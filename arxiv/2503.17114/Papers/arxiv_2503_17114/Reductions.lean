module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Kuntewar, Jayalal Sarma, "Range
   Avoidance in Boolean Circuits via Turan-type Bounds", arXiv:2503.17114,
   https://arxiv.org/abs/2503.17114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17114.Defs
public import CslibFrontier.Computability.Circuit.Encoding.Evaluation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import Papers.arxiv_2503_17114.HypergraphColorings
import CslibFrontier.Computability.Circuit.Encoding.EvaluationTime
import CslibFrontier.Computability.Circuit.Monotone.DualRail
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Circuit Reductions for Monotone and Constant-Locality Range Avoidance

This module formalizes the core circuit reductions and depth-1 special case of the paper:

* **Dual-rail reduction (`Theorem \ref{thm-mon-redn}`)**: `dualRail2n` translates any `n`-input,
  `m`-output De Morgan Boolean circuit into a `2 * n`-input, `m`-output monotone circuit of size
  `2 * c.size` that doubles output locality (`IsNC0 k c → IsMonNC0 (2 * k) (dualRail2n c)`),
  computable in deterministic polynomial time (`computableInPolyTime_dualRailMulti`), yielding
  `thm_mon_redn` and `thm_mon_redn_nc0`.
* **Depth-1 monotone special case (`Proposition \ref{prop:special-case1}`)**:
  `Depth1MonotoneCircuit` and its deterministic polynomial-time range-avoidance solver
  `solveDepth1Monotone` for `m > m₁`, plus composition lifting (`avoidsRange_comp`).
* **Monotone `3`-bit classification (`Theorem \ref{thm-mon-to-maj}`)**: `monotone_three_dichotomy`
  proves every monotone `3`-bit function is either constant, variable-forcing, or `Maj_3`, yielding
  the iterative reduction from `Mon-NC^0_3` to `Maj_3`.
* **Cluster decomposition (`Lemma \ref{obs-cluster}`)**: both linear (`m > n`) and quadratic
  (`m > c * n^2`) stretch versions.
* **Reduction from `2-Inter_3` to `1-Inter_3` (`Lemma \ref{thm-2-inter}`)**: clean direct forcing
  for pairs of `Maj_3` gates sharing two inputs, reducing any `Maj_3` circuit (`m > n`) either to
  direct avoidance or to a `1-Inter_3` circuit preserving `m' > n'`.
-/

public section

namespace Papers.arxiv_2503_17114

open Cslib Cslib.Circuits Finset Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Exact `2n`-Input Dual-Rail Translation (`Theorem \ref{thm-mon-redn}`) -/

/-- Dual-rail wire index on `2 * n` inputs: wire `w` is carried positively by `2 * w` and
negatively by `2 * w + 1`. -/
@[expose]
def railWire2n (pos : Bool) (w : ℕ) : ℕ :=
  2 * w + if pos then 0 else 1

/-- Dual-rail input list for `x`: `[x 0, !x 0, x 1, !x 1, …]` of length `2 * x.length`. -/
@[expose]
def railBits2n (x : List Bool) : List Bool :=
  x.flatMap fun b => [b, !b]

/-- Length of `railBits2n x` is `2 * x.length`. -/
@[simp]
theorem length_railBits2n (x : List Bool) : (railBits2n x).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [railBits2n] at ih ⊢; omega

/-- Appending one bit to `railBits2n`. -/
theorem railBits2n_append (x : List Bool) (v : Bool) :
    railBits2n (x ++ [v]) = railBits2n x ++ [v, !v] := by
  simp [railBits2n]

private theorem getD_railBits2n_pair (x : List Bool) {w : ℕ} (hw : w < x.length) :
    (railBits2n x).getD (2 * w) false = x.getD w false ∧
      (railBits2n x).getD (2 * w + 1) false = !x.getD w false := by
  induction x generalizing w with
  | nil => simp at hw
  | cons b x ih =>
    rcases w with _ | w
    · simp [railBits2n]
    · have hmul : 2 * (w + 1) = 2 * w + 1 + 1 := by omega
      rw [railBits2n, List.flatMap_cons, hmul]
      simpa [railBits2n, List.getD_cons_succ] using ih (by simpa using hw)

/-- Positive rail lookup in `railBits2n`. -/
theorem getD_railBits2n_true (x : List Bool) {w : ℕ} (hw : w < x.length) :
    (railBits2n x).getD (railWire2n true w) false = x.getD w false :=
  (getD_railBits2n_pair x hw).1

/-- Negative rail lookup in `railBits2n`. -/
theorem getD_railBits2n_false (x : List Bool) {w : ℕ} (hw : w < x.length) :
    (railBits2n x).getD (railWire2n false w) false = !x.getD w false :=
  (getD_railBits2n_pair x hw).2

/-- The two monotone gates translating one De Morgan gate on `2 * n` inputs. -/
@[expose]
def dualGates2n (g : Boolean.Op × List ℕ) : List (Monotone.Op × List ℕ) :=
  match g.1 with
  | .const b => [(.const b, []), (.const (!b), [])]
  | .not =>
      [(.or, [railWire2n false (g.2.getD 0 0), railWire2n false (g.2.getD 0 0)]),
        (.or, [railWire2n true (g.2.getD 0 0), railWire2n true (g.2.getD 0 0)])]
  | .and =>
      [(.and, [railWire2n true (g.2.getD 0 0), railWire2n true (g.2.getD 1 0)]),
        (.or, [railWire2n false (g.2.getD 0 0), railWire2n false (g.2.getD 1 0)])]
  | .or =>
      [(.or, [railWire2n true (g.2.getD 0 0), railWire2n true (g.2.getD 1 0)]),
        (.and, [railWire2n false (g.2.getD 0 0), railWire2n false (g.2.getD 1 0)])]

/-- Every De Morgan gate translates to `2` monotone gates. -/
@[simp]
theorem length_dualGates2n (g : Boolean.Op × List ℕ) : (dualGates2n g).length = 2 := by
  rcases g with ⟨_ | _ | _ | _, _⟩ <;> rfl

/-- The `2n`-input dual-rail gate-list translation. -/
@[expose]
def dualCode2n (gates : List (Boolean.Op × List ℕ)) : List (Monotone.Op × List ℕ) :=
  gates.flatMap dualGates2n

/-- `dualCode2n` doubles the gate count. -/
@[simp]
theorem length_dualCode2n (gates : List (Boolean.Op × List ℕ)) :
    (dualCode2n gates).length = 2 * gates.length := by
  induction gates with
  | nil => rfl
  | cons g gates ih =>
    simp only [dualCode2n, List.flatMap_cons, List.length_append, length_dualGates2n,
      List.length_cons] at ih ⊢
    omega

private theorem isCodeFrom_pair_2n {N K : ℕ} {o₁ o₂ : Monotone.Op} {l₁ l₂ : List ℕ}
    (h₁ : l₁.length = Monotone.signature.Arity o₁) (h₂ : l₂.length = Monotone.signature.Arity o₂)
    (hl₁ : ∀ i ∈ l₁, i < N + K) (hl₂ : ∀ i ∈ l₂, i < N + K) :
    Program.IsCodeFrom Monotone.signature N K [(o₁, l₁), (o₂, l₂)] :=
  ⟨⟨h₁, hl₁⟩, ⟨h₂, fun i hi => (hl₂ i hi).trans_le (by omega)⟩, trivial⟩

/-- `dualCode2n` preserves program well-formedness on `2 * n` inputs. -/
theorem isCodeFrom_dualCode2n {n : ℕ} :
    ∀ {k : ℕ} {gates : List (Boolean.Op × List ℕ)},
      Program.IsCodeFrom Boolean.signature n k gates →
        Program.IsCodeFrom Monotone.signature (2 * n) (2 * k) (dualCode2n gates)
  | _, [], _ => trivial
  | k, g :: gates, h => by
    obtain ⟨⟨hlen, hlt⟩, hrest⟩ := h
    rw [show dualCode2n (g :: gates) = dualGates2n g ++ dualCode2n gates from rfl,
      Program.isCodeFrom_append, length_dualGates2n]
    refine ⟨?_, by simpa [Nat.mul_add] using isCodeFrom_dualCode2n hrest⟩
    have hw (j : ℕ) (hj : j < g.2.length) : g.2.getD j 0 < n + k :=
      List.getD_eq_getElem _ _ hj ▸ hlt _ (List.getElem_mem hj)
    rcases g with ⟨_ | _ | _ | _, args⟩ <;> simp only at hlen hw
    · exact isCodeFrom_pair_2n rfl rfl (by simp) (by simp)
    all_goals
      have h₀ := hw 0 (by omega)
      try have h₁ := hw 1 (by omega)
      refine isCodeFrom_pair_2n rfl rfl ?_ ?_ <;>
        simp only [railWire2n, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq] <;>
        omega

private theorem evalCode_pair_2n {σ : Signature} {U : Type*} (I : Interpretation σ U)
    (d : U) (vs : List U) (g₁ g₂ : σ.Op × List ℕ) (h₂ : ∀ i ∈ g₂.2, i < vs.length) :
    evalCode I d vs [g₁, g₂] = vs ++ [I g₁.1 fun a => g₁.2[a.val]?.elim d (vs.getD · d),
      I g₂.1 fun a => g₂.2[a.val]?.elim d (vs.getD · d)] := by
  rw [show [g₁, g₂] = [g₁] ++ [g₂] from rfl, evalCode_append_singleton,
    show [g₁] = [] ++ [g₁] from rfl, evalCode_append_singleton, evalCode_nil]
  have hv : (fun a : Fin (σ.Arity g₂.1) => g₂.2[a.val]?.elim d
      ((vs ++ [I g₁.1 fun a => g₁.2[a.val]?.elim d (vs.getD · d)]).getD · d)) =
      fun a => g₂.2[a.val]?.elim d (vs.getD · d) := by
    funext a
    rcases ha : g₂.2[a.val]? with _ | i
    · rfl
    · simp only [Option.elim]
      rw [List.getD_append _ _ _ _ (h₂ i (List.mem_of_getElem? ha))]
  rw [hv]
  simp

/-- Evaluating `dualCode2n` on `railBits2n x` computes the dual-rail trace of `gates` on `x`. -/
theorem evalCode_dualCode2n (x : List Bool) {gates : List (Boolean.Op × List ℕ)}
    (h : Program.IsCodeFrom Boolean.signature x.length 0 gates) :
    evalCode Monotone.interpretation false (railBits2n x) (dualCode2n gates) =
      railBits2n (evalCode Boolean.interpretation false x gates) := by
  induction gates using List.reverseRecOn with
  | nil => rfl
  | append_singleton gates g ih =>
    rw [Program.isCodeFrom_append] at h
    obtain ⟨hgates, ⟨⟨hlen, hlt⟩, -⟩⟩ := h
    rw [show dualCode2n (gates ++ [g]) = dualCode2n gates ++ dualGates2n g by
        simp [dualCode2n, List.flatMap_append],
      evalCode_append, ih hgates, evalCode_append_singleton]
    set vs := evalCode Boolean.interpretation false x gates
    have hlv : vs.length = x.length + gates.length := length_evalCode _ _ _ _
    have hw (j : ℕ) (hj : j < g.2.length) : g.2.getD j 0 < vs.length := by
      have := List.getD_eq_getElem g.2 0 hj ▸ hlt _ (List.getElem_mem hj)
      omega
    have hlr : (railBits2n vs).length = 2 * vs.length := length_railBits2n vs
    rcases g with ⟨v | _ | _ | _, args⟩ <;> simp only at hlen hw
    · obtain rfl : args = [] := List.length_eq_zero_iff.1 hlen
      rw [railBits2n_append]
      simp only [dualGates2n]
      rw [evalCode_pair_2n _ _ _ _ _ (by simp)]
      change railBits2n vs ++ [_, _] = railBits2n vs ++ [_, _]
      have hB : Boolean.interpretation (Boolean.Op.const v) (fun _ => false) = v := rfl
      simp [Monotone.interpretation, hB]
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hlen
      have ha : a < vs.length := by simpa using hw 0 (by simp)
      have hTa := getD_railBits2n_true vs ha
      have hFa := getD_railBits2n_false vs ha
      simp only [List.getD_eq_getElem?_getD] at hTa hFa
      rw [railBits2n_append]
      simp only [dualGates2n, List.getD_cons_zero]
      rw [evalCode_pair_2n _ _ _ _ _ (by simp [railWire2n]; omega)]
      have hB : Boolean.interpretation Boolean.Op.not
          (fun _ => vs[a]?.getD false) = !(vs[a]?.getD false) := rfl
      simp [Monotone.interpretation, hB, hTa, hFa]
    · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hlen
      have ha : a < vs.length := by simpa using hw 0 (by simp)
      have hb : b < vs.length := by simpa using hw 1 (by simp)
      have hTa := getD_railBits2n_true vs ha; have hFa := getD_railBits2n_false vs ha
      have hTb := getD_railBits2n_true vs hb; have hFb := getD_railBits2n_false vs hb
      simp only [List.getD_eq_getElem?_getD] at hTa hFa hTb hFb
      rw [railBits2n_append]; simp only [dualGates2n, List.getD_cons_zero, List.getD_cons_succ]
      rw [evalCode_pair_2n _ _ _ _ _ (by simp [railWire2n]; omega)]
      have hB : Boolean.interpretation Boolean.Op.and
          (fun a_1 => ([a, b] : List ℕ)[a_1.val]?.elim false (fun x => vs[x]?.getD false)) =
          ((vs[a]?.getD false) && (vs[b]?.getD false)) := rfl
      simp [Monotone.interpretation, hB, hTa, hFa, hTb, hFb]
    · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hlen
      have ha : a < vs.length := by simpa using hw 0 (by simp)
      have hb : b < vs.length := by simpa using hw 1 (by simp)
      have hTa := getD_railBits2n_true vs ha; have hFa := getD_railBits2n_false vs ha
      have hTb := getD_railBits2n_true vs hb; have hFb := getD_railBits2n_false vs hb
      simp only [List.getD_eq_getElem?_getD] at hTa hFa hTb hFb
      rw [railBits2n_append]; simp only [dualGates2n, List.getD_cons_zero, List.getD_cons_succ]
      rw [evalCode_pair_2n _ _ _ _ _ (by simp [railWire2n]; omega)]
      have hB : Boolean.interpretation Boolean.Op.or
          (fun a_1 => ([a, b] : List ℕ)[a_1.val]?.elim false (fun x => vs[x]?.getD false)) =
          ((vs[a]?.getD false) || (vs[b]?.getD false)) := rfl
      simp [Monotone.interpretation, hB, hTa, hFa, hTb, hFb]

private theorem isCodeFrom_circuit_code {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    Program.IsCodeFrom σ n 0 c.code.1 :=
  (Circuit.isSome_ofCode_iff.mp (by rw [Circuit.ofCode_code]; rfl)).1

/-- The `2n`-input dual-rail code of a De Morgan circuit decodes to a valid monotone circuit. -/
theorem isSome_ofCode_dualRail2n {n m : ℕ} (c : Circuit Boolean.signature n m) :
    (Circuit.ofCode (2 * n) m (dualCode2n c.code.1, c.code.2.map (railWire2n true)) :
      Option (Circuit Monotone.signature (2 * n) m)).isSome := by
  rw [Circuit.isSome_ofCode_iff]
  refine ⟨isCodeFrom_dualCode2n (isCodeFrom_circuit_code c), by simp [Circuit.code], fun i hi => ?_⟩
  simp only [Circuit.code, List.mem_map, List.mem_ofFn] at hi
  obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := hi
  have := (c.outputs j).toNat_lt
  have hl := Circuit.length_code_fst c
  simp only [length_dualCode2n, railWire2n, ↓reduceIte]
  omega

/-- The `2n`-input dual-rail monotone circuit associated with a De Morgan Boolean circuit `c`. -/
def dualRail2n {n m : ℕ} (c : Circuit Boolean.signature n m) :
    Circuit Monotone.signature (2 * n) m :=
  (Circuit.ofCode (2 * n) m (dualCode2n c.code.1, c.code.2.map (railWire2n true))).get
    (isSome_ofCode_dualRail2n c)

/-- The serialized code of `dualRail2n c`. -/
theorem code_dualRail2n {n m : ℕ} (c : Circuit Boolean.signature n m) :
    (dualRail2n c).code = (dualCode2n c.code.1, c.code.2.map (railWire2n true)) :=
  Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

/-- `dualRail2n` doubles the gate count. -/
theorem size_dualRail2n {n m : ℕ} (c : Circuit Boolean.signature n m) :
    (dualRail2n c).size = 2 * c.size := by
  rw [← Circuit.length_code_fst, code_dualRail2n, length_dualCode2n, Circuit.length_code_fst]

/-- The `2n`-bit dual-rail input vector corresponding to `x : Fin n → Bool`. -/
def railBitString2n {n : ℕ} (x : Fin n → Bool) : Fin (2 * n) → Bool :=
  fun i => (railBits2n (List.ofFn x)).getD i.val false

theorem ofFn_railBitString2n {n : ℕ} (x : Fin n → Bool) :
    List.ofFn (railBitString2n x) = railBits2n (List.ofFn x) :=
  List.ext_getElem (by simp) fun _ _ h₂ =>
    (List.getElem_ofFn _).trans (List.getD_eq_getElem _ _ h₂)

/-- `dualRail2n c` evaluates identically to `c` on dual-rail inputs. -/
theorem eval_dualRail2n {n m : ℕ} (c : Circuit Boolean.signature n m) (x : Fin n → Bool) :
    (dualRail2n c).eval Monotone.interpretation (railBitString2n x) =
      c.eval Boolean.interpretation x := by
  funext j
  have hout : ((dualRail2n c).outputs j).toNat = railWire2n true (c.outputs j).toNat := by
    simpa [Circuit.code] using congrArg (fun code => code.2[j.val]?) (code_dualRail2n c)
  rw [Circuit.eval_eq_getD _ _ false, Circuit.eval_eq_getD _ _ false, code_dualRail2n,
    hout, ofFn_railBitString2n, evalCode_dualCode2n _ (by simpa using isCodeFrom_circuit_code c)]
  have := (c.outputs j).toNat_lt
  have hl := Circuit.length_code_fst c
  exact getD_railBits2n_true _ (by simp only [length_evalCode, List.length_ofFn]; omega)

/-- Any string avoiding `dualRail2n c` also avoids `c`. -/
theorem avoidsRange_of_dualRail2n {n m : ℕ} (c : Circuit Boolean.signature n m) {y : List Bool}
    (hy : AvoidsRange (dualRail2n c) Monotone.interpretation y) :
    AvoidsRange c Boolean.interpretation y := by
  refine ⟨hy.1, fun x hx => hy.2 (railBitString2n x) ?_⟩
  rwa [eval_dualRail2n]

/-- Helper: mapping an input-support set `S ⊆ Fin n` into `Fin (2 * n)` via `{2i, 2i + 1}`. -/
private def liftSupport2n {n : ℕ} (S : Finset (Fin n)) : Finset (Fin (2 * n)) :=
  S.biUnion fun i => {⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩}

private theorem card_liftSupport2n_le {n : ℕ} (S : Finset (Fin n)) :
    #(liftSupport2n S) ≤ 2 * #S := by
  rw [liftSupport2n]
  refine Finset.card_biUnion_le.trans ?_
  exact (Finset.sum_le_sum fun _ _ => Finset.card_le_two).trans (by simp [mul_comm])

private theorem support_biUnion_fin1 {α : Type*} [DecidableEq α] (f : Fin 1 → Finset α) :
    Finset.univ.biUnion f = f 0 := by
  ext x; simp

private theorem support_biUnion_fin2 {α : Type*} [DecidableEq α] (f : Fin 2 → Finset α) :
    Finset.univ.biUnion f = f 0 ∪ f 1 := by
  ext x; simp [Fin.exists_fin_two]

private theorem evalCode_support_dualCode2n (n : ℕ) :
    ∀ {gates : List (Boolean.Op × List ℕ)},
      Program.IsCodeFrom Boolean.signature n 0 gates →
      let sB := evalCode (supportInterpretation Boolean.signature n) ∅
        (List.ofFn fun i : Fin n => ({i} : Finset (Fin n))) gates
      let sM := evalCode (supportInterpretation Monotone.signature (2 * n)) ∅
        (List.ofFn fun i : Fin (2 * n) => ({i} : Finset (Fin (2 * n)))) (dualCode2n gates)
      ∀ w < sB.length,
        sM.getD (railWire2n true w) ∅ ⊆ liftSupport2n (sB.getD w ∅) ∧
          sM.getD (railWire2n false w) ∅ ⊆ liftSupport2n (sB.getD w ∅) := by
  intro gates h
  induction gates using List.reverseRecOn with
  | nil =>
    intro sB sM w hw
    have hwn : w < n := by simpa [sB] using hw
    have hB : sB.getD w ∅ = {⟨w, hwn⟩} := by
      change (List.ofFn fun i : Fin n => ({i} : Finset (Fin n))).getD w ∅ = _
      rw [List.getD_eq_getElem _ _ (by simp [hwn]), List.getElem_ofFn]
    have hM0 : sM.getD (2 * w) ∅ = {⟨2 * w, by omega⟩} := by
      change (List.ofFn fun i : Fin (2 * n) => ({i} : Finset (Fin (2 * n)))).getD (2 * w) ∅ = _
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    have hM1 : sM.getD (2 * w + 1) ∅ = {⟨2 * w + 1, by omega⟩} := by
      change (List.ofFn fun i : Fin (2 * n) => ({i} : Finset (Fin (2 * n)))).getD (2 * w + 1) ∅ = _
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    simp only [railWire2n, ↓reduceIte, Bool.false_eq_true, Nat.add_zero, hB, hM0, hM1,
      liftSupport2n, Finset.singleton_biUnion]
    exact ⟨by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; left; exact hx,
      by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; right; exact hx⟩
  | append_singleton gates g ih =>
    rw [Program.isCodeFrom_append] at h
    obtain ⟨hgates, ⟨⟨hlen, hlt⟩, -⟩⟩ := h
    have ih' := ih hgates
    intro sB sM
    set sB₀ := evalCode (supportInterpretation Boolean.signature n) ∅
      (List.ofFn fun i : Fin n => ({i} : Finset (Fin n))) gates
    set sM₀ := evalCode (supportInterpretation Monotone.signature (2 * n)) ∅
      (List.ofFn fun i : Fin (2 * n) => ({i} : Finset (Fin (2 * n)))) (dualCode2n gates)
    have hlenB₀ : sB₀.length = n + gates.length := by simp [sB₀]
    have hlenM₀ : sM₀.length = 2 * n + 2 * gates.length := by simp [sM₀]
    have hsB_eq : sB = sB₀ ++ [supportInterpretation Boolean.signature n g.1
        fun a => g.2[a.val]?.elim ∅ (sB₀.getD · ∅)] :=
      evalCode_append_singleton _ _ _ _ _
    have hsM_eq : sM = evalCode (supportInterpretation Monotone.signature (2 * n)) ∅ sM₀
        (dualGates2n g) := by
      dsimp only [sM, dualCode2n]
      rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        evalCode_append]
      rfl
    have hw (j : ℕ) (hj : j < g.2.length) : g.2.getD j 0 < sB₀.length := by
      have := List.getD_eq_getElem g.2 0 hj ▸ hlt _ (List.getElem_mem hj)
      omega
    have hmono : ∀ {A B : Finset (Fin n)}, A ⊆ B → liftSupport2n A ⊆ liftSupport2n B := by
      intro A B hAB x hx
      obtain ⟨i, hiA, hxi⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨i, hAB hiA, hxi⟩
    have hprefix : ∀ w < sB₀.length,
        sM.getD (railWire2n true w) ∅ = sM₀.getD (railWire2n true w) ∅ ∧
        sM.getD (railWire2n false w) ∅ = sM₀.getD (railWire2n false w) ∅ := by
      intro w hwl
      rw [hsM_eq]
      exact ⟨getD_evalCode_of_lt _ _ _ _ (by simp [railWire2n]; omega),
        getD_evalCode_of_lt _ _ _ _ (by simp [railWire2n]; omega)⟩
    intro w hwl
    have hlenB : sB.length = sB₀.length + 1 := by rw [hsB_eq, List.length_append]; simp
    by_cases hltw : w < sB₀.length
    · rw [(hprefix w hltw).1, (hprefix w hltw).2, hsB_eq, List.getD_append _ _ _ _ hltw]
      exact ih' w hltw
    · have hweq : w = sB₀.length := by omega
      subst hweq
      have hBval : sB.getD sB₀.length ∅ =
          supportInterpretation Boolean.signature n g.1
            (fun a => g.2[a.val]?.elim ∅ (sB₀.getD · ∅)) := by
        rw [hsB_eq, List.getD_append_right _ _ _ _ le_rfl]
        simp
      have hpos_idx : railWire2n true sB₀.length = sM₀.length := by simp [railWire2n]; omega
      have hneg_idx : railWire2n false sB₀.length = sM₀.length + 1 := by simp [railWire2n]; omega
      have hsub1 : sM₀.length.succ - sM₀.length = 1 := by omega
      rw [hBval, hpos_idx, hneg_idx, hsM_eq]
      rcases g with ⟨_ | _ | _ | _, args⟩ <;> simp only at hlen hw
      · obtain rfl : args = [] := List.length_eq_zero_iff.1 hlen
        simp only [dualGates2n]
        rw [evalCode_pair_2n _ _ _ _ _ (by simp)]
        simp [supportInterpretation]
      · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hlen
        have ha : a < sB₀.length := by simpa using hw 0 (by simp)
        simp only [dualGates2n, List.getD_cons_zero]
        rw [evalCode_pair_2n _ _ _ _ _ (by simp [railWire2n]; omega)]
        rw [List.getD_append_right _ _ _ _ le_rfl,
          List.getD_append_right _ _ _ _ (Nat.le_succ _), Nat.sub_self, hsub1]
        have hsupNot : supportInterpretation Boolean.signature n Boolean.Op.not
            (fun a_1 => ([a] : List ℕ)[a_1.val]?.elim ∅ (sB₀.getD · ∅)) = sB₀.getD a ∅ := by
          change Finset.univ.biUnion
            (fun a_1 : Fin 1 => ([a] : List ℕ)[a_1.val]?.elim ∅ (sB₀.getD · ∅)) = sB₀.getD a ∅
          rw [support_biUnion_fin1]; rfl
        dsimp only; rw [hsupNot]
        simp only [List.getD_cons_zero, List.getD_cons_succ, supportInterpretation,
          Monotone.signature, support_biUnion_fin2, Fin.val_zero, Fin.val_one,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.elim_some,
          Finset.union_idempotent]
        exact ⟨(ih' a ha).2, (ih' a ha).1⟩
      · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hlen
        have ha : a < sB₀.length := by simpa using hw 0 (by simp)
        have hb : b < sB₀.length := by simpa using hw 1 (by simp)
        simp only [dualGates2n, List.getD_cons_zero, List.getD_cons_succ]
        rw [evalCode_pair_2n _ _ _ _ _ (by simp [railWire2n]; omega),
          List.getD_append_right _ _ _ _ le_rfl,
          List.getD_append_right _ _ _ _ (Nat.le_succ _), Nat.sub_self, hsub1]
        have hsupAnd : supportInterpretation Boolean.signature n Boolean.Op.and
            (fun a_1 => ([a, b] : List ℕ)[a_1.val]?.elim ∅ (sB₀.getD · ∅)) =
            sB₀.getD a ∅ ∪ sB₀.getD b ∅ := by
          change Finset.univ.biUnion
            (fun a_1 : Fin 2 => ([a, b] : List ℕ)[a_1.val]?.elim ∅ (sB₀.getD · ∅)) = _
          rw [support_biUnion_fin2]; rfl
        dsimp only; rw [hsupAnd]
        simp only [List.getD_cons_zero, List.getD_cons_succ, supportInterpretation,
          Monotone.signature, support_biUnion_fin2, Fin.val_zero, Fin.val_one,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.elim_some]
        exact ⟨Finset.union_subset ((ih' a ha).1.trans (hmono Finset.subset_union_left))
            ((ih' b hb).1.trans (hmono Finset.subset_union_right)),
          Finset.union_subset ((ih' a ha).2.trans (hmono Finset.subset_union_left))
            ((ih' b hb).2.trans (hmono Finset.subset_union_right))⟩
      · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hlen
        have ha : a < sB₀.length := by simpa using hw 0 (by simp)
        have hb : b < sB₀.length := by simpa using hw 1 (by simp)
        simp only [dualGates2n, List.getD_cons_zero, List.getD_cons_succ]
        rw [evalCode_pair_2n _ _ _ _ _ (by simp [railWire2n]; omega),
          List.getD_append_right _ _ _ _ le_rfl,
          List.getD_append_right _ _ _ _ (Nat.le_succ _), Nat.sub_self, hsub1]
        have hsupOr : supportInterpretation Boolean.signature n Boolean.Op.or
            (fun a_1 => ([a, b] : List ℕ)[a_1.val]?.elim ∅ (sB₀.getD · ∅)) =
            sB₀.getD a ∅ ∪ sB₀.getD b ∅ := by
          change Finset.univ.biUnion
            (fun a_1 : Fin 2 => ([a, b] : List ℕ)[a_1.val]?.elim ∅ (sB₀.getD · ∅)) = _
          rw [support_biUnion_fin2]; rfl
        dsimp only; rw [hsupOr]
        simp only [List.getD_cons_zero, List.getD_cons_succ, supportInterpretation,
          Monotone.signature, support_biUnion_fin2, Fin.val_zero, Fin.val_one,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.elim_some]
        exact ⟨Finset.union_subset ((ih' a ha).1.trans (hmono Finset.subset_union_left))
            ((ih' b hb).1.trans (hmono Finset.subset_union_right)),
          Finset.union_subset ((ih' a ha).2.trans (hmono Finset.subset_union_left))
            ((ih' b hb).2.trans (hmono Finset.subset_union_right))⟩

/-- `dualRail2n` at most doubles the locality of every output (`NC^0_k → Mon-NC^0_{2k}`). -/
theorem isMonNC0_dualRail2n {n m k : ℕ} {c : Circuit Boolean.signature n m} (hk : IsNC0 k c) :
    IsMonNC0 (2 * k) (dualRail2n c) := by
  intro j
  have hsupB : c.program.wireSupport (c.outputs j) =
      (evalCode (supportInterpretation Boolean.signature n) ∅
        (List.ofFn fun i : Fin n => ({i} : Finset (Fin n))) c.code.1).getD
        (c.outputs j).toNat ∅ :=
    c.eval_eq_getD (supportInterpretation Boolean.signature n) ∅ (fun i => {i}) j
  have hsupM : (dualRail2n c).program.wireSupport ((dualRail2n c).outputs j) =
      (evalCode (supportInterpretation Monotone.signature (2 * n)) ∅
        (List.ofFn fun i : Fin (2 * n) => ({i} : Finset (Fin (2 * n))))
        (dualRail2n c).code.1).getD ((dualRail2n c).outputs j).toNat ∅ :=
    (dualRail2n c).eval_eq_getD (supportInterpretation Monotone.signature (2 * n)) ∅
      (fun i => {i}) j
  have hout : ((dualRail2n c).outputs j).toNat = railWire2n true (c.outputs j).toNat := by
    simpa [Circuit.code] using congrArg (fun code => code.2[j.val]?) (code_dualRail2n c)
  have hlt : (c.outputs j).toNat < (evalCode (supportInterpretation Boolean.signature n) ∅
      (List.ofFn fun i : Fin n => ({i} : Finset (Fin n))) c.code.1).length := by
    have := (c.outputs j).toNat_lt
    have hl := Circuit.length_code_fst c
    simp [length_evalCode, hl, this]
  have hsub := (evalCode_support_dualCode2n n (isCodeFrom_circuit_code c) _ hlt).1
  rw [hsupM, code_dualRail2n, hout]
  rw [← hsupB] at hsub
  exact (Finset.card_le_card hsub).trans ((card_liftSupport2n_le _).trans
    (Nat.mul_le_mul_left 2 (hk j)))

/-- Bundled `MultiBooleanCircuit → MultiMonotoneCircuit` dual-rail reduction. -/
def dualRailMulti (c : MultiBooleanCircuit) : MultiMonotoneCircuit :=
  ⟨2 * c.1, c.2.1, dualRail2n c.2.2⟩

/-- `dualRailMulti` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_dualRailMulti :
    ComputableInPolyTime dualRailMulti encMultiBooleanCircuit encMultiMonotoneCircuit := by
  have hdualGates : ComputableInPolyTime dualGates2n
      (Circuit.encGate Boolean.encOp) (encList (Circuit.encGate Monotone.encOp)) := by
    have harg0 : ComputableInPolyTime (fun g : Boolean.Op × List ℕ => g.2.getD 0 0)
        (Circuit.encGate Boolean.encOp) encNat :=
      listGetD_binary 0 (snd _ _) (const 0)
    have harg1 : ComputableInPolyTime (fun g : Boolean.Op × List ℕ => g.2.getD 1 0)
        (Circuit.encGate Boolean.encOp) encNat :=
      listGetD_binary 0 (snd _ _) (const 1)
    have hpos : ComputableInPolyTime (fun w : ℕ => railWire2n true w) encNat encNat := by
      have : (fun w : ℕ => railWire2n true w) = fun w => 2 * w := funext fun w => by
        simp [railWire2n]
      rw [this]
      fun_prop
    have hneg : ComputableInPolyTime (fun w : ℕ => railWire2n false w) encNat encNat := by
      have : (fun w : ℕ => railWire2n false w) = fun w => 2 * w + 1 := funext fun w => by
        simp [railWire2n]
      rw [this]
      fun_prop
    refine finite_cases (tagEncoding := Boolean.encOp)
      (branch := fun op (g : Boolean.Op × List ℕ) => dualGates2n (op, g.2))
      (fst _ _) fun op => ?_
    cases op with
    | const b => exact const [(Monotone.Op.const b, []), (Monotone.Op.const (!b), [])]
    | not =>
      have hp := hpos.comp harg0
      have hn := hneg.comp harg0
      dsimp only [dualGates2n]
      exact cons' ((const Monotone.Op.or).prod (cons' hn (cons' hn (const []))))
        (cons' ((const Monotone.Op.or).prod (cons' hp (cons' hp (const [])))) (const []))
    | and =>
      have hp0 := hpos.comp harg0
      have hp1 := hpos.comp harg1
      have hn0 := hneg.comp harg0
      have hn1 := hneg.comp harg1
      dsimp only [dualGates2n]
      exact cons' ((const Monotone.Op.and).prod (cons' hp0 (cons' hp1 (const []))))
        (cons' ((const Monotone.Op.or).prod (cons' hn0 (cons' hn1 (const [])))) (const []))
    | or =>
      have hp0 := hpos.comp harg0
      have hp1 := hpos.comp harg1
      have hn0 := hneg.comp harg0
      have hn1 := hneg.comp harg1
      dsimp only [dualGates2n]
      exact cons' ((const Monotone.Op.or).prod (cons' hp0 (cons' hp1 (const []))))
        (cons' ((const Monotone.Op.and).prod (cons' hn0 (cons' hn1 (const [])))) (const []))
  have hdualCode : ComputableInPolyTime dualCode2n
      (encList (Circuit.encGate Boolean.encOp)) (encList (Circuit.encGate Monotone.encOp)) :=
    flatMapWithInput id' (hdualGates.comp (snd _ _))
  have hposNat : ComputableInPolyTime (fun w : ℕ => railWire2n true w) encNat encNat := by
    have : (fun w : ℕ => railWire2n true w) = fun w => 2 * w := funext fun w => by
      simp [railWire2n]
    rw [this]; fun_prop
  have hmapOut : ComputableInPolyTime (List.map (railWire2n true))
      (encList encNat) (encList encNat) :=
    map hposNat
  have hview := computableInPolyTime_multiCircuit_view (σ := Boolean.signature) Boolean.encOp
  have hn2 : ComputableInPolyTime (fun c : MultiBooleanCircuit => 2 * c.1)
      encMultiBooleanCircuit encUnary := by
    have h1 : ComputableInPolyTime (fun c : MultiBooleanCircuit => c.1)
        encMultiBooleanCircuit encUnary := hview.fst'
    have h2 : ComputableInPolyTime (fun c : MultiBooleanCircuit => c.1 + c.1)
        encMultiBooleanCircuit encUnary := unary_add.comp (h1.prod h1)
    convert h2 using 1; funext c; omega
  have hm : ComputableInPolyTime (fun c : MultiBooleanCircuit => c.2.1)
      encMultiBooleanCircuit encUnary := hview.snd'.fst'
  have hcode : ComputableInPolyTime
      (fun c : MultiBooleanCircuit => (dualCode2n c.2.2.code.1,
        c.2.2.code.2.map (railWire2n true)))
      encMultiBooleanCircuit (Circuit.encCode Monotone.encOp) :=
    (hdualCode.comp hview.snd'.snd'.fst').prod (hmapOut.comp hview.snd'.snd'.snd')
  refine (hn2.prod (hm.prod hcode)).of_enc_eq fun c => ?_
  rw [encMultiCircuit_apply, dualRailMulti]
  dsimp only
  rw [code_dualRail2n]

/-- **Theorem (`thm-mon-redn`)**: Any deterministic polynomial-time algorithm for monotone range
avoidance on stretch `m > n` yields a deterministic polynomial-time algorithm for general Boolean
range avoidance on stretch `m > 2 * n`. -/
theorem thm_mon_redn
    (hmon : SolvesAvoidOn (fun c : MultiMonotoneCircuit => c.1 < c.2.1)
      Monotone.interpretation Monotone.encOp) :
    SolvesAvoidOn (fun c : MultiBooleanCircuit => 2 * c.1 < c.2.1)
      Boolean.interpretation Boolean.encOp := by
  obtain ⟨alg, halg, hspec⟩ := hmon
  refine ⟨fun c => alg (dualRailMulti c), halg.comp computableInPolyTime_dualRailMulti, ?_⟩
  intro c hc
  exact avoidsRange_of_dualRail2n c.2.2 (hspec (dualRailMulti c) hc)

/-- **Locality-preserving corollary of `Theorem \ref{thm-mon-redn}`**: Any deterministic
polynomial-time algorithm for `Mon-NC^0_{2k}-Avoid` on stretch `m > n` yields a deterministic
polynomial-time algorithm for `NC^0_k-Avoid` on stretch `m > 2 * n`. -/
theorem thm_mon_redn_nc0 (k : ℕ)
    (hmon : SolvesAvoidOn (fun c : MultiMonotoneCircuit => c.1 < c.2.1 ∧ IsMonNC0 (2 * k) c.2.2)
      Monotone.interpretation Monotone.encOp) :
    SolvesAvoidOn (fun c : MultiBooleanCircuit => 2 * c.1 < c.2.1 ∧ IsNC0 k c.2.2)
      Boolean.interpretation Boolean.encOp := by
  obtain ⟨alg, halg, hspec⟩ := hmon
  refine ⟨fun c => alg (dualRailMulti c), halg.comp computableInPolyTime_dualRailMulti, ?_⟩
  intro c ⟨hc, hk⟩
  exact avoidsRange_of_dualRail2n c.2.2 (hspec (dualRailMulti c) ⟨hc, isMonNC0_dualRail2n hk⟩)

/-! ### 2. Depth-1 Monotone Special Case (`Proposition \ref{prop:special-case1}`) -/

/-- A depth-`1` unbounded-fan-in monotone circuit on `numInputs` input wires: each output gate
`(isAnd, inputs)` computes the unbounded `AND` (`isAnd = true`) or `OR` (`isAnd = false`) of the
listed input wire indices (`< numInputs`). -/
@[ext]
structure Depth1MonotoneCircuit where
  /-- Number of input wires `m₁`. -/
  numInputs : ℕ
  /-- Output gates `(isAnd, inputs)`. -/
  gates : List (Bool × List ℕ)
  deriving DecidableEq

/-- Binary encoding of `Depth1MonotoneCircuit`: `numInputs` in unary, followed by framed gates. -/
enc_structure encDepth1Monotone : Depth1MonotoneCircuit where
  numInputs : encUnary,
  gates : (encList (encPair encBool (encList encNat)))

/-- Evaluate one depth-`1` monotone gate on input `x : ℕ → Bool`. -/
@[expose]
def evalDepth1Gate (x : ℕ → Bool) (g : Bool × List ℕ) : Bool :=
  if g.1 then g.2.all x else g.2.any x

/-- Evaluating an `And` depth-`1` gate. -/
@[simp] theorem evalDepth1Gate_true (x : ℕ → Bool) (vs : List ℕ) :
    evalDepth1Gate x (true, vs) = vs.all x := rfl

/-- Evaluating an `Or` depth-`1` gate. -/
@[simp] theorem evalDepth1Gate_false (x : ℕ → Bool) (vs : List ℕ) :
    evalDepth1Gate x (false, vs) = vs.any x := rfl

/-- Evaluate all outputs of a depth-`1` monotone circuit on `x : Fin c.numInputs → Bool`. -/
@[expose]
def Depth1MonotoneCircuit.eval (c : Depth1MonotoneCircuit) (x : Fin c.numInputs → Bool) :
    List Bool :=
  c.gates.map fun g => evalDepth1Gate (fun i => if h : i < c.numInputs then x ⟨i, h⟩ else false) g

/-- Composition lifting for range avoidance: any string avoiding `D₁` also avoids `D₁ ∘ D_hat`. -/
theorem avoidsRange_comp {n m₁ : ℕ} (D₁ : Depth1MonotoneCircuit) (hm₁ : D₁.numInputs = m₁)
    (D_hat : (Fin n → Bool) → Fin m₁ → Bool) {y : List Bool}
    (hy : y.length = D₁.gates.length ∧ ∀ z : Fin D₁.numInputs → Bool, D₁.eval z ≠ y) :
    y.length = D₁.gates.length ∧ ∀ x : Fin n → Bool, D₁.eval (hm₁ ▸ D_hat x) ≠ y :=
  ⟨hy.1, fun x => hy.2 (hm₁ ▸ D_hat x)⟩

/-- One step of the greedy depth-`1` monotone avoidance solver: state is `(env, out, done)` where
`env : List (Option Bool)` has length `numInputs`, `out : List Bool` accumulates output bits in
order, and `done : Bool` indicates that a contradiction was already forced. -/
private def depth1Step (m₁ : ℕ) (st : List (Option Bool) × List Bool × Bool)
    (g : Bool × List ℕ) : List (Option Bool) × List Bool × Bool :=
  let env := st.1
  let out := st.2.1
  let done := st.2.2
  if done then (env, out ++ [false], true)
  else
    let valid := g.2.filter (· < m₁)
    if g.1 then
      -- AND gate: check if any input is already `some false` or outside `< m₁` (defaults to false).
      let hasOutOfBounds := g.2.any (fun i => !(i < m₁))
      let hasFalse := valid.any (fun i => env.getD i none == some false)
      if hasOutOfBounds || hasFalse then
        (env, out ++ [true], true)
      else
        let free := valid.filter (fun i => env.getD i none == none)
        if free.isEmpty then
          (env, out ++ [false], true)
        else
          let env' := (List.range m₁).map fun i =>
            if free.contains i then some true else env.getD i none
          (env', out ++ [true], false)
    else
      -- OR gate: check if any valid input is already `some true`.
      let hasTrue := valid.any (fun i => env.getD i none == some true)
      if hasTrue then
        (env, out ++ [false], true)
      else
        let free := valid.filter (fun i => env.getD i none == none)
        if free.isEmpty then
          (env, out ++ [true], true)
        else
          let env' := (List.range m₁).map fun i =>
            if free.contains i then some false else env.getD i none
          (env', out ++ [false], false)

/-- Deterministic polynomial-time solver for depth-`1` monotone range avoidance (`m > m₁`). -/
def solveDepth1Monotone (c : Depth1MonotoneCircuit) : List Bool :=
  (c.gates.foldl (depth1Step c.numInputs) (List.replicate c.numInputs none, [], false)).2.1

/-- An assignment `x : Fin m₁ → Bool` agrees with partial environment `env : List (Option Bool)`. -/
private def AgreesWithEnv {m₁ : ℕ} (x : Fin m₁ → Bool) (env : List (Option Bool)) : Prop :=
  ∀ (i : Fin m₁) (b : Bool), env.getD i.val none = some b → x i = b

private theorem depth1Step_invariant {m₁ : ℕ} (gates : List (Bool × List ℕ))
    (env : List (Option Bool)) (out : List Bool) (done : Bool)
    (hlen : env.length = m₁) :
    let res := gates.foldl (depth1Step m₁) (env, out, done)
    res.1.length = m₁ ∧
    res.2.1.length = out.length + gates.length ∧
    (done = true → res.2.2 = true) ∧
    (res.2.2 = false →
      res.1.count none + gates.length ≤ env.count none) ∧
    (∀ x : Fin m₁ → Bool,
      AgreesWithEnv x env →
      (done = false) →
      (gates.map fun g => evalDepth1Gate (fun i => if h : i < m₁ then x ⟨i, h⟩ else false) g) =
        res.2.1.drop out.length →
      res.2.2 = false ∧ AgreesWithEnv x res.1) := by
  induction gates generalizing env out done with
  | nil =>
    refine ⟨hlen, by simp, id, fun _ => by simp, fun x hx hd _ => ⟨hd, hx⟩⟩
  | cons g gs ih =>
    dsimp only [List.foldl_cons]
    set st₁ := depth1Step m₁ (env, out, done) g
    -- Analyze one step `st₁ = depth1Step m₁ (env, out, done) g`.
    have hstep_len : st₁.1.length = m₁ := by
      dsimp only [st₁, depth1Step]
      split_ifs <;> simp [hlen]
    have hstep_out : st₁.2.1.length = out.length + 1 := by
      dsimp only [st₁, depth1Step]
      split_ifs <;> simp
    have hstep_done : done = true → st₁.2.2 = true := by
      intro hd; simp [st₁, depth1Step, hd]
    have hstep_count : st₁.2.2 = false → st₁.1.count none + 1 ≤ env.count none := by
      intro hnd
      have hd0 : done = false := by
        cases h : done
        · rfl
        · exfalso; have := hstep_done h; simp [this] at hnd
      dsimp only [st₁, depth1Step] at hnd ⊢
      rw [hd0] at hnd ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hnd ⊢
      have hcount_drop : ∀ (S : List ℕ) (b : Bool), S ≠ [] →
          (∀ i ∈ S, i < m₁ ∧ env.getD i none = none) →
          ((List.range m₁).map
              fun i => if S.contains i then some b else env.getD i none).count none +
            1 ≤ env.count none := by
        intro S b hSne hS
        -- Pick `i₀ ∈ S`.
        obtain ⟨i₀, hi₀S⟩ : ∃ i₀, i₀ ∈ S := List.exists_mem_of_ne_nil S hSne
        have ⟨hi₀lt, hi₀none⟩ := hS i₀ hi₀S
        let f : ℕ → Option Bool := fun i => if S.contains i then some b else env.getD i none
        have hlen_env : env = (List.range m₁).map (fun i => env.getD i none) := by
          refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
          rw [List.getElem_map, List.getElem_range]
          exact (List.getD_eq_getElem env none hi₁).symm
        have hsub : ((List.range m₁).filter (fun i => f i == none)).length + 1 ≤
            ((List.range m₁).filter (fun i => env.getD i none == none)).length := by
          have hsub_fin : ((List.range m₁).filter (fun i => f i == none)).toFinset ⊂
              ((List.range m₁).filter (fun i => env.getD i none == none)).toFinset := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨i₀, ?_, ?_⟩
              · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq]
                exact ⟨hi₀lt, hi₀none⟩
              · simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq, f,
                  List.contains_iff_mem.mpr hi₀S, ↓reduceIte, not_and]
                intro _ h; cases h
            · intro i hi
              simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq] at hi ⊢
              refine ⟨hi.1, ?_⟩
              dsimp only [f] at hi
              split_ifs at hi with hmem
              · cases hi.2
              · exact hi.2
          have hnodup₁ : ((List.range m₁).filter (fun i => f i == none)).Nodup :=
            (List.nodup_range).filter _
          have hnodup₂ : ((List.range m₁).filter (fun i => env.getD i none == none)).Nodup :=
            (List.nodup_range).filter _
          have hcard := Finset.card_lt_card hsub_fin
          rw [List.toFinset_card_of_nodup hnodup₁, List.toFinset_card_of_nodup hnodup₂] at hcard
          omega
        have hcnt_eq : ∀ (l : List ℕ) (h : ℕ → Option Bool),
            (l.map h).count none = (l.filter (fun i => h i == none)).length := by
          intro l h
          induction l with
          | nil => rfl
          | cons a t iht =>
            simp only [List.map_cons, List.count_cons, List.filter_cons]
            cases h a <;> simp [iht]
        rw [hcnt_eq (List.range m₁) f]
        conv_rhs => rw [hlen_env, hcnt_eq (List.range m₁) (fun i => env.getD i none)]
        exact hsub
      split_ifs at hnd ⊢ with hg1 hbad1 hfree1 hbad2 hfree2
      · exact hcount_drop _ true (by simpa [List.isEmpty_iff] using hfree1) (fun i hi => by
          simp only [List.mem_filter, decide_eq_true_eq, beq_iff_eq] at hi
          exact ⟨hi.1.2, hi.2⟩)
      · exact hcount_drop _ false (by simpa [List.isEmpty_iff] using hfree2) (fun i hi => by
          simp only [List.mem_filter, decide_eq_true_eq, beq_iff_eq] at hi
          exact ⟨hi.1.2, hi.2⟩)
    have hstep_sound : ∀ x : Fin m₁ → Bool, AgreesWithEnv x env → done = false →
        evalDepth1Gate (fun i => if h : i < m₁ then x ⟨i, h⟩ else false) g =
          st₁.2.1.getD out.length false →
        st₁.2.2 = false ∧ AgreesWithEnv x st₁.1 := by
      intro x hx hd hev
      dsimp only [st₁, depth1Step] at hev ⊢
      rw [hd] at hev ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hev ⊢
      split_ifs at hev ⊢ with hg1 hbad1 hfree1 hbad2 hfree2
      · -- AND gate with OOB or false input evaluates to `false`, but output is `true`!
        rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero] at hev
        simp only [evalDepth1Gate, hg1, ↓reduceIte, List.all_eq_true] at hev
        simp only [Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          List.mem_filter, decide_eq_true_eq, beq_iff_eq] at hbad1
        rcases hbad1 with ⟨i, hig, hnotlt⟩ | ⟨i, ⟨hig, hilt⟩, hfalse⟩
        · have := hev i hig
          simp [hnotlt] at this
        · have := hev i hig
          have hxi := hx ⟨i, hilt⟩ false hfalse
          simp [hilt, hxi] at this
      · -- AND gate with all inputs already `some true` evaluates to `true`, but output is `false`!
        rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero] at hev
        simp only [evalDepth1Gate, hg1, ↓reduceIte] at hev
        have hex : ∃ i ∈ g.2, (if h : i < m₁ then x ⟨i, h⟩ else false) = false := by
          have hnot : ¬ g.2.all (fun i => if h : i < m₁ then x ⟨i, h⟩ else false) = true := by
            simp [hev]
          rw [List.all_eq_true] at hnot
          push Not at hnot
          obtain ⟨i, hig, hne⟩ := hnot
          exact ⟨i, hig, Bool.eq_false_of_not_eq_true hne⟩
        obtain ⟨i, hig, hfalse⟩ := hex
        simp only [Bool.or_eq_true, not_or, List.any_eq_true, not_exists, not_and,
          Bool.not_eq_true', decide_eq_false_iff_not, not_not, List.mem_filter,
          decide_eq_true_eq, beq_iff_eq] at hbad1
        have hilt : i < m₁ := hbad1.1 i hig
        have hne_f : env.getD i none ≠ some false := hbad1.2 i ⟨hig, hilt⟩
        have hne_n : env.getD i none ≠ none := by
          intro hnone
          have hmem : i ∈ (g.2.filter (· < m₁)).filter (fun j => env.getD j none == none) :=
            List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hig, decide_eq_true hilt⟩,
              by rw [hnone]; rfl⟩
          rw [List.isEmpty_iff.mp hfree1] at hmem
          cases hmem
        have htrue : env.getD i none = some true := by
          cases hval : env.getD i none with
          | none => exact absurd hval hne_n
          | some b => cases b with
            | false => exact absurd hval hne_f
            | true => rfl
        have hxi := hx ⟨i, hilt⟩ true htrue
        simp [hilt, hxi] at hfalse
      · -- AND gate assigned `true`: forces every free input to `true`.
        rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero] at hev
        simp only [evalDepth1Gate, hg1, ↓reduceIte, List.all_eq_true] at hev
        refine ⟨rfl, fun i b hb => ?_⟩
        rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range] at hb
        split_ifs at hb with hmem
        · cases hb
          have hmem' := List.contains_iff_mem.mp hmem
          have hig := (List.mem_filter.mp (List.mem_filter.mp hmem').1).1
          have := hev i.val hig
          simpa [i.isLt] using this
        · exact hx i b hb
      · -- OR gate with a `some true` input evaluates to `true`, but output is `false`!
        rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero] at hev
        simp only [evalDepth1Gate, hg1, Bool.false_eq_true, ↓reduceIte,
          List.any_eq_false] at hev
        simp only [List.any_eq_true, List.mem_filter, decide_eq_true_eq, beq_iff_eq] at hbad2
        obtain ⟨i, ⟨hig, hilt⟩, htrue⟩ := hbad2
        have := hev i hig
        have hxi := hx ⟨i, hilt⟩ true htrue
        simp [hilt, hxi] at this
      · -- OR gate with all valid inputs already `some false`: evaluates to `false`, output `true`.
        rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero] at hev
        simp only [evalDepth1Gate, hg1, Bool.false_eq_true, ↓reduceIte,
          List.any_eq_true] at hev
        obtain ⟨i, hig, htrue⟩ := hev
        by_cases hilt : i < m₁
        · simp only [List.any_eq_true, not_exists, not_and, List.mem_filter,
            decide_eq_true_eq, beq_iff_eq] at hbad2
          have hne_t : env.getD i none ≠ some true := hbad2 i ⟨hig, hilt⟩
          have hne_n : env.getD i none ≠ none := by
            intro hnone
            have hmem : i ∈ (g.2.filter (· < m₁)).filter (fun j => env.getD j none == none) :=
              List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hig, decide_eq_true hilt⟩,
                by rw [hnone]; rfl⟩
            rw [List.isEmpty_iff.mp hfree2] at hmem
            cases hmem
          have hfalse : env.getD i none = some false := by
            cases hval : env.getD i none with
            | none => exact absurd hval hne_n
            | some b => cases b with
              | false => rfl
              | true => exact absurd hval hne_t
          have hxi := hx ⟨i, hilt⟩ false hfalse
          simp [hilt, hxi] at htrue
        · simp [hilt] at htrue
      · -- OR gate assigned `false`: forces every free input to `false`.
        rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero] at hev
        simp only [evalDepth1Gate, hg1, Bool.false_eq_true, ↓reduceIte,
          List.any_eq_false] at hev
        refine ⟨rfl, fun i b hb => ?_⟩
        rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range] at hb
        split_ifs at hb with hmem
        · cases hb
          have hmem' := List.contains_iff_mem.mp hmem
          have hig := (List.mem_filter.mp (List.mem_filter.mp hmem').1).1
          have := hev i.val hig
          simpa [i.isLt] using this
        · exact hx i b hb
    -- Combine one step with IH on `gs`.
    have hrest := ih st₁.1 st₁.2.1 st₁.2.2 hstep_len
    change let res := gs.foldl (depth1Step m₁) st₁
      res.1.length = m₁ ∧
      res.2.1.length = st₁.2.1.length + gs.length ∧
      (st₁.2.2 = true → res.2.2 = true) ∧
      (res.2.2 = false → res.1.count none + gs.length ≤ st₁.1.count none) ∧
      (∀ x : Fin m₁ → Bool, AgreesWithEnv x st₁.1 → st₁.2.2 = false →
        (gs.map fun g => evalDepth1Gate (fun i => if h : i < m₁ then x ⟨i, h⟩ else false) g) =
          res.2.1.drop st₁.2.1.length →
        res.2.2 = false ∧ AgreesWithEnv x res.1) at hrest
    have hpref : ∀ (l : List (Bool × List ℕ)) (s : List (Option Bool) × List Bool × Bool),
        s.2.1 <+: (l.foldl (depth1Step m₁) s).2.1 := by
      intro l
      induction l with
      | nil => intro s; exact List.prefix_refl _
      | cons g' gs' ihp =>
        intro s
        have h1 : s.2.1 <+: (depth1Step m₁ s g').2.1 := by
          dsimp only [depth1Step]; split_ifs <;> exact List.prefix_append _ _
        exact h1.trans (ihp _)
    refine ⟨hrest.1, by rw [hrest.2.1, hstep_out]; simp; omega,
      fun hd => hrest.2.2.1 (hstep_done hd),
      fun hnd => ?_, fun x hx hd hmatch => ?_⟩
    · have hst₁_nd : st₁.2.2 = false := by
        cases h : st₁.2.2
        · rfl
        · exfalso; have := hrest.2.2.1 h; simp [this] at hnd
      have h1 := hstep_count hst₁_nd
      have h2 := hrest.2.2.2.1 hnd
      simp only [List.length_cons]; omega
    · have hget0 : evalDepth1Gate (fun i => if h : i < m₁ then x ⟨i, h⟩ else false) g =
          st₁.2.1.getD out.length false := by
        have h1 := congrArg (fun l => l.getD 0 false) hmatch
        simp only [List.map_cons, List.getD_cons_zero] at h1
        obtain ⟨suf, hsuf⟩ := hpref gs st₁
        have hlt_out : out.length < st₁.2.1.length := by omega
        have hdrop : (gs.foldl (depth1Step m₁) st₁).2.1.drop out.length =
            st₁.2.1.drop out.length ++ suf := by
          rw [← hsuf, List.drop_append_of_le_length hlt_out.le]
        rw [hdrop, List.getD_append _ _ _ _ (by simp; omega)] at h1
        rw [h1, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_drop,
          List.getD_eq_getElem _ _ hlt_out]
        simp
      obtain ⟨hst₁_nd, hx₁⟩ := hstep_sound x hx hd hget0
      have hmatch_tail : (gs.map fun g' =>
            evalDepth1Gate (fun i => if h : i < m₁ then x ⟨i, h⟩ else false) g') =
          (gs.foldl (depth1Step m₁) st₁).2.1.drop st₁.2.1.length := by
        have htail := congrArg List.tail hmatch
        simp only [List.map_cons, List.tail_cons, List.tail_drop] at htail
        rwa [hstep_out]
      exact hrest.2.2.2.2 x hx₁ hst₁_nd hmatch_tail

/-- **Correctness of `solveDepth1Monotone` (`Proposition \ref{prop:special-case1}`)**: Whenever
`c.numInputs < c.gates.length`, `solveDepth1Monotone c` avoids the range of `c`. -/
theorem solveDepth1Monotone_avoids {c : Depth1MonotoneCircuit}
    (hm : c.numInputs < c.gates.length) :
    (solveDepth1Monotone c).length = c.gates.length ∧
      ∀ x : Fin c.numInputs → Bool, c.eval x ≠ solveDepth1Monotone c := by
  have hinv := depth1Step_invariant c.gates (List.replicate c.numInputs none) [] false
    (List.length_replicate)
  refine ⟨by simpa [solveDepth1Monotone] using hinv.2.1, fun x hx => ?_⟩
  have hres := hinv.2.2.2.2 x (fun i b hb => by
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_replicate] at hb
    cases hb) rfl (by simpa [Depth1MonotoneCircuit.eval, solveDepth1Monotone] using hx)
  have hcnt := hinv.2.2.2.1 hres.1
  rw [List.count_replicate_self] at hcnt
  omega

/-- **Polynomial-time computability of `solveDepth1Monotone` (`Proposition 1`)**:
`solveDepth1Monotone` runs in deterministic polynomial time. -/
theorem computableInPolyTime_solveDepth1Monotone :
    ComputableInPolyTime solveDepth1Monotone encDepth1Monotone encBits := by
  let encOpt := encOption encBool
  let encSt := encPair (encList encOpt) (encPair encBits encBool)
  let encG := encPair encBool (encList encNat)
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × (List (Option Bool) × List Bool × Bool)) × (Bool × List ℕ) =>
        depth1Step p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encSt) encG) encSt := by
    have hm₁ : ComputableInPolyTime
        (fun p : (ℕ × (List (Option Bool) × List Bool × Bool)) × (Bool × List ℕ) => p.1.1)
        (encPair (encPair encUnary encSt) encG) encUnary := by fun_prop
    have henv : ComputableInPolyTime
        (fun p : (ℕ × (List (Option Bool) × List Bool × Bool)) × (Bool × List ℕ) => p.1.2.1)
        (encPair (encPair encUnary encSt) encG) (encList encOpt) := by fun_prop
    have hout : ComputableInPolyTime
        (fun p : (ℕ × (List (Option Bool) × List Bool × Bool)) × (Bool × List ℕ) => p.1.2.2.1)
        (encPair (encPair encUnary encSt) encG) encBits := by fun_prop
    have hdone : ComputableInPolyTime
        (fun p : (ℕ × (List (Option Bool) × List Bool × Bool)) × (Bool × List ℕ) => p.1.2.2.2)
        (encPair (encPair encUnary encSt) encG) encBool := by fun_prop
    have hg1 : ComputableInPolyTime
        (fun p : (ℕ × (List (Option Bool) × List Bool × Bool)) × (Bool × List ℕ) => p.2.1)
        (encPair (encPair encUnary encSt) encG) encBool := by fun_prop
    have hg2 : ComputableInPolyTime
        (fun p : (ℕ × (List (Option Bool) × List Bool × Bool)) × (Bool × List ℕ) => p.2.2)
        (encPair (encPair encUnary encSt) encG) (encList encNat) := by fun_prop
    have hvalid : ComputableInPolyTime
        (fun p : (ℕ × (List (Option Bool) × List Bool × Bool)) × (Bool × List ℕ) =>
          p.2.2.filter (· < p.1.1))
        (encPair (encPair encUnary encSt) encG) (encList encNat) := by
      refine filterWithInput hg2 ?_
      have hlt : ComputableInPolyTime
          (fun q : ((ℕ × (List (Option Bool) × List Bool × Bool)) × (Bool × List ℕ)) × ℕ =>
            decide (q.2 < q.1.1.1))
          (encPair (encPair (encPair encUnary encSt) encG) encNat) encBool := by
        exact binary_lt' (snd _ _) (unary_to_binary.comp (hm₁.comp (fst _ _)))
      exact hlt
    have hoob : ComputableInPolyTime
        (fun p : (ℕ × (List (Option Bool) × List Bool × Bool)) × (Bool × List ℕ) =>
          p.2.2.any (fun i => !(i < p.1.1)))
        (encPair (encPair encUnary encSt) encG) encBool := by
      refine anyWithInput hg2 ?_
      exact bool_not.comp (binary_lt' (snd _ _) (unary_to_binary.comp (hm₁.comp (fst _ _))))
    have hhasVal (b : Bool) : ComputableInPolyTime
        (fun p : (ℕ × (List (Option Bool) × List Bool × Bool)) × (Bool × List ℕ) =>
          (p.2.2.filter (· < p.1.1)).any (fun i => p.1.2.1.getD i none == some b))
        (encPair (encPair encUnary encSt) encG) encBool := by
      refine anyWithInput hvalid ?_
      exact (listGetD_binary (encA := encOpt) none (henv.comp (fst _ _)) (snd _ _)).beq
        (const (some b))
    have hfree : ComputableInPolyTime
        (fun p : (ℕ × (List (Option Bool) × List Bool × Bool)) × (Bool × List ℕ) =>
          (p.2.2.filter (· < p.1.1)).filter (fun i => p.1.2.1.getD i none == none))
        (encPair (encPair encUnary encSt) encG) (encList encNat) := by
      refine filterWithInput hvalid ?_
      exact (listGetD_binary (encA := encOpt) none (henv.comp (fst _ _)) (snd _ _)).beq
        (const none)
    have hupd (b : Bool) : ComputableInPolyTime
        (fun p : (ℕ × (List (Option Bool) × List Bool × Bool)) × (Bool × List ℕ) =>
          (List.range p.1.1).map fun i =>
            if ((p.2.2.filter (· < p.1.1)).filter (fun j => p.1.2.1.getD j none == none)).contains i
            then some b else p.1.2.1.getD i none)
        (encPair (encPair encUnary encSt) encG) (encList encOpt) := by
      refine mapWithInput (range.comp hm₁) ?_
      have hcont : ComputableInPolyTime
          (fun q : ((ℕ × (List (Option Bool) × List Bool × Bool)) × (Bool × List ℕ)) × ℕ =>
            ((q.1.2.2.filter (· < q.1.1.1)).filter
              (fun j => q.1.1.2.1.getD j none == none)).contains q.2)
          (encPair (encPair (encPair encUnary encSt) encG) encUnary) encBool := by
        have hmem : ComputableInPolyTime
            (fun q : ((ℕ × (List (Option Bool) × List Bool × Bool)) × (Bool × List ℕ)) × ℕ =>
              ((q.1.2.2.filter (· < q.1.1.1)).filter
                (fun j => q.1.1.2.1.getD j none == none)).any (· == q.2))
            (encPair (encPair (encPair encUnary encSt) encG) encUnary) encBool := by
          refine anyWithInput (hfree.comp (fst _ _)) ?_
          exact (snd _ _).beq (unary_to_binary.comp ((snd _ _).comp (fst _ _)))
        have hcont_eq :
            (fun q : ((ℕ × (List (Option Bool) × List Bool × Bool)) × (Bool × List ℕ)) × ℕ =>
              ((q.1.2.2.filter (· < q.1.1.1)).filter
                (fun j => q.1.1.2.1.getD j none == none)).any (· == q.2)) =
            (fun q : ((ℕ × (List (Option Bool) × List Bool × Bool)) × (Bool × List ℕ)) × ℕ =>
              ((q.1.2.2.filter (· < q.1.1.1)).filter
                (fun j => q.1.1.2.1.getD j none == none)).contains q.2) := by
          funext q
          rw [List.contains_eq_any_beq]
          congr 1; funext a
          rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, eq_comm]
        exact hcont_eq ▸ hmem
      have hget : ComputableInPolyTime
          (fun q : ((ℕ × (List (Option Bool) × List Bool × Bool)) × (Bool × List ℕ)) × ℕ =>
            q.1.1.2.1.getD q.2 none)
          (encPair (encPair (encPair encUnary encSt) encG) encUnary) encOpt :=
        listGetDWithInput (henv.comp (fst _ _)) (snd _ _) none
      exact hcont.ite (const (some b)) hget
    unfold depth1Step
    exact hdone.ite (henv.prod ((hout.bitsAppend (const [false])).prod (const true)))
      (hg1.ite
        ((bool_or' hoob (hhasVal false)).ite
          (henv.prod ((hout.bitsAppend (const [true])).prod (const true)))
          ((listIsEmpty' encNat |>.comp hfree).ite
            (henv.prod ((hout.bitsAppend (const [false])).prod (const true)))
            ((hupd true).prod ((hout.bitsAppend (const [true])).prod (const false)))))
        ((hhasVal true).ite
          (henv.prod ((hout.bitsAppend (const [false])).prod (const true)))
          ((listIsEmpty' encNat |>.comp hfree).ite
            (henv.prod ((hout.bitsAppend (const [true])).prod (const true)))
            ((hupd false).prod ((hout.bitsAppend (const [false])).prod (const false))))))
  -- Bound the encoded state length on all reachable prefixes.
  have hopt_len : ∀ o : Option Bool, (encOpt o).length ≤ 4 := by
    intro o; rcases o with _ | (_ | _) <;> decide
  have hlist_opt_len : ∀ l : List (Option Bool), (encList encOpt l).length ≤ 9 * l.length := by
    intro l
    induction l with
    | nil => rw [encList_nil]; simp
    | cons a t iht =>
      rw [encList_cons, List.length_append, length_frame]
      have := hopt_len a
      simp only [List.length_cons]
      omega
  have hnum_poly : ComputableInPolyTime (fun c : Depth1MonotoneCircuit => c.numInputs)
      encDepth1Monotone encUnary := by fun_prop
  have hlen_poly : ComputableInPolyTime (fun c : Depth1MonotoneCircuit => c.gates.length)
      encDepth1Monotone encUnary := by fun_prop
  have hfold := ComputableInPolyTime.foldlWith (encIn := encDepth1Monotone) (encA := encG)
    (encB := encSt) (encL := encList encG) (encP := encUnary)
    (par := fun c : Depth1MonotoneCircuit => c.numInputs)
    (list := fun c : Depth1MonotoneCircuit => c.gates)
    (init := fun c : Depth1MonotoneCircuit => (List.replicate c.numInputs none, [], false))
    (step := depth1Step)
    hnum_poly (by fun_prop)
    ((ComputableInPolyTime.replicate hnum_poly (const none)).prod
      ((const []).prod (const false)))
    hstep
    (B := fun c => 2 * (9 * c.numInputs) + 1 + (2 * c.gates.length + 1 + 1))
    (by
      obtain ⟨_, d1, -, c1, h1⟩ := hnum_poly.exists_degree
      obtain ⟨_, d2, -, c2, h2⟩ := hlen_poly.exists_degree
      refine PolyBounded.of_forall_le (18 * c1 + 2 * c2 + 3) (max d1 d2) fun c => ?_
      have h1' : c.numInputs ≤ c1 * ((encDepth1Monotone c).length + 1) ^ d1 := by
        simpa [encUnary_apply] using h1 c
      have h2' : c.gates.length ≤ c2 * ((encDepth1Monotone c).length + 1) ^ d2 := by
        simpa [encUnary_apply] using h2 c
      have hpow1 : ((encDepth1Monotone c).length + 1) ^ d1 ≤
          ((encDepth1Monotone c).length + 1) ^ max d1 d2 :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
      have hpow2 : ((encDepth1Monotone c).length + 1) ^ d2 ≤
          ((encDepth1Monotone c).length + 1) ^ max d1 d2 :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
      have hpow0 : 1 ≤ ((encDepth1Monotone c).length + 1) ^ max d1 d2 :=
        Nat.one_le_pow _ _ (Nat.succ_pos _)
      have ha := h1'.trans (Nat.mul_le_mul_left c1 hpow1)
      have hb := h2'.trans (Nat.mul_le_mul_left c2 hpow2)
      nlinarith)
    (fun c i hi => by
      have hinv := depth1Step_invariant (c.gates.take i) (List.replicate c.numInputs none) [] false
        List.length_replicate
      have h1 : (encList encOpt
          (((c.gates.take i).foldl (depth1Step c.numInputs)
            (List.replicate c.numInputs none, [], false)).1)).length ≤ 9 * c.numInputs := by
        have := hlist_opt_len (((c.gates.take i).foldl (depth1Step c.numInputs)
          (List.replicate c.numInputs none, [], false)).1)
        omega
      have h2 : (((c.gates.take i).foldl (depth1Step c.numInputs)
          (List.replicate c.numInputs none, [], false)).2.1).length ≤ c.gates.length := by
        have := hinv.2.1
        rw [List.length_nil, Nat.zero_add, List.length_take, Nat.min_eq_left hi] at this
        omega
      have h3 : (encBool (((c.gates.take i).foldl (depth1Step c.numInputs)
          (List.replicate c.numInputs none, [], false)).2.2)).length = 1 := by
        cases (((c.gates.take i).foldl (depth1Step c.numInputs)
          (List.replicate c.numInputs none, [], false)).2.2) <;> rfl
      simp only [encSt, length_encPair, encBits_apply]
      omega)
  exact hfold.snd'.fst'

/-! ### 3. Monotone `3`-Bit Dichotomy (`Theorem \ref{thm-mon-to-maj}`) -/

/-- **Monotone `3`-bit dichotomy (`Theorem \ref{thm-mon-to-maj}`)**: Every monotone Boolean function
`f : (Fin 3 → Bool) → Bool` is either:
1. Constant (`∀ x, f x = b`),
2. Variable-forcing (`∃ b r c, ∀ x, f x = b → x r = c`, covering all `18` non-constant non-`Maj_3`
   monotone `3`-bit functions, including the `3` coordinate projections), or
3. Exact `Maj_3` (`∀ x, f x = BitString.strictMajorityOn Finset.univ x`). -/
theorem monotone_three_dichotomy {f : (Fin 3 → Bool) → Bool} (hf : Monotone f) :
    (∃ b : Bool, ∀ x, f x = b) ∨
    (∃ (b : Bool) (r : Fin 3) (c : Bool), ∀ x, f x = b → x r = c) ∨
    (∀ x, f x = BitString.strictMajorityOn Finset.univ x) := by
  by_cases h0 : f (fun _ => false) = true
  · left; refine ⟨true, fun x => ?_⟩
    have hle : (fun _ : Fin 3 => false) ≤ x := fun _ => Bool.false_le _
    exact Bool.eq_true_of_true_le (h0 ▸ hf hle)
  by_cases h1 : f (fun _ => true) = false
  · left; refine ⟨false, fun x => ?_⟩
    have hle : x ≤ (fun _ : Fin 3 => true) := fun _ => Bool.le_true _
    exact Bool.eq_false_of_le_false (h1 ▸ hf hle)
  -- Check if any weight-1 input evaluates to `true`.
  by_cases hw1 : ∃ r : Fin 3, f (fun i => decide (i = r)) = true
  · obtain ⟨r, hr⟩ := hw1
    right; left
    refine ⟨false, r, false, fun x hx => ?_⟩
    by_contra hxr
    have hxr' : x r = true := Bool.eq_true_of_not_eq_false hxr
    have hle : (fun i : Fin 3 => decide (i = r)) ≤ x := by
      intro i
      by_cases hi : i = r
      · subst hi; simp [hxr']
      · simp [hi]
    have := hf hle
    rw [hr, hx] at this
    exact Bool.noConfusion (this rfl)
  -- Check if any weight-2 input evaluates to `false`.
  by_cases hw2 : ∃ r : Fin 3, f (fun i => decide (i ≠ r)) = false
  · obtain ⟨r, hr⟩ := hw2
    right; left
    refine ⟨true, r, true, fun x hx => ?_⟩
    by_contra hxr
    have hxr' : x r = false := Bool.eq_false_of_not_eq_true hxr
    have hle : x ≤ (fun i : Fin 3 => decide (i ≠ r)) := by
      intro i
      by_cases hi : i = r
      · subst hi; simp [hxr']
      · simp [hi]
    have := hf hle
    rw [hr, hx] at this
    exact Bool.noConfusion (this rfl)
  -- Otherwise `f` vanishes on weights 0, 1 and equals `true` on weights 2, 3 — i.e., `Maj_3`!
  right; right
  push Not at hw1 hw2
  have hf0 : f (fun _ => false) = false := Bool.eq_false_of_not_eq_true h0
  have hf1 : f (fun _ => true) = true := Bool.eq_true_of_not_eq_false h1
  have hfw1 : ∀ r : Fin 3, f (fun i => decide (i = r)) = false := fun r =>
    Bool.eq_false_of_not_eq_true (hw1 r)
  have hfw2 : ∀ r : Fin 3, f (fun i => decide (i ≠ r)) = true := fun r =>
    Bool.eq_true_of_not_eq_false (hw2 r)
  intro x
  -- Case split on the 3 bits of `x` (8 cases).
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2
  · have hx : x = fun _ => false := funext fun i => by fin_cases i <;> assumption
    rw [hx, hf0]; decide
  · have hx : x = fun i => decide (i = 2) := funext fun i => by fin_cases i <;> simp [hx0, hx1, hx2]
    rw [hx, hfw1 2]; decide
  · have hx : x = fun i => decide (i = 1) := funext fun i => by fin_cases i <;> simp [hx0, hx1, hx2]
    rw [hx, hfw1 1]; decide
  · have hx : x = fun i => decide (i ≠ 0) := funext fun i => by fin_cases i <;> simp [hx0, hx1, hx2]
    rw [hx, hfw2 0]; decide
  · have hx : x = fun i => decide (i = 0) := funext fun i => by fin_cases i <;> simp [hx0, hx1, hx2]
    rw [hx, hfw1 0]; decide
  · have hx : x = fun i => decide (i ≠ 1) := funext fun i => by fin_cases i <;> simp [hx0, hx1, hx2]
    rw [hx, hfw2 1]; decide
  · have hx : x = fun i => decide (i ≠ 2) := funext fun i => by fin_cases i <;> simp [hx0, hx1, hx2]
    rw [hx, hfw2 2]; decide
  · have hx : x = fun _ => true := funext fun i => by fin_cases i <;> assumption
    rw [hx, hf1]; decide

/-! ### 4. Cluster Decomposition (`Lemma \ref{obs-cluster}`) -/

/-- Two output indices of a circuit are directly linked when their input supports intersect. -/
def OutputShareInput {σ : Signature} {n m : ℕ} (c : Circuit σ n m) (j₁ j₂ : Fin m) : Prop :=
  (c.program.wireSupport (c.outputs j₁) ∩ c.program.wireSupport (c.outputs j₂)).Nonempty

/-- Cluster equivalence relation on output indices: reflexive-symmetric-transitive closure of
`OutputShareInput`. -/
def OutputClusterRel {σ : Signature} {n m : ℕ} (c : Circuit σ n m) : Fin m → Fin m → Prop :=
  Relation.EqvGen (OutputShareInput c)

/-- The cluster of output `j`: all outputs equivalent to `j` under `OutputClusterRel c`. -/
noncomputable def outputCluster {σ : Signature} {n m : ℕ} (c : Circuit σ n m) (j : Fin m) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun j' => OutputClusterRel c j j'

/-- The combined input support `I(K) = ⋃_{j ∈ K} supp(j)` of a set of outputs `K`. -/
def clusterInputs {σ : Signature} {n m : ℕ} (c : Circuit σ n m) (K : Finset (Fin m)) :
    Finset (Fin n) :=
  K.biUnion fun j => c.program.wireSupport (c.outputs j)

/-- Distinct clusters have disjoint output sets and disjoint input supports. -/
theorem disjoint_clusterInputs_of_ne {σ : Signature} {n m : ℕ} (c : Circuit σ n m)
    {j₁ j₂ : Fin m} (hne : outputCluster c j₁ ≠ outputCluster c j₂) :
    Disjoint (outputCluster c j₁) (outputCluster c j₂) ∧
      Disjoint (clusterInputs c (outputCluster c j₁)) (clusterInputs c (outputCluster c j₂)) := by
  classical
  have hnotrel : ¬ OutputClusterRel c j₁ j₂ := by
    intro hrel
    apply hne
    ext j
    simp only [outputCluster, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hrel) h,
      fun h => Relation.EqvGen.trans _ _ _ hrel h⟩
  constructor
  · refine Finset.disjoint_left.mpr fun j hj₁ hj₂ => hnotrel ?_
    simp only [outputCluster, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    exact Relation.EqvGen.trans _ _ _ hj₁ (Relation.EqvGen.symm _ _ hj₂)
  · refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => hnotrel ?_
    obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp hv₁
    obtain ⟨b, hb, hvb⟩ := Finset.mem_biUnion.mp hv₂
    simp only [outputCluster, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hab : OutputShareInput c a b := ⟨v, Finset.mem_inter.mpr ⟨hva, hvb⟩⟩
    exact Relation.EqvGen.trans _ _ _ ha
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hab) (Relation.EqvGen.symm _ _ hb))

/-- **Lemma (`obs-cluster`, linear stretch)**: If `m > n`, some cluster `K` satisfies
`#K > #(clusterInputs c K)`. -/
theorem obs_cluster_linear {σ : Signature} {n m : ℕ} (c : Circuit σ n m) (hm : n < m) :
    ∃ j : Fin m, #(clusterInputs c (outputCluster c j)) < #(outputCluster c j) := by
  classical
  let clusters : Finset (Finset (Fin m)) := Finset.univ.image (outputCluster c)
  have hcov : clusters.biUnion id = Finset.univ := by
    ext j
    simp only [clusters, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq,
      iff_true]
    exact ⟨outputCluster c j, ⟨j, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.refl _⟩⟩
  have hpwK : (clusters : Set (Finset (Fin m))).PairwiseDisjoint id := by
    intro K₁ hK₁ K₂ hK₂ hne
    obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hK₁
    obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.mp hK₂
    exact (disjoint_clusterInputs_of_ne c hne).1
  have hpwI : (clusters : Set (Finset (Fin m))).PairwiseDisjoint (clusterInputs c) := by
    intro K₁ hK₁ K₂ hK₂ hne
    obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hK₁
    obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.mp hK₂
    exact (disjoint_clusterInputs_of_ne c hne).2
  by_contra h
  push Not at h
  have hsumK : ∑ K ∈ clusters, #K = m := by
    change ∑ K ∈ clusters, #(id K) = m
    rw [← Finset.card_biUnion hpwK, hcov, Finset.card_univ, Fintype.card_fin]
  have hsumI : ∑ K ∈ clusters, #(clusterInputs c K) ≤ n := by
    rw [← Finset.card_biUnion hpwI]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hle : ∑ K ∈ clusters, #K ≤ ∑ K ∈ clusters, #(clusterInputs c K) := by
    refine Finset.sum_le_sum fun K hK => ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hK
    exact h j
  omega

/-- **Cluster decomposition (quadratic stretch, Section 5.2)**: If `(m : ℝ) > α * n ^ 2` (`α > 0`),
some cluster `K` satisfies `(#K : ℝ) > α * (#(clusterInputs c K) : ℝ) ^ 2`. -/
theorem obs_cluster_quadratic {σ : Signature} {n m : ℕ} (c : Circuit σ n m) {α : ℝ}
    (hα : 0 < α) (hm : α * (n : ℝ) ^ 2 < (m : ℝ)) :
    ∃ j : Fin m, α * (#(clusterInputs c (outputCluster c j)) : ℝ) ^ 2 <
      (#(outputCluster c j) : ℝ) := by
  classical
  let clusters : Finset (Finset (Fin m)) := Finset.univ.image (outputCluster c)
  have hcov : clusters.biUnion id = Finset.univ := by
    ext j
    simp only [clusters, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq,
      iff_true]
    exact ⟨outputCluster c j, ⟨j, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.refl _⟩⟩
  have hpwK : (clusters : Set (Finset (Fin m))).PairwiseDisjoint id := by
    intro K₁ hK₁ K₂ hK₂ hne
    obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hK₁
    obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.mp hK₂
    exact (disjoint_clusterInputs_of_ne c hne).1
  have hpwI : (clusters : Set (Finset (Fin m))).PairwiseDisjoint (clusterInputs c) := by
    intro K₁ hK₁ K₂ hK₂ hne
    obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hK₁
    obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.mp hK₂
    exact (disjoint_clusterInputs_of_ne c hne).2
  by_contra h
  push Not at h
  have hsumK : (∑ K ∈ clusters, (#K : ℝ)) = (m : ℝ) := by
    have : ∑ K ∈ clusters, #K = m := by
      change ∑ K ∈ clusters, #(id K) = m
      rw [← Finset.card_biUnion hpwK, hcov, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast this
  have hsumI_nat : ∑ K ∈ clusters, #(clusterInputs c K) ≤ n := by
    rw [← Finset.card_biUnion hpwI]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hsum_sq : ∑ K ∈ clusters, (#(clusterInputs c K) : ℝ) ^ 2 ≤
      (∑ K ∈ clusters, (#(clusterInputs c K) : ℝ)) ^ 2 := by
    have hnonneg : ∀ K ∈ clusters, (0 : ℝ) ≤ #(clusterInputs c K) := fun _ _ => Nat.cast_nonneg _
    exact Finset.sum_sq_le_sq_sum_of_nonneg hnonneg
  have hsumI_le : ∑ K ∈ clusters, (#(clusterInputs c K) : ℝ) ≤ n := by exact_mod_cast hsumI_nat
  have hle : (m : ℝ) ≤ α * (n : ℝ) ^ 2 := by
    calc (m : ℝ) = ∑ K ∈ clusters, (#K : ℝ) := hsumK.symm
      _ ≤ ∑ K ∈ clusters, α * (#(clusterInputs c K) : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun K hK => ?_
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hK
          exact h j
      _ = α * ∑ K ∈ clusters, (#(clusterInputs c K) : ℝ) ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ α * (∑ K ∈ clusters, (#(clusterInputs c K) : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_sq hα.le
      _ ≤ α * (n : ℝ) ^ 2 := by
          gcongr
          exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith

/-! ### 5. Clean Forcing for Two-Intersecting `Maj_3` Gates (`Lemma \ref{thm-2-inter}`) -/

/-- **Two-intersection forcing lemma (core of `Lemma \ref{thm-2-inter}`)**:
If two `Maj_3` functions on `{a, b, c}` and `{b, c, d}` (with `a, b, c, d` distinct) are
assigned `1` and `0` respectively, then any preimage `x` is unconditionally forced to satisfy
`x a = true` and `x d = false` (and `x b = !x c`). -/
theorem maj3_two_intersection_forcing {V : Type*} [DecidableEq V] (x : V → Bool)
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hdb : d ≠ b) (hdc : d ≠ c)
    (h1 : BitString.strictMajorityOn ({a, b, c} : Finset V) x = true)
    (h2 : BitString.strictMajorityOn ({b, c, d} : Finset V) x = false) :
    x a = true ∧ x d = false ∧ x b = !x c := by
  have hc1 : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have hc2 : ({b, c, d} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hbc, hdb.symm]), Finset.card_pair hdc.symm]
  have hxa : x a = true := by
    by_contra ha
    have ha' : x a = false := Bool.eq_false_of_not_eq_true ha
    -- `x a = false` and `Maj(a,b,c) = true` forces `x b = true` and `x c = true`.
    have hxb : x b = true := by
      have hcard := card_filter_true_of_strictMajorityOn_true {a, b, c} x h1
      rw [hc1] at hcard
      by_contra hnb
      have hb' : x b = false := Bool.eq_false_of_not_eq_true hnb
      have hsub : ({a, b, c} : Finset V).filter (fun v => x v = true) ⊆ {c} := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvm, hvx⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvm ⊢
        rcases hvm with rfl | rfl | rfl
        · simp [ha'] at hvx
        · simp [hb'] at hvx
        · rfl
      have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
      omega
    have hxc : x c = true := by
      have hcard := card_filter_true_of_strictMajorityOn_true {a, b, c} x h1
      rw [hc1] at hcard
      by_contra hnc
      have hc' : x c = false := Bool.eq_false_of_not_eq_true hnc
      have hsub : ({a, b, c} : Finset V).filter (fun v => x v = true) ⊆ {b} := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvm, hvx⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvm ⊢
        rcases hvm with rfl | rfl | rfl
        · simp [ha'] at hvx
        · rfl
        · simp [hc'] at hvx
      have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
      omega
    -- Then `b, c ∈ {b, c, d}` are both `true`, contradicting `Maj(b,c,d) = false`.
    have hcard2 := card_filter_false_of_strictMajorityOn_false {b, c, d} x h2
    rw [hc2] at hcard2
    have hsub2 : ({b, c, d} : Finset V).filter (fun v => x v = false) ⊆ {d} := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvm, hvx⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvm ⊢
      rcases hvm with rfl | rfl | rfl
      · simp [hxb] at hvx
      · simp [hxc] at hvx
      · rfl
    have := (Finset.card_le_card hsub2).trans_eq (Finset.card_singleton _)
    omega
  have hnot_two_eq : ∀ {p q r : V} {val : Bool},
      ({p, q, r} : Finset V).card = 3 → BitString.strictMajorityOn {p, q, r} x = !val →
      x p = val → x q = val → False := by
    intro p q r val hc hm hp hq
    have hcard : 2 ≤ (({p, q, r} : Finset V).filter fun v => x v = !val).card := by
      cases val
      · simp only [Bool.not_false]
        have := card_filter_true_of_strictMajorityOn_true {p, q, r} x hm; rw [hc] at this; omega
      · simp only [Bool.not_true]
        have := card_filter_false_of_strictMajorityOn_false {p, q, r} x hm; rw [hc] at this; omega
    have hsub : (({p, q, r} : Finset V).filter fun v => x v = !val) ⊆ {r} := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvm, hvx⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvm ⊢
      rcases hvm with rfl | rfl | rfl
      · simp [hp] at hvx
      · simp [hq] at hvx
      · rfl
    have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
    omega
  have hs1 : ({b, c, a} : Finset V) = {a, b, c} := by ext; simp [or_comm, or_left_comm]
  have hs2 : ({b, d, c} : Finset V) = {b, c, d} := by ext; simp [or_comm]
  have hs3 : ({c, d, b} : Finset V) = {b, c, d} := by ext; simp [or_comm, or_left_comm]
  have hxd : x d = false := by
    by_contra hd
    have hd' : x d = true := Bool.eq_true_of_not_eq_false hd
    have hxb : x b = false := by
      by_contra hnb
      exact hnot_two_eq (p := b) (q := d) (r := c) (val := true)
        (hs2 ▸ hc2) (hs2 ▸ h2) (Bool.eq_true_of_not_eq_false hnb) hd'
    have hxc : x c = false := by
      by_contra hnc
      exact hnot_two_eq (p := c) (q := d) (r := b) (val := true)
        (hs3 ▸ hc2) (hs3 ▸ h2) (Bool.eq_true_of_not_eq_false hnc) hd'
    exact hnot_two_eq (p := b) (q := c) (r := a) (val := false) (hs1 ▸ hc1) (hs1 ▸ h1) hxb hxc
  have hxbc : x b = !x c := by
    cases hb : x b <;> cases hc : x c
    · exact absurd (hnot_two_eq (p := b) (q := c) (r := a) (val := false)
        (hs1 ▸ hc1) (hs1 ▸ h1) hb hc) False.elim
    · rfl
    · rfl
    · exact absurd (hnot_two_eq (p := b) (q := c) (r := d) (val := true) hc2 h2 hb hc) False.elim
  exact ⟨hxa, hxd, hxbc⟩

end Papers.arxiv_2503_17114
