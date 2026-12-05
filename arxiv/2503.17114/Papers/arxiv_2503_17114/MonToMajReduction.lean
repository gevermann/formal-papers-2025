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

public import Papers.arxiv_2503_17114.LinearStretchPolyBase
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Reduction from `Mon-NC⁰₃-Avoid` to `Maj₃-Avoid` (`Theorem \ref{thm-mon-to-maj}`)

This module formalizes `Theorem \ref{thm-mon-to-maj}` via the paper's iterative variable-fixing
argument (Cases 1–8):

1. Starting from a monotone `3`-local circuit `C : {0, 1}^n → {0, 1}^m` (`m > n`), iteratively
   eliminate constant/unreachable gates (yielding an immediate avoiding string) and single-variable
   forcing gates (fixing one active root to `0` or `1` and eliminating one output gate, preserving
   `n' < m'` and keeping every remaining active variable unnegated).
2. When no further elimination applies, every remaining gate computes `Maj₃` on `3` distinct active
   roots (`gate3_is_signed_maj3_of_no_elim`). We explicitly synthesize a `5`-gate-per-output
   monotone `Maj₃` circuit `C' : {0, 1}^{n'} → {0, 1}^{m'}` (`n' ≤ n`, `m' ≤ m`, `n' < m'`,
   `IsMajK 3 C'`) via `Circuit.ofCode`.
3. Any avoiding string `y'` for `C'` lifts in deterministic polynomial time (`liftMonFromMaj`) to an
   avoiding string for `C`.

Main theorems:
- `thm_mon_to_maj_karp`: explicit `FP` Karp/Levin reduction (`reduceMonToMaj`, `liftMonFromMaj`)
  with full soundness and `n' ≤ n`, `m' ≤ m`, `n' < m'`, `IsMajK 3 c'.2.2`.
- `thm_mon_to_maj`: Cook reduction `SolvesAvoidOn (Maj₃) → SolvesAvoidOn (Mon-NC⁰₃)`.
-/

public section

namespace Papers.arxiv_2503_17114

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Five-Gate `Maj₃` Circuit Synthesis via `Circuit.ofCode` -/

/-- Five monotone gates implementing `Maj₃(i₀, i₁, i₂)` starting at wire index `base`:
`((x_{i₀} ∧ x_{i₁}) ∨ (x_{i₀} ∧ x_{i₂})) ∨ (x_{i₁} ∧ x_{i₂})`. -/
@[expose]
def maj3Block (base i0 i1 i2 : ℕ) : List (Monotone.signature.Op × List ℕ) :=
  [(Monotone.Op.and, [i0, i1]),
   (Monotone.Op.and, [i0, i2]),
   (Monotone.Op.and, [i1, i2]),
   (Monotone.Op.or, [base, base + 1]),
   (Monotone.Op.or, [base + 3, base + 2])]

/-- Gate list and output wire indices synthesized for `roots` (`n' = roots.length`) and `active`
(`m' = active.length`). Clamps indices to `< n'` (or emits a dummy constant gate when `n' = 0`) so
`Circuit.ofCode` succeeds unconditionally for all inputs. -/
@[expose]
def buildMaj3Code (roots : List ℕ) (active : List Gate3) :
    List (Monotone.signature.Op × List ℕ) × List ℕ :=
  let n' := roots.length
  let m' := active.length
  if n' == 0 then
    ([(Monotone.Op.const false, [])], List.replicate m' 0)
  else
    let gates := (List.range m').flatMap fun k =>
      let g := active.getD k ((0, (0, (0, 0))), maj3TT)
      let i0 := min (indexOfNat roots g.1.2.1) (n' - 1)
      let i1 := min (indexOfNat roots g.1.2.2.1) (n' - 1)
      let i2 := min (indexOfNat roots g.1.2.2.2) (n' - 1)
      maj3Block (n' + 5 * k) i0 i1 i2
    let outs := (List.range m').map fun k => n' + 5 * k + 4
    (gates, outs)

private theorem isCodeFrom_maj3Block {n' base i0 i1 i2 : ℕ}
    (h0 : i0 < n' + base) (h1 : i1 < n' + base) (h2 : i2 < n' + base) :
    Program.IsCodeFrom Monotone.signature n' base (maj3Block (n' + base) i0 i1 i2) := by
  simp only [maj3Block, Program.IsCodeFrom, Monotone.signature, List.length_cons, List.length_nil,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨⟨trivial, by omega, by omega⟩, ⟨trivial, by omega, by omega⟩,
    ⟨trivial, by omega, by omega⟩, ⟨trivial, by omega, by omega⟩,
    ⟨trivial, by omega, by omega⟩, trivial⟩

private theorem length_maj3Gates (roots : List ℕ) (active : List Gate3) (m : ℕ) :
    ((List.range m).flatMap fun k =>
      let g := active.getD k ((0, (0, (0, 0))), maj3TT)
      let i0 := min (indexOfNat roots g.1.2.1) (roots.length - 1)
      let i1 := min (indexOfNat roots g.1.2.2.1) (roots.length - 1)
      let i2 := min (indexOfNat roots g.1.2.2.2) (roots.length - 1)
      maj3Block (roots.length + 5 * k) i0 i1 i2).length = 5 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    simp only [maj3Block, List.length_cons, List.length_nil]
    omega

private theorem isCodeFrom_maj3Gates (roots : List ℕ) (active : List Gate3)
    (hn : 0 < roots.length) (m : ℕ) :
    Program.IsCodeFrom Monotone.signature roots.length 0
      ((List.range m).flatMap fun k =>
        let g := active.getD k ((0, (0, (0, 0))), maj3TT)
        let i0 := min (indexOfNat roots g.1.2.1) (roots.length - 1)
        let i1 := min (indexOfNat roots g.1.2.2.1) (roots.length - 1)
        let i2 := min (indexOfNat roots g.1.2.2.2) (roots.length - 1)
        maj3Block (roots.length + 5 * k) i0 i1 i2) := by
  induction m with
  | zero => simp [Program.IsCodeFrom]
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, Program.isCodeFrom_append]
    refine ⟨ih, ?_⟩
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.zero_add,
      length_maj3Gates roots active m]
    exact isCodeFrom_maj3Block (by omega) (by omega) (by omega)

/-- `buildMaj3Code roots active` unconditionally decodes to a valid monotone circuit. -/
theorem isSome_ofCode_buildMaj3Code (roots : List ℕ) (active : List Gate3) :
    (Circuit.ofCode roots.length active.length (buildMaj3Code roots active) :
      Option (Circuit Monotone.signature roots.length active.length)).isSome := by
  rw [Circuit.isSome_ofCode_iff]
  unfold buildMaj3Code; dsimp only
  by_cases hn0 : roots.length = 0
  · simp only [hn0, beq_self_eq_true, ↓reduceIte, List.length_replicate, true_and]
    refine ⟨by simp [Program.IsCodeFrom], fun w hw => ?_⟩
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hw
    simp
  · simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte, List.length_map,
      List.length_range, true_and]
    refine ⟨isCodeFrom_maj3Gates roots active (Nat.pos_of_ne_zero hn0) active.length,
      fun w hw => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
    have hk_lt : k < active.length := List.mem_range.mp hk
    rw [length_maj3Gates]; omega

/-- Synthesized monotone `Maj₃` circuit for `(roots, active)`. -/
def buildMaj3Circuit (roots : List ℕ) (active : List Gate3) :
    Circuit Monotone.signature roots.length active.length :=
  (Circuit.ofCode roots.length active.length (buildMaj3Code roots active)).get
    (isSome_ofCode_buildMaj3Code roots active)

/-- Serialized code of `buildMaj3Circuit`. -/
theorem code_buildMaj3Circuit (roots : List ℕ) (active : List Gate3) :
    (buildMaj3Circuit roots active).code = buildMaj3Code roots active :=
  Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

private theorem evalCode_maj3Block {α : Type*} (I : Interpretation Monotone.signature α) (d : α)
    (vals : List α) {i0 i1 i2 : ℕ} (h0 : i0 < vals.length) (h1 : i1 < vals.length)
    (h2 : i2 < vals.length) :
    let v0 := I Monotone.Op.and ![vals.getD i0 d, vals.getD i1 d]
    let v1 := I Monotone.Op.and ![vals.getD i0 d, vals.getD i2 d]
    let v2 := I Monotone.Op.and ![vals.getD i1 d, vals.getD i2 d]
    let v3 := I Monotone.Op.or ![v0, v1]
    let v4 := I Monotone.Op.or ![v3, v2]
    evalCode I d vals (maj3Block vals.length i0 i1 i2) = vals ++ [v0, v1, v2, v3, v4] := by
  have hstep : ∀ (acc : List α) (op : Monotone.Op) (a b : ℕ),
      evalCode I d acc [(op, [a, b])] =
        acc ++ [I op (fun i : Fin (Monotone.signature.Arity op) =>
          ([a, b][i.val]?).elim d (acc.getD · d))] := fun _ _ _ _ => rfl
  have hpair : ∀ (op : Monotone.Op) (h2a : Monotone.signature.Arity op = 2)
      (acc : List α) (a b : ℕ),
      I op (fun i : Fin (Monotone.signature.Arity op) =>
        ([a, b][i.val]?).elim d (acc.getD · d)) =
      I op (h2a ▸ ![acc.getD a d, acc.getD b d]) := by
    intro op h2a acc a b
    cases op with
    | const _ => simp at h2a
    | and =>
      congr 1; funext i; fin_cases i <;> rfl
    | or =>
      congr 1; funext i; fin_cases i <;> rfl
  set v0 := I Monotone.Op.and ![vals.getD i0 d, vals.getD i1 d]
  set v1 := I Monotone.Op.and ![vals.getD i0 d, vals.getD i2 d]
  set v2 := I Monotone.Op.and ![vals.getD i1 d, vals.getD i2 d]
  set v3 := I Monotone.Op.or ![v0, v1]
  set v4 := I Monotone.Op.or ![v3, v2]
  have h1' : evalCode I d vals [(Monotone.Op.and, [i0, i1])] = vals ++ [v0] := by
    rw [hstep, hpair .and rfl]
  have h2' : evalCode I d (vals ++ [v0]) [(Monotone.Op.and, [i0, i2])] = vals ++ [v0, v1] := by
    rw [hstep, hpair .and rfl, List.getD_append _ _ _ _ h0, List.getD_append _ _ _ _ h2]
    simp [v1]
  have h3' : evalCode I d (vals ++ [v0, v1]) [(Monotone.Op.and, [i1, i2])] =
      vals ++ [v0, v1, v2] := by
    rw [hstep, hpair .and rfl, List.getD_append _ _ _ _ h1, List.getD_append _ _ _ _ h2]
    simp [v2]
  have h4' : evalCode I d (vals ++ [v0, v1, v2])
      [(Monotone.Op.or, [vals.length, vals.length + 1])] = vals ++ [v0, v1, v2, v3] := by
    rw [hstep, hpair .or rfl, List.getD_append_right _ _ _ _ le_rfl,
      List.getD_append_right _ _ _ _ (Nat.le_succ _)]
    simp [show vals.length + 1 - vals.length = 1 by omega, v3]
  have h5' : evalCode I d (vals ++ [v0, v1, v2, v3])
      [(Monotone.Op.or, [vals.length + 3, vals.length + 2])] = vals ++ [v0, v1, v2, v3, v4] := by
    rw [hstep, hpair .or rfl,
      List.getD_append_right _ _ _ _ (Nat.le_add_right _ 3),
      List.getD_append_right _ _ _ _ (Nat.le_add_right _ 2)]
    simp [show vals.length + 3 - vals.length = 3 by omega,
      show vals.length + 2 - vals.length = 2 by omega, v4]
  change evalCode I d (evalCode I d (evalCode I d (evalCode I d
    (evalCode I d vals [(Monotone.Op.and, [i0, i1])])
    [(Monotone.Op.and, [i0, i2])])
    [(Monotone.Op.and, [i1, i2])])
    [(Monotone.Op.or, [vals.length, vals.length + 1])])
    [(Monotone.Op.or, [vals.length + 3, vals.length + 2])] = _
  rw [h1', h2', h3', h4', h5']

private theorem evalCode_maj3Gates_getD {α : Type*} (I : Interpretation Monotone.signature α)
    (d : α) (roots : List ℕ) (active : List Gate3) (hn : 0 < roots.length)
    (init : List α) (hinit : init.length = roots.length) :
    ∀ (m : ℕ) (k : ℕ), k < m →
      let g := active.getD k ((0, (0, (0, 0))), maj3TT)
      let i0 := min (indexOfNat roots g.1.2.1) (roots.length - 1)
      let i1 := min (indexOfNat roots g.1.2.2.1) (roots.length - 1)
      let i2 := min (indexOfNat roots g.1.2.2.2) (roots.length - 1)
      let v0 := I Monotone.Op.and ![init.getD i0 d, init.getD i1 d]
      let v1 := I Monotone.Op.and ![init.getD i0 d, init.getD i2 d]
      let v2 := I Monotone.Op.and ![init.getD i1 d, init.getD i2 d]
      let v3 := I Monotone.Op.or ![v0, v1]
      let v4 := I Monotone.Op.or ![v3, v2]
      (evalCode I d init
        ((List.range m).flatMap fun j =>
          let gj := active.getD j ((0, (0, (0, 0))), maj3TT)
          let j0 := min (indexOfNat roots gj.1.2.1) (roots.length - 1)
          let j1 := min (indexOfNat roots gj.1.2.2.1) (roots.length - 1)
          let j2 := min (indexOfNat roots gj.1.2.2.2) (roots.length - 1)
          maj3Block (roots.length + 5 * j) j0 j1 j2)).getD (roots.length + 5 * k + 4) d = v4 := by
  intro m
  induction m with
  | zero => intro _ hk; omega
  | succ m ih =>
    intro k hk
    set prefGates := (List.range m).flatMap fun j =>
      let gj := active.getD j ((0, (0, (0, 0))), maj3TT)
      let j0 := min (indexOfNat roots gj.1.2.1) (roots.length - 1)
      let j1 := min (indexOfNat roots gj.1.2.2.1) (roots.length - 1)
      let j2 := min (indexOfNat roots gj.1.2.2.2) (roots.length - 1)
      maj3Block (roots.length + 5 * j) j0 j1 j2
    set prefVals := evalCode I d init prefGates
    have hpref_len : prefVals.length = roots.length + 5 * m := by
      dsimp only [prefVals, prefGates]
      rw [length_evalCode, hinit, length_maj3Gates]
    rw [List.range_succ, List.flatMap_append, evalCode_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    have hblk := evalCode_maj3Block I d prefVals
      (i0 := min (indexOfNat roots (active.getD m ((0, (0, (0, 0))), maj3TT)).1.2.1)
        (roots.length - 1))
      (i1 := min (indexOfNat roots (active.getD m ((0, (0, (0, 0))), maj3TT)).1.2.2.1)
        (roots.length - 1))
      (i2 := min (indexOfNat roots (active.getD m ((0, (0, (0, 0))), maj3TT)).1.2.2.2)
        (roots.length - 1))
      (by omega) (by omega) (by omega)
    rw [hpref_len] at hblk
    rw [hblk]
    by_cases hkm : k < m
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact ih k hkm
    · have hkeq : k = m := by omega
      subst hkeq
      rw [List.getD_append_right _ _ _ _ (by omega)]
      simp only [hpref_len, show roots.length + 5 * k + 4 - (roots.length + 5 * k) = 4 by omega,
        List.getD_cons_succ, List.getD_cons_zero]
      have hget_init : ∀ idx < roots.length, prefVals.getD idx d = init.getD idx d := fun idx hi =>
        getD_evalCode_of_lt I d init prefGates (by omega)
      rw [hget_init _ (by omega), hget_init _ (by omega), hget_init _ (by omega)]

private theorem indexOfNat_getElem {l : List ℕ} {v : ℕ} (hv : v ∈ l) :
    indexOfNat l v < l.length ∧ l[indexOfNat l v]'(by
      rw [indexOfNat_eq_idxOf]; exact List.idxOf_lt_length_of_mem hv) = v := by
  simp only [indexOfNat_eq_idxOf]
  exact ⟨List.idxOf_lt_length_of_mem hv, List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)⟩

/-- Semantics and `IsMajK 3` specification of `buildMaj3Circuit`: whenever every `g ∈ active`
has three pairwise distinct roots in `roots` (`0 < roots.length`), `buildMaj3Circuit roots active`
satisfies `IsMajK 3` and evaluates each output `k` to `evalTT3 maj3TT` on those three roots. -/
theorem buildMaj3Circuit_spec {roots : List ℕ} {active : List Gate3}
    (hn : 0 < roots.length)
    (hdist : ∀ g ∈ active,
      g.1.2.1 ∈ roots ∧ g.1.2.2.1 ∈ roots ∧ g.1.2.2.2 ∈ roots ∧
      g.1.2.1 ≠ g.1.2.2.1 ∧ g.1.2.1 ≠ g.1.2.2.2 ∧ g.1.2.2.1 ≠ g.1.2.2.2) :
    IsMajK 3 (buildMaj3Circuit roots active) ∧
      ∀ (k : Fin active.length) (x' : Fin roots.length → Bool),
        let g := active[k.val]
        let i0 := indexOfNat roots g.1.2.1
        let i1 := indexOfNat roots g.1.2.2.1
        let i2 := indexOfNat roots g.1.2.2.2
        ∃ (h0 : i0 < roots.length) (h1 : i1 < roots.length) (h2 : i2 < roots.length),
          (buildMaj3Circuit roots active).eval Monotone.interpretation x' k =
            evalTT3 maj3TT (x' ⟨i0, h0⟩) (x' ⟨i1, h1⟩) (x' ⟨i2, h2⟩) := by
  have hn0 : roots.length ≠ 0 := Nat.ne_of_gt hn
  have hcode := code_buildMaj3Circuit roots active
  have hout : ∀ k : Fin active.length,
      ((buildMaj3Circuit roots active).outputs k).toNat = roots.length + 5 * k.val + 4 := by
    intro k
    have h1 := congrArg (fun p => p.2[k.val]?) hcode
    simp only [Circuit.code, buildMaj3Code, beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte,
      List.getElem?_ofFn, k.isLt, ↓reduceDIte, List.getElem?_map, List.getElem?_range,
      Option.map_some, Option.some.injEq] at h1
    exact h1
  have heval_k : ∀ (k : Fin active.length) (x' : Fin roots.length → Bool),
      let g := active[k.val]
      let i0 := indexOfNat roots g.1.2.1
      let i1 := indexOfNat roots g.1.2.2.1
      let i2 := indexOfNat roots g.1.2.2.2
      ∃ (h0 : i0 < roots.length) (h1 : i1 < roots.length) (h2 : i2 < roots.length),
        (buildMaj3Circuit roots active).eval Monotone.interpretation x' k =
          evalTT3 maj3TT (x' ⟨i0, h0⟩) (x' ⟨i1, h1⟩) (x' ⟨i2, h2⟩) := by
    intro k x'
    have hg_mem : active[k.val] ∈ active := List.getElem_mem k.isLt
    obtain ⟨hu, hv, hw, _, _, _⟩ := hdist _ hg_mem
    have h0 := (indexOfNat_getElem hu).1
    have h1 := (indexOfNat_getElem hv).1
    have h2 := (indexOfNat_getElem hw).1
    refine ⟨h0, h1, h2, ?_⟩
    rw [Circuit.eval_eq_getD _ _ false, hcode, hout k]
    simp only [buildMaj3Code, beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte]
    rw [evalCode_maj3Gates_getD Monotone.interpretation false roots active hn
      (List.ofFn x') (by simp) active.length k.val k.isLt]
    have hgd : active.getD k.val ((0, (0, (0, 0))), maj3TT) = active[k.val] :=
      List.getD_eq_getElem _ _ k.isLt
    have h0l : indexOfNat roots active[k.val].1.2.1 < (List.ofFn x').length := by simpa using h0
    have h1l : indexOfNat roots active[k.val].1.2.2.1 < (List.ofFn x').length := by simpa using h1
    have h2l : indexOfNat roots active[k.val].1.2.2.2 < (List.ofFn x').length := by simpa using h2
    simp only [hgd, show min (indexOfNat roots active[k.val].1.2.1) (roots.length - 1) =
        indexOfNat roots active[k.val].1.2.1 by omega,
      show min (indexOfNat roots active[k.val].1.2.2.1) (roots.length - 1) =
        indexOfNat roots active[k.val].1.2.2.1 by omega,
      show min (indexOfNat roots active[k.val].1.2.2.2) (roots.length - 1) =
        indexOfNat roots active[k.val].1.2.2.2 by omega,
      List.getD_eq_getElem _ _ h0l, List.getD_eq_getElem _ _ h1l, List.getD_eq_getElem _ _ h2l,
      List.getElem_ofFn, Monotone.interpretation, Matrix.cons_val_zero, Matrix.cons_val_one]
    generalize x' ⟨indexOfNat roots active[k.val].1.2.1, h0⟩ = b0
    generalize x' ⟨indexOfNat roots active[k.val].1.2.2.1, h1⟩ = b1
    generalize x' ⟨indexOfNat roots active[k.val].1.2.2.2, h2⟩ = b2
    cases b0 <;> cases b1 <;> cases b2 <;> decide
  refine ⟨fun k => ?_, heval_k⟩
  have hg_mem : active[k.val] ∈ active := List.getElem_mem k.isLt
  obtain ⟨hu, hv, hw, hne01, hne02, hne12⟩ := hdist _ hg_mem
  obtain ⟨h0, h0_eq⟩ := indexOfNat_getElem hu
  obtain ⟨h1, h1_eq⟩ := indexOfNat_getElem hv
  obtain ⟨h2, h2_eq⟩ := indexOfNat_getElem hw
  set f0 : Fin roots.length := ⟨indexOfNat roots active[k.val].1.2.1, h0⟩
  set f1 : Fin roots.length := ⟨indexOfNat roots active[k.val].1.2.2.1, h1⟩
  set f2 : Fin roots.length := ⟨indexOfNat roots active[k.val].1.2.2.2, h2⟩
  have hf01 : f0 ≠ f1 := fun h => hne01 (by
    have hv' : indexOfNat roots active[k.val].1.2.1 = indexOfNat roots active[k.val].1.2.2.1 :=
      congrArg Fin.val h
    rw [← h0_eq, ← h1_eq]; simp only [hv'])
  have hf02 : f0 ≠ f2 := fun h => hne02 (by
    have hv' : indexOfNat roots active[k.val].1.2.1 = indexOfNat roots active[k.val].1.2.2.2 :=
      congrArg Fin.val h
    rw [← h0_eq, ← h2_eq]; simp only [hv'])
  have hf12 : f1 ≠ f2 := fun h => hne12 (by
    have hv' : indexOfNat roots active[k.val].1.2.2.1 = indexOfNat roots active[k.val].1.2.2.2 :=
      congrArg Fin.val h
    rw [← h1_eq, ← h2_eq]; simp only [hv'])
  have hsup : (buildMaj3Circuit roots active).program.wireSupport
      ((buildMaj3Circuit roots active).outputs k) = {f0, f1, f2} := by
    have hsup_eq := (buildMaj3Circuit roots active).eval_eq_getD
      (supportInterpretation Monotone.signature roots.length) ∅ (fun i => {i}) k
    change (buildMaj3Circuit roots active).program.wireSupport
      ((buildMaj3Circuit roots active).outputs k) = _ at hsup_eq
    rw [hsup_eq, hcode, hout k]
    simp only [buildMaj3Code, beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte]
    set initS : List (Finset (Fin roots.length)) :=
      List.ofFn fun i : Fin roots.length => ({i} : Finset (Fin roots.length))
    rw [evalCode_maj3Gates_getD (supportInterpretation Monotone.signature roots.length) ∅
      roots active hn initS (by simp [initS]) active.length k.val k.isLt]
    have hgd : active.getD k.val ((0, (0, (0, 0))), maj3TT) = active[k.val] :=
      List.getD_eq_getElem _ _ k.isLt
    have h0s : indexOfNat roots active[k.val].1.2.1 < initS.length := by simp [initS, h0]
    have h1s : indexOfNat roots active[k.val].1.2.2.1 < initS.length := by simp [initS, h1]
    have h2s : indexOfNat roots active[k.val].1.2.2.2 < initS.length := by simp [initS, h2]
    simp only [hgd, show min (indexOfNat roots active[k.val].1.2.1) (roots.length - 1) =
        indexOfNat roots active[k.val].1.2.1 by omega,
      show min (indexOfNat roots active[k.val].1.2.2.1) (roots.length - 1) =
        indexOfNat roots active[k.val].1.2.2.1 by omega,
      show min (indexOfNat roots active[k.val].1.2.2.2) (roots.length - 1) =
        indexOfNat roots active[k.val].1.2.2.2 by omega,
      List.getD_eq_getElem _ _ h0s, List.getD_eq_getElem _ _ h1s, List.getD_eq_getElem _ _ h2s,
      initS, List.getElem_ofFn, supportInterpretation]
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_singleton, Finset.mem_insert,
      f0, f1, f2]
    tauto
  refine ⟨by rw [hsup, Finset.card_insert_of_notMem (by simp [hf01, hf02]),
      Finset.card_insert_of_notMem (by simp [hf12]), Finset.card_singleton], fun x' => ?_⟩
  rw [hsup]
  obtain ⟨_, _, _, hev⟩ := heval_k k x'
  rw [hev]
  unfold BitString.strictMajorityOn
  rw [Finset.card_insert_of_notMem (by simp [hf01, hf02]),
    Finset.card_insert_of_notMem (by simp [hf12]), Finset.card_singleton]
  have hflt_card : (({f0, f1, f2} : Finset (Fin roots.length)).filter fun i => x' i = true).card =
      (if x' f0 then 1 else 0) + (if x' f1 then 1 else 0) + (if x' f2 then 1 else 0) := by
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    have hnf01 : f0 ∉ ({f1, f2} : Finset (Fin roots.length)).filter (fun i => x' i = true) :=
      fun h => by have := (Finset.mem_filter.mp h).1; simp [hf01, hf02] at this
    have hnf12 : f1 ∉ ({f2} : Finset (Fin roots.length)).filter (fun i => x' i = true) :=
      fun h => by have := (Finset.mem_filter.mp h).1; simp [hf12] at this
    cases x' f0 <;> cases x' f1 <;> cases x' f2 <;>
      simp [hf01, hf02, hf12]
  rw [hflt_card]
  cases x' f0 <;> cases x' f1 <;> cases x' f2 <;> decide

/-! ### 2. Constant-Only Elimination (`monToMajStep`) and Reduction Definitions -/

/-- One elimination round of `Theorem \ref{thm-mon-to-maj}` (Cases 1–8): eliminates constant
gates (setting `done := true`) and single-variable forcing gates via `setRootConst`, stopping
when every remaining gate is an unnegated `Maj₃` on `3` distinct active roots. -/
@[expose]
def monToMajStep (st : LSState) : LSState :=
  if st.2.2 then st
  else
    let vm := st.1.1
    let active := st.1.2
    let outAssign := st.2.1
    match active.find? fun g => (gate3Unreachable vm g).isSome with
    | some g =>
      let b := (gate3Unreachable vm g).getD false
      let active' := active.filter fun h => h.1.1 != g.1.1
      ((vm, active'), ((g.1.1, b) :: outAssign, true))
    | none =>
      match active.find? fun g => (gate3Forcing vm g).isSome with
      | some g =>
        let f := (gate3Forcing vm g).getD (false, (0, false))
        let vm' := setRootConst vm f.2.1 f.2.2
        let active' := active.filter fun h => h.1.1 != g.1.1
        ((vm', active'), ((g.1.1, f.1) :: outAssign, false))
      | none => st

/-- Run `monToMajStep` for `c.2.1` rounds from the initial state of `c`. -/
@[expose]
def monToMajRun (c : MultiMonotoneCircuit) : LSState :=
  let initVM := (List.range c.1).map fun i => (true, (true, i))
  monToMajStep^[c.2.1] ((initVM, extractAllGate3 c), ([], false))

/-- Explicit Karp/Levin reduction from `Mon-NC⁰₃-Avoid` to `Maj₃-Avoid`:
returns `(y, none)` when elimination already finds an avoiding string `y`, or `([], some c')`
when the remaining circuit reduces to `c' : Maj₃` with `c'.1 ≤ c.1`, `c'.2.1 ≤ c.2.1`, and
`c'.1 < c'.2.1`. -/
@[expose]
def reduceMonToMaj (c : MultiMonotoneCircuit) : List Bool × Option MultiMonotoneCircuit :=
  if c.1 == 0 then
    (bruteForceAvoid 1 Monotone.interpretation c, none)
  else
    let st := monToMajRun c
    if st.2.2 then
      (boolListOfAssign c.2.1 st.2.1, none)
    else
      let roots := activeRoots st.1.1
      ([], some ⟨roots.length, st.1.2.length, buildMaj3Circuit roots st.1.2⟩)

/-- Lift an avoiding string `y'` of the reduced `Maj₃` circuit back to an avoiding string of `c`. -/
@[expose]
def liftMonFromMaj (c : MultiMonotoneCircuit) (y' : List Bool) : List Bool :=
  let st := monToMajRun c
  let active := st.1.2
  let mapped := (List.range active.length).map fun k =>
    ((active.getD k ((0, (0, (0, 0))), maj3TT)).1.1, y'.getD k false)
  boolListOfAssign c.2.1 (mapped ++ st.2.1)

/-! ### 3. Soundness of `reduceMonToMaj` and `liftMonFromMaj` -/

/-- Stronger loop invariant for `monToMajStep`: in addition to `ValidVarMap`, every alive entry
remains an **unnegated self-root** `(true, (true, i))` (because `setRootEquiv` is never used). -/
private def MonToMajInv (c : MultiMonotoneCircuit) (st : LSState) : Prop :=
  let vm := st.1.1
  let active := st.1.2
  let outAssign := st.2.1
  let done := st.2.2
  ValidVarMap c.1 vm ∧
  (∀ i < c.1, (vm.getD i (false, (false, 0))).1 = true →
    vm.getD i (false, (false, 0)) = (true, (true, i))) ∧
  (active.map fun g => g.1.1).Nodup ∧
  active.length ≤ c.2.1 ∧
  (∀ g ∈ active, g.1.1 < c.2.1 ∧ g.1.2.1 < c.1 ∧ g.1.2.2.1 < c.1 ∧ g.1.2.2.2 < c.1 ∧
    IsMonoTT3 g.2 ∧ ∀ p ∈ outAssign, p.1 ≠ g.1.1) ∧
  (∀ g ∈ active, ∀ (hj : g.1.1 < c.2.1) (hu : g.1.2.1 < c.1) (hv : g.1.2.2.1 < c.1)
    (hw : g.1.2.2.2 < c.1) (x : Fin c.1 → Bool),
      c.2.2.eval Monotone.interpretation x ⟨g.1.1, hj⟩ =
        evalTT3 g.2 (x ⟨g.1.2.1, hu⟩) (x ⟨g.1.2.2.1, hv⟩) (x ⟨g.1.2.2.2, hw⟩)) ∧
  (∀ p ∈ outAssign, p.1 < c.2.1) ∧
  (outAssign.map Prod.fst).Nodup ∧
  (∀ x : Fin c.1 → Bool,
    (∀ p ∈ outAssign, ∀ hp : p.1 < c.2.1,
      c.2.2.eval Monotone.interpretation x ⟨p.1, hp⟩ = p.2) →
    ¬done ∧ VarMapSatisfied vm x) ∧
  (¬done → (activeRoots vm).length < active.length)

private theorem evalGateUnder_eq_mon {n : ℕ} {vm : List VarVal} {g : Gate3} {x : Fin n → Bool}
    (hv : ValidVarMap n vm) (hs : VarMapSatisfied vm x)
    (hu : g.1.2.1 < n) (hv_i : g.1.2.2.1 < n) (hw_i : g.1.2.2.2 < n) :
    let rs := gateRoots vm g
    let a0 := if h : rs.getD 0 0 < n then x ⟨rs.getD 0 0, h⟩ else false
    let a1 := if h : rs.getD 1 0 < n then x ⟨rs.getD 1 0, h⟩ else false
    let a2 := if h : rs.getD 2 0 < n then x ⟨rs.getD 2 0, h⟩ else false
    evalTT3 g.2 (x ⟨g.1.2.1, hu⟩) (x ⟨g.1.2.2.1, hv_i⟩) (x ⟨g.1.2.2.2, hw_i⟩) =
      evalGateUnder vm g a0 a1 a2 := by
  set rs := gateRoots vm g
  have hrs_nd : rs.Nodup := nodup_dedupNat _
  have hrs_le : rs.length ≤ 3 :=
    (List.toFinset_card_of_nodup hrs_nd).symm.le.trans
      ((Finset.card_le_card fun z hz =>
        List.mem_toFinset.mpr (mem_dedupNat.mp (List.mem_toFinset.mp hz))).trans
        ((List.toFinset_card_le _).trans
          (by rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp))))
  have hent : ∀ (i : ℕ) (hi : i < n),
      vm.getD i (false, (false, 0)) ∈
        [vm.getD g.1.2.1 (false, (false, 0)),
         vm.getD g.1.2.2.1 (false, (false, 0)),
         vm.getD g.1.2.2.2 (false, (false, 0))] →
      x ⟨i, hi⟩ = evalEntryAt3 (rs.getD 0 0) (rs.getD 1 0) (rs.getD 2 0)
        (if h : rs.getD 0 0 < n then x ⟨rs.getD 0 0, h⟩ else false)
        (if h : rs.getD 1 0 < n then x ⟨rs.getD 1 0, h⟩ else false)
        (if h : rs.getD 2 0 < n then x ⟨rs.getD 2 0, h⟩ else false)
        (vm.getD i (false, (false, 0))) := by
    intro i hi hmem_e
    have hsi := hs ⟨i, hi⟩
    rw [hsi, evalVarVal_eq_ite, evalEntryAt3_eq_ite]
    set e := vm.getD i (false, (false, 0))
    cases he1 : e.1
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hlt : e.2.2 < n := (hv.2 i hi he1).1
      simp only [hlt, ↓reduceDIte]
      have hmem_rs : e.2.2 ∈ rs := mem_dedupNat.mpr
        (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨hmem_e, he1⟩, rfl⟩)
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_rs
      have hidx3 : idx < 3 := by omega
      interval_cases idx
      · have h0 : rs.getD 0 0 = e.2.2 := by rw [List.getD_eq_getElem _ _ hidx_lt, hidx_eq]
        rw [h0]; simp only [beq_self_eq_true, ↓reduceIte, hlt, ↓reduceDIte]
      · have h1 : rs.getD 1 0 = e.2.2 := by rw [List.getD_eq_getElem _ _ hidx_lt, hidx_eq]
        have hne01 : rs.getD 0 0 ≠ e.2.2 := by
          rw [List.getD_eq_getElem _ _ (by omega : 0 < rs.length), ← hidx_eq]
          intro heq
          have h01 := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hrs_nd
            (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, hidx_lt⟩) heq)
          dsimp only at h01; omega
        rw [h1]; simp only [beq_false_of_ne hne01.symm, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte, hlt, ↓reduceDIte]
      · have h2 : rs.getD 2 0 = e.2.2 := by rw [List.getD_eq_getElem _ _ hidx_lt, hidx_eq]
        have hne02 : rs.getD 0 0 ≠ e.2.2 := by
          rw [List.getD_eq_getElem _ _ (by omega : 0 < rs.length), ← hidx_eq]
          intro heq
          have h02 := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hrs_nd
            (a₁ := ⟨0, by omega⟩) (a₂ := ⟨2, hidx_lt⟩) heq)
          dsimp only at h02; omega
        have hne12 : rs.getD 1 0 ≠ e.2.2 := by
          rw [List.getD_eq_getElem _ _ (by omega : 1 < rs.length), ← hidx_eq]
          intro heq
          have h12 := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hrs_nd
            (a₁ := ⟨1, by omega⟩) (a₂ := ⟨2, hidx_lt⟩) heq)
          dsimp only at h12; omega
        rw [h2]; simp only [beq_false_of_ne hne02.symm, beq_false_of_ne hne12.symm,
          Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte]
  dsimp only; rw [evalGateUnder_eq]
  rw [hent g.1.2.1 hu (by simp), hent g.1.2.2.1 hv_i (by simp), hent g.1.2.2.2 hw_i (by simp)]

private theorem monToMajInv_step {c : MultiMonotoneCircuit} {st : LSState}
    (hinv : MonToMajInv c st) :
    MonToMajInv c (monToMajStep st) ∧
      ((monToMajStep st).2.2 = true ∨
        (monToMajStep st).1.2.length < st.1.2.length ∨
        (monToMajStep st = st ∧
          ∀ g ∈ st.1.2, gate3Unreachable st.1.1 g = none ∧ gate3Forcing st.1.1 g = none)) := by
  obtain ⟨hvm, hself, hnd_a, hal_le, hg_bnd, hg_ev, hout_lt, hnd_o, hsound, hcnt⟩ := hinv
  unfold monToMajStep; dsimp only
  cases hdone : st.2.2 with
  | true =>
    simp only [↓reduceIte]
    exact ⟨⟨hvm, hself, hnd_a, hal_le, hg_bnd, hg_ev, hout_lt, hnd_o, hsound, hcnt⟩, Or.inl hdone⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcnt_lt : (activeRoots st.1.1).length < st.1.2.length := hcnt (by simp [hdone])
    cases h1 : st.1.2.find? fun g => (gate3Unreachable st.1.1 g).isSome with
    | some g =>
      dsimp only
      have hg_mem := List.mem_of_find?_eq_some h1
      have h1_p := List.find?_some h1
      obtain ⟨b, hb_eq⟩ := Option.isSome_iff_exists.mp h1_p
      obtain ⟨hj, hu, hv_i, hw_i, _, hdisj⟩ := hg_bnd g hg_mem
      refine ⟨⟨hvm, hself, hnd_a.sublist (List.Sublist.map _ (List.filter_sublist)),
        (List.length_filter_le _ _).trans hal_le,
        fun h hh => ?_, fun h hh => hg_ev h (List.mem_filter.mp hh).1, ?_, ?_, ?_, by simp⟩,
        Or.inl rfl⟩
      · obtain ⟨hh_m, hh_ne⟩ := List.mem_filter.mp hh
        obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hg_bnd h hh_m
        refine ⟨h1', h2', h3', h4', h5', fun p hp => ?_⟩
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Ne.symm (bne_iff_ne.mp hh_ne)
        · exact h6' p hp
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hj
        · exact hout_lt p hp
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, hnd_o⟩
        obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm
        exact hdisj p hp hpeq
      · intro x hx
        exfalso
        have hprev := hsound x fun p hp hlt => hx p (List.mem_cons_of_mem _ hp) hlt
        have hev_b : c.2.2.eval Monotone.interpretation x ⟨g.1.1, hj⟩ = b := by
          have hgt := hx (g.1.1, (gate3Unreachable st.1.1 g).getD false) List.mem_cons_self hj
          rw [hb_eq] at hgt; exact hgt
        rw [hg_ev g hg_mem hj hu hv_i hw_i x,
          evalGateUnder_eq_mon hvm hprev.2 hu hv_i hw_i] at hev_b
        set rs := gateRoots st.1.1 g
        set t : Bool × (Bool × Bool) :=
          (if h : rs.getD 0 0 < c.1 then x ⟨rs.getD 0 0, h⟩ else false,
           (if h : rs.getD 1 0 < c.1 then x ⟨rs.getD 1 0, h⟩ else false,
            if h : rs.getD 2 0 < c.1 then x ⟨rs.getD 2 0, h⟩ else false))
        have ht_mem : t ∈ allTriplesBool := by
          change (t.1, (t.2.1, t.2.2)) ∈ allTriplesBool
          generalize t.1 = b0; generalize t.2.1 = b1; generalize t.2.2 = b2
          exact mem_allTriplesBool b0 b1 b2
        have hev_b' : evalGateUnder st.1.1 g t.1 t.2.1 t.2.2 = b := hev_b
        rw [gate3Unreachable_eq_ite] at hb_eq
        by_cases hf :
            (!(allTriplesBool.any fun u => evalGateUnder st.1.1 g u.1 u.2.1 u.2.2 == false)) = true
        · simp only [hf, ↓reduceIte, Option.some.injEq] at hb_eq
          subst hb_eq
          simp only [Bool.not_eq_true', List.any_eq_false] at hf
          have hft := hf t ht_mem
          rw [beq_iff_eq.mpr hev_b'] at hft; exact hft rfl
        · simp only [Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ↓reduceIte] at hb_eq
          by_cases ht' :
              (!(allTriplesBool.any fun u => evalGateUnder st.1.1 g u.1 u.2.1 u.2.2 == true)) = true
          · simp only [ht', ↓reduceIte, Option.some.injEq] at hb_eq
            subst hb_eq
            simp only [Bool.not_eq_true', List.any_eq_false] at ht'
            have htt := ht' t ht_mem
            rw [beq_iff_eq.mpr hev_b'] at htt; exact htt rfl
          · simp only [Bool.eq_false_iff.mpr ht', Bool.false_eq_true, ↓reduceIte] at hb_eq
            cases hb_eq
    | none =>
      cases h2 : st.1.2.find? fun g => (gate3Forcing st.1.1 g).isSome with
      | some g =>
        dsimp only
        have hg_mem := List.mem_of_find?_eq_some h2
        have h2_p := List.find?_some h2
        obtain ⟨⟨outB, ⟨rStar, valB⟩⟩, hf_eq⟩ := Option.isSome_iff_exists.mp h2_p
        obtain ⟨hj, hu, hv_i, hw_i, _, hdisj⟩ := hg_bnd g hg_mem
        rw [gate3Forcing_eq_find] at hf_eq
        obtain ⟨cand, hcand_eq, hcand_map⟩ := Option.map_eq_some_iff.mp hf_eq
        have hcand_p := List.find?_some hcand_eq
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcand_p
        obtain ⟨hpos_lt, hcand_all⟩ := hcand_p
        have hr_eq : rStar = (gateRoots st.1.1 g).getD cand.2.1 0 :=
          (congrArg (fun p => p.2.1) hcand_map).symm
        have hout_eq : outB = cand.1 := (congrArg Prod.fst hcand_map).symm
        have hval_eq : valB = cand.2.2 := (congrArg (fun p => p.2.2) hcand_map).symm
        have hr_ar : rStar ∈ activeRoots st.1.1 := by
          rw [hr_eq, List.getD_eq_getElem _ _ hpos_lt]
          set r0 := (gateRoots st.1.1 g)[cand.2.1]'hpos_lt
          have hmem_rs : r0 ∈ gateRoots st.1.1 g := List.getElem_mem hpos_lt
          rw [gateRoots_eq_dedupNat] at hmem_rs
          rw [mem_dedupNat, List.mem_map] at hmem_rs
          obtain ⟨e, he_f, he_r⟩ := hmem_rs
          obtain ⟨he_in, he1⟩ := List.mem_filter.mp he_f
          rw [← he_r]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he_in
          rcases he_in with rfl | rfl | rfl
          · exact (mem_activeRoots_iff hvm).mpr (hvm.2 _ hu he1)
          · exact (mem_activeRoots_iff hvm).mpr (hvm.2 _ hv_i he1)
          · exact (mem_activeRoots_iff hvm).mpr (hvm.2 _ hw_i he1)
        have hr_lt : rStar < c.1 := ((mem_activeRoots_iff hvm).mp hr_ar).1
        obtain ⟨hvm', hlen_ar⟩ := validVarMap_setRootConst hvm hr_ar valB
        have hf_getD :
            (gate3Forcing st.1.1 g).getD (false, (0, false)) = (outB, (rStar, valB)) := by
          rw [gate3Forcing_eq_find, hf_eq]; rfl
        have hact_len : (st.1.2.filter fun h => h.1.1 != g.1.1).length + 1 = st.1.2.length := by
          have hcnt_eq : (st.1.2.filter fun h => h.1.1 == g.1.1).length = 1 := by
            have hmap : ((st.1.2.filter fun h => h.1.1 == g.1.1).map fun h => h.1.1) =
                (st.1.2.map fun h => h.1.1).filter (· == g.1.1) := by rw [List.filter_map]; rfl
            rw [← List.length_map (f := fun h : Gate3 => h.1.1), hmap,
              ← List.count_eq_length_filter, List.Nodup.count hnd_a]
            simp only [List.mem_map_of_mem hg_mem, ↓reduceIte]
          have hp := length_filter_compl st.1.2 (fun h => h.1.1 != g.1.1)
          have hn : (st.1.2.filter fun h => !((h.1.1 != g.1.1) : Bool)) =
              st.1.2.filter fun h => h.1.1 == g.1.1 := by congr 1; funext h; simp [_root_.bne]
          rw [hn, hcnt_eq] at hp; exact hp
        rw [hf_getD]
        refine ⟨⟨hvm', fun i hi h1' => ?_,
          hnd_a.sublist (List.Sublist.map _ (List.filter_sublist)),
          (List.length_filter_le _ _).trans hal_le,
          fun h hh => ?_, fun h hh => hg_ev h (List.mem_filter.mp hh).1, ?_, ?_, ?_, ?_⟩,
          Or.inr (Or.inl (by omega))⟩
        · rw [getD_setRootConst hvm rStar valB hi] at h1' ⊢
          by_cases hcond : ((st.1.1.getD i (false, (false, 0))).1 &&
              (st.1.1.getD i (false, (false, 0))).2.2 == rStar) = true
          · simp only [hcond, ↓reduceIte] at h1'; cases h1'
          · simp only [hcond] at h1' ⊢; exact hself i hi h1'
        · obtain ⟨hh_m, hh_ne⟩ := List.mem_filter.mp hh
          obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hg_bnd h hh_m
          refine ⟨h1', h2', h3', h4', h5', fun p hp => ?_⟩
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact Ne.symm (bne_iff_ne.mp hh_ne)
          · exact h6' p hp
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact hj
          · exact hout_lt p hp
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, hnd_o⟩
          obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm
          exact hdisj p hp hpeq
        · intro x hx
          have hprev := hsound x fun p hp hlt => hx p (List.mem_cons_of_mem _ hp) hlt
          refine ⟨by simp, ?_⟩
          have hev_out : c.2.2.eval Monotone.interpretation x ⟨g.1.1, hj⟩ = cand.1 := by
            rw [← hout_eq]; exact hx (g.1.1, outB) List.mem_cons_self hj
          rw [hg_ev g hg_mem hj hu hv_i hw_i x,
            evalGateUnder_eq_mon hvm hprev.2 hu hv_i hw_i] at hev_out
          set rs := gateRoots st.1.1 g
          set t : Bool × (Bool × Bool) :=
            (if h : rs.getD 0 0 < c.1 then x ⟨rs.getD 0 0, h⟩ else false,
             (if h : rs.getD 1 0 < c.1 then x ⟨rs.getD 1 0, h⟩ else false,
              if h : rs.getD 2 0 < c.1 then x ⟨rs.getD 2 0, h⟩ else false))
          have ht_mem : t ∈ allTriplesBool := by
            change (t.1, (t.2.1, t.2.2)) ∈ allTriplesBool
            generalize t.1 = b0; generalize t.2.1 = b1; generalize t.2.2 = b2
            exact mem_allTriplesBool b0 b1 b2
          have hev_out' : evalGateUnder st.1.1 g t.1 t.2.1 t.2.2 = cand.1 := hev_out
          have hall := hcand_all t ht_mem
          simp only [hev_out', beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hall
          have hcand_pos : cand.2.1 < 3 := by
            have hm := List.mem_of_find?_eq_some hcand_eq
            rcases mem_forcing3Cands_iff.mp hm with h | h | h <;> omega
          have hxr : x ⟨rStar, hr_lt⟩ = valB := by
            rw [hval_eq, ← hall]
            interval_cases cand.2.1
            · simp only [tripleCoord_zero, t]
              have hlt0 : rs.getD 0 0 < c.1 := hr_eq ▸ hr_lt
              simp only [hlt0, ↓reduceDIte]; congr 1; exact Fin.ext hr_eq
            · simp only [tripleCoord_one, t]
              have hlt1 : rs.getD 1 0 < c.1 := hr_eq ▸ hr_lt
              simp only [hlt1, ↓reduceDIte]; congr 1; exact Fin.ext hr_eq
            · simp only [tripleCoord_two, t]
              have hlt2 : rs.getD 2 0 < c.1 := hr_eq ▸ hr_lt
              simp only [hlt2, ↓reduceDIte]; congr 1; exact Fin.ext hr_eq
          exact varMapSatisfied_setRootConst hvm hprev.2 hr_lt hxr
        · intro _; dsimp only; omega
      | none =>
        refine ⟨⟨hvm, hself, hnd_a, hal_le, hg_bnd, hg_ev, hout_lt, hnd_o, hsound, hcnt⟩,
          Or.inr (Or.inr ⟨rfl, fun g hg => ⟨?_, ?_⟩⟩)⟩
        · exact Option.not_isSome_iff_eq_none.mp (by simpa using List.find?_eq_none.mp h1 g hg)
        · exact Option.not_isSome_iff_eq_none.mp (by simpa using List.find?_eq_none.mp h2 g hg)

/-- Soundness of the explicit Karp/Levin reduction (`reduceMonToMaj`, `liftMonFromMaj`) from
`Mon-NC⁰₃-Avoid` to `Maj₃-Avoid`. -/
theorem reduceMonToMaj_spec (c : MultiMonotoneCircuit)
    (hm : c.1 < c.2.1) (hnc : IsMonNC0 3 c.2.2) :
    match reduceMonToMaj c with
    | (y, none) => AvoidsRange c.2.2 Monotone.interpretation y
    | (_, some c') =>
      c'.1 ≤ c.1 ∧ c'.2.1 ≤ c.2.1 ∧ c'.1 < c'.2.1 ∧ IsMajK 3 c'.2.2 ∧
        ∀ y', AvoidsRange c'.2.2 Monotone.interpretation y' →
          AvoidsRange c.2.2 Monotone.interpretation (liftMonFromMaj c y') := by
  unfold reduceMonToMaj
  by_cases hn0 : c.1 = 0
  · simp only [hn0, beq_self_eq_true, ↓reduceIte]
    exact bruteForceAvoid_avoids Monotone.interpretation c (by omega) hm
  · simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte]
    have hn_pos : 0 < c.1 := Nat.pos_of_ne_zero hn0
    set initVM := (List.range c.1).map fun i => (true, (true, i))
    set init : LSState := ((initVM, extractAllGate3 c), ([], false))
    have hinv_0 : MonToMajInv c init := by
      refine ⟨validVarMap_init c.1, ?_, ?_, by simp [init],
        ?_, ?_, by simp [init], List.nodup_nil, ?_, ?_⟩
      · intro i hi _
        rw [List.getD_eq_getElem _ _ (by simp [init, initVM, hi])]
        simp [init, initVM]
      · have : ((extractAllGate3 c).map fun g => g.1.1) = List.range c.2.1 := by
          exact map_outIdx_extractAllGate3 c
        rw [this]; exact List.nodup_range
      · intro g hg
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
        have hj' : j < c.2.1 := List.mem_range.mp hj
        obtain ⟨h1, hmo, hu, hv, hw, _⟩ := evalTT3_extractGate3 c hn_pos hnc ⟨j, hj'⟩
        exact ⟨by simpa [h1] using hj', hu, hv, hw, hmo, by simp [init]⟩
      · intro g hg hj hu hv hw x
        obtain ⟨j, hj_r, rfl⟩ := List.mem_map.mp hg
        have hj' : j < c.2.1 := List.mem_range.mp hj_r
        exact (evalTT3_extractGate3 c hn_pos hnc ⟨j, hj'⟩).2.2.2.2.2 x
      · intro x _; exact ⟨by simp [init], varMapSatisfied_init x⟩
      · intro _
        have hflt : activeRoots initVM = List.range c.1 := by
          rw [activeRoots_eq_filter]
          rw [show initVM.length = c.1 by simp [initVM]]
          refine List.filter_eq_self.mpr fun i hi => ?_
          have hi' : i < c.1 := List.mem_range.mp hi
          rw [isActiveRoot_iff (validVarMap_init c.1) hi',
            List.getD_eq_getElem _ _ (by simp [hi'])]
          simp
        rw [hflt, List.length_range]
        simp only [init, length_extractAllGate3]
        exact hm
    have hiter : ∀ k, MonToMajInv c (monToMajStep^[k] init) ∧
        ((monToMajStep^[k] init).2.2 = true ∨
          (monToMajStep^[k] init).1.2.length + k ≤ c.2.1 ∨
          ∀ g ∈ (monToMajStep^[k] init).1.2,
            gate3Unreachable (monToMajStep^[k] init).1.1 g = none ∧
              gate3Forcing (monToMajStep^[k] init).1.1 g = none) := by
      intro k; induction k with
      | zero => exact ⟨hinv_0, Or.inr (Or.inl (by simp [init]))⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨hinv_k, hprog_k⟩ := ih
        obtain ⟨hinv_s, hstep_s⟩ := monToMajInv_step hinv_k
        refine ⟨hinv_s, ?_⟩
        rcases hstep_s with hd | hlt | ⟨heq, hfp⟩
        · exact Or.inl hd
        · rcases hprog_k with hd_k | hle_k | hfp_k
          · left
            generalize monToMajStep^[k] init = st0 at hd_k ⊢
            unfold monToMajStep; simp [hd_k]
          · right; left; omega
          · exfalso
            generalize monToMajStep^[k] init = st0 at hlt hfp_k ⊢
            have : monToMajStep st0 = st0 := by
              unfold monToMajStep; dsimp only
              split_ifs
              · rfl
              · have h1 : (st0.1.2.find? fun g => (gate3Unreachable st0.1.1 g).isSome) = none :=
                  List.find?_eq_none.mpr fun g hg => by simp [(hfp_k g hg).1]
                have h2 : (st0.1.2.find? fun g => (gate3Forcing st0.1.1 g).isSome) = none :=
                  List.find?_eq_none.mpr fun g hg => by simp [(hfp_k g hg).2]
                rw [h1, h2]
            rw [this] at hlt; omega
        · rw [heq]; exact Or.inr (Or.inr hfp)
    obtain ⟨hfin_inv, hfin_prog⟩ := hiter c.2.1
    set st := monToMajRun c
    have hst_def : st = monToMajStep^[c.2.1] init := rfl
    rw [← hst_def] at hfin_inv hfin_prog
    obtain ⟨hvm, hself, hnd_a, hal_le, hg_bnd, hg_ev, hout_lt, hnd_o, hsound, hcnt⟩ := hfin_inv
    by_cases hdone : st.2.2 = true
    · simp only [hdone, ↓reduceIte]
      refine ⟨length_boolListOfAssign _ _, fun x hx => ?_⟩
      have hout_ok : ∀ p ∈ st.2.1, ∀ hp : p.1 < c.2.1,
          c.2.2.eval Monotone.interpretation x ⟨p.1, hp⟩ = p.2 := by
        intro p hp hp_lt
        have h1 := congrArg (fun l => l.getD p.1 false) hx
        rw [List.getD_eq_getElem _ _ (by simp [hp_lt]), List.getElem_ofFn,
          List.getD_eq_getElem _ _ (by simp [hp_lt]), getElem_boolListOfAssign hp_lt] at h1
        rw [h1]
        cases hf : st.2.1.find? fun q => q.1 == p.1 with
        | none =>
          exact absurd (by simp : (p.1 == p.1) = true)
            (by simpa using List.find?_eq_none.mp hf p hp)
        | some q =>
          have hq_m := List.mem_of_find?_eq_some hf
          have hf_p := List.find?_some hf
          have hq_eq : q.1 = p.1 := beq_iff_eq.mp hf_p
          obtain ⟨i1, hi1, hi1_eq⟩ := List.mem_iff_getElem.mp hq_m
          obtain ⟨i2, hi2, hi2_eq⟩ := List.mem_iff_getElem.mp hp
          have hidx : i1 = i2 := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd_o
            (a₁ := ⟨i1, by simpa using hi1⟩) (a₂ := ⟨i2, by simpa using hi2⟩)
            (by simp [hi1_eq, hi2_eq, hq_eq]))
          have hqp : q = p := by subst hidx; exact hi1_eq.symm.trans hi2_eq
          simp [hqp]
      exact (hsound x hout_ok).1 hdone
    · simp only [Bool.eq_false_iff.mpr hdone, Bool.false_eq_true, ↓reduceIte]
      have hcnt_lt : (activeRoots st.1.1).length < st.1.2.length := hcnt (by simp [hdone])
      have hfp : ∀ g ∈ st.1.2,
          gate3Unreachable st.1.1 g = none ∧ gate3Forcing st.1.1 g = none := by
        rcases hfin_prog with hd | hle | hfp
        · exact absurd hd hdone
        · omega
        · exact hfp
      set roots := activeRoots st.1.1
      have hroots_le : roots.length ≤ c.1 := by
        dsimp only [roots]; rw [activeRoots_eq_filter]
        exact (List.length_filter_le _ _).trans (by simp [hvm.1])
      have hdist_and_maj : ∀ g ∈ st.1.2,
          g.1.2.1 ∈ roots ∧ g.1.2.2.1 ∈ roots ∧ g.1.2.2.2 ∈ roots ∧
          g.1.2.1 ≠ g.1.2.2.1 ∧ g.1.2.1 ≠ g.1.2.2.2 ∧ g.1.2.2.1 ≠ g.1.2.2.2 ∧
          g.2 = maj3TT := by
        intro g hg
        obtain ⟨_, hu, hv_i, hw_i, hmono, _⟩ := hg_bnd g hg
        obtain ⟨hunr, hfrc⟩ := hfp g hg
        obtain ⟨heu1, hev1, hew1, hne12, hne13, hne23, hgmaj⟩ :=
          gate3_is_signed_maj3_of_no_elim hmono hunr hfrc
        have heu := hself g.1.2.1 hu heu1
        have hev := hself g.1.2.2.1 hv_i hev1
        have hew := hself g.1.2.2.2 hw_i hew1
        rw [heu, hev] at hne12
        rw [heu, hew] at hne13
        rw [hev, hew] at hne23
        exact ⟨(mem_activeRoots_iff hvm).mpr ⟨hu, heu⟩,
          (mem_activeRoots_iff hvm).mpr ⟨hv_i, hev⟩,
          (mem_activeRoots_iff hvm).mpr ⟨hw_i, hew⟩,
          hne12, hne13, hne23, hgmaj⟩
      have hroots_pos : 0 < roots.length := by
        cases ha : st.1.2 with
        | nil => simp [ha] at hcnt_lt
        | cons g _ =>
          have hmem := (hdist_and_maj g (by simp [ha])).1
          exact List.length_pos_of_mem hmem
      obtain ⟨hmaj_c', heval_c'⟩ := buildMaj3Circuit_spec hroots_pos fun g hg => by
        obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := hdist_and_maj g hg
        exact ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨hroots_le, hal_le, hcnt_lt, hmaj_c', fun y' hy' => ?_⟩
      unfold liftMonFromMaj
      dsimp only
      change AvoidsRange c.2.2 Monotone.interpretation
        (boolListOfAssign c.2.1 (((List.range st.1.2.length).map fun k =>
          ((st.1.2.getD k ((0, (0, (0, 0))), maj3TT)).1.1, y'.getD k false)) ++ st.2.1))
      set mapped := (List.range st.1.2.length).map fun k =>
        ((st.1.2.getD k ((0, (0, (0, 0))), maj3TT)).1.1, y'.getD k false)
      have hnd_all : ((mapped ++ st.2.1).map Prod.fst).Nodup := by
        have hmap_fst : mapped.map Prod.fst = st.1.2.map fun g => g.1.1 := by
          apply List.ext_getElem (by simp [mapped])
          intro i hi1 hi2
          simp only [mapped, List.getElem_map, List.getElem_range]
          rw [List.getD_eq_getElem _ _ (by simpa using hi2)]
        rw [List.map_append, hmap_fst, List.nodup_append]
        refine ⟨hnd_a, hnd_o, fun id1 h1 id2 h2 heq => ?_⟩
        subst heq
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h1
        obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp h2
        exact (hg_bnd g hg).2.2.2.2.2 p hp hpeq
      refine ⟨length_boolListOfAssign _ _, fun x hx => ?_⟩
      have hget_assign : ∀ p ∈ mapped ++ st.2.1, ∀ hp : p.1 < c.2.1,
          c.2.2.eval Monotone.interpretation x ⟨p.1, hp⟩ = p.2 := by
        intro p hp hp_lt
        have h1 := congrArg (fun l => l.getD p.1 false) hx
        rw [List.getD_eq_getElem _ _ (by simp [hp_lt]), List.getElem_ofFn,
          List.getD_eq_getElem _ _ (by simp [hp_lt]), getElem_boolListOfAssign hp_lt] at h1
        rw [h1]
        cases hf : (mapped ++ st.2.1).find? fun q => q.1 == p.1 with
        | none =>
          exact absurd (by simp : (p.1 == p.1) = true)
            (by simpa using List.find?_eq_none.mp hf p hp)
        | some q =>
          have hq_m := List.mem_of_find?_eq_some hf
          have hf_p := List.find?_some hf
          have hq_eq : q.1 = p.1 := beq_iff_eq.mp hf_p
          obtain ⟨i1, hi1, hi1_eq⟩ := List.mem_iff_getElem.mp hq_m
          obtain ⟨i2, hi2, hi2_eq⟩ := List.mem_iff_getElem.mp hp
          have hidx : i1 = i2 := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd_all
            (a₁ := ⟨i1, by simpa using hi1⟩) (a₂ := ⟨i2, by simpa using hi2⟩)
            (by simp only [List.getElem_map, hi1_eq, hi2_eq, hq_eq]))
          have hqp : q = p := by subst hidx; exact hi1_eq.symm.trans hi2_eq
          simp [hqp]
      let x' : Fin roots.length → Bool := fun idx =>
        x ⟨roots[idx.val], ((mem_activeRoots_iff hvm).mp (List.getElem_mem idx.isLt)).1⟩
      apply hy'.2 x'
      apply List.ext_getElem (by simp [hy'.1])
      intro k hk1 hk2
      have hk_lt : k < st.1.2.length := by simpa using hk1
      rw [List.getElem_ofFn]
      obtain ⟨h0, h1, h2, hev⟩ := heval_c' ⟨k, hk_lt⟩ x'
      rw [hev]
      set g := st.1.2[k]'hk_lt
      have hg_mem : g ∈ st.1.2 := List.getElem_mem hk_lt
      obtain ⟨hj, hu, hv_i, hw_i, _, _⟩ := hg_bnd g hg_mem
      obtain ⟨hur, hvr, hwr, _, _, _, hgmaj⟩ := hdist_and_maj g hg_mem
      have h0_eq : roots[indexOfNat roots g.1.2.1]'h0 = g.1.2.1 := (indexOfNat_getElem hur).2
      have h1_eq : roots[indexOfNat roots g.1.2.2.1]'h1 = g.1.2.2.1 := (indexOfNat_getElem hvr).2
      have h2_eq : roots[indexOfNat roots g.1.2.2.2]'h2 = g.1.2.2.2 := (indexOfNat_getElem hwr).2
      have hx0 : x' ⟨indexOfNat roots g.1.2.1, h0⟩ = x ⟨g.1.2.1, hu⟩ :=
        congrArg x (Fin.ext h0_eq)
      have hx1 : x' ⟨indexOfNat roots g.1.2.2.1, h1⟩ = x ⟨g.1.2.2.1, hv_i⟩ :=
        congrArg x (Fin.ext h1_eq)
      have hx2 : x' ⟨indexOfNat roots g.1.2.2.2, h2⟩ = x ⟨g.1.2.2.2, hw_i⟩ :=
        congrArg x (Fin.ext h2_eq)
      rw [hx0, hx1, hx2, ← hgmaj, ← hg_ev g hg_mem hj hu hv_i hw_i x]
      have hpm : (g.1.1, y'.getD k false) ∈ mapped ++ st.2.1 := by
        apply List.mem_append_left
        exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk_lt, by
          rw [List.getD_eq_getElem _ _ hk_lt]⟩
      have hres := hget_assign (g.1.1, y'.getD k false) hpm hj
      rw [hres, List.getD_eq_getElem _ _ hk2]

/-! ### 4. Polynomial-Time Computability and `Theorem \ref{thm-mon-to-maj}` -/

private theorem polyTime_congrM {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hg : ComputableInPolyTime g encA encB) (h : ∀ x, f x = g x) :
    ComputableInPolyTime f encA encB := by
  rwa [show f = g from funext h]

private def monCase2Body (st : LSState) (g : Gate3) : LSState :=
  let f := (gate3Forcing st.1.1 g).getD (false, (0, false))
  let vm' := setRootConst st.1.1 f.2.1 f.2.2
  let active' := st.1.2.filter fun h => h.1.1 != g.1.1
  ((vm', active'), ((g.1.1, f.1) :: st.2.1, false))

private def monCase1Body (st : LSState) (g : Gate3) : LSState :=
  let b := (gate3Unreachable st.1.1 g).getD false
  let active' := st.1.2.filter fun h => h.1.1 != g.1.1
  ((st.1.1, active'), ((g.1.1, b) :: st.2.1, true))

private theorem computableInPolyTime_monToMajStep :
    ComputableInPolyTime monToMajStep encLSState encLSState := by
  let encL := encPair (encList encVarVal) (encList encGate3)
  let encR := encPair (encList (encPair encNat encBool)) encBool
  have pVM : ComputableInPolyTime (fun st : LSState => st.1.1) encLSState (encList encVarVal) :=
    (fst (encList encVarVal) (encList encGate3)).comp (fst encL encR)
  have pAct : ComputableInPolyTime (fun st : LSState => st.1.2) encLSState (encList encGate3) :=
    (snd (encList encVarVal) (encList encGate3)).comp (fst encL encR)
  have pOut : ComputableInPolyTime (fun st : LSState => st.2.1)
      encLSState (encList (encPair encNat encBool)) :=
    (fst (encList (encPair encNat encBool)) encBool).comp (snd encL encR)
  have pDone : ComputableInPolyTime (fun st : LSState => st.2.2) encLSState encBool :=
    (snd (encList (encPair encNat encBool)) encBool).comp (snd encL encR)
  have hFind2 : ComputableInPolyTime
      (fun st : LSState => st.1.2.find? fun g => (gate3Forcing st.1.1 g).isSome)
      encLSState (encOption encGate3) := by
    refine findWithInput pAct ?_
    exact polyTime_congrM
      (optionIsSome (computableInPolyTime_gate3Forcing.comp
        ((pVM.comp (fst encLSState encGate3)).prod (snd encLSState encGate3))))
      fun _ => rfl
  have hCase2Some : ComputableInPolyTime
      (fun q : LSState × Gate3 => monCase2Body q.1 q.2)
      (encPair encLSState encGate3) encLSState := by
    let encQ := encPair encLSState encGate3
    have q1 := fst encLSState encGate3
    have qG := snd encLSState encGate3
    have qVM := pVM.comp q1
    have qAct := pAct.comp q1
    have qOut := pOut.comp q1
    have qGID := (fst encNat _).comp ((fst _ encTT3).comp qG)
    have hfOpt := computableInPolyTime_gate3Forcing.comp (qVM.prod qG)
    have hf : ComputableInPolyTime
        (fun q : LSState × Gate3 => (gate3Forcing q.1.1.1 q.2).getD (false, (0, false)))
        encQ (encPair encBool (encPair encNat encBool)) :=
      polyTime_congrM
        (optionElimWithInput (body := fun _ x => x) hfOpt (const (false, (0, false)))
          (snd encQ (encPair encBool (encPair encNat encBool))))
        fun q => by
          dsimp only [Function.comp_def]
          generalize gate3Forcing q.1.1.1 q.2 = o
          cases o <;> rfl
    have hvm' := computableInPolyTime_setRootConst.comp
      (qVM.prod ((snd encBool (encPair encNat encBool)).comp hf))
    have hact' : ComputableInPolyTime
        (fun q : LSState × Gate3 => q.1.1.2.filter fun h => h.1.1 != q.2.1.1)
        encQ (encList encGate3) := by
      refine filterWithInput qAct ?_
      exact bool_not.comp
        (((fst encNat _).comp ((fst _ encTT3).comp (snd encQ encGate3))).beq
          (qGID.comp (fst encQ encGate3)))
    have hout' := cons' (qGID.prod ((fst encBool _).comp hf)) qOut
    exact polyTime_congrM ((hvm'.prod hact').prod (hout'.prod (const false))) fun _ => rfl
  have hCase2 := optionElimWithInput (body := monCase2Body) hFind2 id' hCase2Some
  have hFind1 : ComputableInPolyTime
      (fun st : LSState => st.1.2.find? fun g => (gate3Unreachable st.1.1 g).isSome)
      encLSState (encOption encGate3) := by
    refine findWithInput pAct ?_
    exact polyTime_congrM
      (optionIsSome (computableInPolyTime_gate3Unreachable.comp
        ((pVM.comp (fst encLSState encGate3)).prod (snd encLSState encGate3))))
      fun _ => rfl
  have hCase1Some : ComputableInPolyTime
      (fun q : LSState × Gate3 => monCase1Body q.1 q.2)
      (encPair encLSState encGate3) encLSState := by
    let encQ := encPair encLSState encGate3
    have q1 := fst encLSState encGate3
    have qG := snd encLSState encGate3
    have qVM := pVM.comp q1
    have qAct := pAct.comp q1
    have qOut := pOut.comp q1
    have qGID := (fst encNat _).comp ((fst _ encTT3).comp qG)
    have hbOpt := computableInPolyTime_gate3Unreachable.comp (qVM.prod qG)
    have hb : ComputableInPolyTime
        (fun q : LSState × Gate3 => (gate3Unreachable q.1.1.1 q.2).getD false)
        encQ encBool :=
      polyTime_congrM
        (optionElimWithInput (body := fun _ x => x) hbOpt (const false) (snd encQ encBool))
        fun q => by
          dsimp only [Function.comp_def]
          generalize gate3Unreachable q.1.1.1 q.2 = o
          cases o <;> rfl
    have hact' : ComputableInPolyTime
        (fun q : LSState × Gate3 => q.1.1.2.filter fun h => h.1.1 != q.2.1.1)
        encQ (encList encGate3) := by
      refine filterWithInput qAct ?_
      exact bool_not.comp
        (((fst encNat _).comp ((fst _ encTT3).comp (snd encQ encGate3))).beq
          (qGID.comp (fst encQ encGate3)))
    have hout' := cons' (qGID.prod hb) qOut
    exact polyTime_congrM ((qVM.prod hact').prod (hout'.prod (const true))) fun _ => rfl
  have hCase1 := optionElimWithInput (body := monCase1Body) hFind1 hCase2 hCase1Some
  exact polyTime_congrM (pDone.ite id' hCase1) fun st => by
    unfold monToMajStep; dsimp only [Function.comp_def]
    cases st.2.2 with
    | true => rfl
    | false =>
      generalize st.1.2.find? (fun g => (gate3Unreachable st.1.1 g).isSome) = o1
      cases o1 with
      | some _ => rfl
      | none =>
        generalize st.1.2.find? (fun g => (gate3Forcing st.1.1 g).isSome) = o2
        cases o2 <;> rfl

private theorem computableInPolyTime_monToMajRunLoop :
    ComputableInPolyTime (fun p : ℕ × LSState => monToMajStep^[p.1] p.2)
      (encPair encUnary encLSState) encLSState := by
  let encIn := encPair encUnary encLSState
  have hstep : ComputableInPolyTime (fun q : (ℕ × LSState) × LSState => monToMajStep q.2)
      (encPair encIn encLSState) encLSState :=
    polyTime_congrM (computableInPolyTime_monToMajStep.comp (snd encIn encLSState)) fun _ => rfl
  refine (iterateWith_spec
    (step := fun (_ : ℕ × LSState) (st : LSState) => monToMajStep st)
    (id' (encIn := encIn)) (fst encUnary encLSState) (snd encUnary encLSState) hstep
    (fun p k st =>
      st.1.1.length = p.2.1.1.length ∧
      (∀ e ∈ st.1.1, (encNat e.2.2).length ≤ (encIn p).length) ∧
      st.1.2.length ≤ p.2.1.2.length ∧
      (∀ g ∈ st.1.2, g ∈ p.2.1.2) ∧
      st.2.1.length ≤ p.2.2.1.length + k ∧
      ∀ x ∈ st.2.1, (encNat x.1).length ≤ (encIn p).length)
    (fun p => by
      set L := (encIn p).length
      have hp2 : (encLSState p.2).length ≤ L := by
        have h := length_encPair (enc₁ := encUnary) (enc₂ := encLSState) p
        change L = _ at h; omega
      have hvm_enc : (encList encVarVal p.2.1.1).length ≤ L := by
        have h := hp2; have := length_encLSState p.2; omega
      have hout_enc : (encList (encPair encNat encBool) p.2.2.1).length ≤ L := by
        have h := hp2; have := length_encLSState p.2; omega
      refine ⟨rfl, fun e he => ?_, le_rfl, fun _ h => h, by omega, fun x hx => ?_⟩
      · have h1 := (SizedListEncoding.length_elem_le (encA := encVarVal) p.2.1.1 e he).trans hvm_enc
        rw [length_encVarVal_le] at h1; omega
      · have h1 := (SizedListEncoding.length_elem_le (encA := encPair encNat encBool)
          p.2.2.1 x hx).trans hout_enc
        simp only [length_encPair] at h1; omega)
    (fun p k st _ hinv => by
      obtain ⟨hvml, hvm_b, hal, hsub, hol, hout_b⟩ := hinv
      set L := (encIn p).length
      have hact_enc : (encList encGate3 p.2.1.2).length ≤ L := by
        have h := length_encPair (enc₁ := encUnary) (enc₂ := encLSState) p
        change L = _ at h
        have h1 : (encLSState p.2).length ≤ L := by omega
        have := length_encLSState p.2; omega
      have hgid_le : ∀ g ∈ st.1.2, (encNat g.1.1).length ≤ L := fun g hg => by
        have h1 := (SizedListEncoding.length_elem_le (encA := encGate3) p.2.1.2 g
          (hsub g hg)).trans hact_enc
        have := length_encGate3 g; omega
      unfold monToMajStep; dsimp only
      split_ifs
      · exact ⟨hvml, hvm_b, hal, hsub, by omega, hout_b⟩
      · cases h1 : st.1.2.find? fun g => (gate3Unreachable st.1.1 g).isSome with
        | some g =>
          dsimp only
          have hgm := List.mem_of_find?_eq_some h1
          refine ⟨hvml, hvm_b, (List.length_filter_le _ _).trans hal,
            fun h hh => hsub h (List.mem_filter.mp hh).1,
            by rw [List.length_cons]; omega, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hgid_le g hgm
          · exact hout_b x hx
        | none =>
          cases h2 : st.1.2.find? fun g => (gate3Forcing st.1.1 g).isSome with
          | none => exact ⟨hvml, hvm_b, hal, hsub, hol.trans (Nat.le_succ _), hout_b⟩
          | some g =>
            dsimp only
            have hgm := List.mem_of_find?_eq_some h2
            refine ⟨by simp [hvml], fun e he => ?_,
              (List.length_filter_le _ _).trans hal,
              fun h hh => hsub h (List.mem_filter.mp hh).1,
              by rw [List.length_cons]; omega, fun x hx => ?_⟩
            · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
              split_ifs
              · rw [length_encNat_eq_size]; simp
              · exact hvm_b e0 he0
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact hgid_le g hgm
              · exact hout_b x hx)
    (size := fun p => 128 * ((encIn p).length + 1) ^ 2)
    (PolyBounded.of_forall_le 128 2 fun _ => le_rfl)
    (fun p k st hk hinv => by
      obtain ⟨hvml, hvm_b, hal, hsub, hol, hout_b⟩ := hinv
      set L := (encIn p).length
      have hp1 : p.1 ≤ L := by
        have h := length_encPair (enc₁ := encUnary) (enc₂ := encLSState) p
        change L = _ at h; simp only [encUnary_apply, List.length_replicate] at h; omega
      have hp2 : (encLSState p.2).length ≤ L := by
        have h := length_encPair (enc₁ := encUnary) (enc₂ := encLSState) p
        change L = _ at h; omega
      have hvm0_enc : (encList encVarVal p.2.1.1).length ≤ L := by
        have h := hp2; have := length_encLSState p.2; omega
      have hvm0_len : p.2.1.1.length ≤ L :=
        (SizedListEncoding.length_le (encA := encVarVal) p.2.1.1).trans hvm0_enc
      have hact0_enc : (encList encGate3 p.2.1.2).length ≤ L := by
        have h := hp2; have := length_encLSState p.2; omega
      have hact0_len : p.2.1.2.length ≤ L :=
        (SizedListEncoding.length_le (encA := encGate3) p.2.1.2).trans hact0_enc
      have hout0_enc : (encList (encPair encNat encBool) p.2.2.1).length ≤ L := by
        have h := hp2; have := length_encLSState p.2; omega
      have hout0_len : p.2.2.1.length ≤ L :=
        (SizedListEncoding.length_le (encA := encPair encNat encBool) p.2.2.1).trans hout0_enc
      have hVM_enc : (encList encVarVal st.1.1).length ≤ L * (2 * (L + 6) + 1) := by
        have h1 := length_encList_le encVarVal st.1.1 (b := L + 6) (fun e he => by
          rw [length_encVarVal_le]; have := hvm_b e he; omega)
        exact h1.trans (Nat.mul_le_mul_right _ (by omega))
      have hAct_enc : (encList encGate3 st.1.2).length ≤ L * (2 * L + 1) := by
        have h1 := length_encList_le encGate3 st.1.2 (b := L) (fun g hg =>
          (SizedListEncoding.length_elem_le (encA := encGate3) p.2.1.2 g (hsub g hg)).trans
            hact0_enc)
        exact h1.trans (Nat.mul_le_mul_right _ (hal.trans hact0_len))
      have hOut_enc : (encList (encPair encNat encBool) st.2.1).length ≤
          (2 * L) * (2 * (2 * L + 2) + 1) := by
        have h1 := length_encList_le (encPair encNat encBool) st.2.1 (b := 2 * L + 2)
          (fun x hx => by
            have := hout_b x hx
            simp only [length_encPair, encBool_apply, List.length_singleton]; omega)
        exact h1.trans (Nat.mul_le_mul_right _ (by omega))
      have hsq : (L + 1) ^ 2 = (L + 1) * (L + 1) := sq (L + 1)
      have hL1 : L ≤ L + 1 := Nat.le_succ L
      have h1_c : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 (L + 1) (Nat.succ_pos L)
      have hVM_c : L * (2 * (L + 6) + 1) ≤ 15 * (L + 1) ^ 2 := by
        rw [hsq]
        have : L * (2 * (L + 6) + 1) ≤ (L + 1) * (15 * (L + 1)) :=
          Nat.mul_le_mul hL1 (by omega)
        rw [Nat.mul_left_comm] at this; exact this
      have hAct_c : L * (2 * L + 1) ≤ 3 * (L + 1) ^ 2 := by
        rw [hsq]
        have : L * (2 * L + 1) ≤ (L + 1) * (3 * (L + 1)) :=
          Nat.mul_le_mul hL1 (by omega)
        rw [Nat.mul_left_comm] at this; exact this
      have hOut_c : (2 * L) * (2 * (2 * L + 2) + 1) ≤ 10 * (L + 1) ^ 2 := by
        rw [hsq]
        have hmul : (2 * L) * (2 * (2 * L + 2) + 1) ≤ (2 * (L + 1)) * (5 * (L + 1)) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h10 : (2 * (L + 1)) * (5 * (L + 1)) = 10 * ((L + 1) * (L + 1)) := by ring
        exact hmul.trans (le_of_eq h10)
      have := length_encLSState st; omega)).1

private theorem computableInPolyTime_monToMajRun :
    ComputableInPolyTime monToMajRun (encMultiCircuit Monotone.encOp) encLSState := by
  have hview := computableInPolyTime_multiCircuit_view (σ := Monotone.signature) Monotone.encOp
  have hn := hview.fst'
  have hm := hview.snd'.fst'
  have hinitVM : ComputableInPolyTime
      (fun c : MultiMonotoneCircuit => (List.range c.1).map fun i => (true, (true, i)))
      (encMultiCircuit Monotone.encOp) (encList encVarVal) := by
    have hmap : ComputableInPolyTime
        (fun l : List ℕ => l.map fun i => (true, (true, i)))
        (encList encUnary) (encList encVarVal) :=
      map ((const true).prod ((const true).prod unary_to_binary))
    exact polyTime_congrM (hmap.comp (range.comp hn)) fun _ => rfl
  have hinit : ComputableInPolyTime
      (fun c : MultiMonotoneCircuit =>
        (((List.range c.1).map fun i => (true, (true, i)), extractAllGate3 c), ([], false)))
      (encMultiCircuit Monotone.encOp) encLSState :=
    polyTime_congrM
      ((hinitVM.prod computableInPolyTime_extractAllGate3).prod ((const []).prod (const false)))
      fun _ => rfl
  exact polyTime_congrM (computableInPolyTime_monToMajRunLoop.comp (hm.prod hinit)) fun _ => rfl

private theorem computableInPolyTime_buildMaj3Code :
    ComputableInPolyTime (fun p : List ℕ × List Gate3 => buildMaj3Code p.1 p.2)
      (encPair (encList encNat) (encList encGate3)) (Circuit.encCode Monotone.encOp) := by
  let encIn := encPair (encList encNat) (encList encGate3)
  have pRoots := fst (encList encNat) (encList encGate3)
  have pAct := snd (encList encNat) (encList encGate3)
  have pN' := (length_list encNat).comp pRoots
  have pM' := (length_list encGate3).comp pAct
  have hGatesPos : ComputableInPolyTime
      (fun p : List ℕ × List Gate3 =>
        (List.range p.2.length).flatMap fun k =>
          let g := p.2.getD k ((0, (0, (0, 0))), maj3TT)
          let i0 := min (indexOfNat p.1 g.1.2.1) (p.1.length - 1)
          let i1 := min (indexOfNat p.1 g.1.2.2.1) (p.1.length - 1)
          let i2 := min (indexOfNat p.1 g.1.2.2.2) (p.1.length - 1)
          maj3Block (p.1.length + 5 * k) i0 i1 i2)
      encIn (encList (Circuit.encGate Monotone.encOp)) := by
    refine flatMapWithInput (range.comp pM') ?_
    have q1 := fst encIn encUnary
    have qK := snd encIn encUnary
    have qRoots := pRoots.comp q1
    have qAct := pAct.comp q1
    have qN' := pN'.comp q1
    have qG := listGetDWithInput qAct qK ((0, (0, (0, 0))), maj3TT)
    have qU := (fst encNat _).comp ((snd encNat _).comp ((fst _ encTT3).comp qG))
    have qV := (fst encNat encNat).comp
      ((snd encNat _).comp ((snd encNat _).comp ((fst _ encTT3).comp qG)))
    have qW := (snd encNat encNat).comp
      ((snd encNat _).comp ((snd encNat _).comp ((fst _ encTT3).comp qG)))
    have qN1 := unary_to_binary.comp (unary_sub' qN' (const 1))
    have qI0 := binary_min' (unary_to_binary.comp
      (computableInPolyTime_indexOfNat.comp (qRoots.prod qU))) qN1
    have qI1 := binary_min' (unary_to_binary.comp
      (computableInPolyTime_indexOfNat.comp (qRoots.prod qV))) qN1
    have qI2 := binary_min' (unary_to_binary.comp
      (computableInPolyTime_indexOfNat.comp (qRoots.prod qW))) qN1
    have qBase := unary_to_binary.comp (unary_add' qN' (unary_mul' (const 5) qK))
    have qB1 := binary_add' qBase (const 1)
    have qB2 := binary_add' qBase (const 2)
    have qB3 := binary_add' qBase (const 3)
    have g0 := (const (encOut := Monotone.encOp) Monotone.Op.and).prod
      (cons' qI0 (cons' qI1 (const [])))
    have g1 := (const (encOut := Monotone.encOp) Monotone.Op.and).prod
      (cons' qI0 (cons' qI2 (const [])))
    have g2 := (const (encOut := Monotone.encOp) Monotone.Op.and).prod
      (cons' qI1 (cons' qI2 (const [])))
    have g3 := (const (encOut := Monotone.encOp) Monotone.Op.or).prod
      (cons' qBase (cons' qB1 (const [])))
    have g4 := (const (encOut := Monotone.encOp) Monotone.Op.or).prod
      (cons' qB3 (cons' qB2 (const [])))
    exact polyTime_congrM (cons' g0 (cons' g1 (cons' g2 (cons' g3 (cons' g4 (const []))))))
      fun _ => rfl
  have hOutsPos : ComputableInPolyTime
      (fun p : List ℕ × List Gate3 =>
        (List.range p.2.length).map fun k => p.1.length + 5 * k + 4)
      encIn (encList encNat) := by
    refine mapWithInput (range.comp pM') ?_
    have qN' := pN'.comp (fst encIn encUnary)
    have qK := snd encIn encUnary
    exact unary_to_binary.comp
      (unary_add' (unary_add' qN' (unary_mul' (const 5) qK)) (const 4))
  have hZero :=
    (const (encOut := encList (Circuit.encGate Monotone.encOp))
      [(Monotone.Op.const false, [])]).prod
      (ComputableInPolyTime.replicate pM' (const (encOut := encNat) 0))
  exact polyTime_congrM ((pN'.beq (const 0)).ite hZero (hGatesPos.prod hOutsPos)) fun _ => rfl

private theorem computableInPolyTime_buildMaj3Multi :
    ComputableInPolyTime
      (fun p : List ℕ × List Gate3 =>
        (⟨p.1.length, p.2.length, buildMaj3Circuit p.1 p.2⟩ : MultiMonotoneCircuit))
      (encPair (encList encNat) (encList encGate3)) (encMultiCircuit Monotone.encOp) := by
  have pN' := (length_list encNat).comp (fst (encList encNat) (encList encGate3))
  have pM' := (length_list encGate3).comp (snd (encList encNat) (encList encGate3))
  refine (pN'.prod (pM'.prod computableInPolyTime_buildMaj3Code)).of_enc_eq fun p => ?_
  rw [encMultiCircuit_apply]
  dsimp only
  rw [code_buildMaj3Circuit]
  rfl

/-- Polynomial-time computability of `reduceMonToMaj`. -/
theorem computableInPolyTime_reduceMonToMaj :
    ComputableInPolyTime reduceMonToMaj
      (encMultiCircuit Monotone.encOp)
      (encPair encBits (encOption (encMultiCircuit Monotone.encOp))) := by
  have hview := computableInPolyTime_multiCircuit_view (σ := Monotone.signature) Monotone.encOp
  have hn := hview.fst'
  have hm := hview.snd'.fst'
  have hrun := computableInPolyTime_monToMajRun
  have hvm := (fst (encList encVarVal) (encList encGate3)).comp ((fst _ _).comp hrun)
  have hact := (snd (encList encVarVal) (encList encGate3)).comp ((fst _ _).comp hrun)
  have hout := (fst (encList (encPair encNat encBool)) encBool).comp ((snd _ _).comp hrun)
  have hdone := (snd (encList (encPair encNat encBool)) encBool).comp ((snd _ _).comp hrun)
  have hbf := (computableInPolyTime_bruteForceAvoid Monotone.encOp 1 Monotone.interpretation).prod
    (const (encOut := encOption (encMultiCircuit (σ := Monotone.signature) Monotone.encOp)) none)
  have hdoneBr := (computableInPolyTime_boolListOfAssign.comp (hm.prod hout)).prod
    (const (encOut := encOption (encMultiCircuit (σ := Monotone.signature) Monotone.encOp)) none)
  have hmajBr := (const (encOut := encBits) []).prod
    ((optionSome (encMultiCircuit (σ := Monotone.signature) Monotone.encOp)).comp
      (computableInPolyTime_buildMaj3Multi.comp
        ((computableInPolyTime_activeRoots.comp hvm).prod hact)))
  exact polyTime_congrM ((hn.beq (const 0)).ite hbf (hdone.ite hdoneBr hmajBr)) fun _ => rfl

/-- Polynomial-time computability of `liftMonFromMaj`. -/
theorem computableInPolyTime_liftMonFromMaj :
    ComputableInPolyTime (fun p : MultiMonotoneCircuit × List Bool => liftMonFromMaj p.1 p.2)
      (encPair (encMultiCircuit Monotone.encOp) encBits) encBits := by
  let encIn := encPair (encMultiCircuit (σ := Monotone.signature) Monotone.encOp) encBits
  have hview := computableInPolyTime_multiCircuit_view (σ := Monotone.signature) Monotone.encOp
  have pC := fst (encMultiCircuit (σ := Monotone.signature) Monotone.encOp) encBits
  have pY := snd (encMultiCircuit (σ := Monotone.signature) Monotone.encOp) encBits
  have pM := hview.snd'.fst'.comp pC
  have pSt := computableInPolyTime_monToMajRun.comp pC
  have pPack := (pM.prod pSt).prod pY
  let encPack := encPair (encPair encUnary encLSState) encBits
  have hLiftCore : ComputableInPolyTime
      (fun q : (ℕ × LSState) × List Bool =>
        let active := q.1.2.1.2
        let mapped := (List.range active.length).map fun k =>
          ((active.getD k ((0, (0, (0, 0))), maj3TT)).1.1, q.2.getD k false)
        boolListOfAssign q.1.1 (mapped ++ q.1.2.2.1))
      encPack encBits := by
    have qM := (fst encUnary encLSState).comp (fst _ encBits)
    have qSt := (snd encUnary encLSState).comp (fst _ encBits)
    have qY := (bits_encList_polyTime encBool).1.comp (snd (encPair encUnary encLSState) encBits)
    have qAct := (snd (encList encVarVal) (encList encGate3)).comp ((fst _ _).comp qSt)
    have qOut := (fst (encList (encPair encNat encBool)) encBool).comp ((snd _ _).comp qSt)
    have hMap : ComputableInPolyTime
        (fun q : (ℕ × LSState) × List Bool =>
          (List.range q.1.2.1.2.length).map fun k =>
            ((q.1.2.1.2.getD k ((0, (0, (0, 0))), maj3TT)).1.1, q.2.getD k false))
        encPack (encList (encPair encNat encBool)) := by
      refine mapWithInput (range.comp ((length_list encGate3).comp qAct)) ?_
      have r1 := fst encPack encUnary
      have rK := snd encPack encUnary
      have rG := listGetDWithInput (qAct.comp r1) rK ((0, (0, (0, 0))), maj3TT)
      have rB := listGetDWithInput (qY.comp r1) rK false
      exact ((fst encNat _).comp ((fst _ encTT3).comp rG)).prod rB
    have hApp := (listAppend (encPair encNat encBool)).comp (hMap.prod qOut)
    exact computableInPolyTime_boolListOfAssign.comp (qM.prod hApp)
  exact polyTime_congrM (hLiftCore.comp pPack) fun _ => rfl

/-- **Theorem (`Theorem \ref{thm-mon-to-maj}`, Karp/Levin form)**: Explicit deterministic
polynomial-time reduction `(reduceMonToMaj, liftMonFromMaj)` from `Mon-NC⁰₃-Avoid` to
`Maj₃-Avoid`. -/
theorem thm_mon_to_maj_karp :
    ComputableInPolyTime reduceMonToMaj
      (encMultiCircuit Monotone.encOp)
      (encPair encBits (encOption (encMultiCircuit Monotone.encOp))) ∧
    ComputableInPolyTime (fun p : MultiMonotoneCircuit × List Bool => liftMonFromMaj p.1 p.2)
      (encPair (encMultiCircuit Monotone.encOp) encBits) encBits ∧
    ∀ c : MultiMonotoneCircuit, c.1 < c.2.1 → IsMonNC0 3 c.2.2 →
      match reduceMonToMaj c with
      | (y, none) => AvoidsRange c.2.2 Monotone.interpretation y
      | (_, some c') =>
        c'.1 ≤ c.1 ∧ c'.2.1 ≤ c.2.1 ∧ c'.1 < c'.2.1 ∧ IsMajK 3 c'.2.2 ∧
          ∀ y', AvoidsRange c'.2.2 Monotone.interpretation y' →
            AvoidsRange c.2.2 Monotone.interpretation (liftMonFromMaj c y') :=
  ⟨computableInPolyTime_reduceMonToMaj, computableInPolyTime_liftMonFromMaj, reduceMonToMaj_spec⟩

/-- **Theorem (`Theorem \ref{thm-mon-to-maj}`)**: Any deterministic polynomial-time algorithm for
`Maj₃-Avoid` (with linear stretch `m > n`) yields a deterministic polynomial-time algorithm for
`Mon-NC⁰₃-Avoid` (with linear stretch `m > n`). -/
theorem thm_mon_to_maj :
    SolvesAvoidOn (fun c => c.1 < c.2.1 ∧ IsMajK 3 c.2.2)
      Monotone.interpretation Monotone.encOp →
    SolvesAvoidOn (fun c => c.1 < c.2.1 ∧ IsMonNC0 3 c.2.2)
      Monotone.interpretation Monotone.encOp := by
  rintro ⟨f, hf_pt, hf_ok⟩
  refine ⟨fun c => match reduceMonToMaj c with
      | (y, none) => y
      | (_, some c') => liftMonFromMaj c (f c'), ?_, fun c ⟨hm, hnc⟩ => ?_⟩
  · have hview := computableInPolyTime_multiCircuit_view (σ := Monotone.signature) Monotone.encOp
    have hn := hview.fst'
    have hm := hview.snd'.fst'
    have hrun := computableInPolyTime_monToMajRun
    have hvm := (fst (encList encVarVal) (encList encGate3)).comp ((fst _ _).comp hrun)
    have hact := (snd (encList encVarVal) (encList encGate3)).comp ((fst _ _).comp hrun)
    have hout := (fst (encList (encPair encNat encBool)) encBool).comp ((snd _ _).comp hrun)
    have hdone := (snd (encList (encPair encNat encBool)) encBool).comp ((snd _ _).comp hrun)
    have hbf := computableInPolyTime_bruteForceAvoid Monotone.encOp 1 Monotone.interpretation
    have hdoneBr := computableInPolyTime_boolListOfAssign.comp (hm.prod hout)
    have hc' := computableInPolyTime_buildMaj3Multi.comp
      ((computableInPolyTime_activeRoots.comp hvm).prod hact)
    have hmajBr := computableInPolyTime_liftMonFromMaj.comp (id'.prod (hf_pt.comp hc'))
    exact polyTime_congrM ((hn.beq (const 0)).ite hbf (hdone.ite hdoneBr hmajBr)) fun c => by
      unfold reduceMonToMaj; dsimp only
      by_cases h0 : c.1 = 0
      · simp [h0]
      · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
        cases h : (monToMajRun c).2.2 <;> simp [h]
  · have hspec := reduceMonToMaj_spec c hm hnc
    dsimp only
    cases h : reduceMonToMaj c with
    | mk y opt =>
      rw [h] at hspec
      cases opt with
      | none => exact hspec
      | some c' => exact hspec.2.2.2.2 (f c') (hf_ok c' ⟨hspec.2.2.1, hspec.2.2.2.1⟩)

end Papers.arxiv_2503_17114
