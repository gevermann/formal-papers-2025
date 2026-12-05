module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hang Liu, Yuan-Hong Tao, jing-Run Lan,
   Shao-Ming Fei, "Quantum Algorithms for Matrix Operations Based on Unitary Transformations and
   Ancillary State Measurements", arXiv:2501.15137, https://arxiv.org/abs/2501.15137. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
public import Papers.arxiv_2501_15137.Defs
import Mathlib.Data.List.FinRange

/-!
# Elementary Quantum Circuit Compiler (`{H, NOT, CNOT, Toffoli}`)

Explicit compilation of multi-controlled Pauli-`X` operators (`P_c ⊗ σ_x + (I - P_c) ⊗ I`),
register `SWAP`, controlled register `C-SWAP` (Fredkin), and general multi-qubit Hadamard layers
into well-formed `Cslib.Quantum.GateCode` circuits over `{H, NOT, CNOT, Toffoli}`.

In particular, `mcxCodes` formalizes the linear-size Toffoli decomposition of multi-controlled
NOT gates cited from Kitaev–Shen–Vyalyi (`\cite{KShV}` in `arXiv:2501.15137`, Section 2.1 Step 2)
with `O(k)` elementary gates and clean scratch ancillas restored to `|0⟩`, proved unconditionally
under standard Lean axioms.

## Main definitions

* `elementaryGateSet`: the `{Hadamard, NOT, CNOT, Toffoli}` gate set.
* `mcxAllOnesCodes`, `mcxCodes`: linear-size `{NOT, CNOT, Toffoli}` decomposition of a
  `k`-controlled Pauli-`X` gate with `max (k - 2) 0` clean ancillas.
* `swapRegCodes`, `cswapWireCodes`, `cswapRegCodes`: `3 * len`-gate register `SWAP` and
  controlled-`SWAP` circuits.
* `regCtrlList`: control wire-pattern pairs for matching an `n`-qubit register to a bitstring.

## Main results

* `isOver_ofCodes`, `length_ofCodes_le`, `length_ofCodes_of_wellFormed`: every `Circuit.ofCodes`
  circuit uses only gates in `elementaryGateSet` and has length bounded by (and equal to, when
  well-formed) its code list.
* `length_mcxCodes_le`, `isClassical_mcxCodes`, `readBit_classicalRun_mcxCodes`: exact
  semantics and `≤ 4 * k + 1` gate count of `mcxCodes`.
* `length_swapRegCodes`, `readBit_classicalRun_swapRegCodes`: exact `3 * len` register swap.
* `length_cswapRegCodes`, `readBit_classicalRun_cswapRegCodes`: exact `3 * len` controlled swap.
* `eval_hadamardCodes_apply_zero`: exact `|0^p⟩` output amplitude of `hadamardCodes o p` on
  arbitrary input states.
-/

public section

namespace Papers.arxiv_2501_15137

open Cslib Cslib.Quantum Cslib.Quantum.GateCode Finset

/-! ### Elementary gate set `{H, NOT, CNOT, Toffoli}` -/

/-- The elementary gate set `{Hadamard, NOT, CNOT, Toffoli}` denoted by `Cslib.Quantum.GateCode`. -/
noncomputable def elementaryGateSet : Set (Σ k, Gate k) :=
  {⟨1, Gate.hadamard⟩, ⟨1, Gate.not⟩, ⟨2, Gate.cnot⟩, ⟨3, Gate.toffoli⟩}

/-- Every placed gate produced by `GateCode.toPlacedGate?` lies in `elementaryGateSet`. -/
theorem mem_elementaryGateSet_of_toPlacedGate? {W : ℕ} {g : GateCode} {pg : PlacedGate W}
    (h : GateCode.toPlacedGate? W g = some pg) :
    (⟨pg.arity, pg.gate⟩ : Σ k, Gate k) ∈ elementaryGateSet := by
  match g with
  | (true, t, []) =>
    simp only [toPlacedGate?] at h
    split_ifs at h
    cases h
    simp [elementaryGateSet]
  | (true, t, _ :: _) => simp [toPlacedGate?] at h
  | (false, t, []) =>
    simp only [toPlacedGate?] at h
    split_ifs at h
    cases h
    simp [elementaryGateSet]
  | (false, t, [c]) =>
    simp only [toPlacedGate?] at h
    split_ifs at h
    cases h
    simp [elementaryGateSet]
  | (false, t, [c₁, c₂]) =>
    simp only [toPlacedGate?] at h
    split_ifs at h
    cases h
    simp [elementaryGateSet]
  | (false, t, _ :: _ :: _ :: _) => simp [toPlacedGate?] at h

/-- Every circuit compiled via `Circuit.ofCodes` uses only gates from `elementaryGateSet`. -/
theorem isOver_ofCodes (W : ℕ) (gs : List GateCode) :
    (Circuit.ofCodes W gs).IsOver elementaryGateSet := by
  intro pg hpg
  simp only [Circuit.ofCodes, List.mem_filterMap] at hpg
  obtain ⟨g, _, hg⟩ := hpg
  exact mem_elementaryGateSet_of_toPlacedGate? hg

/-- The number of placed gates in `Circuit.ofCodes W gs` never exceeds `gs.length`. -/
theorem length_ofCodes_le (W : ℕ) (gs : List GateCode) :
    (Circuit.ofCodes W gs).length ≤ gs.length :=
  List.length_filterMap_le _ _

/-- When every gate code is well formed, `Circuit.ofCodes W gs` has exact length `gs.length`. -/
theorem length_ofCodes_of_wellFormed {W : ℕ} {gs : List GateCode}
    (hwf : ∀ g ∈ gs, g.WellFormed W) :
    (Circuit.ofCodes W gs).length = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hg : (toPlacedGate? W g).isSome :=
      isSome_toPlacedGate?_iff.mpr (hwf g (List.mem_cons_self ..))
    obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp hg
    simp only [Circuit.ofCodes, List.filterMap_cons, hpg, List.length_cons]
    exact congrArg Nat.succ (ih fun g' hg' ↦ hwf g' (List.mem_cons_of_mem _ hg'))

private lemma list_all_congr {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun hp x hx ↦ (h x hx) ▸ hp x hx, fun hq x hx ↦ (h x hx).symm ▸ hq x hx⟩

private lemma isClassical_singleton {W : ℕ} {g : GateCode} (h1 : g.1 = false)
    (h2 : WellFormed W g) : IsClassical W [g] := by
  intro x hx
  rcases List.mem_singleton.mp hx with rfl
  exact ⟨h1, h2⟩

private lemma perm_mcx_step (t c₁ c₂ c₃ : ℕ) (rest : List ℕ) (a : ℕ) (ancs : List ℕ) :
    ((t :: c₁ :: c₂ :: c₃ :: rest) ++ (a :: ancs)).Perm
      (c₁ :: c₂ :: ((t :: a :: c₃ :: rest) ++ ancs)) := by
  simp only [List.cons_append]
  have h1 : (t :: c₁ :: c₂ :: c₃ :: (rest ++ a :: ancs)).Perm
      (c₁ :: c₂ :: t :: c₃ :: (rest ++ a :: ancs)) :=
    (List.Perm.swap c₁ t _).trans (List.Perm.cons c₁ (List.Perm.swap c₂ t _))
  have h2 : (c₃ :: (rest ++ a :: ancs)).Perm (a :: c₃ :: (rest ++ ancs)) :=
    (List.Perm.cons c₃ (List.perm_middle)).trans (List.Perm.swap a c₃ _)
  exact h1.trans (List.Perm.cons c₁ (List.Perm.cons c₂ (List.Perm.cons t h2)))

/-! ### Kitaev–Shen–Vyalyi linear-size multi-controlled NOT decomposition -/

/-- Recursive V-chain of Toffoli gates implementing an all-ones multi-controlled NOT on target `t`
controlled by `cs`, using `max (cs.length - 2) 0` clean ancillas `ancs` restored to `|0⟩`. -/
def mcxAllOnesCodes : List ℕ → ℕ → List ℕ → List GateCode
  | [], t, _ => [(false, t, [])]
  | [c], t, _ => [(false, t, [c])]
  | [c₁, c₂], t, _ => [(false, t, [c₁, c₂])]
  | c₁ :: c₂ :: c₃ :: rest, t, a :: ancs =>
    [(false, a, [c₁, c₂])] ++ mcxAllOnesCodes (a :: c₃ :: rest) t ancs ++ [(false, a, [c₁, c₂])]
  | _ :: _ :: _ :: _, _, [] => []

/-- Linear gate-count bound `(mcxAllOnesCodes cs t ancs).length ≤ 2 * cs.length + 1`. -/
theorem length_mcxAllOnesCodes_le (cs : List ℕ) (t : ℕ) (ancs : List ℕ) :
    (mcxAllOnesCodes cs t ancs).length ≤ 2 * cs.length + 1 := by
  match cs, ancs with
  | [], _ => simp [mcxAllOnesCodes]
  | [_], _ => simp [mcxAllOnesCodes]
  | [_, _], _ => simp [mcxAllOnesCodes]
  | _ :: _ :: _ :: _, [] => simp [mcxAllOnesCodes]
  | c₁ :: c₂ :: c₃ :: rest, a :: ancs =>
    simp only [mcxAllOnesCodes, List.length_append, List.length_cons, List.length_nil]
    have ih := length_mcxAllOnesCodes_le (a :: c₃ :: rest) t ancs
    simp only [List.length_cons] at ih
    omega

/-- Well-formedness and classicality of `mcxAllOnesCodes` under disjoint wire allocation. -/
theorem isClassical_mcxAllOnesCodes {W : ℕ} (cs : List ℕ) (t : ℕ) (ancs : List ℕ)
    (hlen : cs.length ≤ ancs.length + 2)
    (hnd : ((t :: cs) ++ ancs).Nodup)
    (hbnd : ∀ w ∈ (t :: cs) ++ ancs, w < W) :
    IsClassical W (mcxAllOnesCodes cs t ancs) := by
  match cs, ancs with
  | [], _ =>
    rw [mcxAllOnesCodes]
    refine isClassical_singleton rfl ?_
    refine ⟨by simp, by simp, fun i hi ↦ ?_⟩
    rcases List.mem_singleton.mp hi with rfl
    exact hbnd i (by simp)
  | [c], _ =>
    rw [mcxAllOnesCodes]
    have htc : t ≠ c := by
      simp only [List.cons_append, List.nodup_cons, List.mem_cons] at hnd
      exact fun h ↦ hnd.1 (Or.inl h)
    refine isClassical_singleton rfl ⟨by simp, by simp [htc], fun i hi ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> exact hbnd _ (by simp)
  | [c₁, c₂], _ =>
    rw [mcxAllOnesCodes]
    simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append] at hnd
    have htc1 : t ≠ c₁ := fun h ↦ hnd.1 (Or.inl h)
    have htc2 : t ≠ c₂ := fun h ↦ hnd.1 (Or.inr (Or.inl h))
    have hc12 : c₁ ≠ c₂ := fun h ↦ hnd.2.1 (Or.inl h)
    refine isClassical_singleton rfl ⟨by simp, by simp [htc1, htc2, hc12], fun i hi ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> exact hbnd _ (by simp)
  | _ :: _ :: _ :: _, [] =>
    simp only [List.length_cons, List.length_nil] at hlen
    omega
  | c₁ :: c₂ :: c₃ :: rest, a :: ancs =>
    have hperm := perm_mcx_step t c₁ c₂ c₃ rest a ancs
    have hnd' := hperm.nodup_iff.mp hnd
    have hnd_rec : ((t :: a :: c₃ :: rest) ++ ancs).Nodup :=
      (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).2
    have hmem_sub : ∀ w ∈ (t :: a :: c₃ :: rest) ++ ancs,
        w ∈ (t :: c₁ :: c₂ :: c₃ :: rest) ++ (a :: ancs) := fun w hw ↦ by
      simp only [List.mem_append, List.mem_cons] at hw ⊢
      rcases hw with (rfl | rfl | rfl | hw) | hw
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr hw))))
      · exact Or.inr (Or.inr hw)
    have hc1_ne_c2 : c₁ ≠ c₂ := fun h ↦ (List.nodup_cons.mp hnd').1 (by simp [h])
    have ha_ne_c1 : a ≠ c₁ := fun h ↦ (List.nodup_cons.mp hnd').1 (by simp [← h])
    have ha_ne_c2 : a ≠ c₂ :=
      fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).1 (by simp [← h])
    have hstep : IsClassical W [(false, a, [c₁, c₂])] := by
      refine isClassical_singleton rfl ⟨by simp, by simp [ha_ne_c1, ha_ne_c2, hc1_ne_c2], ?_⟩
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> exact hbnd _ (by simp)
    have hih := isClassical_mcxAllOnesCodes (W := W) (a :: c₃ :: rest) t ancs
      (by simp only [List.length_cons] at hlen ⊢; omega) hnd_rec
      (fun w hw ↦ hbnd w (hmem_sub w hw))
    simp only [mcxAllOnesCodes, IsClassical.append]
    exact ⟨⟨hstep, hih⟩, hstep⟩

/-- Exact computational-basis semantics of `mcxAllOnesCodes`: flips target `t` iff all controls
in `cs` are `true`, leaving every other wire (including clean scratch ancillas `ancs`) intact. -/
theorem readBit_classicalRun_mcxAllOnesCodes {W : ℕ} (cs : List ℕ) (t : ℕ) (ancs : List ℕ)
    (hlen : cs.length ≤ ancs.length + 2)
    (hnd : ((t :: cs) ++ ancs).Nodup)
    (hbnd : ∀ w ∈ (t :: cs) ++ ancs, w < W)
    (x : BitString W) (hanc : ∀ a ∈ ancs, readBit x a = false) (q : ℕ) :
    readBit (classicalRun (mcxAllOnesCodes cs t ancs) x) q =
      if q = t then (readBit x t ^^ cs.all (readBit x)) else readBit x q := by
  match cs, ancs with
  | [], _ =>
    have ht : t < W := hbnd t (by simp)
    simp only [mcxAllOnesCodes, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
      target_mk, controls_mk, List.all_nil, Bool.and_true]
    by_cases hqt : q = t
    · rw [hqt]; simp [ht]
    · simp [hqt]
  | [c], _ =>
    have ht : t < W := hbnd t (by simp)
    simp only [mcxAllOnesCodes, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
      target_mk, controls_mk]
    by_cases hqt : q = t
    · rw [hqt]; simp [ht]
    · simp [hqt]
  | [c₁, c₂], _ =>
    have ht : t < W := hbnd t (by simp)
    simp only [mcxAllOnesCodes, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
      target_mk, controls_mk]
    by_cases hqt : q = t
    · rw [hqt]; simp [ht]
    · simp [hqt]
  | _ :: _ :: _ :: _, [] =>
    simp only [List.length_cons, List.length_nil] at hlen
    omega
  | c₁ :: c₂ :: c₃ :: rest, a :: ancs =>
    have hperm := perm_mcx_step t c₁ c₂ c₃ rest a ancs
    have hnd' := hperm.nodup_iff.mp hnd
    have hnd_rec : ((t :: a :: c₃ :: rest) ++ ancs).Nodup :=
      (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).2
    have hmem_sub : ∀ w ∈ (t :: a :: c₃ :: rest) ++ ancs,
        w ∈ (t :: c₁ :: c₂ :: c₃ :: rest) ++ (a :: ancs) := fun w hw ↦ by
      simp only [List.mem_append, List.mem_cons] at hw ⊢
      rcases hw with (rfl | rfl | rfl | hw) | hw
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr hw))))
      · exact Or.inr (Or.inr hw)
    have ha_lt : a < W := hbnd a (by simp)
    have ha_ne_t : a ≠ t := fun h ↦ (List.nodup_cons.mp hnd_rec).1 (by simp [h])
    have ha_not_tail : a ∉ c₃ :: rest := fun hm ↦
      (List.nodup_cons.mp (List.nodup_cons.mp hnd_rec).2).1 (List.mem_append_left _ hm)
    have ha_not_ancs : a ∉ ancs := fun hm ↦
      (List.nodup_cons.mp (List.nodup_cons.mp hnd_rec).2).1 (List.mem_append_right _ hm)
    have hc1_ne_a : c₁ ≠ a := fun h ↦ (List.nodup_cons.mp hnd').1 (by simp [h])
    have hc2_ne_a : c₂ ≠ a := fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).1
      (by simp [h])
    have hc1_ne_t : c₁ ≠ t := fun h ↦ (List.nodup_cons.mp hnd').1 (by simp [h])
    have hc2_ne_t : c₂ ≠ t := fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).1
      (by simp [h])
    set x₁ := classicalStep (false, a, [c₁, c₂]) x
    have hx₁_a : readBit x₁ a = (readBit x c₁ && readBit x c₂) := by
      simp [x₁, readBit_classicalStep, ha_lt, hanc a (List.mem_cons_self ..)]
    have hx₁_ne : ∀ w, w ≠ a → readBit x₁ w = readBit x w := fun w hw ↦ by
      simp [x₁, readBit_classicalStep, hw]
    set x₂ := classicalRun (mcxAllOnesCodes (a :: c₃ :: rest) t ancs) x₁
    have hrec : ∀ w, readBit x₂ w =
        if w = t then (readBit x₁ t ^^ (a :: c₃ :: rest).all (readBit x₁))
        else readBit x₁ w := fun w ↦
      readBit_classicalRun_mcxAllOnesCodes (W := W) (a :: c₃ :: rest) t ancs
        (by simp only [List.length_cons] at hlen ⊢; omega) hnd_rec
        (fun u hu ↦ hbnd u (hmem_sub u hu)) x₁
        (fun a' ha' ↦ by
          rw [hx₁_ne a' (fun h ↦ ha_not_ancs (h ▸ ha'))]
          exact hanc a' (List.mem_cons_of_mem _ ha')) w
    have hall_tail : (c₃ :: rest).all (readBit x₁) = (c₃ :: rest).all (readBit x) :=
      list_all_congr fun u hu ↦ hx₁_ne u (fun h ↦ ha_not_tail (h ▸ hu))
    simp only [mcxAllOnesCodes, classicalRun_append, classicalRun_cons, classicalRun_nil]
    change readBit (classicalStep (false, a, [c₁, c₂]) x₂) q = _
    rw [readBit_classicalStep]
    simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true]
    rw [hrec c₁, hrec c₂, ite_eq_right_iff.mpr (fun h ↦ (hc1_ne_t h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hc2_ne_t h).elim), hx₁_ne c₁ hc1_ne_a,
      hx₁_ne c₂ hc2_ne_a]
    by_cases hqa : q = a
    · rw [hqa, hrec a, ite_eq_right_iff.mpr (fun h ↦ (ha_ne_t h).elim), hx₁_a]
      simp [ha_lt, ha_ne_t, hanc a (List.mem_cons_self ..)]
    · simp only [hqa, false_and, decide_false, Bool.false_and, Bool.xor_false]
      rw [hrec q]
      by_cases hqt : q = t
      · rw [hqt]
        simp only [↓reduceIte, hx₁_ne t ha_ne_t.symm, List.all_cons, hx₁_a, hall_tail,
          Bool.and_assoc]
      · simp [hqt, hx₁_ne q hqa]

/-- Single-qubit NOT gates inverting all `false`-polarity control wires in `ctrls`. -/
def negFlipCodes (ctrls : List (ℕ × Bool)) : List GateCode :=
  (ctrls.filter fun p ↦ !p.2).map fun p ↦ (false, p.1, [])

private lemma negFlipCodes_cons_false (p : ℕ × Bool) (ps : List (ℕ × Bool)) (hp : p.2 = false) :
    negFlipCodes (p :: ps) = (false, p.1, []) :: negFlipCodes ps := by
  simp [negFlipCodes, hp]

private lemma negFlipCodes_cons_true (p : ℕ × Bool) (ps : List (ℕ × Bool)) (hp : p.2 = true) :
    negFlipCodes (p :: ps) = negFlipCodes ps := by
  simp [negFlipCodes, hp]

/-- Length bound for `negFlipCodes`. -/
theorem length_negFlipCodes_le (ctrls : List (ℕ × Bool)) :
    (negFlipCodes ctrls).length ≤ ctrls.length := by
  simp only [negFlipCodes, List.length_map]
  exact List.length_filter_le _ _

/-- `negFlipCodes` is classical when every control wire is below `W`. -/
theorem isClassical_negFlipCodes {W : ℕ} (ctrls : List (ℕ × Bool))
    (hbnd : ∀ p ∈ ctrls, p.1 < W) :
    IsClassical W (negFlipCodes ctrls) := by
  intro g hg
  simp only [negFlipCodes, List.mem_map, List.mem_filter] at hg
  obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hg
  refine ⟨rfl, by simp [WellFormed, hbnd p hp]⟩

/-- Action of `negFlipCodes` on basis strings when control wire indices are pairwise distinct. -/
theorem readBit_classicalRun_negFlipCodes {W : ℕ} (ctrls : List (ℕ × Bool))
    (hnd : (ctrls.map Prod.fst).Nodup) (hbnd : ∀ p ∈ ctrls, p.1 < W)
    (x : BitString W) (q : ℕ) :
    readBit (classicalRun (negFlipCodes ctrls) x) q =
      if ∃ p ∈ ctrls, p.1 = q ∧ p.2 = false then !readBit x q else readBit x q := by
  induction ctrls generalizing x with
  | nil => simp [negFlipCodes]
  | cons p ps ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    have hp_lt : p.1 < W := hbnd p (List.mem_cons_self ..)
    have hps_bnd : ∀ r ∈ ps, r.1 < W := fun r hr ↦ hbnd r (List.mem_cons_of_mem _ hr)
    cases hb : p.2
    · rw [negFlipCodes_cons_false p ps hb, classicalRun_cons, ih hnd.2 hps_bnd]
      simp only [readBit_classicalStep, target_mk, controls_mk, List.all_nil, Bool.and_true]
      by_cases hqp : q = p.1
      · rw [hqp]
        have hnot : ¬ ∃ r ∈ ps, r.1 = p.1 ∧ r.2 = false := by
          rintro ⟨r, hr, hr1, _⟩
          exact hnd.1 (List.mem_map.mpr ⟨r, hr, hr1⟩)
        simp [hnot, hp_lt, hb]
      · simp [hqp, Ne.symm hqp]
    · rw [negFlipCodes_cons_true p ps hb, ih hnd.2 hps_bnd]
      simp [hb]

/-- Arbitrary-polarity multi-controlled Pauli-`X` circuit on target `t`, flipping `t` iff every
pair `(w, b) ∈ ctrls` satisfies `readBit x w = b`, using `max (ctrls.length - 2) 0` clean
ancillas `ancs` restored to `|0⟩`. -/
def mcxCodes (ctrls : List (ℕ × Bool)) (t : ℕ) (ancs : List ℕ) : List GateCode :=
  negFlipCodes ctrls ++ mcxAllOnesCodes (ctrls.map Prod.fst) t ancs ++ negFlipCodes ctrls

/-- Linear gate-count bound `(mcxCodes ctrls t ancs).length ≤ 4 * ctrls.length + 1`. -/
theorem length_mcxCodes_le (ctrls : List (ℕ × Bool)) (t : ℕ) (ancs : List ℕ) :
    (mcxCodes ctrls t ancs).length ≤ 4 * ctrls.length + 1 := by
  simp only [mcxCodes, List.length_append]
  have h1 := length_negFlipCodes_le ctrls
  have h2 := length_mcxAllOnesCodes_le (ctrls.map Prod.fst) t ancs
  simp only [List.length_map] at h2
  omega

/-- Well-formedness and classicality of `mcxCodes`. -/
theorem isClassical_mcxCodes {W : ℕ} (ctrls : List (ℕ × Bool)) (t : ℕ) (ancs : List ℕ)
    (hlen : ctrls.length ≤ ancs.length + 2)
    (hnd : ((t :: ctrls.map Prod.fst) ++ ancs).Nodup)
    (hbnd : ∀ w ∈ (t :: ctrls.map Prod.fst) ++ ancs, w < W) :
    IsClassical W (mcxCodes ctrls t ancs) := by
  simp only [mcxCodes, IsClassical.append]
  have hneg : IsClassical W (negFlipCodes ctrls) :=
    isClassical_negFlipCodes ctrls fun p hp ↦
      hbnd p.1 (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))
  have hmid : IsClassical W (mcxAllOnesCodes (ctrls.map Prod.fst) t ancs) :=
    isClassical_mcxAllOnesCodes (ctrls.map Prod.fst) t ancs (by simpa using hlen) hnd hbnd
  exact ⟨⟨hneg, hmid⟩, hneg⟩

/-- Exact computational-basis semantics of `mcxCodes`. -/
theorem readBit_classicalRun_mcxCodes {W : ℕ} (ctrls : List (ℕ × Bool)) (t : ℕ) (ancs : List ℕ)
    (hlen : ctrls.length ≤ ancs.length + 2)
    (hnd : ((t :: ctrls.map Prod.fst) ++ ancs).Nodup)
    (hbnd : ∀ w ∈ (t :: ctrls.map Prod.fst) ++ ancs, w < W)
    (x : BitString W) (hanc : ∀ a ∈ ancs, readBit x a = false) (q : ℕ) :
    readBit (classicalRun (mcxCodes ctrls t ancs) x) q =
      if q = t then (readBit x t ^^ ctrls.all fun p ↦ readBit x p.1 == p.2) else readBit x q := by
  have hnd_ctrls : (ctrls.map Prod.fst).Nodup :=
    (List.nodup_cons.mp (List.nodup_append.mp hnd).1).2
  have hbnd_ctrls : ∀ p ∈ ctrls, p.1 < W := fun p hp ↦
    hbnd p.1 (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))
  have ht_not_ctrls : t ∉ ctrls.map Prod.fst :=
    (List.nodup_cons.mp (List.nodup_append.mp hnd).1).1
  have hanc_disj : ∀ a ∈ ancs, a ∉ ctrls.map Prod.fst := fun a ha hm ↦
    (List.nodup_append.mp hnd).2.2 a (List.mem_cons_of_mem _ hm) a ha rfl
  set x₁ := classicalRun (negFlipCodes ctrls) x
  have hx₁ : ∀ w, readBit x₁ w =
      if ∃ p ∈ ctrls, p.1 = w ∧ p.2 = false then !readBit x w else readBit x w := fun w ↦
    readBit_classicalRun_negFlipCodes ctrls hnd_ctrls hbnd_ctrls x w
  have hx₁_t : readBit x₁ t = readBit x t := by
    have hnot : ¬ ∃ p ∈ ctrls, p.1 = t ∧ p.2 = false := by
      rintro ⟨p, hp, hp1, _⟩
      exact ht_not_ctrls (List.mem_map.mpr ⟨p, hp, hp1⟩)
    simp [hx₁ t, hnot]
  have hx₁_anc : ∀ a ∈ ancs, readBit x₁ a = false := fun a ha ↦ by
    have hnot : ¬ ∃ p ∈ ctrls, p.1 = a ∧ p.2 = false := by
      rintro ⟨p, hp, hp1, _⟩
      exact hanc_disj a ha (List.mem_map.mpr ⟨p, hp, hp1⟩)
    simp [hx₁ a, hnot, hanc a ha]
  have hall : (ctrls.map Prod.fst).all (readBit x₁) =
      ctrls.all fun p ↦ readBit x p.1 == p.2 := by
    rw [List.all_map]
    refine list_all_congr fun p hp ↦ ?_
    simp only [Function.comp_apply, hx₁ p.1]
    cases hb : p.2
    · have hex : ∃ r ∈ ctrls, r.1 = p.1 ∧ r.2 = false := ⟨p, hp, rfl, hb⟩
      simp [hex]
    · have hnot : ¬ ∃ r ∈ ctrls, r.1 = p.1 ∧ r.2 = false := by
        rintro ⟨r, hr, hr1, hr2⟩
        have huniq : ∀ {l : List (ℕ × Bool)}, (l.map Prod.fst).Nodup →
            ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a = b := by
          intro l hl
          induction l with
          | nil => intro a ha; simp at ha
          | cons u us ihu =>
            rw [List.map_cons, List.nodup_cons] at hl
            intro a ha b hb hab
            rcases List.mem_cons.mp ha with ha' | ha <;>
              rcases List.mem_cons.mp hb with hb' | hb
            · exact ha'.trans hb'.symm
            · exact (hl.1 (List.mem_map.mpr ⟨b, hb, hab.symm.trans (congrArg Prod.fst ha')⟩)).elim
            · exact (hl.1 (List.mem_map.mpr ⟨a, ha, hab.trans (congrArg Prod.fst hb')⟩)).elim
            · exact ihu hl.2 a ha b hb hab
        have hEq := huniq hnd_ctrls r hr p hp hr1
        rw [hEq, hb] at hr2
        simp at hr2
      simp [hnot]
  set x₂ := classicalRun (mcxAllOnesCodes (ctrls.map Prod.fst) t ancs) x₁
  have hx₂ : ∀ w, readBit x₂ w =
      if w = t then (readBit x t ^^ ctrls.all fun p ↦ readBit x p.1 == p.2)
      else readBit x₁ w := fun w ↦ by
    have h := readBit_classicalRun_mcxAllOnesCodes (W := W) (ctrls.map Prod.fst) t ancs
      (by simpa using hlen) hnd hbnd x₁ hx₁_anc w
    rw [hx₁_t, hall] at h
    exact h
  simp only [mcxCodes, classicalRun_append]
  change readBit (classicalRun (negFlipCodes ctrls) x₂) q = _
  rw [readBit_classicalRun_negFlipCodes ctrls hnd_ctrls hbnd_ctrls x₂ q]
  by_cases hqt : q = t
  · rw [hqt]
    have hnot : ¬ ∃ p ∈ ctrls, p.1 = t ∧ p.2 = false := by
      rintro ⟨p, hp, hp1, _⟩
      exact ht_not_ctrls (List.mem_map.mpr ⟨p, hp, hp1⟩)
    simp [hnot, hx₂ t]
  · rw [hx₂ q, ite_eq_right_iff.mpr (fun h ↦ (hqt h).elim), hx₁ q]
    by_cases hex : ∃ p ∈ ctrls, p.1 = q ∧ p.2 = false <;> simp [hex, hqt]

/-! ### Register SWAP and controlled-SWAP (Fredkin) circuits -/

/-- Register-wide `SWAP` circuit exchanging qubit blocks `[r₁, r₁ + len)` and `[r₂, r₂ + len)`
using `3 * len` CNOT gates via `Cslib.Quantum.GateCode.swapWireCodes`. -/
def swapRegCodes (r₁ r₂ len : ℕ) : List GateCode :=
  (List.range len).flatMap fun j ↦ swapWireCodes (r₁ + j) (r₂ + j)

private lemma swapRegCodes_succ (r₁ r₂ k : ℕ) :
    swapRegCodes r₁ r₂ (k + 1) = swapRegCodes r₁ r₂ k ++ swapWireCodes (r₁ + k) (r₂ + k) := by
  simp [swapRegCodes, List.range_succ, List.flatMap_append]

/-- Exact gate count of `swapRegCodes`: `3 * len` elementary CNOT gates. -/
theorem length_swapRegCodes (r₁ r₂ len : ℕ) : (swapRegCodes r₁ r₂ len).length = 3 * len := by
  simp only [swapRegCodes, List.length_flatMap, length_swapWireCodes, List.map_const',
    List.sum_replicate, List.length_range, smul_eq_mul, mul_comm]

/-- Well-formedness and classicality of `swapRegCodes`. -/
theorem isClassical_swapRegCodes {W : ℕ} (r₁ r₂ len : ℕ)
    (hdisj : r₁ + len ≤ r₂ ∨ r₂ + len ≤ r₁) (h₁ : r₁ + len ≤ W) (h₂ : r₂ + len ≤ W) :
    IsClassical W (swapRegCodes r₁ r₂ len) := by
  refine IsClassical.flatMap fun j hj ↦ ?_
  have hjlt := List.mem_range.mp hj
  exact isClassical_swapWireCodes (by omega) (by omega) (by omega)

private lemma readBit_classicalRun_swapWireCodes_right {left right width : ℕ} (hne : left ≠ right)
    (hleft : left < width) (hright : right < width) (x : BitString width) :
    readBit (classicalRun (swapWireCodes left right) x) right = readBit x left := by
  simp only [swapWireCodes, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
    target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true, hleft, hright, and_true,
    hne.symm, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.xor_false]
  cases readBit x left <;> cases readBit x right <;> rfl

/-- Exact computational-basis semantics of `swapRegCodes`. -/
theorem readBit_classicalRun_swapRegCodes {W : ℕ} (r₁ r₂ len : ℕ)
    (hdisj : r₁ + len ≤ r₂ ∨ r₂ + len ≤ r₁) (h₁ : r₁ + len ≤ W) (h₂ : r₂ + len ≤ W)
    (x : BitString W) (q : ℕ) :
    readBit (classicalRun (swapRegCodes r₁ r₂ len) x) q =
      if r₁ ≤ q ∧ q < r₁ + len then readBit x (r₂ + (q - r₁))
      else if r₂ ≤ q ∧ q < r₂ + len then readBit x (r₁ + (q - r₂))
      else readBit x q := by
  induction len generalizing x q with
  | zero =>
    simp only [swapRegCodes, List.range_zero, List.flatMap_nil, classicalRun_nil]
    split_ifs <;> first | rfl | omega
  | succ k ih =>
    rw [swapRegCodes_succ, classicalRun_append]
    set y := classicalRun (swapRegCodes r₁ r₂ k) x
    have hy : ∀ w, readBit y w =
        if r₁ ≤ w ∧ w < r₁ + k then readBit x (r₂ + (w - r₁))
        else if r₂ ≤ w ∧ w < r₂ + k then readBit x (r₁ + (w - r₂))
        else readBit x w := fun w ↦
      ih (by omega) (by omega) (by omega) x w
    by_cases hq1 : q = r₁ + k
    · rw [hq1, readBit_classicalRun_swapWireCodes (by omega) (by omega) (by omega), hy (r₂ + k)]
      split_ifs <;> (congr 1; omega)
    · by_cases hq2 : q = r₂ + k
      · rw [hq2, readBit_classicalRun_swapWireCodes_right (by omega) (by omega) (by omega),
          hy (r₁ + k)]
        split_ifs <;> (congr 1; omega)
      · rw [readBit_classicalRun_swapWireCodes_of_ne hq1 hq2, hy q]
        have h1iff : (r₁ ≤ q ∧ q < r₁ + k) ↔ (r₁ ≤ q ∧ q < r₁ + (k + 1)) := by omega
        have h2iff : (r₂ ≤ q ∧ q < r₂ + k) ↔ (r₂ ≤ q ∧ q < r₂ + (k + 1)) := by omega
        simp [h1iff, h2iff]

/-- Single-qubit controlled-`SWAP` (Fredkin) gate built from 2 CNOTs and 1 Toffoli gate. -/
def cswapWireCodes (ctrl a b : ℕ) : List GateCode :=
  [(false, a, [b]), (false, b, [ctrl, a]), (false, a, [b])]

/-- Exact gate count of `cswapWireCodes`: 3 elementary gates. -/
@[simp] theorem length_cswapWireCodes (ctrl a b : ℕ) :
    (cswapWireCodes ctrl a b).length = 3 := by rfl

/-- Well-formedness and classicality of `cswapWireCodes`. -/
theorem isClassical_cswapWireCodes {W : ℕ} {ctrl a b : ℕ}
    (hca : ctrl ≠ a) (hcb : ctrl ≠ b) (hab : a ≠ b)
    (hc : ctrl < W) (ha : a < W) (hb : b < W) :
    IsClassical W (cswapWireCodes ctrl a b) := by
  intro g hg
  simp only [cswapWireCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact ⟨rfl, by simp [WellFormed, hab, ha, hb]⟩
  · exact ⟨rfl, by simp [WellFormed, hca, hcb.symm, hab.symm, hc, ha, hb]⟩
  · exact ⟨rfl, by simp [WellFormed, hab, ha, hb]⟩

/-- Exact computational-basis semantics of a single controlled-`SWAP` (Fredkin) gate. -/
theorem readBit_classicalRun_cswapWireCodes {W : ℕ} {ctrl a b : ℕ}
    (hca : ctrl ≠ a) (hab : a ≠ b)
    (ha : a < W) (hb : b < W) (x : BitString W) (q : ℕ) :
    readBit (classicalRun (cswapWireCodes ctrl a b) x) q =
      if q = a then (if readBit x ctrl then readBit x b else readBit x a)
      else if q = b then (if readBit x ctrl then readBit x a else readBit x b)
      else readBit x q := by
  simp only [cswapWireCodes, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
    target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true, ha, hb, and_true]
  by_cases hqa : q = a
  · rw [hqa]
    simp only [hab, hca, hab.symm, ↓reduceIte, decide_false, decide_true,
      Bool.false_and, Bool.true_and, Bool.xor_false]
    cases readBit x ctrl <;> cases readBit x a <;> cases readBit x b <;> rfl
  · by_cases hqb : q = b
    · rw [hqb]
      simp only [hca, hab.symm, ↓reduceIte, decide_false,
        decide_true, Bool.false_and, Bool.true_and, Bool.xor_false]
      cases readBit x ctrl <;> cases readBit x a <;> cases readBit x b <;> rfl
    · simp [hqa, hqb]

/-- Register-wide controlled-`SWAP` circuit swapping `[r₁, r₁ + len)` and `[r₂, r₂ + len)`
controlled on wire `ctrl`, using `3 * len` elementary gates (`2 * len` CNOTs + `len` Toffolis). -/
def cswapRegCodes (ctrl r₁ r₂ len : ℕ) : List GateCode :=
  (List.range len).flatMap fun j ↦ cswapWireCodes ctrl (r₁ + j) (r₂ + j)

private lemma cswapRegCodes_succ (ctrl r₁ r₂ k : ℕ) :
    cswapRegCodes ctrl r₁ r₂ (k + 1) =
      cswapRegCodes ctrl r₁ r₂ k ++ cswapWireCodes ctrl (r₁ + k) (r₂ + k) := by
  simp [cswapRegCodes, List.range_succ, List.flatMap_append]

/-- Exact gate count of `cswapRegCodes`: `3 * len` elementary gates. -/
theorem length_cswapRegCodes (ctrl r₁ r₂ len : ℕ) :
    (cswapRegCodes ctrl r₁ r₂ len).length = 3 * len := by
  simp only [cswapRegCodes, List.length_flatMap, length_cswapWireCodes, List.map_const',
    List.sum_replicate, List.length_range, smul_eq_mul, mul_comm]

/-- Well-formedness and classicality of `cswapRegCodes`. -/
theorem isClassical_cswapRegCodes {W : ℕ} (ctrl r₁ r₂ len : ℕ)
    (hdisj : r₁ + len ≤ r₂ ∨ r₂ + len ≤ r₁)
    (hc1 : ctrl < r₁ ∨ r₁ + len ≤ ctrl) (hc2 : ctrl < r₂ ∨ r₂ + len ≤ ctrl)
    (hc : ctrl < W) (h₁ : r₁ + len ≤ W) (h₂ : r₂ + len ≤ W) :
    IsClassical W (cswapRegCodes ctrl r₁ r₂ len) := by
  refine IsClassical.flatMap fun j hj ↦ ?_
  have hjlt := List.mem_range.mp hj
  exact isClassical_cswapWireCodes (by omega) (by omega) (by omega) hc (by omega) (by omega)

/-- Exact computational-basis semantics of `cswapRegCodes`. -/
theorem readBit_classicalRun_cswapRegCodes {W : ℕ} (ctrl r₁ r₂ len : ℕ)
    (hdisj : r₁ + len ≤ r₂ ∨ r₂ + len ≤ r₁)
    (hc1 : ctrl < r₁ ∨ r₁ + len ≤ ctrl) (hc2 : ctrl < r₂ ∨ r₂ + len ≤ ctrl)
    (h₁ : r₁ + len ≤ W) (h₂ : r₂ + len ≤ W)
    (x : BitString W) (q : ℕ) :
    readBit (classicalRun (cswapRegCodes ctrl r₁ r₂ len) x) q =
      if readBit x ctrl then
        if r₁ ≤ q ∧ q < r₁ + len then readBit x (r₂ + (q - r₁))
        else if r₂ ≤ q ∧ q < r₂ + len then readBit x (r₁ + (q - r₂))
        else readBit x q
      else readBit x q := by
  induction len generalizing x q with
  | zero =>
    simp only [cswapRegCodes, List.range_zero, List.flatMap_nil, classicalRun_nil]
    split_ifs <;> first | rfl | omega
  | succ k ih =>
    rw [cswapRegCodes_succ, classicalRun_append]
    set y := classicalRun (cswapRegCodes ctrl r₁ r₂ k) x
    have hy : ∀ w, readBit y w =
        if readBit x ctrl then
          if r₁ ≤ w ∧ w < r₁ + k then readBit x (r₂ + (w - r₁))
          else if r₂ ≤ w ∧ w < r₂ + k then readBit x (r₁ + (w - r₂))
          else readBit x w
        else readBit x w := fun w ↦
      ih (by omega) (by omega) (by omega) (by omega) (by omega) x w
    have hy_ctrl : readBit y ctrl = readBit x ctrl := by
      rw [hy ctrl]
      have h1 : ¬ (r₁ ≤ ctrl ∧ ctrl < r₁ + k) := by omega
      have h2 : ¬ (r₂ ≤ ctrl ∧ ctrl < r₂ + k) := by omega
      simp [h1, h2]
    rw [readBit_classicalRun_cswapWireCodes (by omega) (by omega) (by omega) (by omega), hy_ctrl]
    by_cases hq1 : q = r₁ + k
    · rw [hq1]
      simp only [↓reduceIte, hy (r₂ + k), hy (r₁ + k)]
      cases readBit x ctrl
      · simp
      · simp only [↓reduceIte]
        split_ifs <;> (congr 1; omega)
    · by_cases hq2 : q = r₂ + k
      · rw [hq2]
        simp only [↓reduceIte, hy (r₁ + k), hy (r₂ + k)]
        cases readBit x ctrl
        · simp [show r₂ ≠ r₁ by omega]
        · simp only [↓reduceIte]
          split_ifs <;> first | rfl | (congr 1; omega)
      · simp only [hq1, hq2, ↓reduceIte, hy q]
        have h1iff : (r₁ ≤ q ∧ q < r₁ + k) ↔ (r₁ ≤ q ∧ q < r₁ + (k + 1)) := by omega
        have h2iff : (r₂ ≤ q ∧ q < r₂ + k) ↔ (r₂ ≤ q ∧ q < r₂ + (k + 1)) := by omega
        simp [h1iff, h2iff]

/-! ### General multi-qubit Hadamard layer on arbitrary input states -/

/-- Exact gate count of `Cslib.Quantum.hadamardCodes o p`: `p` Hadamard gates. -/
@[simp] theorem length_hadamardCodes (o p : ℕ) : (hadamardCodes o p).length = p := by
  simp [hadamardCodes]

/-- Action of `hadamardCodes o p` on an arbitrary computational basis state `|X⟩`. -/
theorem eval_hadamardCodes_ket_general {N o p : ℕ} (h : o + p ≤ N) (X : BitString N) :
    Circuit.eval (Circuit.ofCodes N (hadamardCodes o p)) (ket X) =
      ∑ r : BitString p,
        (∏ i : Fin p, Gate.hadamardMatrix (r i) (X (blockEmb o h i))) •
          ket (glue (blockEmb o h) r X) := by
  induction p with
  | zero =>
    have hg : ∀ r : BitString 0, glue (blockEmb o h) r X = X := fun r ↦ by
      funext i
      rw [glue_blockEmb_apply]
      exact dite_eq_right_iff.mpr fun h' ↦ by omega
    simp [hadamardCodes, hg]
  | succ p ih =>
    have h' : o + p ≤ N := by omega
    have ht : o + p < N := by omega
    rw [hadamardCodes, List.range_succ, List.map_append, Circuit.ofCodes_append,
      Circuit.eval_append]
    rw [show (List.range p).map (fun j ↦ ((true, o + j, []) : GateCode)) = hadamardCodes o p
      from rfl, ih h']
    obtain ⟨g, hg⟩ : ∃ g, toPlacedGate? N (true, o + p, []) = some g :=
      Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr ⟨ht, rfl⟩)
    have hC : Circuit.ofCodes N [(true, o + p, [])] = [g] := by
      simp [Circuit.ofCodes, hg]
    simp only [List.map_cons, List.map_nil, hC, map_sum, map_smul, Circuit.eval_cons,
      Circuit.eval_nil, eval_toPlacedGate_hadamard_ket hg ht]
    have hlast (r : BitString p) :
        glue (blockEmb o h') r X ⟨o + p, ht⟩ = X (blockEmb o h (Fin.last p)) := by
      rw [glue_blockEmb_apply, dite_eq_right (by simp)]
      congr 1
      apply Fin.ext
      simp [blockEmb_apply_val]
      omega
    have hupd (r : BitString p) (c : Bool) :
        Function.update (glue (blockEmb o h') r X) ⟨o + p, ht⟩ c =
          glue (blockEmb o h) (Fin.snoc r c) X := by
      funext i
      by_cases hi : (i : ℕ) = o + p
      · rw [show i = ⟨o + p, ht⟩ from Fin.ext hi, Function.update_self, glue_blockEmb_apply,
          dite_eq_left (by simp)]
        simp [Fin.snoc]
      · rw [Function.update_of_ne (fun hne ↦ hi (congrArg Fin.val hne)), glue_blockEmb_apply,
          glue_blockEmb_apply]
        by_cases hi' : o ≤ (i : ℕ) ∧ (i : ℕ) < o + p
        · rw [dite_eq_left hi', dite_eq_left ⟨hi'.1, by omega⟩]
          rw [show (⟨i - o, by omega⟩ : Fin (p + 1)) = Fin.castSucc ⟨i - o, by omega⟩ from rfl,
            Fin.snoc_castSucc]
        · rw [dite_eq_right hi', dite_eq_right (by omega)]
    simp_rw [hlast, hupd, smul_sum, smul_smul]
    have hrhs :
        (∑ r' : BitString (p + 1),
          (∏ i : Fin (p + 1), Gate.hadamardMatrix (r' i) (X (blockEmb o h i))) •
            ket (glue (blockEmb o h) r' X)) =
          ∑ r : BitString p, ∑ c : Bool,
            (∏ i : Fin (p + 1),
              Gate.hadamardMatrix (Fin.snoc (α := fun _ ↦ Bool) r c i) (X (blockEmb o h i))) •
              ket (glue (blockEmb o h) (Fin.snoc (α := fun _ ↦ Bool) r c) X) := by
      rw [← (Fin.snocEquiv (fun _ : Fin (p + 1) ↦ Bool)).sum_comp
        (fun r' : Fin (p + 1) → Bool ↦
          (∏ i : Fin (p + 1), Gate.hadamardMatrix (r' i) (X (blockEmb o h i))) •
            ket (glue (blockEmb o h) r' X)),
        Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      rfl
    rw [hrhs]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    change ((∏ i : Fin p, Gate.hadamardMatrix (r i) (X (blockEmb o h' i))) *
        ((if X (blockEmb o h (Fin.last p)) && c then (-1 : ℂ) else 1) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))) •
        ket (glue (blockEmb o h) (Fin.snoc (α := fun _ ↦ Bool) r c) X) =
      (∏ i : Fin (p + 1),
        Gate.hadamardMatrix (Fin.snoc (α := fun _ ↦ Bool) r c i) (X (blockEmb o h i))) •
        ket (glue (blockEmb o h) (Fin.snoc (α := fun _ ↦ Bool) r c) X)
    congr 1
    rw [Fin.prod_univ_castSucc]
    have hcoeff :
        (∏ i : Fin p, Gate.hadamardMatrix (r i) (X (blockEmb o h' i))) =
          ∏ i : Fin p, Gate.hadamardMatrix ((Fin.snoc (α := fun _ ↦ Bool) r c) i.castSucc)
            (X (blockEmb o h i.castSucc)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Fin.snoc_castSucc]
      rfl
    rw [hcoeff]
    have hlast_mat :
        Gate.hadamardMatrix (Fin.snoc (α := fun _ ↦ Bool) r c (Fin.last p))
            (X (blockEmb o h (Fin.last p))) =
          (if X (blockEmb o h (Fin.last p)) && c then (-1 : ℂ) else 1) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      simp [Gate.hadamardMatrix, Bool.and_comm]
    rw [hlast_mat]

/-- Exact amplitude formula for `hadamardCodes o p` at any output string `y` that is `false` on
the Hadamard block `[o, o + p)`: it sums the input amplitudes over all `2^p` assignments to the
block, scaled by `2^{-p/2}`. -/
theorem eval_hadamardCodes_apply_zero {N o p : ℕ} (h : o + p ≤ N) (ψ : Qubits N)
    (y : BitString N) (hy : ∀ i : Fin p, y (blockEmb o h i) = false) :
    (Circuit.eval (Circuit.ofCodes N (hadamardCodes o p)) ψ).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p *
        ∑ r : BitString p, ψ.ofLp (glue (blockEmb o h) r y) := by
  have hsum : ψ = ∑ X : BitString N, ψ.ofLp X • ket X := (sum_smul_ket ψ).symm
  conv_lhs => rw [hsum]
  simp only [map_sum, map_smul, eval_hadamardCodes_ket_general h, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ket_apply]
  have hterm (X : BitString N) :
      (∑ r : BitString p,
          (∏ i : Fin p, Gate.hadamardMatrix (r i) (X (blockEmb o h i))) *
            (if y = glue (blockEmb o h) r X then (1 : ℂ) else 0)) =
        if AgreeOff (blockEmb o h) X y then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p else 0 := by
    by_cases hag : AgreeOff (blockEmb o h) X y
    · simp only [hag, ↓reduceIte]
      rw [Finset.sum_eq_single (allZeros p)]
      · have hglue : glue (blockEmb o h) (allZeros p) X = y := by
          funext j
          by_cases hj : ∃ i : Fin p, blockEmb o h i = j
          · obtain ⟨i, rfl⟩ := hj
            rw [glue_apply_emb, allZeros_apply, hy i]
          · push Not at hj
            rw [glue_of_not _ _ _ hj]
            exact hag j hj
        simp [hglue.symm, Gate.hadamardMatrix]
      · intro r _ hr
        have hne : y ≠ glue (blockEmb o h) r X := by
          intro heq
          apply hr
          funext i
          have hi := congrFun heq (blockEmb o h i)
          rw [hy i, glue_apply_emb] at hi
          rw [allZeros_apply]
          exact hi.symm
        simp [hne]
      · simp
    · simp only [hag, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : y ≠ glue (blockEmb o h) r X := by
        intro heq
        apply hag
        intro j hj
        have hi := congrFun heq j
        rw [glue_of_not _ _ _ hj] at hi
        exact hi.symm
      simp [hne]
  simp_rw [hterm, mul_ite, mul_zero]
  rw [sum_agreeOff (blockEmb o h) y fun X ↦ ψ.ofLp X * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-! ### Register control pattern helper -/

/-- Control list matching the `k` wires `o, o + 1, …, o + k - 1` to the bitstring `pat`. -/
def regCtrlList (o : ℕ) {k : ℕ} (pat : BitString k) : List (ℕ × Bool) :=
  (List.finRange k).map fun i ↦ (o + i.val, pat i)

/-- Length of `regCtrlList o pat` is `k`. -/
@[simp] theorem length_regCtrlList (o : ℕ) {k : ℕ} (pat : BitString k) :
    (regCtrlList o pat).length = k := by
  simp [regCtrlList]

/-- First coordinates of `regCtrlList o pat` are `o, o + 1, …, o + k - 1`. -/
theorem map_fst_regCtrlList (o : ℕ) {k : ℕ} (pat : BitString k) :
    (regCtrlList o pat).map Prod.fst = (List.range k).map fun j ↦ o + j := by
  simp only [regCtrlList, List.map_map]
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  simp

/-- `regCtrlList o pat` evaluates to `true` iff every bit `o + i` equals `pat i`. -/
theorem all_regCtrlList {W o k : ℕ} (pat : BitString k) (x : BitString W) :
    ((regCtrlList o pat).all fun p ↦ readBit x p.1 == p.2) =
      decide (∀ i : Fin k, readBit x (o + i.val) = pat i) := by
  apply Bool.eq_iff_iff.mpr
  simp [regCtrlList, List.all_eq_true, List.mem_finRange]

end Papers.arxiv_2501_15137
