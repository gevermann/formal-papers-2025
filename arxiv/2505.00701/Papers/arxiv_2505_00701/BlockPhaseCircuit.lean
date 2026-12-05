module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory D. Kahanamoku-Meyer, John Blue,
   Thiago Bergamaschi, Craig Gidney, Isaac L. Chuang, "A log-depth in-place quantum Fourier
   transform that rarely needs ancillas", arXiv:2505.00701, https://arxiv.org/abs/2505.00701.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00701.LayeredCircuit

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adjacent-Block Phase Rotation Circuits and Circuit Reordering

This module proves wire-disjoint circuit commutation lemmas, multiplicativity of
`Cslib.Quantum.place`, and constructs an explicit 0-ancilla depth-`(s₀ + s₁)` circuit
`blockPhaseRotCircuit s₀ s₁` implementing `blockPhaseRot s₀ s₁` in `s₀ * s₁` two-qubit
controlled-phase gates.

## Main definitions

* `Papers.arxiv_2505_00701.blockPhaseAngle`, `blockPhaseRotLayer`, `blockPhaseRotCircuit`:
  explicit depth-`(s₀ + s₁)` circuit for `blockPhaseRot s₀ s₁`.

## Main results

* `Papers.arxiv_2505_00701.place_mul`: `place e (U * V) = place e U * place e V`.
* `Papers.arxiv_2505_00701.circuit_matrix_comm_of_disjoint`: wire-disjoint circuits commute.
* `Papers.arxiv_2505_00701.matrix_blockPhaseRotCircuit`: exact matrix equality
  `(blockPhaseRotCircuit s₀ s₁).matrix = blockPhaseRot s₀ s₁`.
-/

public section

namespace Papers.arxiv_2505_00701

open Matrix Finset Cslib.Quantum
open scoped Real

/-! ### Helper Lemmas for Circuit Reordering -/

section CircuitReordering

/-- A gate commutes across a circuit if it is wire-disjoint from every gate in the circuit. -/
theorem circuit_matrix_comm_right {n : ℕ} (C : Circuit n) (g : PlacedGate n)
    (hdisj : ∀ a ∈ C, GatesDisjoint a g) :
    Circuit.matrix (C ++ [g]) = Circuit.matrix (g :: C) := by
  induction C with
  | nil => simp
  | cons a C ih =>
    have ha : GatesDisjoint a g := hdisj a List.mem_cons_self
    have hC : ∀ b ∈ C, GatesDisjoint b g := fun b hb => hdisj b (List.mem_cons_of_mem a hb)
    have hcomm : g.matrix * a.matrix = a.matrix * g.matrix :=
      place_comm_of_disjoint g.wires a.wires (fun i j => (ha j i).symm) g.gate a.gate
    simp only [List.cons_append, Circuit.matrix_cons]
    rw [ih hC, Circuit.matrix_cons, mul_assoc, hcomm, ← mul_assoc]

/-- Reordering `C₁ ++ g :: C₂` when `g` is wire-disjoint from `C₁`. -/
theorem circuit_matrix_pull_front {n : ℕ} (C₁ C₂ : Circuit n) (g : PlacedGate n)
    (hdisj : ∀ a ∈ C₁, GatesDisjoint a g) :
    Circuit.matrix (C₁ ++ g :: C₂) = Circuit.matrix (g :: (C₁ ++ C₂)) := by
  have h1 : C₁ ++ g :: C₂ = (C₁ ++ [g]) ++ C₂ := by simp
  rw [h1, Circuit.matrix_append, circuit_matrix_comm_right C₁ g hdisj,
    Circuit.matrix_cons, Circuit.matrix_cons, Circuit.matrix_append, mul_assoc]

/-- `place e` is a monoid homomorphism on `Gate k → Gate n`. -/
theorem place_mul {n k : ℕ} (e : Fin k ↪ Fin n) (U V : Gate k) :
    place e (U * V) = place e U * place e V := by
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, place_apply, Submonoid.coe_mul, Matrix.mul_apply]
  have hiff : ∀ u v : Fin n → Bool,
      (∀ j : Fin n, (¬∃ i : Fin k, e i = j) → u j = v j) ↔ AgreeOff e u v := fun u v => by
    unfold AgreeOff
    constructor
    · intro h j hj; exact h j fun ⟨i, hi⟩ => hj i hi
    · intro h j hj; exact h j fun i hi => hj ⟨i, hi⟩
  by_cases h : AgreeOff e y x
  · rw [ite_eq_left ((hiff y x).mpr h)]
    have hsum :
        ∑ z : Fin n → Bool, (place e U : Matrix _ _ ℂ) y z * (place e V : Matrix _ _ ℂ) z x =
        ∑ z : Fin n → Bool,
          if AgreeOff e z x then
            (U : Matrix _ _ ℂ) (y ∘ e) (z ∘ e) * (V : Matrix _ _ ℂ) (z ∘ e) (x ∘ e)
          else 0 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [place_apply, place_apply]
      by_cases hzx : AgreeOff e z x
      · have hyz : AgreeOff e y z := h.trans hzx.symm
        rw [ite_eq_left ((hiff y z).mpr hyz), ite_eq_left ((hiff z x).mpr hzx), ite_eq_left hzx]
      · rw [ite_eq_right (fun h' => hzx ((hiff z x).mp h')), mul_zero, ite_eq_right hzx]
    rw [hsum]
    exact (sum_agreeOff_comp e x fun w =>
      (U : Matrix _ _ ℂ) (y ∘ e) w * (V : Matrix _ _ ℂ) w (x ∘ e)).symm
  · rw [ite_eq_right (fun h' => h ((hiff y x).mp h'))]
    symm
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [place_apply, place_apply]
    by_cases hzx : AgreeOff e z x
    · have hyz : ¬AgreeOff e y z := fun hyz => h (hyz.trans hzx)
      rw [ite_eq_right (fun h' => hyz ((hiff y z).mp h')), zero_mul]
    · rw [ite_eq_right (fun h' => hzx ((hiff z x).mp h')), mul_zero]

/-- Two wire-disjoint circuits commute as unitaries. -/
theorem circuit_matrix_comm_of_disjoint {n : ℕ} (C₁ C₂ : Circuit n)
    (hdisj : ∀ a ∈ C₁, ∀ b ∈ C₂, GatesDisjoint a b) :
    Circuit.matrix C₂ * Circuit.matrix C₁ = Circuit.matrix C₁ * Circuit.matrix C₂ := by
  have hrev : Circuit.matrix (C₁ ++ C₂) = Circuit.matrix (C₂ ++ C₁) := by
    induction C₂ with
    | nil => simp
    | cons g gs ih =>
      have hg : ∀ a ∈ C₁, GatesDisjoint a g := fun a ha => hdisj a ha g List.mem_cons_self
      have hgs : ∀ a ∈ C₁, ∀ b ∈ gs, GatesDisjoint a b :=
        fun a ha b hb => hdisj a ha b (List.mem_cons_of_mem g hb)
      rw [circuit_matrix_pull_front C₁ gs g hg, Circuit.matrix_cons, List.cons_append,
        Circuit.matrix_cons, ih hgs]
  rw [Circuit.matrix_append, Circuit.matrix_append] at hrev
  exact hrev

end CircuitReordering

/-! ### Depth-`(s₀ + s₁)` Circuit for `blockPhaseRot s₀ s₁` -/

section BlockPhaseCircuit

/-- The angle of the controlled-phase gate between bit `a` of the left block (`s₀` bits,
little-endian) and bit `b` of the right block (`s₁` bits, big-endian). -/
noncomputable def blockPhaseAngle (s₀ s₁ a b : ℕ) : ℝ :=
  2 * π * ((2 ^ a : ℕ) : ℝ) * ((2 ^ (s₁ - 1 - b) : ℕ) : ℝ) / ((2 ^ (s₀ + s₁) : ℕ) : ℝ)

private theorem castAdd_ne_natAdd {s₀ s₁ : ℕ} (a : Fin s₀) (b : Fin s₁) :
    Fin.castAdd s₁ a ≠ Fin.natAdd s₀ b := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

/-- Diagonal layer `t` of `blockPhaseRotCircuit s₀ s₁`, pairing `a` with `b = t - a`. -/
noncomputable def blockPhaseRotLayer (s₀ s₁ : ℕ) (t : Fin (s₀ + s₁)) :
    List (PlacedGate (s₀ + s₁)) :=
  (List.finRange s₀).filterMap fun a =>
    if h : a.val ≤ t.val ∧ t.val - a.val < s₁ then
      let b : Fin s₁ := ⟨t.val - a.val, h.2⟩
      some
        { arity := 2
          gate := ctrlPhaseGate (blockPhaseAngle s₀ s₁ a.val b.val)
          wires := wirePair (Fin.castAdd s₁ a) (Fin.natAdd s₀ b) (castAdd_ne_natAdd a b) }
    else none

private theorem blockPhaseRotLayer_valid (s₀ s₁ : ℕ) (t : Fin (s₀ + s₁)) :
    IsParallelLayer (blockPhaseRotLayer s₀ s₁ t) := by
  rw [isParallelLayer_iff]; unfold blockPhaseRotLayer
  refine List.pairwise_filterMap.mpr ?_
  refine (List.nodup_finRange s₀).imp fun {a₁ a₂} hne g₁ hg₁ g₂ hg₂ => ?_
  split_ifs at hg₁ with h₁
  · injection hg₁ with hg₁; subst hg₁
    split_ifs at hg₂ with h₂
    · injection hg₂ with hg₂; subst hg₂
      intro i j heq
      have hv := congrArg Fin.val heq
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, wirePair_zero, wirePair_one, Fin.val_castAdd,
          Fin.val_natAdd] at hv
      · exact hne (Fin.ext hv)
      · omega
      · omega
      · exact hne (Fin.ext (by omega))

/-- Explicit depth-`(s₀ + s₁)` layered quantum circuit implementing `blockPhaseRot s₀ s₁` using
only 2-qubit controlled-phase gates and `0` ancillas. -/
noncomputable def blockPhaseRotCircuit (s₀ s₁ : ℕ) : LayeredCircuit (s₀ + s₁) where
  layers := (List.finRange (s₀ + s₁)).map (blockPhaseRotLayer s₀ s₁)
  valid := by
    intro L hL
    rw [List.mem_map] at hL
    obtain ⟨t, _, rfl⟩ := hL
    exact blockPhaseRotLayer_valid s₀ s₁ t

@[simp] theorem depth_blockPhaseRotCircuit (s₀ s₁ : ℕ) :
    (blockPhaseRotCircuit s₀ s₁).depth = s₀ + s₁ := by
  simp [LayeredCircuit.depth_eq_length, blockPhaseRotCircuit]

theorem arityBounded_blockPhaseRotCircuit (s₀ s₁ : ℕ) :
    (blockPhaseRotCircuit s₀ s₁).ArityBounded 2 := by
  intro L hL g hg
  simp only [blockPhaseRotCircuit, List.mem_map] at hL
  obtain ⟨t, _, rfl⟩ := hL
  simp only [blockPhaseRotLayer, List.mem_filterMap] at hg
  obtain ⟨a, _, hg⟩ := hg
  split_ifs at hg with h
  · injection hg with hg; subst hg; exact le_rfl

theorem localityRange_blockPhaseRotCircuit (s₀ s₁ : ℕ) :
    (blockPhaseRotCircuit s₀ s₁).LocalityRange (s₀ + s₁) := by
  intro L _ g _ i j
  have hi := (g.wires i).isLt
  have hj := (g.wires j).isLt
  omega

/-- Each gate in `blockPhaseRotCircuit` corresponds uniquely to `(a, b) : Fin s₀ × Fin s₁`. -/
private theorem blockPhaseRotCircuit_toCircuit_perm (s₀ s₁ : ℕ) :
    (blockPhaseRotCircuit s₀ s₁).toCircuit.Perm
      ((List.finRange s₀).flatMap fun a => (List.finRange s₁).map fun b =>
        ({ arity := 2
           gate := ctrlPhaseGate (blockPhaseAngle s₀ s₁ a.val b.val)
           wires := wirePair (Fin.castAdd s₁ a) (Fin.natAdd s₀ b) (castAdd_ne_natAdd a b) } :
          PlacedGate (s₀ + s₁))) := by
  let mkGate : Fin s₀ × Fin s₁ → PlacedGate (s₀ + s₁) := fun p =>
    { arity := 2
      gate := ctrlPhaseGate (blockPhaseAngle s₀ s₁ p.1.val p.2.val)
      wires := wirePair (Fin.castAdd s₁ p.1) (Fin.natAdd s₀ p.2) (castAdd_ne_natAdd p.1 p.2) }
  have hL_eq : (blockPhaseRotCircuit s₀ s₁).toCircuit =
      ((List.finRange (s₀ + s₁)).flatMap fun t =>
        (List.finRange s₀).filterMap fun a =>
          if h : a.val ≤ t.val ∧ t.val - a.val < s₁ then
            some (a, (⟨t.val - a.val, h.2⟩ : Fin s₁))
          else none).map mkGate := by
    simp only [LayeredCircuit.toCircuit_eq_flatten, blockPhaseRotCircuit, List.flatMap_def,
      List.map_flatten, List.map_map]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, blockPhaseRotLayer, List.map_filterMap]
    refine List.filterMap_congr fun a _ => ?_
    split_ifs <;> rfl
  have hR_eq : ((List.finRange s₀).flatMap fun a => (List.finRange s₁).map fun b =>
        mkGate (a, b)) =
      ((List.finRange s₀).flatMap fun a => (List.finRange s₁).map fun b => (a, b)).map mkGate := by
    rw [List.map_flatMap]
    refine List.flatMap_congr fun a _ => by rw [List.map_map]; rfl
  rw [hL_eq, hR_eq]
  refine List.Perm.map mkGate ?_
  have hnodupL : ((List.finRange (s₀ + s₁)).flatMap fun t =>
      (List.finRange s₀).filterMap fun a =>
        if h : a.val ≤ t.val ∧ t.val - a.val < s₁ then
          some (a, (⟨t.val - a.val, h.2⟩ : Fin s₁))
        else none).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun t _ => ?_, ?_⟩
    · refine List.pairwise_filterMap.mpr ?_
      refine (List.nodup_finRange s₀).imp fun {a₁ a₂} hne p₁ hp₁ p₂ hp₂ => ?_
      split_ifs at hp₁ with h₁
      · injection hp₁ with hp₁; subst hp₁
        split_ifs at hp₂ with h₂
        · injection hp₂ with hp₂; subst hp₂
          intro heq; exact hne (congrArg Prod.fst heq)
    · refine (List.nodup_finRange (s₀ + s₁)).imp fun {t₁ t₂} hne p hp₁ hp₂ => ?_
      rw [List.mem_filterMap] at hp₁ hp₂
      obtain ⟨a₁, _, hp₁⟩ := hp₁
      obtain ⟨a₂, _, hp₂⟩ := hp₂
      split_ifs at hp₁ with h₁
      · injection hp₁ with hp₁
        split_ifs at hp₂ with h₂
        · injection hp₂ with hp₂
          have h1 : a₁ = a₂ := congrArg Prod.fst (hp₁.trans hp₂.symm)
          have h2 : t₁.val - a₁.val = t₂.val - a₂.val :=
            congrArg (fun q : Fin s₀ × Fin s₁ => q.2.val) (hp₁.trans hp₂.symm)
          subst h1
          exact hne (Fin.ext (by omega))
  have hnodupR : ((List.finRange s₀).flatMap fun a =>
      (List.finRange s₁).map fun b => (a, b)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => (List.nodup_finRange s₁).map (fun _ _ h => congrArg Prod.snd h), ?_⟩
    refine (List.nodup_finRange s₀).imp fun {a₁ a₂} hne p hp₁ hp₂ => ?_
    rw [List.mem_map] at hp₁ hp₂
    obtain ⟨b₁, _, rfl⟩ := hp₁
    obtain ⟨b₂, _, heq⟩ := hp₂
    exact hne (congrArg Prod.fst heq).symm
  refine (List.perm_ext_iff_of_nodup hnodupL hnodupR).mpr fun p => ?_
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap, List.mem_map]
  constructor
  · rintro ⟨t, a, hp⟩
    split_ifs at hp with h
    · injection hp with hp; subst hp
      exact ⟨a, ⟨t.val - a.val, h.2⟩, rfl⟩
  · rintro ⟨a, b, rfl⟩
    refine ⟨⟨a.val + b.val, by omega⟩, a, ?_⟩
    have hcond : a.val ≤ a.val + b.val ∧ a.val + b.val - a.val < s₁ := by omega
    rw [dite_eq_left hcond]
    congr 2; ext; dsimp; omega

theorem gateCount_blockPhaseRotCircuit (s₀ s₁ : ℕ) :
    (blockPhaseRotCircuit s₀ s₁).gateCount = s₀ * s₁ := by
  rw [LayeredCircuit.gateCount_eq_length]
  rw [(blockPhaseRotCircuit_toCircuit_perm s₀ s₁).length_eq]
  simp

/-- **Exact correctness of `blockPhaseRotCircuit`**: its circuit unitary is identically
`blockPhaseRot s₀ s₁`. -/
theorem matrix_blockPhaseRotCircuit (s₀ s₁ : ℕ) :
    (blockPhaseRotCircuit s₀ s₁).matrix = blockPhaseRot s₀ s₁ := by
  apply Subtype.ext
  ext y x
  let mkGate : Fin s₀ → Fin s₁ → PlacedGate (s₀ + s₁) := fun a b =>
    { arity := 2
      gate := ctrlPhaseGate (blockPhaseAngle s₀ s₁ a.val b.val)
      wires := wirePair (Fin.castAdd s₁ a) (Fin.natAdd s₀ b) (castAdd_ne_natAdd a b) }
  let φ : PlacedGate (s₀ + s₁) → (Fin (s₀ + s₁) → Bool) → ℂ := fun g z =>
    (g.matrix : Matrix _ _ ℂ) z z
  have hdiag : ∀ g ∈ (blockPhaseRotCircuit s₀ s₁).toCircuit, ∀ u v,
      (g.matrix : Matrix _ _ ℂ) u v = if u = v then φ g v else 0 := by
    intro g hg u v
    rw [(blockPhaseRotCircuit_toCircuit_perm s₀ s₁).mem_iff] at hg
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hg
    obtain ⟨a, b, rfl⟩ := hg
    change (place (wirePair (Fin.castAdd s₁ a) (Fin.natAdd s₀ b) (castAdd_ne_natAdd a b))
      (ctrlPhaseGate (blockPhaseAngle s₀ s₁ a.val b.val)) : Matrix _ _ ℂ) u v = _
    rw [place_ctrlPhaseGate_apply]
    by_cases huv : u = v
    · subst huv
      rw [ite_eq_left rfl, ite_eq_left rfl]
      simp only [φ]
      change _ = (place (wirePair (Fin.castAdd s₁ a) (Fin.natAdd s₀ b) (castAdd_ne_natAdd a b))
        (ctrlPhaseGate (blockPhaseAngle s₀ s₁ a.val b.val)) : Matrix _ _ ℂ) u u
      rw [place_ctrlPhaseGate_apply, ite_eq_left rfl]
    · rw [ite_eq_right huv, ite_eq_right huv]
  rw [LayeredCircuit.matrix_eq_toCircuit, circuit_matrix_of_diagonal _ φ hdiag y x,
    blockPhaseRot_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hperm := (blockPhaseRotCircuit_toCircuit_perm s₀ s₁).map (fun g => φ g y)
    rw [hperm.prod_eq]
    have hprod_flat :
        (((List.finRange s₀).flatMap fun a =>
            (List.finRange s₁).map fun b => mkGate a b).map (fun g => φ g y)).prod =
          ∏ a : Fin s₀, ∏ b : Fin s₁,
            Complex.exp (if y (Fin.castAdd s₁ a) && y (Fin.natAdd s₀ b) then
              Complex.I * (blockPhaseAngle s₀ s₁ a.val b.val : ℂ) else 0) := by
      rw [List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
      have h1 : ∀ a : Fin s₀,
          (((List.finRange s₁).map fun b => mkGate a b).map (fun g => φ g y)).prod =
            ∏ b : Fin s₁,
              Complex.exp (if y (Fin.castAdd s₁ a) && y (Fin.natAdd s₀ b) then
                Complex.I * (blockPhaseAngle s₀ s₁ a.val b.val : ℂ) else 0) := fun a => by
        rw [List.map_map, ← Fin.prod_univ_def]
        refine Finset.prod_congr rfl fun b _ => ?_
        simp only [Function.comp_apply, φ, mkGate]
        change (place (wirePair (Fin.castAdd s₁ a) (Fin.natAdd s₀ b) _)
          (ctrlPhaseGate _) : Matrix _ _ ℂ) y y = _
        rw [place_ctrlPhaseGate_apply, ite_eq_left rfl]
        cases y (Fin.castAdd s₁ a) <;> cases y (Fin.natAdd s₀ b) <;> simp
      rw [← Fin.prod_univ_def]
      refine Finset.prod_congr rfl fun a _ => h1 a
    rw [hprod_flat]
    simp_rw [← Complex.exp_sum]
    congr 1
    simp only [bitsToNatLittle_eq_sum, bitsToNatBig_eq_sum, Nat.cast_sum]
    have hrhs :
        2 * (Real.pi : ℂ) * Complex.I *
            (∑ a : Fin s₀,
              ((if y (Fin.castAdd s₁ a) then 2 ^ a.val else 0 : ℕ) : ℂ)) *
            (∑ b : Fin s₁,
              ((if y (Fin.natAdd s₀ b) then 2 ^ (s₁ - 1 - b.val) else 0 : ℕ) : ℂ)) /
            ((2 ^ (s₀ + s₁) : ℕ) : ℂ) =
          ∑ a : Fin s₀, ∑ b : Fin s₁,
            2 * (Real.pi : ℂ) * Complex.I *
              ((if y (Fin.castAdd s₁ a) then 2 ^ a.val else 0 : ℕ) : ℂ) *
              ((if y (Fin.natAdd s₀ b) then 2 ^ (s₁ - 1 - b.val) else 0 : ℕ) : ℂ) /
              ((2 ^ (s₀ + s₁) : ℕ) : ℂ) := by
      simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hrhs]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    cases y (Fin.castAdd s₁ a) <;> cases y (Fin.natAdd s₀ b)
    · simp
    · simp
    · simp
    · simp only [Bool.and_self, ↓reduceIte, blockPhaseAngle]
      push_cast; ring
  · rw [ite_eq_right hyx, ite_eq_right hyx]

end BlockPhaseCircuit

end Papers.arxiv_2505_00701
