module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demerson N. Gonçalves, Tharso D. Fernandes,
   Andrias M. M. Cordeiro, Pedro H. G. Lugao, João T. Dias, "Certified Lower Bounds and
   Efficient Estimation of Minimum Accuracy in Quantum Kernel Methods", arXiv:2512.20588,
   https://arxiv.org/abs/2512.20588. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20588.MonteCarlo
public import Papers.arxiv_2512_20588.QuantumPauli
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Intended-Domain Non-Vacuity and Separation Witnesses

Concrete non-degenerate witnesses establishing joint satisfiability and strict separation for the
main theorems of *Certified Lower Bounds and Efficient Estimation of Minimum Accuracy in Quantum
Kernel Methods* (`arXiv:2512.20588`):

1. **Strict separation (`R_min < R*`)**: a 4-point linearly separable dataset in `ℝ^2` where
   axis-aligned classifiers achieve at most `R_min = 3 / 4` while a diagonal linear classifier
   achieves `R* = 1`.
2. **Imbalanced 1-qubit quantum Pauli dataset (`n = 1, d = 4, N = 5`)**: five distinct pure
   density matrices (`Cslib.Quantum.IsDensityMatrix`) with imbalanced labels (3 positive, 2
   negative) jointly inhabiting all hypotheses of Theorems 1, 2, 3 and Corollary 1.

## Main results

* `Papers.arxiv_2512_20588.exists_strict_lower_bound_gap`: concrete dataset with
  `R_min = 3 / 4 < 1 = R*`.
* `Papers.arxiv_2512_20588.quantum_imbalanced_witness`: concrete 1-qubit (`d = 4`, `N = 5`,
  imbalanced) quantum Pauli dataset jointly satisfying Theorems 1–3 and Corollary 1.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2512_20588

section StrictSeparationWitness

/-- Four points in `ℝ^2` arranged diagonally: `(0, 1), (1, 0)` (positive) and `(0, -1), (-1, 0)`
(negative). -/
private noncomputable def diagFeatureMap (k : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm <|
    match k with
    | ⟨0, _⟩ => ![0, 1]
    | ⟨1, _⟩ => ![1, 0]
    | ⟨2, _⟩ => ![0, -1]
    | ⟨3, _⟩ => ![-1, 0]

/-- Labels for the diagonal 4-point dataset: `+1, +1, -1, -1`. -/
private def diagDataset : Fin 4 → Fin 4 × ℤˣ
  | ⟨0, _⟩ => (⟨0, by decide⟩, 1)
  | ⟨1, _⟩ => (⟨1, by decide⟩, 1)
  | ⟨2, _⟩ => (⟨2, by decide⟩, -1)
  | ⟨3, _⟩ => (⟨3, by decide⟩, -1)

/-- Any classifier assigning equal predictions to two oppositely labeled samples in a 4-point
dataset has empirical accuracy at most `3 / 4`. -/
private theorem empiricalAccuracy_le_three_quarters_of_collision {f : Fin 4 → ℤˣ}
    {a b : Fin 4} (hpred : f (diagDataset a).1 = f (diagDataset b).1)
    (hlab : (diagDataset a).2 ≠ (diagDataset b).2) :
    empiricalAccuracy diagDataset f ≤ 3 / 4 := by
  rw [empiricalAccuracy_eq_card_div]
  have hmiss : ∃ c : Fin 4, f (diagDataset c).1 ≠ (diagDataset c).2 := by
    by_cases ha : f (diagDataset a).1 = (diagDataset a).2
    · refine ⟨b, ?_⟩
      intro hb
      exact hlab (ha.symm.trans (hpred.trans hb))
    · exact ⟨a, ha⟩
  obtain ⟨c, hc⟩ := hmiss
  have hsub : (Finset.univ.filter fun k : Fin 4 ↦ f (diagDataset k).1 = (diagDataset k).2) ⊆
      Finset.univ.erase c := by
    intro k hk
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ k⟩
    intro hkc
    subst hkc
    exact hc (Finset.mem_filter.mp hk).2
  have hcard :
      (Finset.univ.filter fun k : Fin 4 ↦ f (diagDataset k).1 = (diagDataset k).2).card ≤ 3 := by
    calc (Finset.univ.filter fun k : Fin 4 ↦ f (diagDataset k).1 = (diagDataset k).2).card
        ≤ (Finset.univ.erase c).card := Finset.card_le_card hsub
      _ = 3 := by simp
  have hcast : ((Finset.univ.filter fun k : Fin 4 ↦
      f (diagDataset k).1 = (diagDataset k).2).card : ℝ) ≤ 3 := by
    exact_mod_cast hcard
  linarith

/-- Two points with equal `i`-th feature coordinate receive the same prediction from
`axisClassifier Φ i τ`. -/
private theorem axisClassifier_eq_of_coord_eq {X : Type*} {d : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin d)) (i : Fin d) (τ : ℝ) {x₁ x₂ : X}
    (hcoord : Φ x₁ i = Φ x₂ i) :
    axisClassifier Φ i τ x₁ = axisClassifier Φ i τ x₂ := by
  by_cases h : τ ≤ Φ x₁ i
  · rw [(axisClassifier_eq_one_iff Φ i τ x₁).mpr h,
      (axisClassifier_eq_one_iff Φ i τ x₂).mpr (hcoord ▸ h)]
  · rw [(axisClassifier_eq_neg_one_iff Φ i τ x₁).mpr (not_le.mp h),
      (axisClassifier_eq_neg_one_iff Φ i τ x₂).mpr (hcoord ▸ not_le.mp h)]

/-- Every axis-aligned classifier on `diagDataset` has accuracy at most `3 / 4`. -/
private theorem minAccuracy_diagDataset_le :
    minAccuracy diagFeatureMap diagDataset ≤ 3 / 4 := by
  rw [minAccuracy_eq_sSup_axisClassifierClass]
  have hne : (empiricalAccuracy diagDataset '' axisClassifierClass diagFeatureMap).Nonempty :=
    ⟨_, axisClassifier diagFeatureMap 0 0,
      axisClassifier_mem_axisClassifierClass diagFeatureMap 0 0, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨i, τ, rfl | rfl⟩ := mem_axisClassifierClass_iff.mp hf
  · fin_cases i
    · refine empiricalAccuracy_le_three_quarters_of_collision
        (a := ⟨0, by decide⟩) (b := ⟨2, by decide⟩) ?_ (by decide)
      exact axisClassifier_eq_of_coord_eq diagFeatureMap 0 τ
        (by simp [diagFeatureMap, diagDataset])
    · refine empiricalAccuracy_le_three_quarters_of_collision
        (a := ⟨1, by decide⟩) (b := ⟨3, by decide⟩) ?_ (by decide)
      exact axisClassifier_eq_of_coord_eq diagFeatureMap 1 τ
        (by simp [diagFeatureMap, diagDataset])
  · fin_cases i
    · refine empiricalAccuracy_le_three_quarters_of_collision
        (a := ⟨0, by decide⟩) (b := ⟨2, by decide⟩) ?_ (by decide)
      exact congrArg Neg.neg
        (axisClassifier_eq_of_coord_eq diagFeatureMap 0 τ
          (by simp [diagFeatureMap, diagDataset]))
    · refine empiricalAccuracy_le_three_quarters_of_collision
        (a := ⟨1, by decide⟩) (b := ⟨3, by decide⟩) ?_ (by decide)
      exact congrArg Neg.neg
        (axisClassifier_eq_of_coord_eq diagFeatureMap 1 τ
          (by simp [diagFeatureMap, diagDataset]))

/-- The diagonal dataset is perfectly separated (`R* = 1`) by `w = (1, 1), b = 0`. -/
private theorem optimalLinearAccuracy_diagDataset_eq_one :
    optimalLinearAccuracy diagFeatureMap diagDataset = 1 := by
  let w : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
  have hlin : empiricalAccuracy diagDataset (linearClassifier diagFeatureMap w 0) = 1 := by
    rw [empiricalAccuracy_eq_sum_div, Fin.sum_univ_four]
    have h0 : linearClassifier diagFeatureMap w 0 ⟨0, by decide⟩ = 1 := by
      rw [linearClassifier_eq_one_iff, PiLp.inner_apply, Fin.sum_univ_two]
      simp [w, diagFeatureMap]
    have h1 : linearClassifier diagFeatureMap w 0 ⟨1, by decide⟩ = 1 := by
      rw [linearClassifier_eq_one_iff, PiLp.inner_apply, Fin.sum_univ_two]
      simp [w, diagFeatureMap]
    have h2 : linearClassifier diagFeatureMap w 0 ⟨2, by decide⟩ = -1 := by
      rw [linearClassifier_eq_neg_one_iff, PiLp.inner_apply, Fin.sum_univ_two]
      simp [w, diagFeatureMap]
    have h3 : linearClassifier diagFeatureMap w 0 ⟨3, by decide⟩ = -1 := by
      rw [linearClassifier_eq_neg_one_iff, PiLp.inner_apply, Fin.sum_univ_two]
      simp [w, diagFeatureMap]
    simp only [diagDataset, h0, h1, h2, h3]
    norm_num
  exact le_antisymm (optimalLinearAccuracy_le_one diagFeatureMap diagDataset)
    (hlin ▸ empiricalAccuracy_le_optimalLinearAccuracy diagFeatureMap diagDataset
      (linearClassifier_mem_linearClassifierClass diagFeatureMap w 0))

/-- **Strict separation witness**: there exists a concrete 4-point binary dataset in `ℝ^2` with
`R_min = 3 / 4 < 1 = R*`, demonstrating that the inequality in Theorem 1 (`thm:lower_bound`) can
be strict. -/
theorem exists_strict_lower_bound_gap :
    ∃ (Φ : Fin 4 → EuclideanSpace ℝ (Fin 2)) (D : Fin 4 → Fin 4 × ℤˣ),
      minAccuracy Φ D = 3 / 4 ∧ optimalLinearAccuracy Φ D = 1 ∧
        minAccuracy Φ D < optimalLinearAccuracy Φ D := by
  have hlower : (3 / 4 : ℝ) ≤ minAccuracy diagFeatureMap diagDataset := by
    have hacc : empiricalAccuracy diagDataset (axisClassifier diagFeatureMap 0 (1 / 2)) =
        3 / 4 := by
      rw [empiricalAccuracy_eq_sum_div, Fin.sum_univ_four]
      have h0 : axisClassifier diagFeatureMap 0 (1 / 2) ⟨0, by decide⟩ = -1 := by
        rw [axisClassifier_eq_neg_one_iff]
        simp [diagFeatureMap]
      have h1 : axisClassifier diagFeatureMap 0 (1 / 2) ⟨1, by decide⟩ = 1 := by
        rw [axisClassifier_eq_one_iff]
        simp [diagFeatureMap]
        norm_num
      have h2 : axisClassifier diagFeatureMap 0 (1 / 2) ⟨2, by decide⟩ = -1 := by
        rw [axisClassifier_eq_neg_one_iff]
        simp [diagFeatureMap]
      have h3 : axisClassifier diagFeatureMap 0 (1 / 2) ⟨3, by decide⟩ = -1 := by
        rw [axisClassifier_eq_neg_one_iff]
        simp [diagFeatureMap]
        norm_num
      simp only [diagDataset, h0, h1, h2, h3]
      norm_num
    rw [minAccuracy_eq_sSup_axisClassifierClass, ← hacc]
    exact le_csSup (bddAbove_empiricalAccuracy_image diagDataset _)
      ⟨_, axisClassifier_mem_axisClassifierClass diagFeatureMap 0 (1 / 2), rfl⟩
  have hRmin : minAccuracy diagFeatureMap diagDataset = 3 / 4 :=
    le_antisymm minAccuracy_diagDataset_le hlower
  have hRstar : optimalLinearAccuracy diagFeatureMap diagDataset = 1 :=
    optimalLinearAccuracy_diagDataset_eq_one
  exact ⟨diagFeatureMap, diagDataset, hRmin, hRstar, by linarith⟩

end StrictSeparationWitness

section QuantumImbalancedWitness

/-- Five unit-norm 1-qubit state vectors on the Bloch sphere with rational amplitudes. -/
private noncomputable def qubitKet (k : Fin 5) : EuclideanSpace ℂ (Fin 1 → Fin 2) :=
  (EuclideanSpace.equiv (Fin 1 → Fin 2) ℂ).symm fun b ↦
    match k, b 0 with
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨0, _⟩, ⟨1, _⟩ => 0
    | ⟨1, _⟩, ⟨0, _⟩ => (4 / 5 : ℂ)
    | ⟨1, _⟩, ⟨1, _⟩ => (3 / 5 : ℂ)
    | ⟨2, _⟩, ⟨0, _⟩ => (4 / 5 : ℂ)
    | ⟨2, _⟩, ⟨1, _⟩ => (-3 / 5 : ℂ)
    | ⟨3, _⟩, ⟨0, _⟩ => 0
    | ⟨3, _⟩, ⟨1, _⟩ => 1
    | ⟨4, _⟩, ⟨0, _⟩ => (3 / 5 : ℂ)
    | ⟨4, _⟩, ⟨1, _⟩ => (4 / 5 : ℂ)

/-- Five 1-qubit pure density matrices `ρ_k = |ψ_k⟩⟨ψ_k|`. -/
private noncomputable def qubitState (k : Fin 5) :
    Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ :=
  Cslib.Quantum.pureState (qubitKet k)

/-- Imbalanced 5-sample dataset (3 positive, 2 negative) over the five 1-qubit states. -/
private def qubitDataset : Fin 5 → Fin 5 × ℤˣ
  | ⟨0, _⟩ => (⟨0, by decide⟩, 1)
  | ⟨1, _⟩ => (⟨1, by decide⟩, 1)
  | ⟨2, _⟩ => (⟨2, by decide⟩, 1)
  | ⟨3, _⟩ => (⟨3, by decide⟩, -1)
  | ⟨4, _⟩ => (⟨4, by decide⟩, -1)

/-- Each `qubitKet k` has unit Euclidean norm. -/
private theorem norm_qubitKet (k : Fin 5) : ‖qubitKet k‖ = 1 := by
  have hsq : ‖qubitKet k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ b : Fin 1 → Fin 2, ‖qubitKet k b‖ ^ 2 =
        ‖qubitKet k (fun _ ↦ 0)‖ ^ 2 + ‖qubitKet k (fun _ ↦ 1)‖ ^ 2 := by
      have heq := Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2))
        (fun b : Fin 1 → Fin 2 ↦ ‖qubitKet k b‖ ^ 2)
        (fun j : Fin 2 ↦ ‖qubitKet k (fun _ ↦ j)‖ ^ 2)
        (fun b ↦ by
          have hb : b = fun _ ↦ b 0 := funext fun i ↦ by rw [Fin.eq_zero i]
          conv_lhs => rw [hb]
          rfl)
      rw [heq, Fin.sum_univ_two]
    rw [hsum]
    fin_cases k <;> norm_num [qubitKet]
  have hnn : 0 ≤ ‖qubitKet k‖ := norm_nonneg _
  nlinarith

/-- Each `qubitState k` is a genuine density matrix (`Cslib.Quantum.IsDensityMatrix`). -/
private theorem isDensityMatrix_qubitState (k : Fin 5) :
    Cslib.Quantum.IsDensityMatrix (qubitState k) :=
  Cslib.Quantum.isDensityMatrix_pureState (norm_qubitKet k)

/-- Explicit `Z`-axis Pauli coordinate of `qubitState k`. -/
private theorem pauliFeatureMap_qubitState_z (k : Fin 5) :
    let iZ : Fin (4 ^ 1) := (pauliIndexEquiv 1).symm (fun _ ↦ 3)
    pauliFeatureMap 1 qubitState k iZ =
      (Real.sqrt 2)⁻¹ *
        ((qubitKet k (fun _ ↦ 0)).re ^ 2 - (qubitKet k (fun _ ↦ 1)).re ^ 2) := by
  intro iZ
  have hiZ : pauliBasis 1 iZ = pauliString 1 (fun _ ↦ 3) := pauliBasis_symm_apply 1 (fun _ ↦ 3)
  rw [pauliFeatureMap_apply, hiZ]
  simp only [Matrix.trace, Matrix.diag_apply]
  have hfun1 : ∀ r : Fin 1 → Fin 2, r = fun _ ↦ r 0 := fun r ↦
    funext fun i ↦ by rw [Fin.eq_zero i]
  have hsum : ∑ r : Fin 1 → Fin 2, (qubitState k * pauliString 1 (fun _ ↦ 3)) r r =
      (qubitState k * pauliString 1 (fun _ ↦ 3)) (fun _ ↦ 0) (fun _ ↦ 0) +
        (qubitState k * pauliString 1 (fun _ ↦ 3)) (fun _ ↦ 1) (fun _ ↦ 1) := by
    have heq := Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2))
      (fun r : Fin 1 → Fin 2 ↦ (qubitState k * pauliString 1 (fun _ ↦ 3)) r r)
      (fun j : Fin 2 ↦ (qubitState k * pauliString 1 (fun _ ↦ 3)) (fun _ ↦ j) (fun _ ↦ j))
      (fun r ↦ by
        conv_lhs => rw [hfun1 r]
        rfl)
    rw [heq, Fin.sum_univ_two]
  rw [hsum]
  have hmul : ∀ j : Fin 2, (qubitState k * pauliString 1 (fun _ ↦ 3)) (fun _ ↦ j) (fun _ ↦ j) =
      qubitState k (fun _ ↦ j) (fun _ ↦ 0) * pauliString 1 (fun _ ↦ 3) (fun _ ↦ 0) (fun _ ↦ j) +
      qubitState k (fun _ ↦ j) (fun _ ↦ 1) * pauliString 1 (fun _ ↦ 3) (fun _ ↦ 1) (fun _ ↦ j) := by
    intro j
    rw [Matrix.mul_apply]
    have heq := Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2))
      (fun c : Fin 1 → Fin 2 ↦
        qubitState k (fun _ ↦ j) c * pauliString 1 (fun _ ↦ 3) c (fun _ ↦ j))
      (fun l : Fin 2 ↦
        qubitState k (fun _ ↦ j) (fun _ ↦ l) * pauliString 1 (fun _ ↦ 3) (fun _ ↦ l) (fun _ ↦ j))
      (fun c ↦ by
        conv_lhs => rw [hfun1 c]
        rfl)
    rw [heq, Fin.sum_univ_two]
  rw [hmul 0, hmul 1]
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases k <;>
    simp [qubitState, Cslib.Quantum.pureState_apply, qubitKet, pauliString_apply,
      pauli1_three_apply] <;>
    field_simp [hsqrt_ne] <;>
    nlinarith [hsqrt_sq]

/-- **Intended-domain joint non-vacuity witness**: there exists an imbalanced 5-sample 1-qubit
quantum Pauli dataset (`n = 1`, `d = 4`, `N = 5`, 3 positive and 2 negative labels) of genuine
density matrices (`Cslib.Quantum.IsDensityMatrix`) jointly satisfying all hypotheses of Theorems
1–3, Corollary 1, and the quantum kernel identity, with `R_min = R* = 1`, `S(1) ≥ 1 / 4`, and
`ℙ(R̂_min(T) ≥ 1) ≥ 1 / 2` for `t = 3`. -/
theorem quantum_imbalanced_witness :
    ∃ (ρ : Fin 5 → Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ) (D : Fin 5 → Fin 5 × ℤˣ),
      let Φ := pauliFeatureMap 1 ρ
      (∀ k : Fin 5, Cslib.Quantum.IsDensityMatrix (ρ k)) ∧
      posTotal D = 3 ∧
      negTotal D = 2 ∧
      minAccuracy Φ D = 1 ∧
      optimalLinearAccuracy Φ D = 1 ∧
      (1 / 4 : ℝ) ≤ survivalFunction Φ D 1 ∧
      (1 / (1 / 4 : ℝ)) * Real.log (1 / (1 / 2 : ℝ)) ≤ (3 : ℕ) ∧
      (1 / 2 : ℝ) ≤ (uniformSubsetLaw 4 3).real {T | 1 ≤ mcEstimator Φ D T} := by
  refine ⟨qubitState, qubitDataset, ?_⟩
  intro Φ
  have hpos : posTotal qubitDataset = 3 := by
    rw [posTotal_eq_card]
    decide
  have hneg : negTotal qubitDataset = 2 := by
    rw [negTotal_eq_card]
    decide
  let iZ : Fin 4 := (pauliIndexEquiv 1).symm (fun _ ↦ 3)
  have hsqrt_pos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hrZ : axisOptimalAccuracy Φ qubitDataset iZ = 1 := by
    apply le_antisymm (axisOptimalAccuracy_le_one Φ qubitDataset iZ)
    have hacc : empiricalAccuracy qubitDataset (axisClassifier Φ iZ 0) = 1 := by
      rw [empiricalAccuracy_eq_sum_div, Fin.sum_univ_five]
      have h0 : axisClassifier Φ iZ 0 ⟨0, by decide⟩ = 1 := by
        rw [axisClassifier_eq_one_iff]
        have := pauliFeatureMap_qubitState_z ⟨0, by decide⟩
        simp only [Φ, iZ] at this ⊢
        rw [this]
        simp [qubitKet]
      have h1 : axisClassifier Φ iZ 0 ⟨1, by decide⟩ = 1 := by
        rw [axisClassifier_eq_one_iff]
        have := pauliFeatureMap_qubitState_z ⟨1, by decide⟩
        simp only [Φ, iZ] at this ⊢
        rw [this]
        simp [qubitKet]
        nlinarith
      have h2 : axisClassifier Φ iZ 0 ⟨2, by decide⟩ = 1 := by
        rw [axisClassifier_eq_one_iff]
        have := pauliFeatureMap_qubitState_z ⟨2, by decide⟩
        simp only [Φ, iZ] at this ⊢
        rw [this]
        simp [qubitKet]
        nlinarith
      have h3 : axisClassifier Φ iZ 0 ⟨3, by decide⟩ = -1 := by
        rw [axisClassifier_eq_neg_one_iff]
        have := pauliFeatureMap_qubitState_z ⟨3, by decide⟩
        simp only [Φ, iZ] at this ⊢
        rw [this]
        simp [qubitKet]
      have h4 : axisClassifier Φ iZ 0 ⟨4, by decide⟩ = -1 := by
        rw [axisClassifier_eq_neg_one_iff]
        have := pauliFeatureMap_qubitState_z ⟨4, by decide⟩
        simp only [Φ, iZ] at this ⊢
        rw [this]
        simp [qubitKet]
        nlinarith
      simp only [qubitDataset, h0, h1, h2, h3, h4]
      norm_num
    have hthr : (1 : ℝ) ≤ axisThresholdAccuracy Φ qubitDataset iZ 0 := by
      rw [axisThresholdAccuracy_eq_max_empiricalAccuracy]
      exact hacc ▸ le_max_right _ _
    exact hthr.trans (axisThresholdAccuracy_le_axisOptimalAccuracy Φ qubitDataset iZ 0)
  have hRmin : minAccuracy Φ qubitDataset = 1 :=
    le_antisymm (minAccuracy_le_one Φ qubitDataset)
      (hrZ ▸ axisOptimalAccuracy_le_minAccuracy Φ qubitDataset iZ)
  have hRstar : optimalLinearAccuracy Φ qubitDataset = 1 :=
    le_antisymm (optimalLinearAccuracy_le_one Φ qubitDataset)
      (hRmin ▸ minAccuracy_le_optimalLinearAccuracy Φ qubitDataset)
  have hsurv : (1 / 4 : ℝ) ≤ survivalFunction Φ qubitDataset 1 := by
    have h := one_div_le_survivalFunction_of_exists Φ qubitDataset (η := 1) ⟨iZ, le_of_eq hrZ.symm⟩
    norm_num at h
    exact h
  have ht_low : (1 / (1 / 4 : ℝ)) * Real.log (1 / (1 / 2 : ℝ)) ≤ (3 : ℕ) := by
    have h2 : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
    have h4 : (1 : ℝ) / (1 / 4 : ℝ) = 4 := by norm_num
    rw [h2, h4]
    have hlog : Real.log 2 < 3 / 4 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)]
      have hexp1 : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hpow : (2 : ℝ) ^ 4 < (Real.exp (3 / 4 : ℝ)) ^ 4 := by
        have heq : (Real.exp (3 / 4 : ℝ)) ^ 4 = (Real.exp 1) ^ 3 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          norm_num
        rw [heq]
        calc (2 : ℝ) ^ 4 < (2.71828 : ℝ) ^ 3 := by norm_num
          _ < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
      by_contra hge
      have hle : Real.exp (3 / 4 : ℝ) ≤ 2 := not_lt.mp hge
      have := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hle 4
      linarith
    norm_num
    linarith
  have hcov : (1 / 2 : ℝ) ≤ (uniformSubsetLaw 4 3).real {T | 1 ≤ mcEstimator Φ qubitDataset T} := by
    have h := sample_size_quantile_coverage (Φ := Φ) (D := qubitDataset) (η := 1)
      (p := 1 / 4) (δ := 1 / 2) (t := 3)
      (by norm_num) (by norm_num) (by norm_num) hsurv ht_low (by decide)
    have h' : (1 / 2 : ℝ) ≤ (uniformSubsetLaw (4 ^ 1) 3).real
        {T | 1 ≤ mcEstimator Φ qubitDataset T} := by
      linarith
    exact h'
  exact ⟨isDensityMatrix_qubitState, hpos, hneg, hRmin, hRstar, hsurv, ht_low, hcov⟩

end QuantumImbalancedWitness

end Papers.arxiv_2512_20588
