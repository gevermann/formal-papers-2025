module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Díaz-Elbal, Andrei
   Martínez-Finkelshtein, Darío Ramos-López, "Sampling patterns for Zernike-like bases in
   non-standard geometries", arXiv:2504.04442, https://arxiv.org/abs/2504.04442v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04442.DiskSampling
public import Papers.arxiv_2504_04442.TransformedBases
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Order.Field

/-!
# Conditioning Bounds for Transformed Zernike Collocation Matrices

Formalizes matrix $p$-norm condition number bounds for collocation matrices of transplanted
Zernike-like bases across general diffeomorphisms, regular polygons and the inscribed regular
hexagon, axis-aligned ellipses, and circular annuli under standard Lean axioms.

## Main declarations

* **Induced matrix $p$-norms & condition number**: `matrixToPiLpCLM`, `matrixLpCond`,
  `matrixLpCond_smul`, `matrixLpCond_mul_le`, `opNorm_matrixToPiLpCLM_diagonal_le`,
  `opNorm_matrixToPiLpCLM_diagonal_eq`, `matrixLpCond_diagonal_le`.
* **General diffeomorphic conditioning (Proposition 4.1)**: `generalCollocationMatrix`,
  `transferredNodes`, `transplantedCollocationMatrix_eq`,
  `matrixLpCond_transplantedCollocationMatrix`,
  `weightedTransplantedCollocationMatrix_eq_mul_diagonal`,
  `weightedTransplantedCollocationMatrix_const_eq`,
  `matrixLpCond_weightedTransplantedCollocationMatrix_const`.
* **Polygonal & hexagonal conditioning (Proposition 4.2)**: `polyCollocationMatrixK`,
  `polyCollocationMatrixH`, `hexCollocationMatrixK`, `hexCollocationMatrixH`,
  `polyScalingDiagMatrix`, `hexScalingDiagMatrix`, `hexCollocationMatrixK_eq`,
  `matrixLpCond_hexCollocationMatrixK`, `hexCollocationMatrixH_eq_mul_diag`,
  `matrixLpCond_hexScalingDiagMatrix_le`, `matrixLpCond_hexCollocationMatrixH_le`,
  `matrixLpCond_polyCollocationMatrixH_le`.
* **Elliptical & annular conditioning**: `ellipseCollocationMatrixE_eq`,
  `matrixLpCond_ellipseCollocationMatrixE`, `annulusCollocationMatrixC_eq`,
  `matrixLpCond_annulusCollocationMatrixC`, `annulusCollocationMatrixO_eq_mul_diag`,
  `not_isUnit_annulusCollocationMatrixO_of_exists_zero`,
  `not_isUnit_annulusCollocationMatrixO_ocsNodes_even`, `perturbedDiskNodes`,
  `perturbedAnnulusNodes`, `isUnit_annulusCollocationMatrixO_perturbed_iff`,
  `isUnit_annulusCollocationMatrixO_ocsNodes_even_perturbed`,
  `tendsto_annulusWeight_inner_perturbation`,
  `tendsto_matrixLpCond_annulusCollocationMatrixO_inner_perturbation`,
  `tendsto_annulusWeight_nhdsLT`.

## Source correspondence

* `template.tex` (Section 4):
  - Proposition 4.1: `transplantedCollocationMatrix_eq`,
    `matrixLpCond_transplantedCollocationMatrix`,
    `weightedTransplantedCollocationMatrix_eq_mul_diagonal`,
    `matrixLpCond_weightedTransplantedCollocationMatrix_const`.
  - Proposition 4.2: `hexCollocationMatrixK_eq`,
    `matrixLpCond_hexCollocationMatrixK`, `hexCollocationMatrixH_eq_mul_diag`,
    `matrixLpCond_hexScalingDiagMatrix_le`, `matrixLpCond_hexCollocationMatrixH_le`.
  - Elliptical & annular collocation conditioning: `matrixLpCond_ellipseCollocationMatrixE`,
    `matrixLpCond_annulusCollocationMatrixC`, `annulusCollocationMatrixO_eq_mul_diag`,
    `not_isUnit_annulusCollocationMatrixO_of_exists_zero`,
    `isUnit_annulusCollocationMatrixO_perturbed_iff`,
    `tendsto_annulusWeight_inner_perturbation`, `tendsto_annulusWeight_nhdsLT`.

## Formalization Notes

None.
-/

public section

open Filter Finset Matrix Topology
open scoped ENNReal Matrix Real

namespace TauCeti

@[expose] noncomputable def conditionNumber {R : Type*} [SeminormedRing R] (x : R) : ℝ :=
  ‖x‖ * ‖Ring.inverse x‖

private lemma conditionNumber_def {R : Type*} [SeminormedRing R] (x : R) :
    conditionNumber x = ‖x‖ * ‖Ring.inverse x‖ := rfl

private lemma conditionNumber_nonneg {R : Type*} [SeminormedRing R] (x : R) :
    0 ≤ conditionNumber x :=
  mul_nonneg (norm_nonneg x) (norm_nonneg _)

private lemma conditionNumber_of_not_isUnit {R : Type*} [SeminormedRing R] {x : R}
    (hx : ¬ IsUnit x) : conditionNumber x = 0 := by
  simp [conditionNumber, Ring.inverse_non_unit _ hx]

private lemma one_le_conditionNumber {R : Type*} [SeminormedRing R] [NormOneClass R] {x : R}
    (hx : IsUnit x) : 1 ≤ conditionNumber x := by
  obtain ⟨u, rfl⟩ := hx
  rw [conditionNumber_def, Ring.inverse_unit]
  calc (1 : ℝ) = ‖(1 : R)‖ := norm_one.symm
    _ = ‖(u : R) * ((u⁻¹ : Rˣ) : R)‖ := by rw [Units.mul_inv]
    _ ≤ ‖(u : R)‖ * ‖((u⁻¹ : Rˣ) : R)‖ := norm_mul_le _ _

private lemma conditionNumber_one {R : Type*} [SeminormedRing R] [NormOneClass R] :
    conditionNumber (1 : R) = 1 := by
  simp [conditionNumber]

end TauCeti

namespace Papers.arxiv_2504_04442

/-! ### 1. Induced Matrix $p$-Norms and Condition Number $\kappa_p$ -/

section MatrixLpNorms

private lemma matrix_mul_inv_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private lemma matrix_inv_mul_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private lemma isUnit_inv_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) : IsUnit A⁻¹ :=
  ⟨⟨A⁻¹, A, matrix_inv_mul_of_isUnit hA, matrix_mul_inv_of_isUnit hA⟩, rfl⟩

private lemma matrix_inv_eq_of_mul_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : IsUnit A) (hmul : A * B = 1) : A⁻¹ = B := by
  have h1 : (A⁻¹ * A) * B = B := by rw [matrix_inv_mul_of_isUnit hA]; simp
  have h2 : (A⁻¹ * A) * B = A⁻¹ := by rw [Matrix.mul_assoc, hmul]; simp
  exact h2.symm.trans h1

private lemma isUnit_diagonal_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, d i ≠ 0) : IsUnit (Matrix.diagonal d) := by
  refine ⟨⟨Matrix.diagonal d, Matrix.diagonal (fun i ↦ (d i)⁻¹), ?_, ?_⟩, rfl⟩
  · rw [Matrix.diagonal_mul_diagonal]; ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply, mul_inv_cancel₀ (hd i)]
  · rw [Matrix.diagonal_mul_diagonal]; ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply, inv_mul_cancel₀ (hd i)]

private lemma inv_diagonal_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine matrix_inv_eq_of_mul_eq_one (isUnit_diagonal_of_ne_zero hd) ?_
  rw [Matrix.diagonal_mul_diagonal]; ext i j
  simp [Matrix.diagonal_apply, Matrix.one_apply, mul_inv_cancel₀ (hd i)]

/-- Continuous linear operator on `PiLp p (fun _ : ι ↦ ℝ)` induced by a square real matrix `A`. -/
@[expose] noncomputable def matrixToPiLpCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) : PiLp p (fun _ : ι ↦ ℝ) →L[ℝ] PiLp p (fun _ : ι ↦ ℝ) :=
  let e : PiLp p (fun _ : ι ↦ ℝ) ≃ₗ[ℝ] (ι → ℝ) := WithLp.linearEquiv p ℝ (ι → ℝ)
  (e.symm.toLinearMap.comp ((Matrix.mulVecLin A).comp e.toLinearMap)).toContinuousLinearMap

theorem matrixToPiLpCLM_def (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) :
    matrixToPiLpCLM p A =
      let e : PiLp p (fun _ : ι ↦ ℝ) ≃ₗ[ℝ] (ι → ℝ) := WithLp.linearEquiv p ℝ (ι → ℝ)
      (e.symm.toLinearMap.comp ((Matrix.mulVecLin A).comp e.toLinearMap)).toContinuousLinearMap :=
  rfl

@[simp, grind =]
theorem matrixToPiLpCLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (x : PiLp p (fun _ : ι ↦ ℝ)) (i : ι) :
    matrixToPiLpCLM p A x i = (A *ᵥ WithLp.ofLp x) i := rfl

@[simp]
theorem matrixToPiLpCLM_one (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι] [DecidableEq ι] :
    matrixToPiLpCLM p (1 : Matrix ι ι ℝ) = 1 := by ext x i; simp

@[simp]
theorem matrixToPiLpCLM_mul (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℝ) :
    matrixToPiLpCLM p (A * B) = matrixToPiLpCLM p A * matrixToPiLpCLM p B := by
  ext x i
  change ((A * B) *ᵥ WithLp.ofLp x) i = (A *ᵥ (B *ᵥ WithLp.ofLp x)) i
  rw [Matrix.mulVec_mulVec]

@[simp]
theorem matrixToPiLpCLM_smul (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    (c : ℝ) (A : Matrix ι ι ℝ) :
    matrixToPiLpCLM p (c • A) = c • matrixToPiLpCLM p A := by ext x i; simp [Matrix.smul_mulVec]

/-- A real square matrix is a unit if and only if its induced `PiLp p` operator is a unit. -/
theorem isUnit_matrixToPiLpCLM_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) : IsUnit (matrixToPiLpCLM p A) ↔ IsUnit A := by
  constructor
  · rintro ⟨u, hu⟩
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro v₁ v₂ hv
    have hv' : matrixToPiLpCLM p A (WithLp.toLp p v₁) = matrixToPiLpCLM p A (WithLp.toLp p v₂) := by
      ext i; simpa using congrFun hv i
    rw [← hu] at hv'
    have hinv := congrArg u.inv hv'
    change (u.inv * u.1) (WithLp.toLp p v₁) = (u.inv * u.1) (WithLp.toLp p v₂) at hinv
    rw [u.inv_val] at hinv
    exact WithLp.toLp_injective (p := p) hinv
  · rintro ⟨u, rfl⟩
    refine ⟨⟨matrixToPiLpCLM p u.1, matrixToPiLpCLM p u.2, ?_, ?_⟩, rfl⟩
    · rw [← matrixToPiLpCLM_mul, u.val_inv, matrixToPiLpCLM_one]
    · rw [← matrixToPiLpCLM_mul, u.inv_val, matrixToPiLpCLM_one]

/-- Ring inverse of `matrixToPiLpCLM p A` for an invertible matrix `A`. -/
theorem ringInverse_matrixToPiLpCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : IsUnit A) :
    Ring.inverse (matrixToPiLpCLM p A) = matrixToPiLpCLM p A⁻¹ := by
  let u : (PiLp p (fun _ : ι ↦ ℝ) →L[ℝ] PiLp p (fun _ : ι ↦ ℝ))ˣ :=
    ⟨matrixToPiLpCLM p A, matrixToPiLpCLM p A⁻¹,
      by rw [← matrixToPiLpCLM_mul, matrix_mul_inv_of_isUnit hA, matrixToPiLpCLM_one],
      by rw [← matrixToPiLpCLM_mul, matrix_inv_mul_of_isUnit hA, matrixToPiLpCLM_one]⟩
  change Ring.inverse (u : PiLp p (fun _ : ι ↦ ℝ) →L[ℝ] PiLp p (fun _ : ι ↦ ℝ)) = _
  rw [Ring.inverse_unit]; rfl

/-- Matrix condition number `κ_p(A) = ‖A‖_p ‖A⁻¹‖_p` induced by the `ℓ^p` vector norm. -/
@[expose] noncomputable def matrixLpCond (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) : ℝ :=
  TauCeti.conditionNumber (matrixToPiLpCLM p A)

theorem matrixLpCond_def (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    matrixLpCond p A = TauCeti.conditionNumber (matrixToPiLpCLM p A) := rfl

theorem matrixLpCond_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    0 ≤ matrixLpCond p A := TauCeti.conditionNumber_nonneg _

theorem matrixLpCond_of_not_isUnit (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : ¬ IsUnit A) : matrixLpCond p A = 0 :=
  TauCeti.conditionNumber_of_not_isUnit (by rwa [isUnit_matrixToPiLpCLM_iff])

theorem matrixLpCond_eq_mul_inv (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : IsUnit A) :
    matrixLpCond p A = ‖matrixToPiLpCLM p A‖ * ‖matrixToPiLpCLM p A⁻¹‖ := by
  rw [matrixLpCond_def, TauCeti.conditionNumber_def, ringInverse_matrixToPiLpCLM p hA]

private lemma nontrivial_piLp_of_nonempty (p : ℝ≥0∞) {ι : Type*} [Nonempty ι] :
    Nontrivial (PiLp p (fun _ : ι ↦ ℝ)) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨⟨PiLp.single p i₀ 1, 0, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦ x i₀) h; simp at h0

theorem one_le_matrixLpCond (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : IsUnit A) : 1 ≤ matrixLpCond p A := by
  have := nontrivial_piLp_of_nonempty p (ι := ι)
  let _ : NormOneClass (PiLp p (fun _ : ι ↦ ℝ) →L[ℝ] PiLp p (fun _ : ι ↦ ℝ)) :=
    ⟨ContinuousLinearMap.norm_id⟩
  exact TauCeti.one_le_conditionNumber ((isUnit_matrixToPiLpCLM_iff p A).mpr hA)

theorem matrixLpCond_one (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] : matrixLpCond p (1 : Matrix ι ι ℝ) = 1 := by
  have := nontrivial_piLp_of_nonempty p (ι := ι)
  let _ : NormOneClass (PiLp p (fun _ : ι ↦ ℝ) →L[ℝ] PiLp p (fun _ : ι ↦ ℝ)) :=
    ⟨ContinuousLinearMap.norm_id⟩
  rw [matrixLpCond_def, matrixToPiLpCLM_one, TauCeti.conditionNumber_one]

private lemma isUnit_smul_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : c ≠ 0)
    {A : Matrix ι ι ℝ} (hA : IsUnit A) : IsUnit (c • A) := by
  obtain ⟨u, rfl⟩ := hA
  refine ⟨⟨c • u.1, c⁻¹ • u.2, ?_, ?_⟩, rfl⟩
  · rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, u.val_inv, one_smul]
  · rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, u.inv_val, one_smul]

/-- Nonzero scalar multiples leave `matrixLpCond` invariant. -/
theorem matrixLpCond_smul (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    {c : ℝ} (hc : c ≠ 0) (A : Matrix ι ι ℝ) : matrixLpCond p (c • A) = matrixLpCond p A := by
  classical
  by_cases hA : IsUnit A
  · have hcA := isUnit_smul_of_isUnit hc hA
    have hinv : (c • A)⁻¹ = c⁻¹ • A⁻¹ := matrix_inv_eq_of_mul_eq_one hcA <| by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, matrix_mul_inv_of_isUnit hA, one_smul]
    rw [matrixLpCond_eq_mul_inv p hcA, matrixLpCond_eq_mul_inv p hA, hinv,
      matrixToPiLpCLM_smul, matrixToPiLpCLM_smul, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_inv]
    calc |c| * ‖matrixToPiLpCLM p A‖ * (|c|⁻¹ * ‖matrixToPiLpCLM p A⁻¹‖)
        = (|c| * |c|⁻¹) * (‖matrixToPiLpCLM p A‖ * ‖matrixToPiLpCLM p A⁻¹‖) := by ring
      _ = ‖matrixToPiLpCLM p A‖ * ‖matrixToPiLpCLM p A⁻¹‖ := by
          rw [mul_inv_cancel₀ (abs_ne_zero.mpr hc), one_mul]
  · have hncA : ¬ IsUnit (c • A) := fun hcA ↦ hA <| by
      have heq : A = c⁻¹ • (c • A) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [heq]; exact isUnit_smul_of_isUnit (inv_ne_zero hc) hcA
    rw [matrixLpCond_of_not_isUnit p hncA, matrixLpCond_of_not_isUnit p hA]

/-- Submultiplicativity `κ_p(A B) ≤ κ_p(A) κ_p(B)` for invertible matrices `A` and `B`. -/
theorem matrixLpCond_mul_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : IsUnit A) (hB : IsUnit B) :
    matrixLpCond p (A * B) ≤ matrixLpCond p A * matrixLpCond p B := by
  rw [matrixLpCond_eq_mul_inv p (hA.mul hB), matrixLpCond_eq_mul_inv p hA,
    matrixLpCond_eq_mul_inv p hB, Matrix.mul_inv_rev, matrixToPiLpCLM_mul, matrixToPiLpCLM_mul]
  calc ‖matrixToPiLpCLM p A * matrixToPiLpCLM p B‖ *
        ‖matrixToPiLpCLM p B⁻¹ * matrixToPiLpCLM p A⁻¹‖
      ≤ (‖matrixToPiLpCLM p A‖ * ‖matrixToPiLpCLM p B‖) *
          (‖matrixToPiLpCLM p B⁻¹‖ * ‖matrixToPiLpCLM p A⁻¹‖) :=
        mul_le_mul (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _)
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (‖matrixToPiLpCLM p A‖ * ‖matrixToPiLpCLM p A⁻¹‖) *
          (‖matrixToPiLpCLM p B‖ * ‖matrixToPiLpCLM p B⁻¹‖) := by ring

/-- Upper bound `‖diag(d)‖_p ≤ C` whenever `|d i| ≤ C` for all `i`. -/
theorem opNorm_matrixToPiLpCLM_diagonal_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (d : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ i, |d i| ≤ C) :
    ‖matrixToPiLpCLM p (Matrix.diagonal d)‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [Subsingleton.elim x 0, map_zero, norm_zero, mul_zero]
  · have hcoord : ∀ i, ‖matrixToPiLpCLM p (Matrix.diagonal d) x i‖ ≤ C * ‖x i‖ := fun i ↦ by
      rw [matrixToPiLpCLM_apply, Matrix.mulVec_diagonal, Real.norm_eq_abs, abs_mul,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hd i) (abs_nonneg _)
    by_cases hp : p = ∞
    · subst hp
      let C' : NNReal := ⟨C, hC⟩
      have hnn : ‖matrixToPiLpCLM ∞ (Matrix.diagonal d) x‖₊ ≤ C' * ‖x‖₊ := by
        rw [PiLp.nnNorm_eq_ciSup]; refine ciSup_le fun i ↦ ?_
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm]
        exact (hcoord i).trans
          (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (PiLp.nnNorm_apply_le x i)) hC)
      exact NNReal.coe_le_coe.mpr hnn
    · have hp0 : 0 < p.toReal := p.toReal_pos_iff_ne_top.mpr hp
      rw [PiLp.norm_eq_sum hp0, PiLp.norm_eq_sum hp0]
      have hsum : ∑ i : ι, ‖matrixToPiLpCLM p (Matrix.diagonal d) x i‖ ^ p.toReal ≤
          C ^ p.toReal * ∑ i : ι, ‖x i‖ ^ p.toReal := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
        calc ‖matrixToPiLpCLM p (Matrix.diagonal d) x i‖ ^ p.toReal
            ≤ (C * ‖x i‖) ^ p.toReal := Real.rpow_le_rpow (norm_nonneg _) (hcoord i) hp0.le
          _ = C ^ p.toReal * ‖x i‖ ^ p.toReal := Real.mul_rpow hC (norm_nonneg _)
      calc (∑ i : ι, ‖matrixToPiLpCLM p (Matrix.diagonal d) x i‖ ^ p.toReal) ^ (1 / p.toReal)
          ≤ (C ^ p.toReal * ∑ i : ι, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              hsum (one_div_nonneg.mpr hp0.le)
        _ = (C ^ p.toReal) ^ (1 / p.toReal) * (∑ i : ι, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal) :=
            Real.mul_rpow (Real.rpow_nonneg hC _)
              (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        _ = C * (∑ i : ι, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal) := by
            rw [one_div, Real.rpow_rpow_inv hC hp0.ne']

/-- Exact formula `‖diag(d)‖_p = max_i |d i|` for nonempty index sets. -/
theorem opNorm_matrixToPiLpCLM_diagonal_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (d : ι → ℝ) :
    ‖matrixToPiLpCLM p (Matrix.diagonal d)‖ =
      Finset.sup' Finset.univ Finset.univ_nonempty (fun i ↦ |d i|) := by
  set M : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty (fun i ↦ |d i|)
  have hM0 : 0 ≤ M := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (abs_nonneg (d i₀)).trans (Finset.le_sup' (fun i ↦ |d i|) (Finset.mem_univ i₀))
  refine le_antisymm
    (opNorm_matrixToPiLpCLM_diagonal_le p d hM0 fun i ↦
      Finset.le_sup' (fun j ↦ |d j|) (Finset.mem_univ i))
    (Finset.sup'_le _ _ fun i _ ↦ ?_)
  let e : PiLp p (fun _ : ι ↦ ℝ) := PiLp.single p i 1
  have hAe : matrixToPiLpCLM p (Matrix.diagonal d) e = PiLp.single p i (d i) := by
    ext j
    rw [matrixToPiLpCLM_apply, Matrix.mulVec_diagonal]
    by_cases hji : j = i <;> simp [e, hji]
  simpa [e, hAe, PiLp.norm_single] using
    ContinuousLinearMap.le_opNorm (matrixToPiLpCLM p (Matrix.diagonal d)) e

/-- Condition number bound `κ_p(diag(d)) ≤ M / m` when `0 < m ≤ |d i| ≤ M` for all `i`. -/
theorem matrixLpCond_diagonal_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (d : ι → ℝ) {m M : ℝ} (hm : 0 < m)
    (hlow : ∀ i, m ≤ |d i|) (hhigh : ∀ i, |d i| ≤ M) :
    matrixLpCond p (Matrix.diagonal d) ≤ M / m := by
  have hd_ne : ∀ i, d i ≠ 0 := fun i h0 ↦ by have := hlow i; rw [h0, abs_zero] at this; linarith
  have hM : 0 ≤ M := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›; exact (hm.le.trans (hlow i₀)).trans (hhigh i₀)
  rw [matrixLpCond_eq_mul_inv p (isUnit_diagonal_of_ne_zero hd_ne), inv_diagonal_of_ne_zero hd_ne]
  have h2 : ‖matrixToPiLpCLM p (Matrix.diagonal (fun i ↦ (d i)⁻¹))‖ ≤ m⁻¹ :=
    opNorm_matrixToPiLpCLM_diagonal_le p _ (inv_nonneg.mpr hm.le) fun i ↦ by
      rw [abs_inv]; exact inv_anti₀ hm (hlow i)
  calc ‖matrixToPiLpCLM p (Matrix.diagonal d)‖ *
        ‖matrixToPiLpCLM p (Matrix.diagonal (fun i ↦ (d i)⁻¹))‖
      ≤ M * m⁻¹ := mul_le_mul (opNorm_matrixToPiLpCLM_diagonal_le p d hM hhigh) h2
        (norm_nonneg _) hM
    _ = M / m := (div_eq_mul_inv M m).symm

end MatrixLpNorms

/-! ### 2. General Diffeomorphic Collocation Conditioning (Proposition 4.1) -/

section GeneralConditioning

/-- Collocation matrix `(F_{i-1}(y_j))_{i,j=1}^N` at `N = zernikeCount n` nodes `y`. -/
@[expose] noncomputable def generalCollocationMatrix (n : ℕ)
    (F : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin (zernikeCount n)) (Fin (zernikeCount n)) ℝ :=
  Matrix.of fun i j ↦ F i.1 (y j)

theorem generalCollocationMatrix_def (n : ℕ) (F : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    generalCollocationMatrix n F y = Matrix.of fun i j ↦ F i.1 (y j) := rfl

@[simp, grind =]
theorem generalCollocationMatrix_apply (n : ℕ) (F : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) (i j : Fin (zernikeCount n)) :
    generalCollocationMatrix n F y i j = F i.1 (y j) := rfl

/-- Transferred node configuration `φ(S) = (φ(s_1), …, φ(s_N))`. -/
@[expose] def transferredNodes {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2) := fun j ↦ φ (s j)

theorem transferredNodes_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    transferredNodes φ s = fun j ↦ φ (s j) := rfl

@[simp, grind =]
theorem transferredNodes_apply {n : ℕ} (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) (j : Fin (zernikeCount n)) :
    transferredNodes φ s j = φ (s j) := rfl

/-- **Proposition 4.1 (unweighted invariance)**: `P_j = Z_j ∘ φ⁻¹` at `φ(S)` yields `Z_N`. -/
theorem transplantedCollocationMatrix_eq (n : ℕ)
    {φ φInv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)}
    (hinv : ∀ j, φInv (φ (s j)) = s j) :
    generalCollocationMatrix n (transplantedZernike φInv) (transferredNodes φ s) =
      zernikeCollocationMatrix n s := by ext i j; simp [hinv j]

/-- **Proposition 4.1 (condition number invariance)**: `κ_p` of `P_j = Z_j ∘ φ⁻¹` at `φ(S)`
equals `κ_p(Z_N)` for every `1 ≤ p ≤ ∞`. -/
theorem matrixLpCond_transplantedCollocationMatrix (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ)
    {φ φInv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)}
    (hinv : ∀ j, φInv (φ (s j)) = s j) :
    matrixLpCond p
        (generalCollocationMatrix n (transplantedZernike φInv) (transferredNodes φ s)) =
      matrixLpCond p (zernikeCollocationMatrix n s) := by
  rw [transplantedCollocationMatrix_eq n hinv]

/-- Diagonal preconditioning factorization for `Q_j(x) = q(x) Z_j(φ⁻¹(x))` at `φ(S)`. -/
theorem weightedTransplantedCollocationMatrix_eq_mul_diagonal (n : ℕ)
    (q : EuclideanSpace ℝ (Fin 2) → ℝ)
    {φ φInv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)}
    (hinv : ∀ j, φInv (φ (s j)) = s j) :
    generalCollocationMatrix n (weightedTransplantedZernike q φInv) (transferredNodes φ s) =
      zernikeCollocationMatrix n s * Matrix.diagonal (fun j ↦ q (φ (s j))) := by
  ext i j; simp [Matrix.mul_diagonal, hinv j, mul_comm]

/-- For constant weight `q ≡ c`, the collocation matrix of `Q_j` at `φ(S)` equals `c • Z_N`. -/
theorem weightedTransplantedCollocationMatrix_const_eq (n : ℕ) (c : ℝ)
    {φ φInv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)}
    (hinv : ∀ j, φInv (φ (s j)) = s j) :
    generalCollocationMatrix n (weightedTransplantedZernike (fun _ ↦ c) φInv)
        (transferredNodes φ s) =
      c • zernikeCollocationMatrix n s := by ext i j; simp [hinv j]

/-- **Proposition 4.1 (constant-weight invariance)**: for any `c ≠ 0`, `κ_p` of `Q_j` at `φ(S)`
equals `κ_p(Z_N)`. -/
theorem matrixLpCond_weightedTransplantedCollocationMatrix_const (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ)
    {c : ℝ} (hc : c ≠ 0)
    {φ φInv : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)}
    (hinv : ∀ j, φInv (φ (s j)) = s j) :
    matrixLpCond p
        (generalCollocationMatrix n (weightedTransplantedZernike (fun _ ↦ c) φInv)
          (transferredNodes φ s)) =
      matrixLpCond p (zernikeCollocationMatrix n s) := by
  rw [weightedTransplantedCollocationMatrix_const_eq n c hinv, matrixLpCond_smul p hc]

end GeneralConditioning

/-! ### 3. Polygonal and Hexagonal Conditioning (Proposition 4.2) -/

section PolygonAndHexagonConditioning

/-- Polygonal collocation matrix `K_N = (K_{i-1}(y_j))_{i,j=1}^N`. -/
@[expose] noncomputable def polyCollocationMatrixK (α : ℝ) (n : ℕ)
    (y : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin (zernikeCount n)) (Fin (zernikeCount n)) ℝ :=
  generalCollocationMatrix n (polyZernikeK α) y

theorem polyCollocationMatrixK_def (α : ℝ) (n : ℕ)
    (y : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    polyCollocationMatrixK α n y = generalCollocationMatrix n (polyZernikeK α) y := rfl

@[simp, grind =]
theorem polyCollocationMatrixK_apply (α : ℝ) (n : ℕ)
    (y : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) (i j : Fin (zernikeCount n)) :
    polyCollocationMatrixK α n y i j = polyZernikeK α i.1 (y j) := rfl

/-- Polygonal collocation matrix `H_N = (H_{i-1}(y_j))_{i,j=1}^N`. -/
@[expose] noncomputable def polyCollocationMatrixH (α : ℝ) (n : ℕ)
    (y : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin (zernikeCount n)) (Fin (zernikeCount n)) ℝ :=
  generalCollocationMatrix n (polyZernikeH α) y

theorem polyCollocationMatrixH_def (α : ℝ) (n : ℕ)
    (y : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    polyCollocationMatrixH α n y = generalCollocationMatrix n (polyZernikeH α) y := rfl

@[simp, grind =]
theorem polyCollocationMatrixH_apply (α : ℝ) (n : ℕ)
    (y : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) (i j : Fin (zernikeCount n)) :
    polyCollocationMatrixH α n y i j = polyZernikeH α i.1 (y j) := rfl

/-- Hexagonal collocation matrix `K_N` (`α = π / 6`). -/
@[expose] noncomputable def hexCollocationMatrixK (n : ℕ)
    (y : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin (zernikeCount n)) (Fin (zernikeCount n)) ℝ :=
  polyCollocationMatrixK (Real.pi / 6) n y

theorem hexCollocationMatrixK_def (n : ℕ)
    (y : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    hexCollocationMatrixK n y = polyCollocationMatrixK (Real.pi / 6) n y := rfl

@[simp, grind =]
theorem hexCollocationMatrixK_apply (n : ℕ)
    (y : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) (i j : Fin (zernikeCount n)) :
    hexCollocationMatrixK n y i j = hexZernikeK i.1 (y j) := rfl

/-- Hexagonal collocation matrix `H_N` (`α = π / 6`). -/
@[expose] noncomputable def hexCollocationMatrixH (n : ℕ)
    (y : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin (zernikeCount n)) (Fin (zernikeCount n)) ℝ :=
  polyCollocationMatrixH (Real.pi / 6) n y

theorem hexCollocationMatrixH_def (n : ℕ)
    (y : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    hexCollocationMatrixH n y = polyCollocationMatrixH (Real.pi / 6) n y := rfl

@[simp, grind =]
theorem hexCollocationMatrixH_apply (n : ℕ)
    (y : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) (i j : Fin (zernikeCount n)) :
    hexCollocationMatrixH n y i j = hexZernikeH i.1 (y j) := rfl

/-- Diagonal radial scaling matrix `D_N = diag(1 / R_α(θ_j))` for polygonal conditioning. -/
@[expose] noncomputable def polyScalingDiagMatrix (α : ℝ) (n : ℕ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin (zernikeCount n)) (Fin (zernikeCount n)) ℝ :=
  Matrix.diagonal (fun j ↦ 1 / polyRadial α (polarAngle (s j)))

theorem polyScalingDiagMatrix_def (α : ℝ) (n : ℕ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    polyScalingDiagMatrix α n s =
      Matrix.diagonal (fun j ↦ 1 / polyRadial α (polarAngle (s j))) := rfl

@[simp, grind =]
theorem polyScalingDiagMatrix_apply (α : ℝ) (n : ℕ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) (i j : Fin (zernikeCount n)) :
    polyScalingDiagMatrix α n s i j =
      if i = j then 1 / polyRadial α (polarAngle (s i)) else 0 := by
  simp [polyScalingDiagMatrix_def, Matrix.diagonal_apply]

/-- Diagonal hexagonal radial scaling matrix `D_N = diag(1 / R_{π/6}(θ_j))`. -/
@[expose] noncomputable def hexScalingDiagMatrix (n : ℕ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin (zernikeCount n)) (Fin (zernikeCount n)) ℝ :=
  polyScalingDiagMatrix (Real.pi / 6) n s

theorem hexScalingDiagMatrix_def (n : ℕ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    hexScalingDiagMatrix n s = polyScalingDiagMatrix (Real.pi / 6) n s := rfl

@[simp, grind =]
theorem hexScalingDiagMatrix_apply (n : ℕ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) (i j : Fin (zernikeCount n)) :
    hexScalingDiagMatrix n s i j =
      if i = j then 1 / polyRadial (Real.pi / 6) (polarAngle (s i)) else 0 :=
  polyScalingDiagMatrix_apply (Real.pi / 6) n s i j

theorem polyCollocationMatrixK_eq {α : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2) (n : ℕ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    polyCollocationMatrixK α n (transferredNodes (polyMap α) s) =
      zernikeCollocationMatrix n s := by ext i j; simp [polyMapInv_polyMap hα0 hα2]

theorem matrixLpCond_polyCollocationMatrixK (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < Real.pi / 2) (n : ℕ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    matrixLpCond p (polyCollocationMatrixK α n (transferredNodes (polyMap α) s)) =
      matrixLpCond p (zernikeCollocationMatrix n s) := by
  rw [polyCollocationMatrixK_eq hα0 hα2 n s]

theorem polyCollocationMatrixH_eq_mul_diag {α : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2) (n : ℕ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    polyCollocationMatrixH α n (transferredNodes (polyMap α) s) =
      zernikeCollocationMatrix n s * polyScalingDiagMatrix α n s := by
  ext i j
  have hinv : polyMapInv α (polyMap α (s j)) = s j := polyMapInv_polyMap hα0 hα2 (s j)
  have hang : polarAngle (polyMap α (s j)) = polarAngle (s j) := by
    rw [polyMap_def]; exact polarAngle_smul_pos (polyRadial_pos hα0 hα2 _) _
  simp only [polyCollocationMatrixH_apply, transferredNodes_apply, polyZernikeH_apply, hinv, hang,
    polyScalingDiagMatrix_def, Matrix.mul_diagonal, zernikeCollocationMatrix_apply, mul_comm]

theorem isUnit_polyScalingDiagMatrix {α : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2) (n : ℕ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) : IsUnit (polyScalingDiagMatrix α n s) :=
  isUnit_diagonal_of_ne_zero fun _ ↦ one_div_ne_zero (polyRadial_pos hα0 hα2 _).ne'

theorem matrixLpCond_polyScalingDiagMatrix_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < Real.pi / 2) (n : ℕ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    matrixLpCond p (polyScalingDiagMatrix α n s) ≤ 1 / Real.cos α := by
  rw [polyScalingDiagMatrix_def]
  have hb := fun j ↦ inv_polyRadial_mem_Icc hα0 hα2 (polarAngle (s j))
  have h1 := matrixLpCond_diagonal_le p (fun j ↦ 1 / polyRadial α (polarAngle (s j))) zero_lt_one
    (fun j ↦ by rw [abs_of_nonneg (zero_le_one.trans (hb j).1)]; exact (hb j).1)
    (fun j ↦ by rw [abs_of_nonneg (zero_le_one.trans (hb j).1)]; exact (hb j).2)
  simpa using h1

/-- Regular `p'`-gon conditioning bound `κ_p(H_N) ≤ (1 / cos(π / p')) κ_p(Z_N)` for `3 ≤ p'`. -/
theorem matrixLpCond_polyCollocationMatrixH_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {p' : ℕ} (hp' : 3 ≤ p')
    (n : ℕ) {s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)}
    (hs : IsUnit (zernikeCollocationMatrix n s)) :
    matrixLpCond p
        (polyCollocationMatrixH (Real.pi / p') n (transferredNodes (polyMap (Real.pi / p')) s)) ≤
      (1 / Real.cos (Real.pi / p')) * matrixLpCond p (zernikeCollocationMatrix n s) := by
  have hp'_pos : (0 : ℝ) < p' := Nat.cast_pos.mpr (by omega)
  have hp'2 : (2 : ℝ) < p' := by exact_mod_cast (by omega : 2 < p')
  have hα0 : 0 < Real.pi / p' := div_pos Real.pi_pos hp'_pos
  have hα2 : Real.pi / p' < Real.pi / 2 :=
    (div_lt_div_iff₀ hp'_pos two_pos).mpr (by nlinarith [Real.pi_pos])
  rw [polyCollocationMatrixH_eq_mul_diag hα0 hα2 n s]
  calc matrixLpCond p (zernikeCollocationMatrix n s * polyScalingDiagMatrix (Real.pi / p') n s)
      ≤ matrixLpCond p (zernikeCollocationMatrix n s) *
          matrixLpCond p (polyScalingDiagMatrix (Real.pi / p') n s) :=
        matrixLpCond_mul_le p hs (isUnit_polyScalingDiagMatrix hα0 hα2 n s)
    _ ≤ matrixLpCond p (zernikeCollocationMatrix n s) * (1 / Real.cos (Real.pi / p')) :=
        mul_le_mul_of_nonneg_left (matrixLpCond_polyScalingDiagMatrix_le p hα0 hα2 n s)
          (matrixLpCond_nonneg p _)
    _ = (1 / Real.cos (Real.pi / p')) * matrixLpCond p (zernikeCollocationMatrix n s) := by ring

private lemma one_div_cos_pi_div_six : 1 / Real.cos (Real.pi / 6) = 2 * Real.sqrt 3 / 3 := by
  rw [Real.cos_pi_div_six]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']; norm_num

theorem hexCollocationMatrixK_eq (n : ℕ) (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    hexCollocationMatrixK n (transferredNodes (polyMap (Real.pi / 6)) s) =
      zernikeCollocationMatrix n s :=
  polyCollocationMatrixK_eq (by positivity) (by linarith [Real.pi_pos]) n s

theorem matrixLpCond_hexCollocationMatrixK (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    matrixLpCond p (hexCollocationMatrixK n (transferredNodes (polyMap (Real.pi / 6)) s)) =
      matrixLpCond p (zernikeCollocationMatrix n s) :=
  matrixLpCond_polyCollocationMatrixK p (by positivity) (by linarith [Real.pi_pos]) n s

/-- **Proposition 4.2 (factorization)**: `H_N(φ_hex(S)) = Z_N(S) * D_N`. -/
theorem hexCollocationMatrixH_eq_mul_diag (n : ℕ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    hexCollocationMatrixH n (transferredNodes (polyMap (Real.pi / 6)) s) =
      zernikeCollocationMatrix n s * hexScalingDiagMatrix n s :=
  polyCollocationMatrixH_eq_mul_diag (by positivity) (by linarith [Real.pi_pos]) n s

theorem isUnit_hexScalingDiagMatrix (n : ℕ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) : IsUnit (hexScalingDiagMatrix n s) :=
  isUnit_polyScalingDiagMatrix (by positivity) (by linarith [Real.pi_pos]) n s

/-- **Proposition 4.2 (diagonal bound)**: `κ_p(D_N) ≤ 2√3 / 3`. -/
theorem matrixLpCond_hexScalingDiagMatrix_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    matrixLpCond p (hexScalingDiagMatrix n s) ≤ 2 * Real.sqrt 3 / 3 := by
  rw [hexScalingDiagMatrix_def, ← one_div_cos_pi_div_six]
  exact matrixLpCond_polyScalingDiagMatrix_le p (by positivity) (by linarith [Real.pi_pos]) n s

/-- **Proposition 4.2**: `κ_p(H_N(φ_hex(S))) ≤ (2√3 / 3) κ_p(Z_N(S))` for unisolvent `S`. -/
theorem matrixLpCond_hexCollocationMatrixH_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ)
    {s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)}
    (hs : IsUnit (zernikeCollocationMatrix n s)) :
    matrixLpCond p (hexCollocationMatrixH n (transferredNodes (polyMap (Real.pi / 6)) s)) ≤
      (2 * Real.sqrt 3 / 3) * matrixLpCond p (zernikeCollocationMatrix n s) := by
  rw [hexCollocationMatrixH_def, ← one_div_cos_pi_div_six]
  exact matrixLpCond_polyCollocationMatrixH_le p (by decide : 3 ≤ 6) n hs

theorem isUnit_hexCollocationMatrixH_ocsNodes (n : ℕ) :
    IsUnit (hexCollocationMatrixH n (transferredNodes (polyMap (Real.pi / 6)) (ocsNodes n))) := by
  rw [hexCollocationMatrixH_eq_mul_diag]
  exact (isUnit_zernikeCollocationMatrix_ocsNodes n).mul (isUnit_hexScalingDiagMatrix n _)

theorem matrixLpCond_hexCollocationMatrixH_ocsNodes_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    matrixLpCond p
        (hexCollocationMatrixH n (transferredNodes (polyMap (Real.pi / 6)) (ocsNodes n))) ≤
      (2 * Real.sqrt 3 / 3) * matrixLpCond p (zernikeCollocationMatrix n (ocsNodes n)) :=
  matrixLpCond_hexCollocationMatrixH_le p n (isUnit_zernikeCollocationMatrix_ocsNodes n)

theorem isUnit_hexCollocationMatrixH_carnicerNodes (n : ℕ) {a : ℝ} (ha : 0 < a) :
    IsUnit (hexCollocationMatrixH n
      (transferredNodes (polyMap (Real.pi / 6)) (carnicerNodes n a))) := by
  rw [hexCollocationMatrixH_eq_mul_diag]
  exact (isUnit_zernikeCollocationMatrix_carnicerNodes n ha).mul (isUnit_hexScalingDiagMatrix n _)

theorem matrixLpCond_hexCollocationMatrixH_carnicerNodes_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ)
    {a : ℝ} (ha : 0 < a) :
    matrixLpCond p
        (hexCollocationMatrixH n
          (transferredNodes (polyMap (Real.pi / 6)) (carnicerNodes n a))) ≤
      (2 * Real.sqrt 3 / 3) * matrixLpCond p (zernikeCollocationMatrix n (carnicerNodes n a)) :=
  matrixLpCond_hexCollocationMatrixH_le p n (isUnit_zernikeCollocationMatrix_carnicerNodes n ha)

end PolygonAndHexagonConditioning

/-! ### 4. Elliptical and Annular Collocation Conditioning -/

section EllipseAndAnnulusConditioning

theorem ellipseCollocationMatrixE_eq {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (n : ℕ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    generalCollocationMatrix n (ellipseZernikeE A B) (transferredNodes (ellipseMap A B) s) =
      (1 / Real.sqrt (A * B)) • zernikeCollocationMatrix n s := by
  ext i j; simp [ellipseMapInv_ellipseMap hA hB]

theorem matrixLpCond_ellipseCollocationMatrixE (p : ℝ≥0∞) [Fact (1 ≤ p)] {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (n : ℕ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    matrixLpCond p
        (generalCollocationMatrix n (ellipseZernikeE A B) (transferredNodes (ellipseMap A B) s)) =
      matrixLpCond p (zernikeCollocationMatrix n s) := by
  rw [ellipseCollocationMatrixE_eq hA hB n s,
    matrixLpCond_smul p (one_div_ne_zero (Real.sqrt_pos.mpr (mul_pos hA hB)).ne')]

theorem annulusCollocationMatrixC_eq {a A : ℝ} (ha : 0 ≤ a) (haA : a < A) (n : ℕ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    generalCollocationMatrix n (annulusZernikeC a A) (transferredNodes (annulusMap a A) s) =
      zernikeCollocationMatrix n s := by
  ext i j; simp [annulusMapInv_annulusMap ha haA]

theorem matrixLpCond_annulusCollocationMatrixC (p : ℝ≥0∞) [Fact (1 ≤ p)] {a A : ℝ}
    (ha : 0 ≤ a) (haA : a < A) (n : ℕ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    matrixLpCond p
        (generalCollocationMatrix n (annulusZernikeC a A) (transferredNodes (annulusMap a A) s)) =
      matrixLpCond p (zernikeCollocationMatrix n s) := by
  rw [annulusCollocationMatrixC_eq ha haA n s]

theorem annulusCollocationMatrixO_eq_mul_diag {a A : ℝ} (ha : 0 ≤ a) (haA : a < A) (n : ℕ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    generalCollocationMatrix n (annulusZernikeO a A) (transferredNodes (annulusMap a A) s) =
      zernikeCollocationMatrix n s *
        Matrix.diagonal (fun j ↦ annulusWeight a A (annulusMap a A (s j))) := by
  ext i j; simp [Matrix.mul_diagonal, annulusMapInv_annulusMap ha haA, mul_comm]

private lemma norm_basis0_smul (r : ℝ) :
    ‖(!₂[r, 0] : EuclideanSpace ℝ (Fin 2))‖ = |r| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg r)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs]; simp

theorem annulusWeight_annulusMap_zero {a A : ℝ} (ha : 0 ≤ a) (haA : a < A) :
    annulusWeight a A (annulusMap a A 0) = 0 := by
  have hA : 0 < A := ha.trans_lt haA
  rw [annulusMap_zero, annulusWeight_apply, norm_basis0_smul, abs_of_nonneg ha,
    div_mul_cancel₀ _ hA.ne', sub_self, zero_div, Real.sqrt_zero]

/-- Whenever `s` places a node at `0`, `O_N(φ_ann(S))` has a zero column and is singular. -/
theorem not_isUnit_annulusCollocationMatrixO_of_exists_zero {a A : ℝ} (ha : 0 ≤ a) (haA : a < A)
    (n : ℕ) {s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)} (h0 : ∃ j₀, s j₀ = 0) :
    ¬ IsUnit
      (generalCollocationMatrix n (annulusZernikeO a A) (transferredNodes (annulusMap a A) s)) := by
  obtain ⟨j₀, hj₀⟩ := h0
  rw [annulusCollocationMatrixO_eq_mul_diag ha haA n s, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_mul, Matrix.det_diagonal]
  have hprod : (∏ i : Fin (zernikeCount n), annulusWeight a A (annulusMap a A (s i))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hj₀, annulusWeight_annulusMap_zero ha haA])
  rw [hprod, mul_zero]; exact not_isUnit_zero

theorem exists_ocsNodes_even_eq_zero (m : ℕ) : ∃ j₀, ocsNodes (2 * m) j₀ = 0 := by
  let j_in : Fin (bosNumCircles (2 * m)) := ⟨m, by rw [bosNumCircles_def]; omega⟩
  let ℓ_in : Fin (bosCircleNodeCount (2 * m) j_in) := ⟨0, bosCircleNodeCount_pos j_in.2⟩
  refine ⟨bosNodeIndexEquiv (2 * m) ⟨j_in, ℓ_in⟩, ?_⟩
  rw [ocsNodes_apply, bosNodes_apply]
  have hr0 : ocsRadius (2 * m) j_in = 0 := ocsRadius_even_last m
  ext i; fin_cases i <;> simp [hr0]

theorem not_isUnit_annulusCollocationMatrixO_ocsNodes_even {a A : ℝ} (ha : 0 ≤ a) (haA : a < A)
    (m : ℕ) :
    ¬ IsUnit (generalCollocationMatrix (2 * m) (annulusZernikeO a A)
      (transferredNodes (annulusMap a A) (ocsNodes (2 * m)))) :=
  not_isUnit_annulusCollocationMatrixO_of_exists_zero ha haA (2 * m)
    (exists_ocsNodes_even_eq_zero m)

theorem matrixLpCond_annulusCollocationMatrixO_of_exists_zero (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {a A : ℝ} (ha : 0 ≤ a) (haA : a < A) (n : ℕ)
    {s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)} (h0 : ∃ j₀, s j₀ = 0) :
    matrixLpCond p
        (generalCollocationMatrix n (annulusZernikeO a A) (transferredNodes (annulusMap a A) s)) =
      0 :=
  matrixLpCond_of_not_isUnit p (not_isUnit_annulusCollocationMatrixO_of_exists_zero ha haA n h0)

/-- Perturbed disk node configuration replacing origin nodes `0` by `!₂[ε / (A - a), 0]`. -/
@[expose] noncomputable def perturbedDiskNodes {n : ℕ} (a A ε : ℝ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2) :=
  fun j ↦ if s j = 0 then !₂[ε / (A - a), 0] else s j

theorem perturbedDiskNodes_def {n : ℕ} (a A ε : ℝ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    perturbedDiskNodes a A ε s = fun j ↦ if s j = 0 then !₂[ε / (A - a), 0] else s j := rfl

@[simp, grind =]
theorem perturbedDiskNodes_apply {n : ℕ} (a A ε : ℝ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) (j : Fin (zernikeCount n)) :
    perturbedDiskNodes a A ε s j = if s j = 0 then !₂[ε / (A - a), 0] else s j := rfl

/-- Perturbed annular node configuration replacing `(a, 0)` by `(a + ε, 0)` for `ε > 0`. -/
@[expose] noncomputable def perturbedAnnulusNodes {n : ℕ} (a A ε : ℝ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2) :=
  fun j ↦ if s j = 0 then !₂[a + ε, 0] else annulusMap a A (s j)

theorem perturbedAnnulusNodes_def {n : ℕ} (a A ε : ℝ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    perturbedAnnulusNodes a A ε s =
      fun j ↦ if s j = 0 then !₂[a + ε, 0] else annulusMap a A (s j) := rfl

@[simp, grind =]
theorem perturbedAnnulusNodes_apply {n : ℕ} (a A ε : ℝ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) (j : Fin (zernikeCount n)) :
    perturbedAnnulusNodes a A ε s j =
      if s j = 0 then !₂[a + ε, 0] else annulusMap a A (s j) := rfl

private lemma annulusMap_perturbedDiskNodes {a A ε : ℝ} (haA : a < A) (hε : 0 < ε) (n : ℕ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) (j : Fin (zernikeCount n)) :
    annulusMap a A (perturbedDiskNodes a A ε s j) = perturbedAnnulusNodes a A ε s j := by
  rw [perturbedDiskNodes_apply, perturbedAnnulusNodes_apply]
  split_ifs with h0
  · have hAa : 0 < A - a := sub_pos.mpr haA
    have hr : 0 < ε / (A - a) := div_pos hε hAa
    have hnorm : ‖(!₂[ε / (A - a), 0] : EuclideanSpace ℝ (Fin 2))‖ = ε / (A - a) := by
      rw [norm_basis0_smul, abs_of_pos hr]
    have hne : (!₂[ε / (A - a), 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [hnorm]; exact hr.ne')
    rw [annulusMap_of_ne_zero a A hne, hnorm]
    ext i; fin_cases i <;> simp; field_simp [hAa.ne', hr.ne']
  · rfl

private lemma annulusWeight_pos_of_norm_gt {a A : ℝ} (ha : 0 ≤ a) (haA : a < A)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : a < ‖x‖) : 0 < annulusWeight a A x := by
  have hA : 0 < A := ha.trans_lt haA
  have hx_pos : 0 < ‖x‖ := ha.trans_lt hx
  have hnum : 0 < ‖x‖ - (a / A) * A := by rw [div_mul_cancel₀ _ hA.ne']; linarith
  have h1a : 0 < 1 - a / A := by rw [sub_pos, div_lt_one hA]; exact haA
  rw [annulusWeight_apply]; exact Real.sqrt_pos.mpr (div_pos hnum (by positivity))

private lemma norm_perturbedAnnulusNodes_gt {a A ε : ℝ} (ha : 0 ≤ a) (haA : a < A) (hε : 0 < ε)
    {n : ℕ} (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) (j : Fin (zernikeCount n)) :
    a < ‖perturbedAnnulusNodes a A ε s j‖ := by
  rw [perturbedAnnulusNodes_apply]
  split_ifs with h0
  · rw [norm_basis0_smul, abs_of_pos (by linarith)]; linarith
  · rw [norm_annulusMap ha haA]
    have hnorm : 0 < ‖s j‖ := norm_pos_iff.mpr h0
    have hAa : 0 < A - a := sub_pos.mpr haA
    nlinarith

theorem annulusCollocationMatrixO_perturbed_eq_mul_diag {a A ε : ℝ} (ha : 0 ≤ a) (haA : a < A)
    (hε : 0 < ε) (n : ℕ) (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    generalCollocationMatrix n (annulusZernikeO a A) (perturbedAnnulusNodes a A ε s) =
      zernikeCollocationMatrix n (perturbedDiskNodes a A ε s) *
        Matrix.diagonal (fun j ↦ annulusWeight a A (perturbedAnnulusNodes a A ε s j)) := by
  have htr : perturbedAnnulusNodes a A ε s =
      transferredNodes (annulusMap a A) (perturbedDiskNodes a A ε s) :=
    funext fun j ↦ (annulusMap_perturbedDiskNodes haA hε n s j).symm
  rw [htr, annulusCollocationMatrixO_eq_mul_diag ha haA n (perturbedDiskNodes a A ε s)]
  congr 1

/-- Inner-node perturbation regularization (`0 < ε`): `O_N` on `perturbedAnnulusNodes` is
invertible if and only if `Z_N` on `perturbedDiskNodes` is invertible. -/
theorem isUnit_annulusCollocationMatrixO_perturbed_iff {a A ε : ℝ} (ha : 0 ≤ a) (haA : a < A)
    (hε : 0 < ε) (n : ℕ) (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    IsUnit (generalCollocationMatrix n (annulusZernikeO a A) (perturbedAnnulusNodes a A ε s)) ↔
      IsUnit (zernikeCollocationMatrix n (perturbedDiskNodes a A ε s)) := by
  rw [annulusCollocationMatrixO_perturbed_eq_mul_diag ha haA hε n s]
  have hD : IsUnit
      (Matrix.diagonal (fun j ↦ annulusWeight a A (perturbedAnnulusNodes a A ε s j))) :=
    isUnit_diagonal_of_ne_zero fun j ↦
      (annulusWeight_pos_of_norm_gt ha haA (norm_perturbedAnnulusNodes_gt ha haA hε s j)).ne'
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, IsUnit.mul_iff,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.isUnit_iff_isUnit_det]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hD⟩⟩

/-- For even-order OCS `ocsNodes (2 * m)` (`1 ≤ m`), any inner-node perturbation
`0 < ε < (A - a) * r_{m-1}` yields an invertible annular collocation matrix `O_N`. -/
theorem isUnit_annulusCollocationMatrixO_ocsNodes_even_perturbed {a A ε : ℝ} (ha : 0 ≤ a)
    (haA : a < A) {m : ℕ} (hm : 1 ≤ m) (hε : 0 < ε)
    (hε_lt : ε < (A - a) * ocsRadius (2 * m) ⟨m - 1, by rw [bosNumCircles_def]; omega⟩) :
    IsUnit
      (generalCollocationMatrix (2 * m) (annulusZernikeO a A)
        (perturbedAnnulusNodes a A ε (ocsNodes (2 * m)))) := by
  have hAa : 0 < A - a := sub_pos.mpr haA
  have hr_prev_lt : ocsRadius (2 * m) ⟨m - 1, by rw [bosNumCircles_def]; omega⟩ < 1 :=
    ocsRadius_lt_one (2 * m) _
  have hεA : ε ≤ A - a := by nlinarith
  rw [isUnit_annulusCollocationMatrixO_perturbed_iff ha haA hε]
  let r' : Fin (bosNumCircles (2 * m)) → ℝ := fun j ↦
    if j.1 = m then ε / (A - a) else ocsRadius (2 * m) j
  have hocs := (isBosRadii_iff (2 * m) (ocsRadius (2 * m))).mp (isBosRadii_ocsRadius (2 * m))
  have hpert_eq : perturbedDiskNodes a A ε (ocsNodes (2 * m)) =
      bosNodes (2 * m) r' (fun _ ↦ 0) := by
    ext x i
    obtain ⟨⟨j, ℓ⟩, rfl⟩ := (bosNodeIndexEquiv (2 * m)).surjective x
    rw [perturbedDiskNodes_apply, ocsNodes_apply, bosNodes_apply, bosNodes_apply]
    have hj_lt : j.1 < (2 * m) / 2 + 1 := bosNumCircles_def (2 * m) ▸ j.2
    have hj_le : j.1 ≤ m := by omega
    rcases hj_le.eq_or_lt with hjm | hjlt
    · have hj_eq : j = ⟨m, by rw [bosNumCircles_def]; omega⟩ := Fin.ext hjm
      have hrad0 : ocsRadius (2 * m) j = 0 := hj_eq ▸ ocsRadius_even_last m
      have h0 : (!₂[ocsRadius (2 * m) j * Real.cos (bosCircleAngle (2 * m) j ℓ (fun _ ↦ 0)),
          ocsRadius (2 * m) j * Real.sin (bosCircleAngle (2 * m) j ℓ (fun _ ↦ 0))] :
          EuclideanSpace ℝ (Fin 2)) = 0 := by
        rw [hrad0]; ext k; fin_cases k <;> simp
      have hcnt : ℓ.1 < 2 * (2 * m) + 1 - 4 * j.1 := bosCircleNodeCount_def (2 * m) j.1 ▸ ℓ.2
      have hℓ0 : (ℓ : ℝ) = 0 := by exact_mod_cast (by omega : ℓ.1 = 0)
      rw [ite_eq_left_iff.mpr (fun hne ↦ absurd h0 hne)]
      fin_cases i <;> simp [r', hjm, bosCircleAngle_def, hℓ0]
    · have hj_ne : j.1 ≠ m := by omega
      have hr_pos : 0 < ocsRadius (2 * m) j :=
        hocs.2.2 j (by rw [bosCircleNodeCount_def]; omega)
      have hne0 : (!₂[ocsRadius (2 * m) j * Real.cos (bosCircleAngle (2 * m) j ℓ (fun _ ↦ 0)),
          ocsRadius (2 * m) j * Real.sin (bosCircleAngle (2 * m) j ℓ (fun _ ↦ 0))] :
          EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
        intro h0
        have hnorm := congrArg norm h0
        have hpol : ‖(!₂[ocsRadius (2 * m) j * Real.cos (bosCircleAngle (2 * m) j ℓ (fun _ ↦ 0)),
            ocsRadius (2 * m) j * Real.sin (bosCircleAngle (2 * m) j ℓ (fun _ ↦ 0))] :
            EuclideanSpace ℝ (Fin 2))‖ = ocsRadius (2 * m) j := by
          refine (sq_eq_sq₀ (norm_nonneg _) hr_pos.le).mp ?_
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination ocsRadius (2 * m) j ^ 2 * Real.cos_sq_add_sin_sq _
        rw [hpol, norm_zero] at hnorm; linarith
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne0)]; simp [r', hj_ne]
  rw [hpert_eq]
  refine isUnit_zernikeCollocationMatrix_bosNodes ?_ (fun _ ↦ 0)
  rw [isBosRadii_iff]
  refine ⟨fun j₁ j₂ hj ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_⟩
  · dsimp only [r']
    have hj2_lt : j₂.1 < (2 * m) / 2 + 1 := bosNumCircles_def (2 * m) ▸ j₂.2
    have hj2_le : j₂.1 ≤ m := by omega
    rcases hj2_le.eq_or_lt with hj2m | hj2lt
    · have hj1_ne : j₁.1 ≠ m := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj1_ne),
        ite_eq_left_iff.mpr (fun h ↦ absurd hj2m h), div_lt_iff₀ hAa]
      have hj1_le : j₁.1 ≤ m - 1 := by omega
      have hr_le : ocsRadius (2 * m) ⟨m - 1, by rw [bosNumCircles_def]; omega⟩ ≤
          ocsRadius (2 * m) j₁ := by
        rcases hj1_le.eq_or_lt with h1 | h1
        · exact (congrArg (ocsRadius (2 * m)) (Fin.ext h1)).ge
        · exact (hocs.1 (Fin.mk_lt_mk.mpr h1)).le
      nlinarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      exact hocs.1 hj
  · dsimp only [r']; split_ifs
    · exact ⟨(div_pos hε hAa).le, (div_le_one hAa).mpr hεA⟩
    · exact hocs.2.1 j
  · dsimp only [r']; split_ifs
    · exact div_pos hε hAa
    · exact hocs.2.2 j hj

/-- For `0 < a < A`, `annulusWeight a A !₂[a + ε, 0] → 0` as `ε → 0⁺`. -/
theorem tendsto_annulusWeight_inner_perturbation {a A : ℝ} (ha : 0 < a) (haA : a < A) :
    Tendsto (fun ε ↦ annulusWeight a A !₂[a + ε, 0]) (𝓝[>] 0) (𝓝 0) := by
  have hA : 0 < A := ha.trans haA
  have hAa : A - a ≠ 0 := sub_ne_zero.mpr haA.ne'
  have hden_ne : (a + 0) * (A - a) ^ 2 ≠ 0 := by positivity
  have hcont : ContinuousAt (fun ε : ℝ ↦ Real.sqrt (ε / ((a + ε) * (A - a) ^ 2))) 0 :=
    (continuousAt_id.div ((continuousAt_const.add continuousAt_id).mul continuousAt_const)
      hden_ne).sqrt
  have hev : (fun ε ↦ annulusWeight a A !₂[a + ε, 0]) =ᶠ[𝓝[>] 0]
      fun ε ↦ Real.sqrt (ε / ((a + ε) * (A - a) ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [annulusWeight_apply, norm_basis0_smul, abs_of_pos (by linarith)]
    congr 1; field_simp [hA.ne', hAa, (by linarith : a + ε ≠ 0)]; ring
  rw [tendsto_congr' hev]
  simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma opNorm_matrixToPiLpCLM_le_of_entry_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*}
    [Fintype ι] (M : Matrix ι ι ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hM : ∀ i j, |M i j| ≤ δ) :
    ‖matrixToPiLpCLM p M‖ ≤ (Fintype.card ι : ℝ) ^ 2 * δ := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  let f : ι → PiLp p (fun _ : ι ↦ ℝ) := fun i ↦ PiLp.single p i (matrixToPiLpCLM p M x i)
  have hsum_eq : matrixToPiLpCLM p M x = ∑ i : ι, f i := by ext j; simp [f, Finset.sum_apply]
  have hcoord : ∀ i, ‖matrixToPiLpCLM p M x i‖ ≤ (Fintype.card ι : ℝ) * δ * ‖x‖ := fun i ↦ by
    rw [matrixToPiLpCLM_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs]
    calc |∑ j : ι, M i j * WithLp.ofLp x j|
        ≤ ∑ j : ι, |M i j * WithLp.ofLp x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : ι, δ * ‖x‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul (hM i j) (PiLp.norm_apply_le x j) (abs_nonneg _) hδ
      _ = (Fintype.card ι : ℝ) * δ * ‖x‖ := by simp [mul_assoc]
  have htri : ‖∑ i : ι, f i‖ ≤ ∑ i : ι, ‖f i‖ := norm_sum_le Finset.univ f
  have hsingle : (∑ i : ι, ‖f i‖) = ∑ i : ι, ‖matrixToPiLpCLM p M x i‖ := by
    simp [f, PiLp.norm_single]
  calc ‖matrixToPiLpCLM p M x‖ = ‖∑ i : ι, f i‖ := by rw [← hsum_eq]
    _ ≤ ∑ i : ι, ‖f i‖ := htri
    _ = ∑ i : ι, ‖matrixToPiLpCLM p M x i‖ := hsingle
    _ ≤ ∑ _i : ι, (Fintype.card ι : ℝ) * δ * ‖x‖ := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (Fintype.card ι : ℝ) ^ 2 * δ * ‖x‖ := by simp [sq]; ring

/-- As `ε → 0⁺`, `κ_p` of the inner-node regularized annular collocation matrix `O_N` diverges
to `+∞` when `0 < a < A`, `s j₀ = 0`, `s j₁ ≠ 0`, and `IsUnit (Z_N(s))`. -/
theorem tendsto_matrixLpCond_annulusCollocationMatrixO_inner_perturbation
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {a A : ℝ} (ha : 0 < a) (haA : a < A) (n : ℕ)
    {s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)}
    {j₀ j₁ : Fin (zernikeCount n)} (hj₀ : s j₀ = 0) (hj₁ : s j₁ ≠ 0)
    (hZ0 : IsUnit (zernikeCollocationMatrix n s)) :
    Tendsto
      (fun ε ↦
        matrixLpCond p
          (generalCollocationMatrix n (annulusZernikeO a A) (perturbedAnnulusNodes a A ε s)))
      (𝓝[>] 0) atTop := by
  have hAa : 0 < A - a := sub_pos.mpr haA
  set c₁ : ℝ := annulusWeight a A (annulusMap a A (s j₁))
  have hc₁ : 0 < c₁ := by
    refine annulusWeight_pos_of_norm_gt ha.le haA ?_
    rw [norm_annulusMap ha.le haA]
    have hnorm : 0 < ‖s j₁‖ := norm_pos_iff.mpr hj₁; nlinarith
  have hdiag_top : Tendsto
      (fun ε ↦ matrixLpCond p
        (Matrix.diagonal (fun j ↦ annulusWeight a A (perturbedAnnulusNodes a A ε s j))))
      (𝓝[>] 0) atTop := by
    have hdiv_top : Tendsto (fun ε ↦ c₁ / annulusWeight a A !₂[a + ε, 0]) (𝓝[>] 0) atTop := by
      refine Tendsto.const_mul_atTop hc₁ (tendsto_inv_nhdsGT_zero.comp ?_)
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_annulusWeight_inner_perturbation ha haA, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact annulusWeight_pos_of_norm_gt ha.le haA
        (by rw [norm_basis0_smul, abs_of_pos (by linarith)]; linarith)
    refine tendsto_atTop_mono' _ ?_ hdiv_top
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    set d : Fin (zernikeCount n) → ℝ :=
      fun j ↦ annulusWeight a A (perturbedAnnulusNodes a A ε s j)
    have hd_pos : ∀ j, 0 < d j := fun j ↦
      annulusWeight_pos_of_norm_gt ha.le haA (norm_perturbedAnnulusNodes_gt ha.le haA hε s j)
    rw [matrixLpCond_eq_mul_inv p (isUnit_diagonal_of_ne_zero fun j ↦ (hd_pos j).ne'),
      inv_diagonal_of_ne_zero fun j ↦ (hd_pos j).ne',
      opNorm_matrixToPiLpCLM_diagonal_eq, opNorm_matrixToPiLpCLM_diagonal_eq]
    have hc₁_le : c₁ ≤ Finset.sup' Finset.univ Finset.univ_nonempty (fun j ↦ |d j|) := by
      have hd1 : |d j₁| = c₁ := by
        rw [abs_of_pos (hd_pos j₁)]; simp [d, perturbedAnnulusNodes_apply, hj₁, c₁]
      rw [← hd1]; exact Finset.le_sup' (fun j ↦ |d j|) (Finset.mem_univ j₁)
    have hinv0_le : (annulusWeight a A !₂[a + ε, 0])⁻¹ ≤
        Finset.sup' Finset.univ Finset.univ_nonempty (fun j ↦ |(d j)⁻¹|) := by
      have hd0 : |(d j₀)⁻¹| = (annulusWeight a A !₂[a + ε, 0])⁻¹ := by
        rw [abs_of_pos (inv_pos.mpr (hd_pos j₀))]; simp [d, perturbedAnnulusNodes_apply, hj₀]
      rw [← hd0]; exact Finset.le_sup' (fun j ↦ |(d j)⁻¹|) (Finset.mem_univ j₀)
    have hw_nn : 0 ≤ (annulusWeight a A !₂[a + ε, 0])⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    calc c₁ / annulusWeight a A !₂[a + ε, 0]
        = c₁ * (annulusWeight a A !₂[a + ε, 0])⁻¹ := div_eq_mul_inv _ _
      _ ≤ Finset.sup' Finset.univ Finset.univ_nonempty (fun j ↦ |d j|) *
            Finset.sup' Finset.univ Finset.univ_nonempty (fun j ↦ |(d j)⁻¹|) :=
          mul_le_mul hc₁_le hinv0_le hw_nn (le_trans hc₁.le hc₁_le)
  set Z0 := zernikeCollocationMatrix n s
  set N : ℝ := (zernikeCount n : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (zernikeCount_pos n)
  set C0 : ℝ := ‖matrixToPiLpCLM p Z0⁻¹‖
  set δ : ℝ := 1 / (2 * N ^ 2 * (C0 + 1))
  have hδ_pos : 0 < δ := by positivity
  have hZ_cont : ∀ i j : Fin (zernikeCount n),
      ContinuousAt (fun ε : ℝ ↦ zernikeCollocationMatrix n (perturbedDiskNodes a A ε s) i j) 0 := by
    intro i j; simp only [zernikeCollocationMatrix_apply, perturbedDiskNodes_apply]
    split_ifs with h0
    · have hvec : Continuous (fun ε : ℝ ↦ (!₂[ε / (A - a), 0] : EuclideanSpace ℝ (Fin 2))) := by
        rw [show (fun ε : ℝ ↦ (!₂[ε / (A - a), 0] : EuclideanSpace ℝ (Fin 2))) =
          fun ε ↦ (ε / (A - a)) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) by
          ext ε k; fin_cases k <;> simp]
        fun_prop
      exact (continuous_zernikeDiskSingle i.1).continuousAt.comp hvec.continuousAt
    · exact continuousAt_const
  have hZ_zero : ∀ i j : Fin (zernikeCount n),
      zernikeCollocationMatrix n (perturbedDiskNodes a A 0 s) i j = Z0 i j := by
    intro i j; simp only [zernikeCollocationMatrix_apply, perturbedDiskNodes_apply, Z0]
    split_ifs with h0
    · rw [h0, zero_div]; congr 1; ext k; fin_cases k <;> simp
    · rfl
  have hev_entry : ∀ᶠ ε in 𝓝[>] 0, ∀ i j : Fin (zernikeCount n),
      |zernikeCollocationMatrix n (perturbedDiskNodes a A ε s) i j - Z0 i j| ≤ δ := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    have hlim : Tendsto
        (fun ε : ℝ ↦ zernikeCollocationMatrix n (perturbedDiskNodes a A ε s) i j)
        (𝓝[>] 0) (𝓝 (Z0 i j)) := by
      rw [← hZ_zero i j]; exact (hZ_cont i j).tendsto.mono_left nhdsWithin_le_nhds
    exact (Metric.tendsto_nhds.mp hlim δ hδ_pos).mono fun ε hε ↦ by
      rw [Real.dist_eq] at hε; exact hε.le
  set K : ℝ := (‖matrixToPiLpCLM p Z0‖ + 1) * (2 * C0)
  have hK_pos : 0 < K := by
    have h1 : 1 ≤ matrixLpCond p Z0 := one_le_matrixLpCond p hZ0
    rw [matrixLpCond_eq_mul_inv p hZ0] at h1
    have hC0_pos : 0 < C0 := by
      by_contra hle; push Not at hle
      have h0 : C0 = 0 := le_antisymm hle (norm_nonneg _)
      dsimp only [C0] at h0; rw [h0, mul_zero] at h1; linarith
    positivity
  have hZ_ub : ∀ᶠ ε in 𝓝[>] 0,
      IsUnit (zernikeCollocationMatrix n (perturbedDiskNodes a A ε s)) ∧
        matrixLpCond p (zernikeCollocationMatrix n (perturbedDiskNodes a A ε s)) ≤ K := by
    filter_upwards [hev_entry] with ε hε
    obtain ⟨Zε, hZε_eq⟩ : ∃ M, zernikeCollocationMatrix n (perturbedDiskNodes a A ε s) = M :=
      ⟨_, rfl⟩
    rw [hZε_eq] at hε ⊢
    have hdiff_norm : ‖matrixToPiLpCLM p (Zε - Z0)‖ ≤ 1 / (2 * (C0 + 1)) := by
      have h1 := opNorm_matrixToPiLpCLM_le_of_entry_le p (Zε - Z0) hδ_pos.le hε
      have hcard : (Fintype.card (Fin (zernikeCount n)) : ℝ) = N := by simp [N]
      rw [hcard] at h1
      have hNδ : N ^ 2 * δ = 1 / (2 * (C0 + 1)) := by dsimp only [δ]; field_simp [hN_pos.ne']
      linarith
    have hC0_nn : 0 ≤ C0 := norm_nonneg _
    have hdiff_le_one : ‖matrixToPiLpCLM p (Zε - Z0)‖ ≤ 1 := by
      have h2 : (1 : ℝ) / (2 * (C0 + 1)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have hZε_norm : ‖matrixToPiLpCLM p Zε‖ ≤ ‖matrixToPiLpCLM p Z0‖ + 1 := by
      have hdecomp : matrixToPiLpCLM p Zε =
          matrixToPiLpCLM p Z0 + matrixToPiLpCLM p (Zε - Z0) := by
        ext x i; simp [Matrix.sub_mulVec]
      rw [hdecomp]; linarith [norm_add_le (matrixToPiLpCLM p Z0) (matrixToPiLpCLM p (Zε - Z0))]
    have hlow_vec : ∀ x : PiLp p (fun _ : Fin (zernikeCount n) ↦ ℝ),
        ‖x‖ ≤ (2 * C0) * ‖matrixToPiLpCLM p Zε x‖ := by
      intro x
      have hZ0x : matrixToPiLpCLM p Z0 x =
          matrixToPiLpCLM p Zε x - matrixToPiLpCLM p (Zε - Z0) x := by
        ext i; simp [Matrix.sub_mulVec]
      have hx_eq : matrixToPiLpCLM p Z0⁻¹ (matrixToPiLpCLM p Z0 x) = x := by
        change (matrixToPiLpCLM p Z0⁻¹ * matrixToPiLpCLM p Z0) x = x
        rw [← matrixToPiLpCLM_mul, matrix_inv_mul_of_isUnit hZ0, matrixToPiLpCLM_one]; simp
      have hstep1 : ‖x‖ ≤ C0 * ‖matrixToPiLpCLM p Z0 x‖ := by
        have hle := ContinuousLinearMap.le_opNorm (matrixToPiLpCLM p Z0⁻¹) (matrixToPiLpCLM p Z0 x)
        rwa [hx_eq] at hle
      have hstep2 : ‖matrixToPiLpCLM p Z0 x‖ ≤
          ‖matrixToPiLpCLM p Zε x‖ + ‖matrixToPiLpCLM p (Zε - Z0)‖ * ‖x‖ := by
        rw [hZ0x]
        linarith [norm_sub_le (matrixToPiLpCLM p Zε x) (matrixToPiLpCLM p (Zε - Z0) x),
          ContinuousLinearMap.le_opNorm (matrixToPiLpCLM p (Zε - Z0)) x]
      have hC0_mul : C0 * ‖matrixToPiLpCLM p (Zε - Z0)‖ ≤ 1 / 2 := by
        have h1 : C0 * ‖matrixToPiLpCLM p (Zε - Z0)‖ ≤ C0 * (1 / (2 * (C0 + 1))) :=
          mul_le_mul_of_nonneg_left hdiff_norm hC0_nn
        have h2 : C0 * (1 / (2 * (C0 + 1))) ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]; linarith
        linarith
      nlinarith [norm_nonneg x, norm_nonneg (matrixToPiLpCLM p Zε x)]
    have huZε : IsUnit Zε := by
      rw [← Matrix.mulVec_injective_iff_isUnit]
      intro v₁ v₂ hv
      have hv0 : matrixToPiLpCLM p Zε (WithLp.toLp p (v₁ - v₂)) = 0 := by
        ext i; simpa [Matrix.mulVec_sub] using sub_eq_zero.mpr (congrFun hv i)
      have hle := hlow_vec (WithLp.toLp p (v₁ - v₂))
      rw [hv0, norm_zero, mul_zero] at hle
      exact sub_eq_zero.mp (WithLp.toLp_injective (p := p) (norm_le_zero_iff.mp hle))
    refine ⟨huZε, ?_⟩
    rw [matrixLpCond_eq_mul_inv p huZε]
    have hZε_inv_norm : ‖matrixToPiLpCLM p Zε⁻¹‖ ≤ 2 * C0 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
      have hy : matrixToPiLpCLM p Zε (matrixToPiLpCLM p Zε⁻¹ y) = y := by
        change (matrixToPiLpCLM p Zε * matrixToPiLpCLM p Zε⁻¹) y = y
        rw [← matrixToPiLpCLM_mul, matrix_mul_inv_of_isUnit huZε, matrixToPiLpCLM_one]; simp
      have h := hlow_vec (matrixToPiLpCLM p Zε⁻¹ y)
      rwa [hy] at h
    exact mul_le_mul hZε_norm hZε_inv_norm (norm_nonneg _) (by positivity)
  have hfinal : Tendsto
      (fun ε ↦ (1 / K) * matrixLpCond p
        (Matrix.diagonal (fun j ↦ annulusWeight a A (perturbedAnnulusNodes a A ε s j))))
      (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop (one_div_pos.mpr hK_pos) hdiag_top
  refine tendsto_atTop_mono' _ ?_ hfinal
  filter_upwards [self_mem_nhdsWithin, hZ_ub] with ε (hε : 0 < ε) ⟨huZε, hcondZε⟩
  set Zε := zernikeCollocationMatrix n (perturbedDiskNodes a A ε s)
  set Dε := Matrix.diagonal (fun j ↦ annulusWeight a A (perturbedAnnulusNodes a A ε s j))
  have huDε : IsUnit Dε := isUnit_diagonal_of_ne_zero fun j ↦
    (annulusWeight_pos_of_norm_gt ha.le haA (norm_perturbedAnnulusNodes_gt ha.le haA hε s j)).ne'
  have hD_eq : Dε = Zε⁻¹ * (Zε * Dε) := by
    rw [← Matrix.mul_assoc, matrix_inv_mul_of_isUnit huZε, Matrix.one_mul]
  have hcond_inv : matrixLpCond p Zε⁻¹ = matrixLpCond p Zε := by
    rw [matrixLpCond_eq_mul_inv p (isUnit_inv_of_isUnit huZε), matrixLpCond_eq_mul_inv p huZε,
      Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det Zε).mp huZε), mul_comm]
  have hsub := matrixLpCond_mul_le p (isUnit_inv_of_isUnit huZε) (huZε.mul huDε)
  rw [← hD_eq, hcond_inv] at hsub
  rw [annulusCollocationMatrixO_perturbed_eq_mul_diag ha.le haA hε n s]
  calc (1 / K) * matrixLpCond p Dε
      ≤ (1 / K) * (matrixLpCond p Zε * matrixLpCond p (Zε * Dε)) :=
        mul_le_mul_of_nonneg_left hsub (one_div_nonneg.mpr hK_pos.le)
    _ ≤ (1 / K) * (K * matrixLpCond p (Zε * Dε)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcondZε (matrixLpCond_nonneg p _))
          (one_div_nonneg.mpr hK_pos.le)
    _ = matrixLpCond p (Zε * Dε) := by field_simp [hK_pos.ne']

/-- When `a → A⁻`, the annular weight `q(φ_ann(u))` diverges to `+∞` for `0 < ‖u‖`. -/
theorem tendsto_annulusWeight_nhdsLT {A : ℝ} (hA : 0 < A)
    {u : EuclideanSpace ℝ (Fin 2)} (hu0 : 0 < ‖u‖) :
    Tendsto (fun a ↦ annulusWeight a A (annulusMap a A u)) (𝓝[<] A) atTop := by
  have hev : (fun a ↦ annulusWeight a A (annulusMap a A u)) =ᶠ[𝓝[<] A]
      fun a ↦ Real.sqrt (‖u‖ / ((a + (A - a) * ‖u‖) * (A - a))) := by
    filter_upwards [Ioo_mem_nhdsLT hA] with a ⟨ha0, haA⟩
    rw [annulusWeight_apply, norm_annulusMap ha0.le haA u]
    have hAa : A - a ≠ 0 := sub_ne_zero.mpr haA.ne'
    have hden_ne : a + (A - a) * ‖u‖ ≠ 0 := by
      have : 0 < (A - a) * ‖u‖ := mul_pos (sub_pos.mpr haA) hu0; linarith
    congr 1; field_simp [hA.ne', hAa, hden_ne]; ring
  rw [tendsto_congr' hev]
  have hden_tendsto : Tendsto (fun a ↦ (a + (A - a) * ‖u‖) * (A - a)) (𝓝[<] A) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous fun a : ℝ ↦ (a + (A - a) * ‖u‖) * (A - a) := by fun_prop
      have h0 : (A + (A - A) * ‖u‖) * (A - A) = 0 := by ring
      rw [← h0]; exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hA] with a ⟨ha0, haA⟩
      have hAa : 0 < A - a := sub_pos.mpr haA
      exact mul_pos (by positivity) hAa
  have hquot_top : Tendsto (fun a ↦ ‖u‖ / ((a + (A - a) * ‖u‖) * (A - a))) (𝓝[<] A) atTop :=
    Tendsto.const_mul_atTop hu0 (tendsto_inv_nhdsGT_zero.comp hden_tendsto)
  rw [tendsto_atTop] at hquot_top ⊢
  intro b
  filter_upwards [hquot_top (max b 0 ^ 2)] with a ha
  have hnonneg : 0 ≤ max b 0 := le_max_right b 0
  calc b ≤ max b 0 := le_max_left b 0
    _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq hnonneg).symm
    _ ≤ Real.sqrt (‖u‖ / ((a + (A - a) * ‖u‖) * (A - a))) := Real.sqrt_le_sqrt ha

end EllipseAndAnnulusConditioning

end Papers.arxiv_2504_04442
