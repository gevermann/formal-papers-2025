module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Updike, Nicholas Bohlsen, Hong Qin,
   Nathaniel Fisch, "On Minimizing Phase Space Energies", arXiv:2503.07965 (v1),
   https://arxiv.org/abs/2503.07965v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Foundations for Phase Space Energy Minimization

This module formalizes the foundational setup of Section 1 and Section 2 of Updike, Bohlsen, Qin,
and Fisch (`arXiv:2503.07965v1`, *On Minimizing Phase Space Energies*).

## Main declarations

* `Papers.arxiv_2503_07965.PhaseSpace`: standard `2n`-dimensional canonical phase space
  `Fin n ⊕ Fin n → ℝ`.
* `Papers.arxiv_2503_07965.QuadraticPotential` and
  `Papers.arxiv_2503_07965.CenteredQuadraticPotential`: general and centered quadratic reference
  energy functions `ℰ(z) = a + b · z + zᵀ V z = V₀ + (z - d)ᵀ V (z - d)`.
* `Papers.arxiv_2503_07965.distributionEnergy`,
  `Papers.arxiv_2503_07965.linearGromovEnergy`, and
  `Papers.arxiv_2503_07965.linearGardnerEnergy`: phase-space energy functional and infima over
  affine symplectic (`Sp(2n)`) and area-preserving (`SL(2n)`) transformations.
* `Papers.arxiv_2503_07965.particleNumber`, `Papers.arxiv_2503_07965.centerOfMass`, and
  `Papers.arxiv_2503_07965.covarianceMatrix`: zeroth, first, and centered second moments of a
  phase-space distribution, together with `posDef_covarianceMatrix`.
* `Papers.arxiv_2503_07965.integral_quadForm_comp_eq_trace` and
  `Papers.arxiv_2503_07965.iInf_translate_distributionEnergy`: reduction of the translation
  infimum to the trace objective `V₀ N + tr(V A H Aᵀ)`.

## Source correspondence

* Section 1 (`2nd_draft.tex`, lines 101–107): `distributionEnergy`, `linearGromovEnergy`
  (Eq. `\ref{Esp}`), `linearGardnerEnergy`, and `linearGardnerEnergy_le_linearGromovEnergy`.
* Section 2 (`2nd_draft.tex`, lines 110–130): `QuadraticPotential`, `CenteredQuadraticPotential`,
  `particleNumber`, `centerOfMass`, `covarianceMatrix`, `posDef_covarianceMatrix`,
  `iInf_translate_distributionEnergy` (Eq. `\ref{affine}`), and
  `integral_quadForm_comp_eq_trace`.

## Formalization Notes

None.
-/

public section

open Matrix MeasureTheory
open scoped Matrix.SpecialLinearGroup

namespace Papers.arxiv_2503_07965

/-- Standard `2n`-dimensional canonical phase space `ℝ^{2n}` indexed by `(q, p) : Fin n ⊕ Fin n`. -/
abbrev PhaseSpace (n : ℕ) := Fin n ⊕ Fin n → ℝ

/-- General quadratic reference potential `ℰ(z) = a + b · z + zᵀ V z` on `PhaseSpace n`. -/
@[ext]
structure QuadraticPotential (n : ℕ) where
  /-- Constant term `a`. -/
  a : ℝ
  /-- Linear coefficient vector `b`. -/
  b : PhaseSpace n
  /-- Quadratic form matrix `V`. -/
  V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ
  /-- Symmetry of `V`. -/
  V_symm : V.IsSymm

/-- Centered quadratic reference potential `ℰ(z) = V₀ + (z - d)ᵀ V (z - d)` on `PhaseSpace n`. -/
@[ext]
structure CenteredQuadraticPotential (n : ℕ) where
  /-- Minimum potential value `V₀`. -/
  V₀ : ℝ
  /-- Potential center `d`. -/
  d : PhaseSpace n
  /-- Symmetric curvature matrix `V`. -/
  V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ
  /-- Symmetry of `V`. -/
  V_symm : V.IsSymm

/-- Evaluation of a general quadratic potential `ℰ(z) = a + b · z + zᵀ V z`. -/
def QuadraticPotential.eval {n : ℕ} (P : QuadraticPotential n) (z : PhaseSpace n) : ℝ :=
  P.a + dotProduct P.b z + dotProduct z (P.V *ᵥ z)

/-- Evaluation of a centered quadratic potential `ℰ(z) = V₀ + (z - d)ᵀ V (z - d)`. -/
def CenteredQuadraticPotential.eval {n : ℕ} (P : CenteredQuadraticPotential n)
    (z : PhaseSpace n) : ℝ :=
  P.V₀ + dotProduct (z - P.d) (P.V *ᵥ (z - P.d))

lemma QuadraticPotential.eval_def {n : ℕ} (P : QuadraticPotential n) :
    P.eval = fun z ↦ P.a + dotProduct P.b z + dotProduct z (P.V *ᵥ z) := by rfl

@[simp]
lemma QuadraticPotential.eval_apply {n : ℕ} (P : QuadraticPotential n) (z : PhaseSpace n) :
    P.eval z = P.a + dotProduct P.b z + dotProduct z (P.V *ᵥ z) := by rfl

lemma CenteredQuadraticPotential.eval_def {n : ℕ} (P : CenteredQuadraticPotential n) :
    P.eval = fun z ↦ P.V₀ + dotProduct (z - P.d) (P.V *ᵥ (z - P.d)) := by rfl

@[simp]
lemma CenteredQuadraticPotential.eval_apply {n : ℕ} (P : CenteredQuadraticPotential n)
    (z : PhaseSpace n) :
    P.eval z = P.V₀ + dotProduct (z - P.d) (P.V *ᵥ (z - P.d)) := by rfl

/-- Completing the square for a symmetric positive-definite quadratic potential `P`. -/
noncomputable def QuadraticPotential.toCentered {n : ℕ} (P : QuadraticPotential n) :
    CenteredQuadraticPotential n where
  V₀ := P.a - dotProduct (-((2⁻¹ : ℝ) • (P.V⁻¹ *ᵥ P.b)))
    (P.V *ᵥ (-((2⁻¹ : ℝ) • (P.V⁻¹ *ᵥ P.b))))
  d := -((2⁻¹ : ℝ) • (P.V⁻¹ *ᵥ P.b))
  V := P.V
  V_symm := P.V_symm

@[simp]
lemma QuadraticPotential.toCentered_V {n : ℕ} (P : QuadraticPotential n) :
    P.toCentered.V = P.V := by rfl

@[simp]
lemma QuadraticPotential.toCentered_d {n : ℕ} (P : QuadraticPotential n) :
    P.toCentered.d = -((2⁻¹ : ℝ) • (P.V⁻¹ *ᵥ P.b)) := by rfl

lemma QuadraticPotential.toCentered_V₀ {n : ℕ} (P : QuadraticPotential n) :
    P.toCentered.V₀ = P.a - dotProduct (-((2⁻¹ : ℝ) • (P.V⁻¹ *ᵥ P.b)))
      (P.V *ᵥ (-((2⁻¹ : ℝ) • (P.V⁻¹ *ᵥ P.b)))) := by rfl

/-- Completing the square reproduces `P.eval` identically when `P.V` is positive definite. -/
theorem QuadraticPotential.toCentered_eval {n : ℕ} (P : QuadraticPotential n) (hV : P.V.PosDef)
    (z : PhaseSpace n) :
    P.toCentered.eval z = P.eval z := by
  have hunit : IsUnit P.V.det := isUnit_iff_ne_zero.mpr hV.det_pos.ne'
  let w : PhaseSpace n := (2⁻¹ : ℝ) • (P.V⁻¹ *ᵥ P.b)
  have hVw : P.V *ᵥ w = (2⁻¹ : ℝ) • P.b := by
    dsimp [w]
    rw [mulVec_smul, mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, one_mulVec]
  have hsymm : ∀ u v : PhaseSpace n, dotProduct u (P.V *ᵥ v) = dotProduct v (P.V *ᵥ u) := by
    intro u v
    rw [dotProduct_mulVec, ← dotProduct_comm, ← mulVec_transpose, P.V_symm.eq]
  have h1 : dotProduct w (P.V *ᵥ z) = 2⁻¹ * dotProduct P.b z := by
    rw [hsymm w z, hVw, dotProduct_smul, dotProduct_comm, smul_eq_mul]
  have h2 : dotProduct z (P.V *ᵥ w) = 2⁻¹ * dotProduct P.b z := by
    rw [hVw, dotProduct_smul, dotProduct_comm, smul_eq_mul]
  have hsub : z - -w = z + w := sub_neg_eq_add z w
  rw [CenteredQuadraticPotential.eval_apply, QuadraticPotential.eval_apply,
    QuadraticPotential.toCentered_d, QuadraticPotential.toCentered_V,
    QuadraticPotential.toCentered_V₀]
  change P.a - dotProduct (-w) (P.V *ᵥ (-w)) + dotProduct (z - -w) (P.V *ᵥ (z - -w)) =
    P.a + dotProduct P.b z + dotProduct z (P.V *ᵥ z)
  rw [hsub, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg,
    mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, h1, h2]
  linarith

/-- Total potential energy `E[f] = ∫ ℰ(z) f(z) dz` of a phase-space distribution `f`. -/
noncomputable def distributionEnergy {n : ℕ} (ℰ f : PhaseSpace n → ℝ) : ℝ :=
  ∫ z, ℰ z * f z

lemma distributionEnergy_def {n : ℕ} (ℰ f : PhaseSpace n → ℝ) :
    distributionEnergy ℰ f = ∫ z, ℰ z * f z := by rfl

/-- Pushforward distribution `z ↦ f₀(A⁻¹ z + b)` under an affine phase-space map. -/
noncomputable def linearTransformDist {n : ℕ}
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (b : PhaseSpace n)
    (f₀ : PhaseSpace n → ℝ) (z : PhaseSpace n) : ℝ :=
  f₀ (A⁻¹ *ᵥ z + b)

lemma linearTransformDist_def {n : ℕ}
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (b : PhaseSpace n)
    (f₀ : PhaseSpace n → ℝ) :
    linearTransformDist A b f₀ = fun z ↦ f₀ (A⁻¹ *ᵥ z + b) := by rfl

@[simp]
lemma linearTransformDist_apply {n : ℕ}
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (b : PhaseSpace n)
    (f₀ : PhaseSpace n → ℝ) (z : PhaseSpace n) :
    linearTransformDist A b f₀ z = f₀ (A⁻¹ *ᵥ z + b) := by rfl

/-- Linear Gromov energy `E_{Sp(2n)} = inf_{A ∈ Sp(2n), b ∈ ℝ^{2n}} E[f₀(A⁻¹ · + b)]`. -/
noncomputable def linearGromovEnergy {n : ℕ} (ℰ f₀ : PhaseSpace n → ℝ) : ℝ :=
  ⨅ (A : Matrix.symplecticGroup (Fin n) ℝ) (b : PhaseSpace n),
    distributionEnergy ℰ (linearTransformDist (A : Matrix _ _ ℝ) b f₀)

lemma linearGromovEnergy_def {n : ℕ} (ℰ f₀ : PhaseSpace n → ℝ) :
    linearGromovEnergy ℰ f₀ =
      ⨅ (A : Matrix.symplecticGroup (Fin n) ℝ) (b : PhaseSpace n),
        distributionEnergy ℰ (linearTransformDist (A : Matrix _ _ ℝ) b f₀) := by rfl

/-- Linear Gardner energy `E_{SL(2n)} = inf_{A ∈ SL(2n), b ∈ ℝ^{2n}} E[f₀(A⁻¹ · + b)]`. -/
noncomputable def linearGardnerEnergy {n : ℕ} (ℰ f₀ : PhaseSpace n → ℝ) : ℝ :=
  ⨅ (A : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ) (b : PhaseSpace n),
    distributionEnergy ℰ (linearTransformDist (A : Matrix _ _ ℝ) b f₀)

lemma linearGardnerEnergy_def {n : ℕ} (ℰ f₀ : PhaseSpace n → ℝ) :
    linearGardnerEnergy ℰ f₀ =
      ⨅ (A : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ) (b : PhaseSpace n),
        distributionEnergy ℰ (linearTransformDist (A : Matrix _ _ ℝ) b f₀) := by rfl

/-- Every symplectic matrix lies in `SL(2n)` since `det A = 1`. -/
def symplecticToSL {n : ℕ} (A : Matrix.symplecticGroup (Fin n) ℝ) :
    Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ :=
  ⟨(A : Matrix _ _ ℝ), SymplecticGroup.det_eq_one A.2⟩

@[simp]
lemma coe_symplecticToSL {n : ℕ} (A : Matrix.symplecticGroup (Fin n) ℝ) :
    ((symplecticToSL A : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) = (A : Matrix _ _ ℝ) := by rfl

/-- Since `Sp(2n) ⊆ SL(2n)`, the linear Gardner energy never exceeds the linear Gromov energy
whenever the `SL(2n)` energy family is bounded below. -/
theorem linearGardnerEnergy_le_linearGromovEnergy {n : ℕ} (ℰ f₀ : PhaseSpace n → ℝ)
    (hbdd : BddBelow (Set.range fun p :
      Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ × PhaseSpace n ↦
      distributionEnergy ℰ (linearTransformDist (p.1 : Matrix _ _ ℝ) p.2 f₀))) :
    linearGardnerEnergy ℰ f₀ ≤ linearGromovEnergy ℰ f₀ := by
  obtain ⟨m, hm⟩ := hbdd
  have houter : BddBelow (Set.range fun A : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ ↦
      ⨅ b : PhaseSpace n, distributionEnergy ℰ (linearTransformDist (A : Matrix _ _ ℝ) b f₀)) :=
    ⟨m, by
      rintro _ ⟨A, rfl⟩
      exact le_ciInf fun b ↦ hm ⟨(A, b), rfl⟩⟩
  rw [linearGardnerEnergy_def, linearGromovEnergy_def]
  refine le_ciInf fun A ↦ le_ciInf fun b ↦ ?_
  have hinner : BddBelow (Set.range fun q : PhaseSpace n ↦
      distributionEnergy ℰ (linearTransformDist ((symplecticToSL A :
        Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ) : Matrix _ _ ℝ) q f₀)) :=
    ⟨m, by
      rintro _ ⟨q, rfl⟩
      exact hm ⟨(symplecticToSL A, q), rfl⟩⟩
  exact (ciInf_le houter (symplecticToSL A)).trans (ciInf_le hinner b)

/-- Total particle number `N = ∫ f₀(z) dz`. -/
noncomputable def particleNumber {n : ℕ} (f₀ : PhaseSpace n → ℝ) : ℝ :=
  ∫ z, f₀ z

/-- Center of mass `c = N⁻¹ ∫ z f₀(z) dz` of `f₀`. -/
noncomputable def centerOfMass {n : ℕ} (f₀ : PhaseSpace n → ℝ) : PhaseSpace n :=
  fun i ↦ (particleNumber f₀)⁻¹ * ∫ z, z i * f₀ z

/-- Centered second-moment matrix `H_{ij} = ∫ z_i z_j f₀(z + c) dz`. -/
noncomputable def covarianceMatrix {n : ℕ} (f₀ : PhaseSpace n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ z, z i * z j * f₀ (z + centerOfMass f₀)

lemma particleNumber_def {n : ℕ} (f₀ : PhaseSpace n → ℝ) :
    particleNumber f₀ = ∫ z, f₀ z := by rfl

lemma centerOfMass_def {n : ℕ} (f₀ : PhaseSpace n → ℝ) :
    centerOfMass f₀ = fun i ↦ (particleNumber f₀)⁻¹ * ∫ z, z i * f₀ z := by rfl

@[simp]
lemma centerOfMass_apply {n : ℕ} (f₀ : PhaseSpace n → ℝ) (i : Fin n ⊕ Fin n) :
    centerOfMass f₀ i = (particleNumber f₀)⁻¹ * ∫ z, z i * f₀ z := by rfl

lemma covarianceMatrix_def {n : ℕ} (f₀ : PhaseSpace n → ℝ) :
    covarianceMatrix f₀ = Matrix.of fun i j ↦ ∫ z, z i * z j * f₀ (z + centerOfMass f₀) := by rfl

@[simp]
lemma covarianceMatrix_apply {n : ℕ} (f₀ : PhaseSpace n → ℝ) (i j : Fin n ⊕ Fin n) :
    covarianceMatrix f₀ i j = ∫ z, z i * z j * f₀ (z + centerOfMass f₀) := by rfl

/-- Symmetry of the centered second-moment matrix `H`. -/
theorem isSymm_covarianceMatrix {n : ℕ} (f₀ : PhaseSpace n → ℝ) :
    (covarianceMatrix f₀).IsSymm := by
  ext i j
  simp only [transpose_apply, covarianceMatrix_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  ring

/-- The centered distribution `z ↦ f₀(z + c)` has zero first moment when `N ≠ 0` and
`z ↦ z_i f₀(z)` is integrable. -/
theorem integral_coord_mul_centered_eq_zero {n : ℕ} {f₀ : PhaseSpace n → ℝ}
    (hN : particleNumber f₀ ≠ 0) (hf : Integrable f₀)
    (hzm : ∀ i, Integrable (fun z ↦ z i * f₀ z)) (i : Fin n ⊕ Fin n) :
    (∫ z, z i * f₀ (z + centerOfMass f₀)) = 0 := by
  have hshift :
      (∫ z : PhaseSpace n, z i * f₀ (z + centerOfMass f₀)) =
        ∫ z : PhaseSpace n, (z i - centerOfMass f₀ i) * f₀ z := by
    have h := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure (PhaseSpace n)))
      (fun z : PhaseSpace n ↦ (z i - centerOfMass f₀ i) * f₀ z) (centerOfMass f₀)
    refine (integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)).trans h
    rw [Pi.add_apply, add_sub_cancel_right]
  rw [hshift]
  have hsub :
      (∫ z, (z i - centerOfMass f₀ i) * f₀ z) =
        (∫ z, z i * f₀ z) - centerOfMass f₀ i * particleNumber f₀ := by
    have h1 : (fun z : PhaseSpace n ↦ (z i - centerOfMass f₀ i) * f₀ z) =
        (fun z ↦ z i * f₀ z - centerOfMass f₀ i * f₀ z) := by
      ext z; ring
    rw [h1, integral_sub (hzm i) (hf.const_mul _), integral_const_mul, particleNumber_def]
  rw [hsub, centerOfMass_apply]
  calc (∫ z, z i * f₀ z) - ((particleNumber f₀)⁻¹ * ∫ z, z i * f₀ z) * particleNumber f₀
      = (∫ z, z i * f₀ z) - (∫ z, z i * f₀ z) * ((particleNumber f₀)⁻¹ * particleNumber f₀) := by
          ring
    _ = 0 := by rw [inv_mul_cancel₀ hN, mul_one, sub_self]

/-- Quadratic form of `covarianceMatrix f₀` expressed as a single integral
`ξᵀ H ξ = ∫ (ξ · z)² f₀(z + c) dz`. -/
theorem dotProduct_covarianceMatrix_mulVec {n : ℕ} {f₀ : PhaseSpace n → ℝ}
    (hint : ∀ i j, Integrable (fun z ↦ z i * z j * f₀ (z + centerOfMass f₀)))
    (ξ : PhaseSpace n) :
    dotProduct ξ (covarianceMatrix f₀ *ᵥ ξ) =
      ∫ z, (dotProduct ξ z) ^ 2 * f₀ (z + centerOfMass f₀) := by
  have hexp :
      dotProduct ξ (covarianceMatrix f₀ *ᵥ ξ) =
        ∑ i, ∑ j, ξ i * (ξ j * ∫ z, z i * z j * f₀ (z + centerOfMass f₀)) := by
    simp only [dotProduct, mulVec, covarianceMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexp]
  have hsum :
      (∑ i, ∑ j, ξ i * (ξ j * ∫ z, z i * z j * f₀ (z + centerOfMass f₀))) =
        ∫ z, ∑ i, ∑ j, ξ i * (ξ j * (z i * z j * f₀ (z + centerOfMass f₀))) := by
    have h1 : ∀ i ∈ Finset.univ, Integrable
        (fun z ↦ ∑ j, ξ i * (ξ j * (z i * z j * f₀ (z + centerOfMass f₀)))) :=
      fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ((hint i j).const_mul _).const_mul _
    rw [integral_finsetSum Finset.univ h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ ((hint i j).const_mul _).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_const_mul]
  rw [hsum]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The covariance matrix `H` of a nonnegative distribution `f₀` that is strictly positive on a
nonempty open set is symmetric positive definite. -/
theorem posDef_covarianceMatrix {n : ℕ} {f₀ : PhaseSpace n → ℝ}
    (hf_nonneg : ∀ z, 0 ≤ f₀ z)
    (hint : ∀ i j, Integrable (fun z ↦ z i * z j * f₀ (z + centerOfMass f₀)))
    {U : Set (PhaseSpace n)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_pos : ∀ z ∈ U, 0 < f₀ z) :
    (covarianceMatrix f₀).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun ξ hξ ↦ ?_⟩
  · simpa only [isHermitian_iff_isSymm] using isSymm_covarianceMatrix f₀
  · rw [star_trivial, dotProduct_covarianceMatrix_mulVec hint]
    set g : PhaseSpace n → ℝ := fun z ↦ (dotProduct ξ z) ^ 2 * f₀ (z + centerOfMass f₀)
    have hg_nonneg : ∀ z, 0 ≤ g z := fun z ↦ mul_nonneg (sq_nonneg _) (hf_nonneg _)
    have hg_int : Integrable g := by
      have h_eq : g = fun z ↦ ∑ i, ∑ j, ξ i * (ξ j * (z i * z j * f₀ (z + centerOfMass f₀))) := by
        ext z
        simp only [g, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [h_eq]
      exact integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ ((hint i j).const_mul _).const_mul _
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hξ
    obtain ⟨u₀, hu₀⟩ := hU_ne
    let z₀ : PhaseSpace n := u₀ - centerOfMass f₀
    have hz₀_mem : z₀ + centerOfMass f₀ ∈ U := by simpa [z₀] using hu₀
    have hV_open : IsOpen ((fun z : PhaseSpace n ↦ z + centerOfMass f₀) ⁻¹' U) :=
      hU_open.preimage (continuous_id.add continuous_const)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_open z₀ hz₀_mem
    let δ : ℝ := r / 2
    have hδ_pos : 0 < δ := half_pos hr_pos
    let z₁ : PhaseSpace n :=
      if dotProduct ξ z₀ = 0 then z₀ + Pi.single i₀ δ else z₀
    have hz₁_dist : dist z₁ z₀ < r := by
      dsimp [z₁]
      split_ifs
      · rw [dist_eq_norm, add_sub_cancel_left, Pi.norm_single, Real.norm_of_nonneg hδ_pos.le]
        exact half_lt_self hr_pos
      · simpa using hr_pos
    have hz₁_dot : dotProduct ξ z₁ ≠ 0 := by
      dsimp [z₁]
      split_ifs with h0
      · rw [dotProduct_add, h0, zero_add]
        simp only [dotProduct, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        exact mul_ne_zero hi₀ hδ_pos.ne'
      · exact h0
    have hcont : Continuous (fun z : PhaseSpace n ↦ dotProduct ξ z) := by
      simp only [dotProduct]
      fun_prop
    have hopen_pos : IsOpen (((fun z ↦ z + centerOfMass f₀) ⁻¹' U) ∩
        { z | dotProduct ξ z ≠ 0 }) :=
      hV_open.inter (isOpen_ne_fun hcont continuous_const)
    have hz₁_in : z₁ ∈ ((fun z ↦ z + centerOfMass f₀) ⁻¹' U) ∩ { z | dotProduct ξ z ≠ 0 } :=
      ⟨hr_sub hz₁_dist, hz₁_dot⟩
    have hpos_on : ∀ z ∈ ((fun z ↦ z + centerOfMass f₀) ⁻¹' U) ∩ { z | dotProduct ξ z ≠ 0 },
        0 < g z := by
      rintro z ⟨hzU, hzdot⟩
      exact mul_pos (sq_pos_of_ne_zero hzdot) (hU_pos _ hzU)
    have hmeas_pos : 0 < volume (((fun z ↦ z + centerOfMass f₀) ⁻¹' U) ∩
        { z | dotProduct ξ z ≠ 0 }) :=
      hopen_pos.measure_pos volume ⟨z₁, hz₁_in⟩
    exact (integral_pos_iff_support_of_nonneg hg_nonneg hg_int).mpr
      (lt_of_lt_of_le hmeas_pos (measure_mono fun z hz ↦ (hpos_on z hz).ne'))

/-- Linear volume-preserving map on `PhaseSpace n` induced by a matrix with `|det A| = 1`. -/
private lemma measurePreserving_mulVec {n : ℕ}
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hdet : |A.det| = 1) :
    MeasurePreserving (fun z : PhaseSpace n ↦ A *ᵥ z) (volume : Measure (PhaseSpace n))
      (volume : Measure (PhaseSpace n)) := by
  let f : (Fin n ⊕ Fin n → ℝ) →ₗ[ℝ] (Fin n ⊕ Fin n → ℝ) := Matrix.toLin' A
  have hdet_lin : LinearMap.det f ≠ 0 := by
    rw [LinearMap.det_toLin']
    exact fun h0 ↦ by simp [h0] at hdet
  have hmp : MeasurePreserving f (volume : Measure (Fin n ⊕ Fin n → ℝ))
      (volume : Measure (Fin n ⊕ Fin n → ℝ)) := by
    refine ⟨(LinearMap.continuous_of_finiteDimensional f).measurable, ?_⟩
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet_lin, LinearMap.det_toLin',
      abs_inv, hdet, inv_one, ENNReal.ofReal_one, one_smul]
  have heq : (f : PhaseSpace n → PhaseSpace n) = fun z ↦ A *ᵥ z := by
    ext z i
    rfl
  rwa [heq] at hmp

/-- Change-of-variables lemma for an invertible matrix `A` with `|det A| = 1` on `PhaseSpace n`. -/
theorem integral_comp_mulVec_of_abs_det_eq_one {n : ℕ}
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hdet : |A.det| = 1)
    (g : PhaseSpace n → ℝ) :
    (∫ z, g (A *ᵥ z)) = ∫ z, g z := by
  have huA : IsUnit A.det := isUnit_iff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hdet)
  let e : PhaseSpace n ≃ᵐ PhaseSpace n :=
    { toFun := fun z ↦ A *ᵥ z
      invFun := fun z ↦ A⁻¹ *ᵥ z
      left_inv := fun z ↦ by
        dsimp only
        rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ huA, one_mulVec]
      right_inv := fun z ↦ by
        dsimp only
        rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ huA, one_mulVec]
      measurable_toFun := (measurePreserving_mulVec hdet).measurable
      measurable_invFun := by
        have h := (LinearMap.continuous_of_finiteDimensional (Matrix.toLin' A⁻¹)).measurable
        have heq : (Matrix.toLin' A⁻¹ : PhaseSpace n → PhaseSpace n) = fun z ↦ A⁻¹ *ᵥ z := by
          ext z i; rfl
        rwa [heq] at h }
  have hmp : MeasurePreserving e (volume : Measure (PhaseSpace n))
      (volume : Measure (PhaseSpace n)) := measurePreserving_mulVec hdet
  exact hmp.integral_comp' g

/-- Quadratic trace identity `∫ zᵀ V z f₀(A⁻¹ z + c) dz = tr(V A H Aᵀ)` for `A ∈ SL(2n)`. -/
theorem integral_quadForm_comp_eq_trace {n : ℕ}
    (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (A : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ)
    {f₀ : PhaseSpace n → ℝ}
    (hint : ∀ i j, Integrable (fun z ↦ z i * z j * f₀ (z + centerOfMass f₀))) :
    (∫ z, dotProduct z (V *ᵥ z) * f₀ ((A : Matrix _ _ ℝ)⁻¹ *ᵥ z + centerOfMass f₀)) =
      (V * (A : Matrix _ _ ℝ) * covarianceMatrix f₀ * (A : Matrix _ _ ℝ)ᵀ).trace := by
  let Amat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := (A : Matrix _ _ ℝ)
  have hdetA : |Amat.det| = 1 := by simp [Amat, A.2]
  have huA : IsUnit Amat.det := by simp [Amat, A.2]
  have hinv_mulVec : ∀ w : PhaseSpace n, Amat⁻¹ *ᵥ (Amat *ᵥ w) = w := fun w ↦ by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ huA, one_mulVec]
  have hcov :
      (∫ z, dotProduct z (V *ᵥ z) * f₀ (Amat⁻¹ *ᵥ z + centerOfMass f₀)) =
        ∫ w, dotProduct (Amat *ᵥ w) (V *ᵥ (Amat *ᵥ w)) * f₀ (w + centerOfMass f₀) := by
    rw [← integral_comp_mulVec_of_abs_det_eq_one hdetA
      (fun z ↦ dotProduct z (V *ᵥ z) * f₀ (Amat⁻¹ *ᵥ z + centerOfMass f₀))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [hinv_mulVec w]
  rw [hcov]
  let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Amatᵀ * V * Amat
  have hexp :
      (fun w : PhaseSpace n ↦
        dotProduct (Amat *ᵥ w) (V *ᵥ (Amat *ᵥ w)) * f₀ (w + centerOfMass f₀)) =
        fun w ↦ ∑ k, ∑ l, M k l * (w k * w l * f₀ (w + centerOfMass f₀)) := by
    ext w
    have h1 : dotProduct (Amat *ᵥ w) (V *ᵥ (Amat *ᵥ w)) =
        dotProduct w (M *ᵥ w) := by
      dsimp [M]
      rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
        Matrix.mul_assoc]
    rw [h1]
    simp only [dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hexp]
  have hsum1 :
      (∫ w : PhaseSpace n, ∑ k, ∑ l, M k l * (w k * w l * f₀ (w + centerOfMass f₀))) =
        ∑ k, ∑ l, M k l * (∫ w : PhaseSpace n, w k * w l * f₀ (w + centerOfMass f₀)) := by
    have hint1 : ∀ k ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)),
        Integrable (fun w : PhaseSpace n ↦
          ∑ l, M k l * (w k * w l * f₀ (w + centerOfMass f₀))) :=
      fun k _ ↦ integrable_finsetSum Finset.univ fun l _ ↦ (hint k l).const_mul (M k l)
    rw [integral_finsetSum Finset.univ hint1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun l _ ↦ (hint k l).const_mul (M k l)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul]
  rw [hsum1]
  have htrace :
      (V * Amat * covarianceMatrix f₀ * Amatᵀ).trace =
        ∑ k, ∑ l, M k l * covarianceMatrix f₀ k l := by
    have hcyc : (V * Amat * covarianceMatrix f₀ * Amatᵀ).trace =
        (M * covarianceMatrix f₀).trace := by
      rw [Matrix.trace_mul_comm (V * Amat * covarianceMatrix f₀) Amatᵀ]
      dsimp [M]
      simp only [Matrix.mul_assoc]
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hsymmH : covarianceMatrix f₀ l k = covarianceMatrix f₀ k l := by
      simpa only [transpose_apply] using
        congrFun (congrFun (isSymm_covarianceMatrix f₀).eq k) l
    rw [hsymmH]
  rw [htrace]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [covarianceMatrix_apply]

/-- Optimal translation minimization (Eq. `\ref{affine}`): for fixed `A ∈ SL(2n)` and positive
definite `V`, minimizing over `b ∈ ℝ^{2n}` centers `f₀` at `d` and gives
`V₀ N + tr(V A H Aᵀ)`. -/
theorem iInf_translate_distributionEnergy {n : ℕ} (P : CenteredQuadraticPotential n)
    (hV : P.V.PosDef) (A : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ)
    {f₀ : PhaseSpace n → ℝ}
    (hN : 0 < particleNumber f₀) (hf : Integrable f₀)
    (hzm : ∀ i, Integrable (fun z ↦ z i * f₀ z))
    (hint : ∀ i j, Integrable (fun z ↦ z i * z j * f₀ (z + centerOfMass f₀))) :
    (⨅ b : PhaseSpace n, distributionEnergy P.eval (linearTransformDist (A : Matrix _ _ ℝ) b f₀)) =
      P.V₀ * particleNumber f₀ +
        (P.V * (A : Matrix _ _ ℝ) * covarianceMatrix f₀ * (A : Matrix _ _ ℝ)ᵀ).trace := by
  let Amat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := (A : Matrix _ _ ℝ)
  have hdetA : |Amat.det| = 1 := by simp [Amat, A.2]
  have huA : IsUnit Amat.det := by simp [Amat, A.2]
  have hinv_mulVec : ∀ w : PhaseSpace n, Amat⁻¹ *ᵥ (Amat *ᵥ w) = w := fun w ↦ by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ huA, one_mulVec]
  have hmul_inv_mulVec : ∀ w : PhaseSpace n, Amat *ᵥ (Amat⁻¹ *ᵥ w) = w := fun w ↦ by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ huA, one_mulVec]
  have hdet_inv : |Amat⁻¹.det| = 1 := by
    have hmul_det : Amat.det * Amat⁻¹.det = 1 := by
      rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _ huA, Matrix.det_one]
    have habs : |Amat.det| * |Amat⁻¹.det| = 1 := by
      rw [← abs_mul, hmul_det, abs_one]
    rw [hdetA, one_mul] at habs
    exact habs
  have hmp_inv := measurePreserving_mulVec hdet_inv
  have hmp_shift :
      MeasurePreserving (fun w : PhaseSpace n ↦ w + centerOfMass f₀)
        (volume : Measure (PhaseSpace n)) (volume : Measure (PhaseSpace n)) :=
    measurePreserving_add_right (volume : Measure (PhaseSpace n)) (centerOfMass f₀)
  have hf_shift : Integrable (fun w : PhaseSpace n ↦ f₀ (w + centerOfMass f₀)) :=
    (hmp_shift.integrable_comp hf.aestronglyMeasurable).mpr hf
  have hlin_shift : ∀ j : Fin n ⊕ Fin n,
      Integrable (fun w : PhaseSpace n ↦ w j * f₀ (w + centerOfMass f₀)) := by
    intro j
    have h1 : Integrable (fun w : PhaseSpace n ↦
        (w j + centerOfMass f₀ j) * f₀ (w + centerOfMass f₀)) :=
      (hmp_shift.integrable_comp (hzm j).aestronglyMeasurable).mpr (hzm j)
    have hsub_j : (fun w : PhaseSpace n ↦ w j * f₀ (w + centerOfMass f₀)) =
        fun w ↦ (w j + centerOfMass f₀ j) * f₀ (w + centerOfMass f₀) -
          centerOfMass f₀ j * f₀ (w + centerOfMass f₀) := by
      ext w; ring
    rw [hsub_j]
    exact h1.sub (hf_shift.const_mul _)
  have hsymmV : ∀ u w : PhaseSpace n, dotProduct u (P.V *ᵥ w) = dotProduct w (P.V *ᵥ u) := by
    intro u w
    rw [dotProduct_mulVec, ← dotProduct_comm, ← mulVec_transpose, P.V_symm.eq]
  have h_eval (δ : PhaseSpace n) :
      distributionEnergy P.eval
        (linearTransformDist Amat (centerOfMass f₀ - Amat⁻¹ *ᵥ (P.d + δ)) f₀) =
        P.V₀ * particleNumber f₀ +
          (P.V * Amat * covarianceMatrix f₀ * Amatᵀ).trace +
          particleNumber f₀ * dotProduct δ (P.V *ᵥ δ) := by
    rw [distributionEnergy_def]
    simp only [CenteredQuadraticPotential.eval_apply, linearTransformDist_apply]
    have hshift :
        (∫ z : PhaseSpace n, (P.V₀ + dotProduct (z - P.d) (P.V *ᵥ (z - P.d))) *
          f₀ (Amat⁻¹ *ᵥ z + (centerOfMass f₀ - Amat⁻¹ *ᵥ (P.d + δ)))) =
          ∫ y : PhaseSpace n, (P.V₀ + dotProduct (y + δ) (P.V *ᵥ (y + δ))) *
            f₀ (Amat⁻¹ *ᵥ y + centerOfMass f₀) := by
      have h := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure (PhaseSpace n)))
        (fun y : PhaseSpace n ↦
          (P.V₀ + dotProduct (y + δ) (P.V *ᵥ (y + δ))) *
            f₀ (Amat⁻¹ *ᵥ y + centerOfMass f₀)) (-(P.d + δ))
      rw [← h]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only
      have h1 : z + -(P.d + δ) + δ = z - P.d := by abel
      have h2 : Amat⁻¹ *ᵥ (z + -(P.d + δ)) + centerOfMass f₀ =
          Amat⁻¹ *ᵥ z + (centerOfMass f₀ - Amat⁻¹ *ᵥ (P.d + δ)) := by
        rw [mulVec_add, mulVec_neg]
        abel
      rw [h1, h2]
    rw [hshift]
    have hcent_int :
        Integrable (fun y : PhaseSpace n ↦ f₀ (Amat⁻¹ *ᵥ y + centerOfMass f₀)) :=
      (hmp_inv.integrable_comp hf_shift.aestronglyMeasurable).mpr hf_shift
    have hmass :
        (∫ y : PhaseSpace n, f₀ (Amat⁻¹ *ᵥ y + centerOfMass f₀)) = particleNumber f₀ := by
      rw [← integral_comp_mulVec_of_abs_det_eq_one hdetA
        (fun y : PhaseSpace n ↦ f₀ (Amat⁻¹ *ᵥ y + centerOfMass f₀))]
      have h2 :
          (∫ w : PhaseSpace n, f₀ (Amat⁻¹ *ᵥ (Amat *ᵥ w) + centerOfMass f₀)) =
            ∫ w : PhaseSpace n, f₀ (w + centerOfMass f₀) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
        dsimp only
        rw [hinv_mulVec w]
      rw [h2, MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure (PhaseSpace n)))
        f₀ (centerOfMass f₀), particleNumber_def]
    have hlin : ∀ i : Fin n ⊕ Fin n,
        Integrable (fun y : PhaseSpace n ↦ y i * f₀ (Amat⁻¹ *ᵥ y + centerOfMass f₀)) := by
      intro i
      have h1 : Integrable (fun w : PhaseSpace n ↦
          (Amat *ᵥ w) i * f₀ (w + centerOfMass f₀)) := by
        simp only [mulVec, dotProduct, Finset.sum_mul]
        refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
        simpa [mul_assoc] using (hlin_shift j).const_mul (Amat i j)
      have hcomp := (hmp_inv.integrable_comp h1.aestronglyMeasurable).mpr h1
      refine hcomp.congr (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [Function.comp_apply]
      rw [hmul_inv_mulVec y]
    have hcross_int :
        Integrable (fun y : PhaseSpace n ↦
          dotProduct δ (P.V *ᵥ y) * f₀ (Amat⁻¹ *ᵥ y + centerOfMass f₀)) := by
      have heq : (fun y : PhaseSpace n ↦
          dotProduct δ (P.V *ᵥ y) * f₀ (Amat⁻¹ *ᵥ y + centerOfMass f₀)) =
          fun y ↦ ∑ i, (P.Vᵀ *ᵥ δ) i * (y i * f₀ (Amat⁻¹ *ᵥ y + centerOfMass f₀)) := by
        ext y
        rw [dotProduct_mulVec]
        simp only [dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hent : (δ ᵥ* P.V) i = (P.Vᵀ *ᵥ δ) i := by
          simp [vecMul, mulVec, dotProduct, mul_comm]
        rw [hent]
        ring
      rw [heq]
      exact integrable_finsetSum Finset.univ fun i _ ↦ (hlin i).const_mul _
    have hcross_zero :
        (∫ y : PhaseSpace n,
          dotProduct δ (P.V *ᵥ y) * f₀ (Amat⁻¹ *ᵥ y + centerOfMass f₀)) = 0 := by
      rw [← integral_comp_mulVec_of_abs_det_eq_one hdetA
        (fun y : PhaseSpace n ↦
          dotProduct δ (P.V *ᵥ y) * f₀ (Amat⁻¹ *ᵥ y + centerOfMass f₀))]
      have h2 :
          (∫ w : PhaseSpace n,
            dotProduct δ (P.V *ᵥ (Amat *ᵥ w)) * f₀ (Amat⁻¹ *ᵥ (Amat *ᵥ w) + centerOfMass f₀)) =
            ∫ w : PhaseSpace n,
              dotProduct δ (P.V *ᵥ (Amat *ᵥ w)) * f₀ (w + centerOfMass f₀) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
        dsimp only
        rw [hinv_mulVec w]
      rw [h2]
      have heq : (fun w : PhaseSpace n ↦
          dotProduct δ (P.V *ᵥ (Amat *ᵥ w)) * f₀ (w + centerOfMass f₀)) =
          fun w ↦ ∑ j, ((Amatᵀ * P.Vᵀ) *ᵥ δ) j * (w j * f₀ (w + centerOfMass f₀)) := by
        ext w
        rw [mulVec_mulVec, dotProduct_mulVec]
        simp only [dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hent : (δ ᵥ* (P.V * Amat)) j = ((Amatᵀ * P.Vᵀ) *ᵥ δ) j := by
          have ht : (P.V * Amat)ᵀ = Amatᵀ * P.Vᵀ := Matrix.transpose_mul P.V Amat
          rw [← ht]
          simp [vecMul, mulVec, dotProduct, mul_comm]
        rw [hent]
        ring
      rw [heq, integral_finsetSum Finset.univ fun j _ ↦ (hlin_shift j).const_mul _]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [integral_const_mul, integral_coord_mul_centered_eq_zero hN.ne' hf hzm j, mul_zero]
    have hquad_int :
        Integrable (fun y : PhaseSpace n ↦
          dotProduct y (P.V *ᵥ y) * f₀ (Amat⁻¹ *ᵥ y + centerOfMass f₀)) := by
      let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Amatᵀ * P.V * Amat
      have h1 : Integrable (fun w : PhaseSpace n ↦
          dotProduct (Amat *ᵥ w) (P.V *ᵥ (Amat *ᵥ w)) * f₀ (w + centerOfMass f₀)) := by
        have hexp :
            (fun w : PhaseSpace n ↦
              dotProduct (Amat *ᵥ w) (P.V *ᵥ (Amat *ᵥ w)) * f₀ (w + centerOfMass f₀)) =
              fun w ↦ ∑ k, ∑ l, M k l * (w k * w l * f₀ (w + centerOfMass f₀)) := by
          ext w
          have h1' : dotProduct (Amat *ᵥ w) (P.V *ᵥ (Amat *ᵥ w)) = dotProduct w (M *ᵥ w) := by
            dsimp [M]
            rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
              Matrix.mul_assoc]
          rw [h1']
          simp only [dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          ring
        rw [hexp]
        exact integrable_finsetSum Finset.univ fun k _ ↦
          integrable_finsetSum Finset.univ fun l _ ↦ (hint k l).const_mul (M k l)
      have hcomp := (hmp_inv.integrable_comp h1.aestronglyMeasurable).mpr h1
      refine hcomp.congr (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [Function.comp_apply]
      rw [hmul_inv_mulVec y]
    have h1_int : Integrable (fun y : PhaseSpace n ↦
        P.V₀ * f₀ (Amat⁻¹ *ᵥ y + centerOfMass f₀) +
          dotProduct y (P.V *ᵥ y) * f₀ (Amat⁻¹ *ᵥ y + centerOfMass f₀)) :=
      (hcent_int.const_mul P.V₀).add hquad_int
    have h2_int : Integrable (fun y : PhaseSpace n ↦
        2 * (dotProduct δ (P.V *ᵥ y) * f₀ (Amat⁻¹ *ᵥ y + centerOfMass f₀)) +
          dotProduct δ (P.V *ᵥ δ) * f₀ (Amat⁻¹ *ᵥ y + centerOfMass f₀)) :=
      (hcross_int.const_mul 2).add (hcent_int.const_mul (dotProduct δ (P.V *ᵥ δ)))
    have hdecomp :
        (∫ y : PhaseSpace n,
          (P.V₀ + dotProduct (y + δ) (P.V *ᵥ (y + δ))) *
            f₀ (Amat⁻¹ *ᵥ y + centerOfMass f₀)) =
          (∫ y : PhaseSpace n,
            (P.V₀ * f₀ (Amat⁻¹ *ᵥ y + centerOfMass f₀) +
              dotProduct y (P.V *ᵥ y) * f₀ (Amat⁻¹ *ᵥ y + centerOfMass f₀)) +
            (2 * (dotProduct δ (P.V *ᵥ y) * f₀ (Amat⁻¹ *ᵥ y + centerOfMass f₀)) +
              dotProduct δ (P.V *ᵥ δ) * f₀ (Amat⁻¹ *ᵥ y + centerOfMass f₀))) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      have hquad_exp : dotProduct (y + δ) (P.V *ᵥ (y + δ)) =
          dotProduct y (P.V *ᵥ y) + 2 * dotProduct δ (P.V *ᵥ y) + dotProduct δ (P.V *ᵥ δ) := by
        rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsymmV y δ]
        ring
      rw [hquad_exp]
      ring
    rw [hdecomp, integral_add h1_int h2_int,
      integral_add (hcent_int.const_mul P.V₀) hquad_int,
      integral_add (hcross_int.const_mul 2) (hcent_int.const_mul (dotProduct δ (P.V *ᵥ δ)))]
    simp only [integral_const_mul, hmass, hcross_zero, mul_zero, zero_add]
    have hq := integral_quadForm_comp_eq_trace P.V A hint
    dsimp [Amat]
    rw [hq]
    ring
  have h_reparam (b : PhaseSpace n) :
      ∃ δ : PhaseSpace n, b = centerOfMass f₀ - Amat⁻¹ *ᵥ (P.d + δ) := by
    refine ⟨Amat *ᵥ (centerOfMass f₀ - b) - P.d, ?_⟩
    have h1 : P.d + (Amat *ᵥ (centerOfMass f₀ - b) - P.d) = Amat *ᵥ (centerOfMass f₀ - b) := by
      abel
    rw [h1, hinv_mulVec]
    abel
  apply le_antisymm
  · have hb_ge : ∀ b : PhaseSpace n,
        P.V₀ * particleNumber f₀ +
          (P.V * Amat * covarianceMatrix f₀ * Amatᵀ).trace ≤
          distributionEnergy P.eval (linearTransformDist Amat b f₀) := by
      intro b
      obtain ⟨δ, rfl⟩ := h_reparam b
      rw [h_eval δ]
      have hpos : 0 ≤ particleNumber f₀ * dotProduct δ (P.V *ᵥ δ) :=
        mul_nonneg hN.le (by simpa using hV.posSemidef.re_dotProduct_nonneg δ)
      linarith
    refine ciInf_le_of_le ?_ (centerOfMass f₀ - Amat⁻¹ *ᵥ P.d) ?_
    · exact ⟨P.V₀ * particleNumber f₀ + (P.V * Amat * covarianceMatrix f₀ * Amatᵀ).trace, by
        rintro _ ⟨b, rfl⟩
        exact hb_ge b⟩
    · have h0 := h_eval 0
      rw [add_zero, mulVec_zero, dotProduct_zero, mul_zero, add_zero] at h0
      exact h0.le
  · refine le_ciInf fun b ↦ ?_
    obtain ⟨δ, rfl⟩ := h_reparam b
    rw [h_eval δ]
    have hpos : 0 ≤ particleNumber f₀ * dotProduct δ (P.V *ᵥ δ) :=
      mul_nonneg hN.le (by simpa using hV.posSemidef.re_dotProduct_nonneg δ)
    linarith

/-- Translation minimization for a general quadratic potential `ℰ(z) = a + b · z + zᵀ V z` via
completing the square (`P.toCentered`). -/
theorem iInf_translate_distributionEnergy_general {n : ℕ} (P : QuadraticPotential n)
    (hV : P.V.PosDef) (A : Matrix.SpecialLinearGroup (Fin n ⊕ Fin n) ℝ)
    {f₀ : PhaseSpace n → ℝ}
    (hN : 0 < particleNumber f₀) (hf : Integrable f₀)
    (hzm : ∀ i, Integrable (fun z ↦ z i * f₀ z))
    (hint : ∀ i j, Integrable (fun z ↦ z i * z j * f₀ (z + centerOfMass f₀))) :
    (⨅ b : PhaseSpace n, distributionEnergy P.eval (linearTransformDist (A : Matrix _ _ ℝ) b f₀)) =
      P.toCentered.V₀ * particleNumber f₀ +
        (P.V * (A : Matrix _ _ ℝ) * covarianceMatrix f₀ * (A : Matrix _ _ ℝ)ᵀ).trace := by
  have heq : P.eval = P.toCentered.eval := funext fun z ↦ (P.toCentered_eval hV z).symm
  rw [heq, iInf_translate_distributionEnergy P.toCentered hV A hN hf hzm hint,
    QuadraticPotential.toCentered_V]

end Papers.arxiv_2503_07965
