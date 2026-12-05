module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Calvetti, Erkki Somersalo,
   "Subspace Splitting Fast Sampling from Gaussian Posterior Distributions of Linear Inverse
   Problems", arXiv:2502.05703, https://arxiv.org/abs/2502.05703. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Papers.arxiv_2502_05703.CovarianceWhitening

import PaperLib.LinearAlgebra.Matrix.WoodburyPinv
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Smoothness Priors, Orthogonal Range Filtering, and Thin QR Pseudoinverses

This module formalizes the second half of Section 3 ("Priors and linear transformations", lines
639–700) and the preconditioned forward-operator identity from Section 4 (line 737) of Daniela
Calvetti and Erkki Somersalo, *Subspace Splitting Fast Sampling from Gaussian Posterior
Distributions of Linear Inverse Problems* (`arXiv:2502.05703v1`, 2025):

1. **Smoothness prior `z = L x`**: pseudoinverse normal-equation formula
   `L.pinv = (Lᵀ * L)⁻¹ * Lᵀ`, range projection `L (L.pinv z) = (range L).starProjection z`,
   and Gaussian laws linking `x ~ N(0, (Lᵀ * L)⁻¹)` and `z = L x ~ N(0, L * L.pinv)`.
2. **Orthogonal range filtering**: `ℝᵖ = ker Lᵀ ⊕ range L`, objective splitting
   `smoothnessObjective_split`, minimizer splitting `isMin_smoothnessObjective_split_iff`,
   filtering equivalence `pinv_smoothnessRto_filtering_eq`, and exact posterior law recovery for
   both unprojected and pre-projected perturbations (`hasLaw_pinv_smoothnessRto_unproj`,
   `hasLaw_pinv_smoothnessRto_proj`).
3. **Thin QR & normal-equation pseudoinverse reduction**: `pinv_eq_inv_mul_transpose_of_thin_qr`,
   `exists_thin_qr_pinv`, `existsUnique_thin_qr_pinv`, `pinv_mulVec_eq_inv_transpose_mul_self`,
   `pinv_transpose_mulVec_eq_mul_inv`, and `mul_pinv_eq_transpose_inv_mul_transpose`.
4. **Concrete `3 × 2` smoothness witness**: `exists_smoothnessPrior_fin_three_two_witness`.

## Main declarations

* `Papers.«arxiv-2502.05703».{posDef_transpose_mul_self_of_rank_eq,
  isUnit_transpose_mul_self_of_rank_eq, mulVec_injective_of_rank_eq,
  toEuclideanLin_injective_of_rank_eq, pinv_eq_inv_transpose_mul_self_mul_transpose,
  pinv_mul_self_eq_one_of_rank_eq, pinv_toEuclideanLin_toEuclideanLin_of_rank_eq,
  toEuclideanLin_pinv_of_mem_range, toEuclideanLin_pinv_eq_starProjection_range,
  posSemidef_mul_pinv, pinv_mul_pinv_transpose_eq_inv_transpose_mul_self,
  mul_pinv_eq_mul_inv_transpose_mul_self_mul_transpose, range_mul_pinv_toEuclideanLin}`
* `Papers.«arxiv-2502.05703».{hasLaw_toEuclideanLin_of_hasLaw_inv_transpose_mul_self,
  ae_mem_range_multivariateGaussian_mul_pinv, hasLaw_pinv_toEuclideanLin_of_hasLaw_std,
  hasLaw_mul_pinv_toEuclideanLin_of_hasLaw_std}`
* `Papers.«arxiv-2502.05703».{smoothnessObjective_eq_of_eq_toEuclideanLin,
  orthogonal_range_toEuclideanLin, isCompl_ker_transpose_range_toEuclideanLin,
  pinv_toEuclideanLin_eq_zero_of_mem_ker_transpose, pinv_toEuclideanLin_starProjection_range,
  smoothnessObjective_split, isMin_smoothnessObjective_split_iff,
  isMin_smoothnessObjective_proj_iff_mem_range, posDef_transpose_mul_self_add_transpose_mul_self,
  pinv_smoothnessRto_filtering_eq, hasLaw_pinv_smoothnessRto_unproj,
  hasLaw_pinv_smoothnessRto_proj}`
* `Papers.«arxiv-2502.05703».{pinv_eq_inv_mul_transpose_of_thin_qr, exists_thin_qr_pinv,
  existsUnique_thin_qr_pinv, pinv_mulVec_eq_inv_transpose_mul_self,
  pinv_transpose_eq_mul_inv_transpose_mul_self, pinv_transpose_mulVec_eq_mul_inv,
  mul_pinv_eq_transpose_inv_mul_transpose}`
* `Papers.«arxiv-2502.05703».exists_smoothnessPrior_fin_three_two_witness`

## Source correspondence

Corresponds to Section 3 (`\label{difference}`, `\label{x sample}`, `\label{minimizer z}`,
lines 639–700) and Section 4 (line 737) of `FastGaussianSampler.tex`
(`arXiv:2502.05703v1`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace Real

namespace Papers.arxiv_2502_05703

/-! ### 1. Rectangular smoothness prior `z = L x` pseudoinverse algebra -/

section SmoothnessPinvAlgebra

variable {p n : ℕ}

/-- A full-column-rank `p × n` matrix satisfies `n ≤ p`. -/
private lemma le_of_rank_eq_cols {L : Matrix (Fin p) (Fin n) ℝ} (hL : L.rank = n) : n ≤ p := by
  simpa [hL] using L.rank_le_card_height

/-- If `L : Matrix (Fin p) (Fin n) ℝ` has full column rank `n`, then `Lᵀ * L` is positive
definite. -/
theorem posDef_transpose_mul_self_of_rank_eq {L : Matrix (Fin p) (Fin n) ℝ} (hL : L.rank = n) :
    (Lᵀ * L).PosDef := by
  have hpsd : (Lᵀ * L).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self L
  have hunit : IsUnit (Lᵀ * L) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card L).mpr (by simpa using hL)
  exact hpsd.posDef_iff_isUnit.mpr hunit

/-- If `L : Matrix (Fin p) (Fin n) ℝ` has full column rank `n`, then `Lᵀ * L` is invertible. -/
theorem isUnit_transpose_mul_self_of_rank_eq {L : Matrix (Fin p) (Fin n) ℝ} (hL : L.rank = n) :
    IsUnit (Lᵀ * L) := (posDef_transpose_mul_self_of_rank_eq hL).isUnit

/-- If `L : Matrix (Fin p) (Fin n) ℝ` has full column rank `n`, then `L.mulVec` is injective. -/
theorem mulVec_injective_of_rank_eq {L : Matrix (Fin p) (Fin n) ℝ} (hL : L.rank = n) :
    Function.Injective L.mulVec :=
  (Matrix.rank_eq_card_iff_mulVec_injective L).mp (by simpa using hL)

/-- If `L : Matrix (Fin p) (Fin n) ℝ` has full column rank `n`, then `L.toEuclideanLin` is
injective. -/
theorem toEuclideanLin_injective_of_rank_eq {L : Matrix (Fin p) (Fin n) ℝ} (hL : L.rank = n) :
    Function.Injective L.toEuclideanLin := by
  intro x y hxy
  exact (WithLp.ofLp_injective 2) (mulVec_injective_of_rank_eq hL (congrArg WithLp.ofLp hxy))

/-- **Normal-equation pseudoinverse formula**: when `L.rank = n`, `L.pinv = (Lᵀ * L)⁻¹ * Lᵀ`. -/
theorem pinv_eq_inv_transpose_mul_self_mul_transpose {L : Matrix (Fin p) (Fin n) ℝ}
    (hL : L.rank = n) : L.pinv = (Lᵀ * L)⁻¹ * Lᵀ := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.pinv_eq_of_mulVec_injective (mulVec_injective_of_rank_eq hL)

/-- Left-inverse property `L.pinv * L = 1` when `L.rank = n`. -/
theorem pinv_mul_self_eq_one_of_rank_eq {L : Matrix (Fin p) (Fin n) ℝ} (hL : L.rank = n) :
    L.pinv * L = 1 := by
  have hdet : IsUnit (Lᵀ * L).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_of_rank_eq hL)
  rw [pinv_eq_inv_transpose_mul_self_mul_transpose hL, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet]

/-- `L.pinv (L x) = x` when `L.rank = n`. -/
theorem pinv_toEuclideanLin_toEuclideanLin_of_rank_eq {L : Matrix (Fin p) (Fin n) ℝ}
    (hL : L.rank = n) (x : EuclideanSpace ℝ (Fin n)) :
    L.pinv.toEuclideanLin (L.toEuclideanLin x) = x := by
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, pinv_mul_self_eq_one_of_rank_eq hL,
    Matrix.toLpLin_one, LinearMap.id_apply]

/-- For every `z ∈ LinearMap.range L.toEuclideanLin`, `L (L.pinv z) = z`. -/
theorem toEuclideanLin_pinv_of_mem_range (L : Matrix (Fin p) (Fin n) ℝ)
    {z : EuclideanSpace ℝ (Fin p)} (hz : z ∈ LinearMap.range L.toEuclideanLin) :
    L.toEuclideanLin (L.pinv.toEuclideanLin z) = z := by
  obtain ⟨x, rfl⟩ := hz
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same, Matrix.mul_pinv_mul_self]

/-- For every `z : EuclideanSpace ℝ (Fin p)`, `L (L.pinv z)` is the orthogonal projection of `z`
onto `LinearMap.range L.toEuclideanLin`. -/
theorem toEuclideanLin_pinv_eq_starProjection_range (L : Matrix (Fin p) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin p)) :
    L.toEuclideanLin (L.pinv.toEuclideanLin z) =
      (LinearMap.range L.toEuclideanLin).starProjection z := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (LinearMap.mem_range_self L.toEuclideanLin _) ?_).symm
  rintro _ ⟨x, rfl⟩
  have hLadj : Lᴴ * (1 - L * L.pinv) = 0 := by
    calc
      Lᴴ * (1 - L * L.pinv) = Lᴴ - Lᴴ * (L * L.pinv) := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = Lᴴ - Lᴴ * (L * L.pinv)ᴴ := by rw [(Matrix.isHermitian_mul_pinv L).eq]
      _ = Lᴴ - (L * L.pinv * L)ᴴ := by rw [← Matrix.conjTranspose_mul]
      _ = 0 := by rw [Matrix.mul_pinv_mul_self, sub_self]
  have hsub : z - L.toEuclideanLin (L.pinv.toEuclideanLin z) =
      (1 - L * L.pinv).toEuclideanLin z := by
    simp [map_sub, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  rw [hsub, real_inner_comm, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same, hLadj, map_zero, LinearMap.zero_apply, inner_zero_right]

/-- The orthogonal range projector `L * L.pinv` is positive semidefinite. -/
theorem posSemidef_mul_pinv (L : Matrix (Fin p) (Fin n) ℝ) : (L * L.pinv).PosSemidef := by
  have hsym : (L * L.pinv)ᴴ = L * L.pinv := (Matrix.isHermitian_mul_pinv L).eq
  have hid : (L * L.pinv) * (L * L.pinv)ᴴ = L * L.pinv := by
    rw [hsym, Matrix.mul_assoc, ← Matrix.mul_assoc L.pinv L L.pinv, Matrix.pinv_mul_self_mul_pinv]
  rw [← hid]
  exact Matrix.posSemidef_self_mul_conjTranspose (L * L.pinv)

/-- When `L.rank = n`, `L.pinv * L.pinvᵀ = (Lᵀ * L)⁻¹`. -/
theorem pinv_mul_pinv_transpose_eq_inv_transpose_mul_self {L : Matrix (Fin p) (Fin n) ℝ}
    (hL : L.rank = n) : L.pinv * L.pinvᵀ = (Lᵀ * L)⁻¹ := by
  have hinv := Matrix.inv_transpose_mul_self_of_rank_eq_card (A := L) (by simpa using hL)
  have hpinvT : Lᵀ.pinv = L.pinvᵀ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.pinv_conjTranspose L
  rw [hinv, hpinvT]

/-- When `L.rank = n`, `L * L.pinv = L * (Lᵀ * L)⁻¹ * Lᵀ`. -/
theorem mul_pinv_eq_mul_inv_transpose_mul_self_mul_transpose {L : Matrix (Fin p) (Fin n) ℝ}
    (hL : L.rank = n) : L * L.pinv = L * (Lᵀ * L)⁻¹ * Lᵀ := by
  rw [pinv_eq_inv_transpose_mul_self_mul_transpose hL, Matrix.mul_assoc]

/-- The range of `(L * L.pinv).toEuclideanLin` equals `LinearMap.range L.toEuclideanLin`. -/
theorem range_mul_pinv_toEuclideanLin (L : Matrix (Fin p) (Fin n) ℝ) :
    LinearMap.range (L * L.pinv).toEuclideanLin = LinearMap.range L.toEuclideanLin := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    exact ⟨L.pinv.toEuclideanLin z, by rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨L.toEuclideanLin x, ?_⟩
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    change (L.toEuclideanLin ∘ₗ L.pinv.toEuclideanLin ∘ₗ L.toEuclideanLin) x = L.toEuclideanLin x
    rw [← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same, ← Matrix.mul_assoc,
      Matrix.mul_pinv_mul_self]

end SmoothnessPinvAlgebra

/-! ### 2. Gaussian subspace laws and orthogonal range filtering -/

section SmoothnessLaws

variable {p n : ℕ}

private lemma hasLaw_smoothness_linear {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ ι}
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (M : Matrix κ ι ℝ)
    (hξ : HasLaw ξ (multivariateGaussian 0 C) P) :
    HasLaw (fun ω ↦ M.toEuclideanLin (ξ ω)) (multivariateGaussian 0 (M * C * Mᵀ)) P := by
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) hC M 0
  rw [map_zero, zero_add] at hmap
  exact (⟨by fun_prop, by simpa only [add_zero] using hmap⟩ :
    HasLaw (fun u ↦ M.toEuclideanLin u) (multivariateGaussian 0 (M * C * Mᵀ))
      (multivariateGaussian 0 C)).fun_comp hξ

private lemma hasLaw_smoothness_std {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ ι}
    (M : Matrix κ ι ℝ) (hξ : HasLaw ξ (multivariateGaussian 0 1) P) :
    HasLaw (fun ω ↦ M.toEuclideanLin (ξ ω)) (multivariateGaussian 0 (M * Mᵀ)) P := by
  simpa [Matrix.mul_one] using hasLaw_smoothness_linear Matrix.PosSemidef.one M hξ

private lemma hasLaw_smoothness_const_add {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (μ : EuclideanSpace ℝ ι)
    (hX : HasLaw X (multivariateGaussian 0 C) P) :
    HasLaw (fun ω ↦ μ + X ω) (multivariateGaussian μ C) P := by
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) hC (1 : Matrix ι ι ℝ) μ
  simp only [map_zero, zero_add, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
    Matrix.toLpLin_one, LinearMap.id_apply] at hmap
  exact (⟨by fun_prop, by simpa only [add_comm _ μ] using hmap⟩ :
    HasLaw (fun u ↦ μ + u) (multivariateGaussian μ C) (multivariateGaussian 0 C)).fun_comp hX

/-- If `x ~ N(0, (Lᵀ * L)⁻¹)` and `L.rank = n`, then `z = L x ~ N(0, L * L.pinv)`. -/
theorem hasLaw_toEuclideanLin_of_hasLaw_inv_transpose_mul_self
    {L : Matrix (Fin p) (Fin n) ℝ} (hL : L.rank = n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {x : Ω → EuclideanSpace ℝ (Fin n)}
    (hx : HasLaw x (multivariateGaussian 0 (Lᵀ * L)⁻¹) P) :
    HasLaw (fun ω ↦ L.toEuclideanLin (x ω)) (multivariateGaussian 0 (L * L.pinv)) P := by
  have hpsd := (posDef_transpose_mul_self_of_rank_eq hL).inv.posSemidef
  simpa [← mul_pinv_eq_mul_inv_transpose_mul_self_mul_transpose hL] using
    hasLaw_smoothness_linear hpsd L hx

/-- `multivariateGaussian 0 (L * L.pinv)` is almost surely supported on
`LinearMap.range L.toEuclideanLin`. -/
theorem ae_mem_range_multivariateGaussian_mul_pinv (L : Matrix (Fin p) (Fin n) ℝ) :
    ∀ᵐ z ∂(multivariateGaussian 0 (L * L.pinv)),
      z ∈ (LinearMap.range L.toEuclideanLin : Set (EuclideanSpace ℝ (Fin p))) := by
  have hae := TauCeti.Probability.ae_mem_affineRange_multivariateGaussian
    (posSemidef_mul_pinv L) (0 : EuclideanSpace ℝ (Fin p))
  filter_upwards [hae] with z hz
  rw [← range_mul_pinv_toEuclideanLin L]
  simpa [AffineSubspace.mem_mk', vsub_eq_sub] using hz

/-- If `ν ~ N(0, I_p)` and `L.rank = n`, then `L.pinv ν ~ N(0, (Lᵀ * L)⁻¹)`. -/
theorem hasLaw_pinv_toEuclideanLin_of_hasLaw_std
    {L : Matrix (Fin p) (Fin n) ℝ} (hL : L.rank = n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Ω → EuclideanSpace ℝ (Fin p)}
    (hν : HasLaw ν (multivariateGaussian 0 1) P) :
    HasLaw (fun ω ↦ L.pinv.toEuclideanLin (ν ω)) (multivariateGaussian 0 (Lᵀ * L)⁻¹) P := by
  have h := hasLaw_smoothness_std L.pinv hν
  rwa [pinv_mul_pinv_transpose_eq_inv_transpose_mul_self hL] at h

/-- If `ν ~ N(0, I_p)`, then `(L * L.pinv) ν ~ N(0, L * L.pinv)`. -/
theorem hasLaw_mul_pinv_toEuclideanLin_of_hasLaw_std (L : Matrix (Fin p) (Fin n) ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Ω → EuclideanSpace ℝ (Fin p)}
    (hν : HasLaw ν (multivariateGaussian 0 1) P) :
    HasLaw (fun ω ↦ (L * L.pinv).toEuclideanLin (ν ω))
      (multivariateGaussian 0 (L * L.pinv)) P := by
  have hsym : (L * L.pinv)ᵀ = L * L.pinv := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_mul_pinv L).eq
  have hcov : (L * L.pinv) * (L * L.pinv)ᵀ = L * L.pinv := by
    rw [hsym, Matrix.mul_assoc, ← Matrix.mul_assoc L.pinv L L.pinv, Matrix.pinv_mul_self_mul_pinv]
  have h := hasLaw_smoothness_std (L * L.pinv) hν
  rwa [hcov] at h

end SmoothnessLaws

section SmoothnessSplitting

variable {m p n : ℕ}

/-- When `L.rank = n` and `z = L x`, one recovers `x = L.pinv z` and the MAP objective
`‖b - A x‖² + ‖L x‖²` equals `‖b - A L.pinv z‖² + ‖z‖²`. -/
theorem smoothnessObjective_eq_of_eq_toEuclideanLin (A : Matrix (Fin m) (Fin n) ℝ)
    {L : Matrix (Fin p) (Fin n) ℝ} (hL : L.rank = n) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin p)) (hz : z = L.toEuclideanLin x) :
    L.pinv.toEuclideanLin z = x ∧
      ‖b - A.toEuclideanLin x‖ ^ 2 + ‖L.toEuclideanLin x‖ ^ 2 =
        ‖b - (A * L.pinv).toEuclideanLin z‖ ^ 2 + ‖z‖ ^ 2 := by
  subst hz
  have hrec := pinv_toEuclideanLin_toEuclideanLin_of_rank_eq hL x
  refine ⟨hrec, ?_⟩
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, hrec]

/-- The orthogonal complement of `LinearMap.range L.toEuclideanLin` is
`LinearMap.ker Lᵀ.toEuclideanLin`. -/
theorem orthogonal_range_toEuclideanLin (L : Matrix (Fin p) (Fin n) ℝ) :
    (LinearMap.range L.toEuclideanLin)ᗮ = LinearMap.ker Lᵀ.toEuclideanLin := by
  rw [LinearMap.orthogonal_range, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

/-- `LinearMap.ker Lᵀ.toEuclideanLin` and `LinearMap.range L.toEuclideanLin` are complementary
subspaces of `EuclideanSpace ℝ (Fin p)`. -/
theorem isCompl_ker_transpose_range_toEuclideanLin (L : Matrix (Fin p) (Fin n) ℝ) :
    IsCompl (LinearMap.ker Lᵀ.toEuclideanLin) (LinearMap.range L.toEuclideanLin) := by
  rw [← orthogonal_range_toEuclideanLin]
  exact (Submodule.isCompl_orthogonal (LinearMap.range L.toEuclideanLin)).symm

/-- Any vector `z₂ ∈ LinearMap.ker Lᵀ.toEuclideanLin` lies in the kernel of `L.pinv`. -/
theorem pinv_toEuclideanLin_eq_zero_of_mem_ker_transpose (L : Matrix (Fin p) (Fin n) ℝ)
    {z₂ : EuclideanSpace ℝ (Fin p)} (hz₂ : z₂ ∈ LinearMap.ker Lᵀ.toEuclideanLin) :
    L.pinv.toEuclideanLin z₂ = 0 := by
  have hfac : L.pinv = (L.pinv * L.pinvᵀ) * Lᵀ := by
    have hsym : (L * L.pinv)ᵀ = L * L.pinv := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_mul_pinv L).eq
    calc
      L.pinv = L.pinv * (L * L.pinv) := by rw [← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
      _ = L.pinv * (L * L.pinv)ᵀ := by rw [hsym]
      _ = (L.pinv * L.pinvᵀ) * Lᵀ := by rw [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hfac, Matrix.toLpLin_mul_same, LinearMap.comp_apply, LinearMap.mem_ker.mp hz₂, map_zero]

/-- Applying `L.pinv` after orthogonal projection onto `LinearMap.range L.toEuclideanLin` equals
applying `L.pinv` directly. -/
theorem pinv_toEuclideanLin_starProjection_range (L : Matrix (Fin p) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin p)) :
    L.pinv.toEuclideanLin ((LinearMap.range L.toEuclideanLin).starProjection z) =
      L.pinv.toEuclideanLin z := by
  have hsub : z - (LinearMap.range L.toEuclideanLin).starProjection z ∈
      LinearMap.ker Lᵀ.toEuclideanLin := by
    rw [← orthogonal_range_toEuclideanLin]
    exact Submodule.sub_starProjection_mem_orthogonal z
  have h0 := pinv_toEuclideanLin_eq_zero_of_mem_ker_transpose L hsub
  rw [map_sub, sub_eq_zero] at h0
  exact h0.symm

/-- **Orthogonal objective decomposition**: splitting `z = z₁ + z₂` and `ν = ν₁ + ν₂` with
`z₁, ν₁ ∈ range L` and `z₂, ν₂ ∈ ker Lᵀ` decomposes the `z`-objective as
`‖b + η - A L.pinv z₁‖² + ‖z₁ - ν₁‖² + ‖z₂ - ν₂‖²`. -/
theorem smoothnessObjective_split (A : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin p) (Fin n) ℝ)
    (b η : EuclideanSpace ℝ (Fin m)) {z z₁ z₂ ν ν₁ ν₂ : EuclideanSpace ℝ (Fin p)}
    (hz : z = z₁ + z₂) (hν : ν = ν₁ + ν₂)
    (hz₁ : z₁ ∈ LinearMap.range L.toEuclideanLin)
    (hz₂ : z₂ ∈ LinearMap.ker Lᵀ.toEuclideanLin)
    (hν₁ : ν₁ ∈ LinearMap.range L.toEuclideanLin)
    (hν₂ : ν₂ ∈ LinearMap.ker Lᵀ.toEuclideanLin) :
    ‖b + η - (A * L.pinv).toEuclideanLin z‖ ^ 2 + ‖z - ν‖ ^ 2 =
      ‖b + η - (A * L.pinv).toEuclideanLin z₁‖ ^ 2 + ‖z₁ - ν₁‖ ^ 2 + ‖z₂ - ν₂‖ ^ 2 := by
  have hAz : (A * L.pinv).toEuclideanLin z = (A * L.pinv).toEuclideanLin z₁ := by
    rw [hz, map_add, Matrix.toLpLin_mul_same, LinearMap.comp_apply, LinearMap.comp_apply,
      pinv_toEuclideanLin_eq_zero_of_mem_ker_transpose L hz₂, map_zero, add_zero]
  have hdiff : z - ν = (z₁ - ν₁) + (z₂ - ν₂) := by rw [hz, hν]; abel
  have horth : ⟪z₁ - ν₁, z₂ - ν₂⟫ = 0 := by
    have h1 : z₁ - ν₁ ∈ LinearMap.range L.toEuclideanLin := Submodule.sub_mem _ hz₁ hν₁
    have h2 : z₂ - ν₂ ∈ (LinearMap.range L.toEuclideanLin)ᗮ := by
      rw [orthogonal_range_toEuclideanLin]; exact Submodule.sub_mem _ hz₂ hν₂
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' _ _).mp h2 _ h1
  have hnorm : ‖z - ν‖ ^ 2 = ‖z₁ - ν₁‖ ^ 2 + ‖z₂ - ν₂‖ ^ 2 := by
    rw [hdiff, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq]
  rw [hAz, hnorm, add_assoc]

/-- **Minimizer splitting**: under `z = z₁ + z₂` and `ν = ν₁ + ν₂` with `z₁, ν₁ ∈ range L` and
`z₂, ν₂ ∈ ker Lᵀ`, `z` minimizes the `z`-objective with perturbation `ν` if and only if
`z₂ = ν₂` and `z₁` minimizes the `z`-objective with projected perturbation `ν₁`. -/
theorem isMin_smoothnessObjective_split_iff (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) (b η : EuclideanSpace ℝ (Fin m))
    {z z₁ z₂ ν ν₁ ν₂ : EuclideanSpace ℝ (Fin p)}
    (hz : z = z₁ + z₂) (hν : ν = ν₁ + ν₂)
    (hz₁ : z₁ ∈ LinearMap.range L.toEuclideanLin)
    (hz₂ : z₂ ∈ LinearMap.ker Lᵀ.toEuclideanLin)
    (hν₁ : ν₁ ∈ LinearMap.range L.toEuclideanLin)
    (hν₂ : ν₂ ∈ LinearMap.ker Lᵀ.toEuclideanLin) :
    (∀ w : EuclideanSpace ℝ (Fin p),
        ‖b + η - (A * L.pinv).toEuclideanLin z‖ ^ 2 + ‖z - ν‖ ^ 2 ≤
          ‖b + η - (A * L.pinv).toEuclideanLin w‖ ^ 2 + ‖w - ν‖ ^ 2) ↔
      z₂ = ν₂ ∧ ∀ w : EuclideanSpace ℝ (Fin p),
        ‖b + η - (A * L.pinv).toEuclideanLin z₁‖ ^ 2 + ‖z₁ - ν₁‖ ^ 2 ≤
          ‖b + η - (A * L.pinv).toEuclideanLin w‖ ^ 2 + ‖w - ν₁‖ ^ 2 := by
  let K := LinearMap.range L.toEuclideanLin
  have hsplit := smoothnessObjective_split A L b η hz hν hz₁ hz₂ hν₁ hν₂
  have hdecomp (w : EuclideanSpace ℝ (Fin p)) :
      w = K.starProjection w + (w - K.starProjection w) ∧
        K.starProjection w ∈ K ∧ w - K.starProjection w ∈ LinearMap.ker Lᵀ.toEuclideanLin := by
    refine ⟨(add_sub_cancel _ _).symm, Submodule.starProjection_apply_mem K w, ?_⟩
    rw [← orthogonal_range_toEuclideanLin]
    exact Submodule.sub_starProjection_mem_orthogonal w
  constructor
  · intro hmin
    have hsplit_z1ν2 := smoothnessObjective_split A L b η (rfl : z₁ + ν₂ = z₁ + ν₂) hν
      hz₁ hν₂ hν₁ hν₂
    have hle1 := hmin (z₁ + ν₂)
    rw [hsplit, hsplit_z1ν2, sub_self, norm_zero, zero_pow two_ne_zero, add_zero] at hle1
    have hz2_eq : z₂ = ν₂ := by
      have hsq0 : ‖z₂ - ν₂‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
    refine ⟨hz2_eq, fun w ↦ ?_⟩
    obtain ⟨hw, hw₁, hw₂⟩ := hdecomp w
    have hsplit_wν1 := smoothnessObjective_split A L b η hw (add_zero ν₁).symm
      hw₁ hw₂ hν₁ (Submodule.zero_mem _)
    have hsplit_wν2 := smoothnessObjective_split A L b η (rfl : K.starProjection w + ν₂ = _) hν
      hw₁ hν₂ hν₁ hν₂
    have hle_w := hmin (K.starProjection w + ν₂)
    rw [hsplit, hz2_eq, sub_self, norm_zero, zero_pow two_ne_zero, add_zero,
      hsplit_wν2, sub_self, norm_zero, zero_pow two_ne_zero, add_zero] at hle_w
    rw [hsplit_wν1, sub_zero]
    exact hle_w.trans (le_add_of_nonneg_right (sq_nonneg _))
  · rintro ⟨rfl, hmin1⟩ w
    obtain ⟨hw, hw₁, hw₂⟩ := hdecomp w
    have hsplit_w := smoothnessObjective_split A L b η hw hν hw₁ hw₂ hν₁ hν₂
    rw [hsplit, hsplit_w, sub_self, norm_zero, zero_pow two_ne_zero, add_zero]
    exact (hmin1 (K.starProjection w)).trans (le_add_of_nonneg_right (sq_nonneg _))

/-- Minimizing the `ν₁`-projected objective over `LinearMap.range L.toEuclideanLin` is equivalent
to minimizing it over all of `EuclideanSpace ℝ (Fin p)` whenever `ν₁ ∈ range L`. -/
theorem isMin_smoothnessObjective_proj_iff_mem_range (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) (b η : EuclideanSpace ℝ (Fin m))
    {z₁ ν₁ : EuclideanSpace ℝ (Fin p)} (hν₁ : ν₁ ∈ LinearMap.range L.toEuclideanLin) :
    (∀ w ∈ LinearMap.range L.toEuclideanLin,
        ‖b + η - (A * L.pinv).toEuclideanLin z₁‖ ^ 2 + ‖z₁ - ν₁‖ ^ 2 ≤
          ‖b + η - (A * L.pinv).toEuclideanLin w‖ ^ 2 + ‖w - ν₁‖ ^ 2) ↔
      ∀ w : EuclideanSpace ℝ (Fin p),
        ‖b + η - (A * L.pinv).toEuclideanLin z₁‖ ^ 2 + ‖z₁ - ν₁‖ ^ 2 ≤
          ‖b + η - (A * L.pinv).toEuclideanLin w‖ ^ 2 + ‖w - ν₁‖ ^ 2 := by
  refine ⟨fun h w ↦ ?_, fun h w _ ↦ h w⟩
  let w₁ := (LinearMap.range L.toEuclideanLin).starProjection w
  have hw₁ : w₁ ∈ LinearMap.range L.toEuclideanLin := Submodule.starProjection_apply_mem _ w
  have hw₂ : w - w₁ ∈ LinearMap.ker Lᵀ.toEuclideanLin := by
    rw [← orthogonal_range_toEuclideanLin]
    exact Submodule.sub_starProjection_mem_orthogonal w
  have hsplit := smoothnessObjective_split A L b η (add_sub_cancel w₁ w).symm (add_zero ν₁).symm
    hw₁ hw₂ hν₁ (Submodule.zero_mem _)
  rw [hsplit, sub_zero]
  exact (h w₁ hw₁).trans (le_add_of_nonneg_right (sq_nonneg _))

/-- When `L.rank = n`, `Aᵀ * A + Lᵀ * L` is positive definite. -/
theorem posDef_transpose_mul_self_add_transpose_mul_self
    (A : Matrix (Fin m) (Fin n) ℝ) {L : Matrix (Fin p) (Fin n) ℝ} (hL : L.rank = n) :
    (Aᵀ * A + Lᵀ * L).PosDef := by
  have hA : (Aᵀ * A).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  exact Matrix.PosDef.posSemidef_add hA (posDef_transpose_mul_self_of_rank_eq hL)

private lemma mem_range_stdPosterior_of_mem_range (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) (b η : EuclideanSpace ℝ (Fin m))
    {ν₁ : EuclideanSpace ℝ (Fin p)} (hν₁ : ν₁ ∈ LinearMap.range L.toEuclideanLin) :
    stdPosteriorMean (A * L.pinv) (b + η) +
      (stdPosteriorCov (A * L.pinv)).toEuclideanLin ν₁ ∈ LinearMap.range L.toEuclideanLin := by
  let w := stdPosteriorMean (A * L.pinv) (b + η) + (stdPosteriorCov (A * L.pinv)).toEuclideanLin ν₁
  let w₁ := (LinearMap.range L.toEuclideanLin).starProjection w
  let w₂ := w - w₁
  have hw₁ : w₁ ∈ LinearMap.range L.toEuclideanLin := Submodule.starProjection_apply_mem _ w
  have hw₂ : w₂ ∈ LinearMap.ker Lᵀ.toEuclideanLin := by
    rw [← orthogonal_range_toEuclideanLin]
    exact Submodule.sub_starProjection_mem_orthogonal w
  have hmin : ∀ y : EuclideanSpace ℝ (Fin p),
      ‖b + η - (A * L.pinv).toEuclideanLin w‖ ^ 2 + ‖w - ν₁‖ ^ 2 ≤
        ‖b + η - (A * L.pinv).toEuclideanLin y‖ ^ 2 + ‖y - ν₁‖ ^ 2 :=
    ((stdRtoObjective_min_tfae (A * L.pinv) b η ν₁ w).out 4 1).mp rfl
  have hsplit := (isMin_smoothnessObjective_split_iff A L b η (add_sub_cancel w₁ w).symm
    (add_zero ν₁).symm hw₁ hw₂ hν₁ (Submodule.zero_mem _)).mp hmin
  have hw2_eq : w - w₁ = 0 := hsplit.1
  have hw_eq : w = w₁ := by rw [← add_sub_cancel w₁ w, hw2_eq, add_zero]
  change w ∈ LinearMap.range L.toEuclideanLin
  rw [hw_eq]
  exact hw₁

/-- **Filtering equivalence**: projecting `ν` to `range L` before solving the `z`-RTO problem vs.
solving with unprojected `ν` and multiplying by `L.pinv` at the end yield the exact same vector
`(Aᵀ * A + Lᵀ * L)⁻¹ (Aᵀ (b + η) + Lᵀ ν)`. -/
theorem pinv_smoothnessRto_filtering_eq (A : Matrix (Fin m) (Fin n) ℝ)
    {L : Matrix (Fin p) (Fin n) ℝ} (hL : L.rank = n)
    (b η : EuclideanSpace ℝ (Fin m)) (ν : EuclideanSpace ℝ (Fin p)) :
    let ν₁ := (LinearMap.range L.toEuclideanLin).starProjection ν
    let z_unproj := stdPosteriorMean (A * L.pinv) (b + η) +
      (stdPosteriorCov (A * L.pinv)).toEuclideanLin ν
    let z_proj := stdPosteriorMean (A * L.pinv) (b + η) +
      (stdPosteriorCov (A * L.pinv)).toEuclideanLin ν₁
    L.pinv.toEuclideanLin z_unproj = L.pinv.toEuclideanLin z_proj ∧
      L.pinv.toEuclideanLin z_proj =
        (Aᵀ * A + Lᵀ * L)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin (b + η) + Lᵀ.toEuclideanLin ν) := by
  intro ν₁ z_unproj z_proj
  have hν₂_ker : ν - ν₁ ∈ LinearMap.ker Lᵀ.toEuclideanLin := by
    rw [← orthogonal_range_toEuclideanLin]
    exact Submodule.sub_starProjection_mem_orthogonal ν
  have hcov_fix : (stdPosteriorCov (A * L.pinv)).toEuclideanLin (ν - ν₁) = ν - ν₁ := by
    have hnorm_ν₂ : ((A * L.pinv)ᵀ * (A * L.pinv) + 1).toEuclideanLin (ν - ν₁) = ν - ν₁ := by
      have hpinv_ν₂ : (A * L.pinv).toEuclideanLin (ν - ν₁) = 0 := by
        rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply,
          pinv_toEuclideanLin_eq_zero_of_mem_ker_transpose L hν₂_ker, map_zero]
      rw [map_add (Matrix.toLpLin 2 2), LinearMap.add_apply, Matrix.toLpLin_one,
        LinearMap.id_apply, Matrix.toLpLin_mul_same, LinearMap.comp_apply, hpinv_ν₂,
        map_zero, zero_add]
    have hposM : ((A * L.pinv)ᵀ * (A * L.pinv) + 1).PosDef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posDef_conjTranspose_mul_self_add_smul_one (A * L.pinv) one_pos
    have hdetM : IsUnit ((A * L.pinv)ᵀ * (A * L.pinv) + 1).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hposM.isUnit
    calc
      (stdPosteriorCov (A * L.pinv)).toEuclideanLin (ν - ν₁)
          = (stdPosteriorCov (A * L.pinv)).toEuclideanLin
              (((A * L.pinv)ᵀ * (A * L.pinv) + 1).toEuclideanLin (ν - ν₁)) := by rw [hnorm_ν₂]
      _ = ν - ν₁ := by
          rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, stdPosteriorCov_def,
            Matrix.nonsing_inv_mul _ hdetM, Matrix.toLpLin_one, LinearMap.id_apply]
  have hdiff_z : z_unproj - z_proj = ν - ν₁ := by
    calc
      z_unproj - z_proj = (stdPosteriorCov (A * L.pinv)).toEuclideanLin (ν - ν₁) := by
          simp only [z_unproj, z_proj, map_sub]; abel
      _ = ν - ν₁ := hcov_fix
  have hfilt : L.pinv.toEuclideanLin z_unproj = L.pinv.toEuclideanLin z_proj := by
    have h0 := pinv_toEuclideanLin_eq_zero_of_mem_ker_transpose L hν₂_ker
    rw [← hdiff_z, map_sub, sub_eq_zero] at h0
    exact h0
  refine ⟨hfilt, ?_⟩
  let x := L.pinv.toEuclideanLin z_proj
  have hzproj_mem : z_proj ∈ LinearMap.range L.toEuclideanLin :=
    mem_range_stdPosterior_of_mem_range A L b η (Submodule.starProjection_apply_mem _ ν)
  have hLx : L.toEuclideanLin x = z_proj := toEuclideanLin_pinv_of_mem_range L hzproj_mem
  have hnorm_z : ((A * L.pinv)ᵀ * (A * L.pinv) + 1).toEuclideanLin z_unproj =
      (A * L.pinv)ᵀ.toEuclideanLin (b + η) + ν := by
    have h43 := ((stdRtoObjective_min_tfae (A * L.pinv) b η ν z_unproj).out 4 3).mp rfl
    exact (WithLp.ofLp_injective 2) h43
  have hLt_pinv : Lᵀ * (A * L.pinv)ᵀ = Aᵀ := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
      pinv_mul_self_eq_one_of_rank_eq hL, Matrix.transpose_one, Matrix.one_mul]
  have hlhs1 : Lᵀ.toEuclideanLin (((A * L.pinv)ᵀ * (A * L.pinv)).toEuclideanLin z_unproj) =
      (Aᵀ * A).toEuclideanLin x := by
    have hAz : (A * L.pinv).toEuclideanLin z_unproj = A.toEuclideanLin x := by
      rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, hfilt]
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← Matrix.mul_assoc, hLt_pinv,
      Matrix.toLpLin_mul_same, LinearMap.comp_apply, hAz, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul_same]
  have hlhs2 : Lᵀ.toEuclideanLin z_unproj = (Lᵀ * L).toEuclideanLin x := by
    have hzunp : z_unproj = L.toEuclideanLin x + (ν - ν₁) := by rw [hLx, ← hdiff_z]; abel
    rw [hzunp, map_add, LinearMap.mem_ker.mp hν₂_ker, add_zero, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul_same]
  have hrhs : Lᵀ.toEuclideanLin ((A * L.pinv)ᵀ.toEuclideanLin (b + η) + ν) =
      Aᵀ.toEuclideanLin (b + η) + Lᵀ.toEuclideanLin ν := by
    rw [map_add, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hLt_pinv]
  have hnormal : (Aᵀ * A + Lᵀ * L).toEuclideanLin x =
      Aᵀ.toEuclideanLin (b + η) + Lᵀ.toEuclideanLin ν := by
    have hLapp := congrArg Lᵀ.toEuclideanLin hnorm_z
    rw [map_add (Matrix.toLpLin 2 2), LinearMap.add_apply, Matrix.toLpLin_one,
      LinearMap.id_apply, map_add, hlhs1, hlhs2, hrhs, ← LinearMap.add_apply,
      ← map_add (Matrix.toLpLin 2 2)] at hLapp
    exact hLapp
  have hPpos := posDef_transpose_mul_self_add_transpose_mul_self A hL
  have hdetP : IsUnit (Aᵀ * A + Lᵀ * L).det := (Matrix.isUnit_iff_isUnit_det _).mp hPpos.isUnit
  calc
    x = ((Aᵀ * A + Lᵀ * L)⁻¹ * (Aᵀ * A + Lᵀ * L)).toEuclideanLin x := by
        rw [Matrix.nonsing_inv_mul _ hdetP, Matrix.toLpLin_one, LinearMap.id_apply]
    _ = (Aᵀ * A + Lᵀ * L)⁻¹.toEuclideanLin ((Aᵀ * A + Lᵀ * L).toEuclideanLin x) := by
        rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    _ = (Aᵀ * A + Lᵀ * L)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin (b + η) + Lᵀ.toEuclideanLin ν) := by
        rw [hnormal]

/-- **Posterior distribution of the unprojected smoothness RTO sampler**: when `L.rank = n` and
`η ~ N(0, I_m)`, `ν ~ N(0, I_p)` are independent, applying `L.pinv` to the unprojected `z`-RTO
minimizer yields a sample from
`N((Aᵀ * A + Lᵀ * L)⁻¹ (Aᵀ b), (Aᵀ * A + Lᵀ * L)⁻¹)`. -/
theorem hasLaw_pinv_smoothnessRto_unproj (A : Matrix (Fin m) (Fin n) ℝ)
    {L : Matrix (Fin p) (Fin n) ℝ} (hL : L.rank = n) (b : EuclideanSpace ℝ (Fin m))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → EuclideanSpace ℝ (Fin m)} {ν : Ω → EuclideanSpace ℝ (Fin p)}
    (hην : IndepFun η ν P) (hη : HasLaw η (multivariateGaussian 0 1) P)
    (hν : HasLaw ν (multivariateGaussian 0 1) P) :
    HasLaw
      (fun ω ↦ L.pinv.toEuclideanLin
        (stdPosteriorMean (A * L.pinv) (b + η ω) +
          (stdPosteriorCov (A * L.pinv)).toEuclideanLin (ν ω)))
      (multivariateGaussian
        ((Aᵀ * A + Lᵀ * L)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin b))
        (Aᵀ * A + Lᵀ * L)⁻¹) P := by
  let _ : IsProbabilityMeasure P := hη.isProbabilityMeasure
  let Q := Aᵀ * A + Lᵀ * L
  let C := Q⁻¹
  let μ := C.toEuclideanLin (Aᵀ.toEuclideanLin b)
  let X₁ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ (C * Aᵀ).toEuclideanLin (η ω)
  let X₂ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ (C * Lᵀ).toEuclideanLin (ν ω)
  have hQ : Q.PosDef := posDef_transpose_mul_self_add_transpose_mul_self A hL
  have hC : C.PosDef := hQ.inv
  have hdetQ : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have hS₁ : ((C * Aᵀ) * (C * Aᵀ)ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (C * Aᵀ)
  have hS₂ : ((C * Lᵀ) * (C * Lᵀ)ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (C * Lᵀ)
  have hsum_cov : (C * Aᵀ) * (C * Aᵀ)ᵀ + (C * Lᵀ) * (C * Lᵀ)ᵀ = C := by
    have hCt : Cᵀ = C := hC.isHermitian.eq
    calc
      (C * Aᵀ) * (C * Aᵀ)ᵀ + (C * Lᵀ) * (C * Lᵀ)ᵀ
          = C * (Aᵀ * A) * C + C * (Lᵀ * L) * C := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hCt, Matrix.mul_assoc]
      _ = C * (Aᵀ * A + Lᵀ * L) * C := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = (C * Q) * C := rfl
      _ = C := by rw [Matrix.nonsing_inv_mul Q hdetQ, Matrix.one_mul]
  have hsum_law : HasLaw (fun ω ↦ X₁ ω + X₂ ω) (multivariateGaussian 0 C) P := by
    have hconv := (hην.comp (by fun_prop) (by fun_prop)).hasLaw_add
      (hasLaw_smoothness_std (C * Aᵀ) hη) (hasLaw_smoothness_std (C * Lᵀ) hν)
    rw [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0 hS₁ hS₂,
      zero_add, hsum_cov] at hconv
    exact hconv
  have hshift := hasLaw_smoothness_const_add hC.posSemidef μ hsum_law
  have hfun :
      (fun ω ↦ L.pinv.toEuclideanLin (stdPosteriorMean (A * L.pinv) (b + η ω) +
        (stdPosteriorCov (A * L.pinv)).toEuclideanLin (ν ω))) =
        fun ω ↦ μ + (X₁ ω + X₂ ω) := by
    funext ω
    obtain ⟨h1, h2⟩ := pinv_smoothnessRto_filtering_eq A hL b (η ω) (ν ω)
    rw [h1, h2]
    simp only [μ, X₁, X₂, C, Q, map_add, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
    abel
  rwa [hfun]

/-- **Posterior distribution of the pre-projected smoothness RTO sampler**: when `L.rank = n` and
`η ~ N(0, I_m)`, `ν ~ N(0, I_p)` are independent, projecting `ν` onto `range L` before solving
and applying `L.pinv` yields the same posterior law
`N((Aᵀ * A + Lᵀ * L)⁻¹ (Aᵀ b), (Aᵀ * A + Lᵀ * L)⁻¹)`. -/
theorem hasLaw_pinv_smoothnessRto_proj (A : Matrix (Fin m) (Fin n) ℝ)
    {L : Matrix (Fin p) (Fin n) ℝ} (hL : L.rank = n) (b : EuclideanSpace ℝ (Fin m))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Ω → EuclideanSpace ℝ (Fin m)} {ν : Ω → EuclideanSpace ℝ (Fin p)}
    (hην : IndepFun η ν P) (hη : HasLaw η (multivariateGaussian 0 1) P)
    (hν : HasLaw ν (multivariateGaussian 0 1) P) :
    HasLaw
      (fun ω ↦ L.pinv.toEuclideanLin
        (stdPosteriorMean (A * L.pinv) (b + η ω) +
          (stdPosteriorCov (A * L.pinv)).toEuclideanLin
            ((LinearMap.range L.toEuclideanLin).starProjection (ν ω))))
      (multivariateGaussian
        ((Aᵀ * A + Lᵀ * L)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin b))
        (Aᵀ * A + Lᵀ * L)⁻¹) P := by
  have hfun :
      (fun ω ↦ L.pinv.toEuclideanLin (stdPosteriorMean (A * L.pinv) (b + η ω) +
        (stdPosteriorCov (A * L.pinv)).toEuclideanLin
          ((LinearMap.range L.toEuclideanLin).starProjection (ν ω)))) =
        fun ω ↦ L.pinv.toEuclideanLin (stdPosteriorMean (A * L.pinv) (b + η ω) +
          (stdPosteriorCov (A * L.pinv)).toEuclideanLin (ν ω)) := by
    funext ω
    exact (pinv_smoothnessRto_filtering_eq A hL b (η ω) (ν ω)).1.symm
  rw [hfun]
  exact hasLaw_pinv_smoothnessRto_unproj A hL b hην hη hν

end SmoothnessSplitting

/-! ### 3. Reduced / thin QR & normal-equation pseudoinverse formulas -/

section ThinQRAndNormalEquations

variable {m p n : ℕ}

private lemma isUnit_of_isUpperTriangular_pos_diag {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangular) (hpos : ∀ j : Fin n, 0 < R j j) : IsUnit R := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hR, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hpos j).ne'

/-- **Thin QR pseudoinverse formula**: if `L = Q * R` with `Q.IsUnitaryCols`,
`R.IsUpperTriangular`, and strictly positive diagonal entries `0 < R j j`, then `IsUnit R` and
`L.pinv = R⁻¹ * Qᵀ`. -/
theorem pinv_eq_inv_mul_transpose_of_thin_qr {L Q : Matrix (Fin p) (Fin n) ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsUnitaryCols) (hR : R.IsUpperTriangular)
    (hpos : ∀ j : Fin n, 0 < R j j) (hL : L = Q * R) :
    IsUnit R ∧ L.pinv = R⁻¹ * Qᵀ := by
  have hRunit : IsUnit R := isUnit_of_isUpperTriangular_pos_diag hR hpos
  have hQtr : Qᵀ * Q = 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp hQ
  exact ⟨hRunit, Matrix.pinv_of_transpose_mul_eq_one_of_isUnit hL hQtr hRunit⟩

/-- **Existence and uniqueness of thin QR and pseudoinverse** for full-column-rank `L`:
there exist unique `(Q, R)` with `Qᵀ * Q = 1`, `R` upper triangular with positive diagonal and
`IsUnit R`, such that `L = Q * R` and `L.pinv = R⁻¹ * Qᵀ`. -/
theorem exists_thin_qr_pinv {L : Matrix (Fin p) (Fin n) ℝ} (hL : L.rank = n) :
    ∃ (Q : Matrix (Fin p) (Fin n) ℝ) (R : Matrix (Fin n) (Fin n) ℝ),
      Q.IsUnitaryCols ∧ Qᵀ * Q = 1 ∧ R.IsUpperTriangular ∧ (∀ j : Fin n, 0 < R j j) ∧
        IsUnit R ∧ L = Q * R ∧ L.pinv = R⁻¹ * Qᵀ ∧
        ∀ (Q' : Matrix (Fin p) (Fin n) ℝ) (R' : Matrix (Fin n) (Fin n) ℝ),
          Q'.IsUnitaryCols → R'.IsUpperTriangular → (∀ j : Fin n, 0 < R' j j) →
            L = Q' * R' → Q' = Q ∧ R' = R := by
  obtain ⟨Q, R, hQ, hR, _, hEq, hpos_fn⟩ :=
    Matrix.exists_thin_qr_factorization (le_of_rank_eq_cols hL) L
  have hpos := hpos_fn hL
  obtain ⟨hRunit, hpinv⟩ := pinv_eq_inv_mul_transpose_of_thin_qr hQ hR hpos hEq
  have hQtr : Qᵀ * Q = 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp hQ
  refine ⟨Q, R, hQ, hQtr, hR, hpos, hRunit, hEq, hpinv, fun Q' R' hQ' hR' hpos' hEq' ↦ ?_⟩
  exact Matrix.thin_qr_unique hQ' hR' hpos' hEq' hQ hR hpos hEq

/-- **Unique thin QR pair `(Q, R)`** realizing `L = Q * R` and `L.pinv = R⁻¹ * Qᵀ` when
`L.rank = n`. -/
theorem existsUnique_thin_qr_pinv {L : Matrix (Fin p) (Fin n) ℝ} (hL : L.rank = n) :
    ∃! qr : Matrix (Fin p) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
      qr.1.IsUnitaryCols ∧ qr.2.IsUpperTriangular ∧ (∀ j : Fin n, 0 < qr.2 j j) ∧
        IsUnit qr.2 ∧ L = qr.1 * qr.2 ∧ L.pinv = qr.2⁻¹ * qr.1ᵀ := by
  obtain ⟨Q, R, hQ, _, hR, hpos, hRunit, hEq, hpinv, huniq⟩ := exists_thin_qr_pinv hL
  refine ⟨(Q, R), ⟨hQ, hR, hpos, hRunit, hEq, hpinv⟩, ?_⟩
  rintro ⟨Q', R'⟩ ⟨hQ', hR', hpos', _, hEq', _⟩
  obtain ⟨rfl, rfl⟩ := huniq Q' R' hQ' hR' hpos' hEq'
  rfl

/-- Normal-equation action of `L.pinv` on a vector: `L.pinv *ᵥ z = (Lᵀ * L)⁻¹ *ᵥ (Lᵀ *ᵥ z)`. -/
theorem pinv_mulVec_eq_inv_transpose_mul_self {L : Matrix (Fin p) (Fin n) ℝ} (hL : L.rank = n)
    (z : Fin p → ℝ) : L.pinv *ᵥ z = (Lᵀ * L)⁻¹ *ᵥ (Lᵀ *ᵥ z) := by
  rw [pinv_eq_inv_transpose_mul_self_mul_transpose hL, Matrix.mulVec_mulVec]

/-- Normal-equation matrix formula for the transpose pseudoinverse: `L.pinvᵀ = L * (Lᵀ * L)⁻¹`. -/
theorem pinv_transpose_eq_mul_inv_transpose_mul_self {L : Matrix (Fin p) (Fin n) ℝ}
    (hL : L.rank = n) : L.pinvᵀ = L * (Lᵀ * L)⁻¹ := by
  have hsym : ((Lᵀ * L)⁻¹)ᵀ = (Lᵀ * L)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [pinv_eq_inv_transpose_mul_self_mul_transpose hL, Matrix.transpose_mul,
    Matrix.transpose_transpose, hsym]

/-- Normal-equation action of `L.pinvᵀ` on a vector:
`L.pinvᵀ *ᵥ y = L *ᵥ ((Lᵀ * L)⁻¹ *ᵥ y)`. -/
theorem pinv_transpose_mulVec_eq_mul_inv {L : Matrix (Fin p) (Fin n) ℝ} (hL : L.rank = n)
    (y : Fin n → ℝ) : L.pinvᵀ *ᵥ y = L *ᵥ ((Lᵀ * L)⁻¹ *ᵥ y) := by
  rw [pinv_transpose_eq_mul_inv_transpose_mul_self hL, Matrix.mulVec_mulVec]

/-- **Preconditioned forward-operator identity**: `A * L.pinv = ((Lᵀ * L)⁻¹ * Aᵀ)ᵀ * Lᵀ`. -/
theorem mul_pinv_eq_transpose_inv_mul_transpose (A : Matrix (Fin m) (Fin n) ℝ)
    {L : Matrix (Fin p) (Fin n) ℝ} (hL : L.rank = n) :
    A * L.pinv = ((Lᵀ * L)⁻¹ * Aᵀ)ᵀ * Lᵀ := by
  have hsym : ((Lᵀ * L)⁻¹)ᵀ = (Lᵀ * L)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [pinv_eq_inv_transpose_mul_self_mul_transpose hL, Matrix.transpose_mul,
    Matrix.transpose_transpose, hsym, Matrix.mul_assoc]

end ThinQRAndNormalEquations

/-! ### 4. Concrete `3 × 2` smoothness witness -/

section Witness

/-- **Concrete `3 × 2` first-order difference smoothness witness**: verifies `L₂.rank = 2`,
explicit `(L₂ᵀ * L₂)⁻¹`, `L₂.pinv`, thin QR factorization `L₂ = Q₂ * R₂`, orthogonal projection
filtering on an off-range vector `z₂ ∉ range L₂`, and identical posterior `HasLaw` for unprojected
and pre-projected RTO sampling on `N(0, I₁) × N(0, I₃)`. -/
theorem exists_smoothnessPrior_fin_three_two_witness :
    let L₂ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 1], ![0, -1]]
    let A₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let b₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3]
    let z₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 1]
    let Q₂ : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of ![![1 / √2, 1 / √6], ![-(1 / √2), 1 / √6], ![0, -(2 / √6)]]
    let R₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![√2, -(1 / √2)], ![0, √6 / 2]]
    let P₂ : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) :=
      (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).prod
        (multivariateGaussian 0 (1 : Matrix (Fin 3) (Fin 3) ℝ))
    L₂.rank = 2 ∧
      (L₂ᵀ * L₂)⁻¹ = Matrix.of ![![(2 / 3 : ℝ), 1 / 3], ![1 / 3, 2 / 3]] ∧
      L₂.pinv = (L₂ᵀ * L₂)⁻¹ * L₂ᵀ ∧
      L₂.pinv = Matrix.of ![![(2 / 3 : ℝ), -(1 / 3), -(1 / 3)], ![1 / 3, 1 / 3, -(2 / 3)]] ∧
      Q₂.IsUnitaryCols ∧ R₂.IsUpperTriangular ∧ (∀ j : Fin 2, 0 < R₂ j j) ∧
      L₂ = Q₂ * R₂ ∧ L₂.pinv = R₂⁻¹ * Q₂ᵀ ∧
      z₂ ∉ LinearMap.range L₂.toEuclideanLin ∧
      L₂.pinv.toEuclideanLin z₂ =
        L₂.pinv.toEuclideanLin ((LinearMap.range L₂.toEuclideanLin).starProjection z₂) ∧
      L₂.pinv.toEuclideanLin z₂ = WithLp.toLp 2 ![(1 / 3 : ℝ), -(1 / 3)] ∧
      (A₂ᵀ * A₂ + L₂ᵀ * L₂)⁻¹ = (1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (A₂ᵀ * A₂ + L₂ᵀ * L₂)⁻¹.toEuclideanLin (A₂ᵀ.toEuclideanLin b₂) =
        WithLp.toLp 2 ![(1 : ℝ), 1] ∧
      HasLaw
        (fun ω ↦ L₂.pinv.toEuclideanLin
          (stdPosteriorMean (A₂ * L₂.pinv) (b₂ + ω.1) +
            (stdPosteriorCov (A₂ * L₂.pinv)).toEuclideanLin ω.2))
        (multivariateGaussian
          ((A₂ᵀ * A₂ + L₂ᵀ * L₂)⁻¹.toEuclideanLin (A₂ᵀ.toEuclideanLin b₂))
          (A₂ᵀ * A₂ + L₂ᵀ * L₂)⁻¹) P₂ ∧
      HasLaw
        (fun ω ↦ L₂.pinv.toEuclideanLin
          (stdPosteriorMean (A₂ * L₂.pinv) (b₂ + ω.1) +
            (stdPosteriorCov (A₂ * L₂.pinv)).toEuclideanLin
              ((LinearMap.range L₂.toEuclideanLin).starProjection ω.2)))
        (multivariateGaussian
          ((A₂ᵀ * A₂ + L₂ᵀ * L₂)⁻¹.toEuclideanLin (A₂ᵀ.toEuclideanLin b₂))
          (A₂ᵀ * A₂ + L₂ᵀ * L₂)⁻¹) P₂ := by
  intro L₂ A₂ b₂ z₂ Q₂ R₂ P₂
  have hL₂tL₂ : L₂ᵀ * L₂ = Matrix.of ![![(2 : ℝ), -1], ![-1, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L₂, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hL₂tL₂_inv : (L₂ᵀ * L₂)⁻¹ = Matrix.of ![![(2 / 3 : ℝ), 1 / 3], ![1 / 3, 2 / 3]] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hL₂tL₂]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hL₂_rank : L₂.rank = 2 := by
    change L₂.rank = Fintype.card (Fin 2)
    rw [← Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card,
      Matrix.conjTranspose_eq_transpose_of_trivial, hL₂tL₂, Matrix.isUnit_iff_isUnit_det]
    refine isUnit_iff_ne_zero.mpr ?_
    simp [Matrix.det_fin_two]
    norm_num
  have hL₂_pinv := pinv_eq_inv_transpose_mul_self_mul_transpose hL₂_rank
  have hL₂_pinv_mat :
      L₂.pinv = Matrix.of ![![(2 / 3 : ℝ), -(1 / 3), -(1 / 3)], ![1 / 3, 1 / 3, -(2 / 3)]] := by
    rw [hL₂_pinv, hL₂tL₂_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L₂, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hsq2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq6 : √(6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hQ₂ : Q₂.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [Q₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
          Fin.zero_eta, Fin.mk_one, one_div, neg_mul, mul_neg, neg_zero, add_zero, zero_mul]
        field_simp; norm_num [hsq2, hsq6]
  have hR₂_tri : R₂.IsUpperTriangular := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [R₂]
  have hR₂_pos : ∀ j : Fin 2, 0 < R₂ j j := fun j ↦ by
    fin_cases j <;> simp [R₂]
  have hL₂_QR : L₂ = Q₂ * R₂ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [L₂, Q₂, R₂, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, one_div,
        mul_neg, neg_mul, mul_zero, add_zero, zero_mul]
    · norm_num [hsq2]
    · field_simp; norm_num [hsq2]
    · norm_num [hsq2]
    · field_simp; norm_num [hsq2]
    · field_simp; norm_num [hsq6]
  have hL₂_QR_pinv : L₂.pinv = R₂⁻¹ * Q₂ᵀ :=
    (pinv_eq_inv_mul_transpose_of_thin_qr hQ₂ hR₂_tri hR₂_pos hL₂_QR).2
  have hz₂_not_mem : z₂ ∉ LinearMap.range L₂.toEuclideanLin := by
    rintro ⟨x, hx⟩
    have hsum :
        (L₂.toEuclideanLin x) 0 + (L₂.toEuclideanLin x) 1 + (L₂.toEuclideanLin x) 2 = 0 := by
      simp [L₂, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
    have hzsum : z₂ 0 + z₂ 1 + z₂ 2 = 2 := by norm_num [z₂]
    rw [hx] at hsum
    linarith
  have hfilt₂ := (pinv_toEuclideanLin_starProjection_range L₂ z₂).symm
  have hpinv_z₂ : L₂.pinv.toEuclideanLin z₂ = WithLp.toLp 2 ![(1 / 3 : ℝ), -(1 / 3)] := by
    rw [hL₂_pinv_mat]
    ext i; fin_cases i <;> simp [z₂, Matrix.toLpLin_apply] <;> norm_num
  have hpostQ : A₂ᵀ * A₂ + L₂ᵀ * L₂ = (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hL₂tL₂]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₂, Matrix.mul_apply] <;> norm_num
  have hpostC : (A₂ᵀ * A₂ + L₂ᵀ * L₂)⁻¹ = (1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hpostQ, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hpostμ : (A₂ᵀ * A₂ + L₂ᵀ * L₂)⁻¹.toEuclideanLin (A₂ᵀ.toEuclideanLin b₂) =
      WithLp.toLp 2 ![(1 : ℝ), 1] := by
    rw [hpostC]
    ext i; fin_cases i <;> simp [A₂, b₂, Matrix.toLpLin_apply]
  have hind₂ : IndepFun (Prod.fst : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) → _)
      Prod.snd P₂ := indepFun_prod measurable_id measurable_id
  have hη₂ : HasLaw (Prod.fst : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) → _)
      (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) P₂ := measurePreserving_fst.hasLaw
  have hν₂ : HasLaw (Prod.snd : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) → _)
      (multivariateGaussian 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)) P₂ := measurePreserving_snd.hasLaw
  refine ⟨hL₂_rank, hL₂tL₂_inv, hL₂_pinv, hL₂_pinv_mat, hQ₂, hR₂_tri, hR₂_pos, hL₂_QR, hL₂_QR_pinv,
    hz₂_not_mem, hfilt₂, hpinv_z₂, hpostC, hpostμ,
    hasLaw_pinv_smoothnessRto_unproj A₂ hL₂_rank b₂ hind₂ hη₂ hν₂,
    hasLaw_pinv_smoothnessRto_proj A₂ hL₂_rank b₂ hind₂ hη₂ hν₂⟩

end Witness

end Papers.arxiv_2502_05703

end
