module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Filip Bělík, Yanlai Chen, Akil Narayan, "Greedy Rational
Approximation for Frequency-Domain Model Reduction of Parametric LTI Systems",
arXiv:2512.23814 (v1), https://arxiv.org/abs/2512.23814. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2512_23814/README.md. -/

public import PaperLib.Analysis.Matrix.NumericalRange
public import PaperLib.LinearAlgebra.Matrix.PencilPoleResidue.Basic
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic

/-!
# Strict Dissipativity, Sectorial Matrices, Projections, and Extremal Singular Values

Matrix-analytic, stability, projection, and extremal singular-value foundations for Filip Bělík,
Yanlai Chen, and Akil Narayan, *Greedy Rational Approximation for Frequency-Domain Model Reduction
of Parametric LTI Systems* (`arXiv:2512.23814v1`, Sections 2.1, 2.2, 3.2, 3.4, and 3.5).

## Main declarations
* `Matrix.hermitianPart`, `Matrix.re_inner_hermitianPart_eq`, `Matrix.inner_hermitianPart_eq`,
  `abs_re_inner_hermitianPart_conjTranspose_mul_le`,
  `mem_numericalRange_iff_exists_div`,
  `spectrum_subset_numericalRange`.
* `Matrix.IsHurwitzMatrix`, `Matrix.IsHurwitzMatrix.isHurwitzPencil`,
  `IsHurwitzMatrix.isUnit_I_mul_sub`, `IsHurwitzMatrix.exists_norm_exp_smul_le`,
  `IsStrictlyDissipative`, `IsParametricHurwitz`,
  `IsParametricStrictlyDissipative`,
  `IsStrictlyDissipative.exists_re_le_neg`, `IsStrictlyDissipative.isHurwitzMatrix`,
  `IsStrictlyDissipative.norm_exp_smul_le`.
* `Complex.sectorialCone`, `Complex.mem_sectorialCone_iff`, `Complex.convex_sectorialCone`,
  `sectorialCone_sdiff_subset_re_neg`, `IsSectorialMatrix`,
  `isStrictlyDissipative_iff_exists_isSectorialMatrix`.
* `Matrix.galerkinProjA`, `Matrix.galerkinProjB`, `Matrix.galerkinProjC`,
`petrovGalerkinProjA`,
  `petrovGalerkinProjB`, `petrovGalerkinProjC`,
  `IsStrictlyDissipative.galerkin`,
  `IsSectorialMatrix.galerkin`, `petrovGalerkin_not_dissipative_not_hurwitz_witness`.
* `Matrix.minSingularValue`, `Matrix.maxSingularValue`, `Matrix.minSingularValue_mul_norm_le`,
  `minSingularValue_pos_iff_isUnit`, `l2_opNorm_inv_eq_inv_minSingularValue`,
  `minSingularValue_sq_eq_eigenvalues₀_last`, `minSingularValue_sq_eq_sInf`,
  `coupled_fin2_dissipative_sectorial_singularValues_witness`.

## Source correspondence
* Section 2.1:
  `mem_numericalRange_iff_exists_div`, `IsHurwitzMatrix`,
  `IsStrictlyDissipative`,
  `IsParametricHurwitz`, `IsParametricStrictlyDissipative`,
  `IsHurwitzMatrix.exists_norm_exp_smul_le`, `IsStrictlyDissipative.isHurwitzMatrix`,
  `IsStrictlyDissipative.norm_exp_smul_le`.
* Section 2.2:
  `galerkinProjA`, `galerkinProjB`, `galerkinProjC`,
  `petrovGalerkinProjA`,
  `petrovGalerkinProjB`, `petrovGalerkinProjC`,
  `IsStrictlyDissipative.galerkin`,
  `IsStrictlyDissipative.isHurwitzMatrix_galerkin`,
  `petrovGalerkin_not_dissipative_not_hurwitz_witness`.
* Section 3.2:
  `sectorialCone`, `mem_sectorialCone_iff`, `convex_sectorialCone`,
  `sectorialCone_sdiff_subset_re_neg`, `IsSectorialMatrix`,
  `IsSectorialMatrix.isStrictlyDissipative`, `IsSectorialMatrix.isHurwitzMatrix`,
  `IsSectorialMatrix.galerkin`, `isStrictlyDissipative_iff_exists_isSectorialMatrix`.
* Sections 3.4 & 3.5: `hermitianPart`, `minSingularValue`,
  `maxSingularValue`, `minSingularValue_mul_norm_le`,
  `norm_toEuclideanLin_le_maxSingularValue`, `minSingularValue_pos_iff_isUnit`,
  `l2_opNorm_inv_eq_inv_minSingularValue`, `minSingularValue_sq_eq_eigenvalues₀_last`,
  `minSingularValue_sq_eq_sInf`,
  `coupled_fin2_dissipative_sectorial_singularValues_witness`.
## Formalization Notes
None.
-/
public section
noncomputable section
open Set
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder Polynomial
namespace Papers.arxiv_2512_23814
open Matrix
/-! ### 1. Hermitian Part of a Complex Square Matrix -/
section HermitianPartAlgebra
variable {ι : Type*}
/-- The Hermitian part $M^{\mathrm{H}} = \frac{1}{2}(M + M^*)$ of a complex square matrix `M`. -/
def hermitianPart (M : Matrix ι ι ℂ) : Matrix ι ι ℂ := (1 / 2 : ℂ) • (M + Mᴴ)
theorem hermitianPart_def (M : Matrix ι ι ℂ) : (hermitianPart M) = (1 / 2 : ℂ) • (M + Mᴴ) := by rfl
@[simp, grind =] theorem hermitianPart_apply (M : Matrix ι ι ℂ) (i j : ι) :
    (hermitianPart M) i j = (1 / 2 : ℂ) * (M i j + star (M j i)) := by simp [hermitianPart_def]
@[simp, grind =] theorem hermitianPart_zero : (hermitianPart (0 : Matrix ι ι ℂ)) = 0 := by
  simp [hermitianPart_def]
@[simp, grind =] theorem hermitianPart_neg (M : Matrix ι ι ℂ) :
    (hermitianPart (-M)) = -(hermitianPart M) := by
  rw [hermitianPart_def, hermitianPart_def, conjTranspose_neg, ← neg_add, smul_neg]
/-- Conjugate transposition leaves `hermitianPart` invariant. -/
@[simp, grind =] theorem hermitianPart_conjTranspose (M : Matrix ι ι ℂ) :
    hermitianPart Mᴴ = hermitianPart M := by ext i j; simp [hermitianPart_apply, add_comm]
/-- The Hermitian part of every complex square matrix is Hermitian. -/
theorem isHermitian_hermitianPart (M : Matrix ι ι ℂ) : (hermitianPart M).IsHermitian := by
  have hstar : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [IsHermitian, hermitianPart_def, conjTranspose_smul, hstar, conjTranspose_add,
    conjTranspose_conjTranspose, add_comm]
/-- Every Hermitian matrix equals its own `hermitianPart`. -/
theorem hermitianPart_eq_self_of_isHermitian {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    (hermitianPart M) = M := by ext i j; rw [hermitianPart_apply, hM.apply i j]; ring
/-- Additivity of `hermitianPart`. -/
@[simp, grind =] theorem hermitianPart_add (M N : Matrix ι ι ℂ) :
    (hermitianPart (M + N)) = (hermitianPart M) + (hermitianPart N) := by
  rw [hermitianPart_def, hermitianPart_def, hermitianPart_def, conjTranspose_add,
    add_add_add_comm, smul_add]
@[simp, grind =] theorem hermitianPart_sub (M N : Matrix ι ι ℂ) :
    (hermitianPart (M - N)) = (hermitianPart M) - (hermitianPart N) := by
  rw [hermitianPart_def, hermitianPart_def, hermitianPart_def, conjTranspose_sub,
    sub_add_sub_comm, smul_sub]
/-- Real scalar homogeneity of `hermitianPart`. -/
@[simp, grind =] theorem hermitianPart_smul_real (r : ℝ) (M : Matrix ι ι ℂ) :
    (hermitianPart (r • M)) = r • (hermitianPart M) := by
  have hr (X : Matrix ι ι ℂ) : r • X = (r : ℂ) • X := by ext i j; simp [Complex.real_smul]
  rw [hr M, hr (hermitianPart M), hermitianPart_def, hermitianPart_def, conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, ← smul_add, smul_smul, mul_comm, ← smul_smul]
end HermitianPartAlgebra
section UnitNormalize
variable {ι : Type*} [Fintype ι]
private lemma unit_normalize {v : EuclideanSpace ℂ ι} (hv : v ≠ 0) :
    0 < ‖v‖ ∧ ‖(‖v‖ : ℂ)⁻¹ • v‖ = 1 ∧ v = (‖v‖ : ℂ) • ((‖v‖ : ℂ)⁻¹ • v) := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨hv_pos, ?_, (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hv_pos.ne') v).symm⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
    inv_mul_cancel₀ hv_pos.ne']
end UnitNormalize
section HermitianPartInner
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private lemma inner_toEuclideanLin_eq_star_dotProduct {κ : Type*} [Fintype κ] (M : Matrix κ ι ℂ)
    (x : EuclideanSpace ℂ κ) (y : EuclideanSpace ℂ ι) :
    ⟪x, M.toEuclideanLin y⟫_ℂ = star x.ofLp ⬝ᵥ M *ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def, dotProduct,
    Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma inner_conjTranspose_mul_toEuclideanLin {κ : Type*} [Fintype κ]
    (M₀ M₁ : Matrix κ ι ℂ) (x y : EuclideanSpace ℂ ι) :
    ⟪x, (M₀ᴴ * M₁).toEuclideanLin y⟫_ℂ = ⟪M₀.toEuclideanLin x, M₁.toEuclideanLin y⟫_ℂ := by
  rw [inner_toEuclideanLin_eq_star_dotProduct, inner_toEuclideanLin_eq_star_dotProduct,
    ← mulVec_mulVec]
  set u : ι → ℂ := x.ofLp; set w : κ → ℂ := M₁ *ᵥ y.ofLp
  calc
    star u ⬝ᵥ M₀ᴴ *ᵥ w = ∑ j : ι, ∑ k : κ, star (u j) * (star (M₀ k j) * w k) := by
      simp only [dotProduct, mulVec, Pi.star_apply, conjTranspose_apply, Finset.mul_sum]
    _ = ∑ k : κ, ∑ j : ι, (star (M₀ k j) * star (u j)) * w k := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = star (M₀ *ᵥ u) ⬝ᵥ w := by
      simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
omit [DecidableEq ι] in
private lemma star_dotProduct_self_eq_norm_sq (x : ι → ℂ) :
    star x ⬝ᵥ x = ((‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ ^ 2 : ℝ) : ℂ) := by
  classical
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  have h1 : ⟪v, v⟫_ℂ = star x ⬝ᵥ x := by
    simpa [v, toEuclideanLin, toLpLin_one] using
      inner_toEuclideanLin_eq_star_dotProduct (1 : Matrix ι ι ℂ) v v
  rw [← h1, inner_self_eq_norm_sq_to_K]; norm_cast
/-- The quadratic form of `hermitianPart M` equals the real part of `⟪x, M x⟫_ℂ`
embedded in `ℂ`. -/
theorem inner_hermitianPart_eq (M : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    ⟪x, (hermitianPart M).toEuclideanLin x⟫_ℂ = (RCLike.re ⟪x, M.toEuclideanLin x⟫_ℂ : ℂ) := by
  have hadj : ⟪x, Mᴴ.toEuclideanLin x⟫_ℂ = star ⟪x, M.toEuclideanLin x⟫_ℂ := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, RCLike.star_def,
      inner_conj_symm]
  have hre_eq : RCLike.re ⟪x, M.toEuclideanLin x⟫_ℂ = (⟪x, M.toEuclideanLin x⟫_ℂ).re := rfl
  rw [hre_eq, hermitianPart_def, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
    inner_smul_right, inner_add_right, hadj, Complex.star_def, Complex.add_conj,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring
/-- Real-part quadratic-form identity between `M` and `(hermitianPart M)`, and exact real-valuedness
of `⟪x, (hermitianPart M) x⟫_ℂ`. -/
theorem re_inner_hermitianPart_eq (M : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    RCLike.re ⟪x, M.toEuclideanLin x⟫_ℂ = RCLike.re ⟪x, (hermitianPart M).toEuclideanLin x⟫_ℂ ∧
      ⟪x, (hermitianPart M).toEuclideanLin x⟫_ℂ = (RCLike.re ⟪x, M.toEuclideanLin x⟫_ℂ : ℂ) :=
  ⟨(M.re_inner_hermitianPart x).trans (by rw [← hermitianPart_def]), (inner_hermitianPart_eq M) x⟩
/-- Cauchy–Schwarz bound `|(⟪v, (hermitianPart (M₀ᴴ * M₁)) v⟫_ℂ).re| ≤ ‖M₀ v‖ * ‖M₁ v‖`. -/
theorem abs_re_inner_hermitianPart_conjTranspose_mul_le {κ : Type*} [Fintype κ]
    (M₀ M₁ : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) :
    |(⟪v, (hermitianPart (M₀ᴴ * M₁)).toEuclideanLin v⟫_ℂ).re| ≤
      ‖M₀.toEuclideanLin v‖ * ‖M₁.toEuclideanLin v‖ := by
  have h1 := ((re_inner_hermitianPart_eq (M₀ᴴ * M₁)) v).1
  change (⟪v, (M₀ᴴ * M₁).toEuclideanLin v⟫_ℂ).re =
    (⟪v, (hermitianPart (M₀ᴴ * M₁)).toEuclideanLin v⟫_ℂ).re at h1
  rw [← h1, inner_conjTranspose_mul_toEuclideanLin]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
/-! ### 2. Numerical Range Rayleigh-Quotient Equivalence -/
/-- Equivalence between unit-sphere membership in `M.numericalRange` and the nonzero Rayleigh
quotient `(star x ⬝ᵥ M *ᵥ x) / (star x ⬝ᵥ x)`. -/
theorem mem_numericalRange_iff_exists_div {M : Matrix ι ι ℂ} {z : ℂ} :
    z ∈ M.numericalRange ↔ ∃ x : ι → ℂ, x ≠ 0 ∧ (star x ⬝ᵥ M *ᵥ x) / (star x ⬝ᵥ x) = z := by
  rw [mem_numericalRange_iff_exists_dotProduct]; constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u.ofLp, fun h0 ↦ by simp [WithLp.ofLp_injective 2 h0] at hu, ?_⟩
    rw [star_dotProduct_self_eq_norm_sq, WithLp.toLp_ofLp, hu]; simp
  · rintro ⟨x, hx, rfl⟩
    let v : EuclideanSpace ℂ ι := WithLp.toLp 2 x
    obtain ⟨hv_pos, hu, -⟩ := unit_normalize (v := v) fun h0 ↦ hx (congrArg WithLp.ofLp h0)
    refine ⟨(‖v‖ : ℂ)⁻¹ • v, hu, ?_⟩
    have hu_ofLp : ((‖v‖ : ℂ)⁻¹ • v).ofLp = (‖v‖ : ℂ)⁻¹ • x := rfl
    rw [hu_ofLp, star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, star_inv₀,
      Complex.star_def, Complex.conj_ofReal, star_dotProduct_self_eq_norm_sq]
    change (‖v‖ : ℂ)⁻¹ * ((‖v‖ : ℂ)⁻¹ * (star x ⬝ᵥ M *ᵥ x)) =
      (star x ⬝ᵥ M *ᵥ x) / ((‖v‖ ^ 2 : ℝ) : ℂ)
    have hv_ne : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
    push_cast; field_simp [hv_ne]
/-- Every complex eigenvalue in `spectrum ℂ A` belongs to `A.numericalRange`. -/
theorem spectrum_subset_numericalRange (A : Matrix ι ι ℂ) : spectrum ℂ A ⊆ A.numericalRange := by
  intro μ hμ; rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
  have hnot_inj : ¬ Function.Injective (A - μ • (1 : Matrix ι ι ℂ)).mulVecLin :=
    mt mulVec_injective_iff_isUnit.mp fun h ↦ hμ (by simpa [neg_sub] using h.neg)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj; push Not at hnot_inj
  obtain ⟨v, hv_ker, hv_ne⟩ := hnot_inj
  rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec,
    sub_eq_zero] at hv_ker
  exact mem_numericalRange_of_mulVec_eq_smul hv_ker hv_ne
end HermitianPartInner
/-! ### 3. Hurwitz Stability and Strict Dissipativity -/
section HurwitzAndDissipative
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- A square complex matrix `A` is Hurwitz-stable if `∀ μ ∈ spectrum ℂ A, μ.re < 0`. -/
def IsHurwitzMatrix (A : Matrix ι ι ℂ) : Prop := ∀ μ ∈ spectrum ℂ A, μ.re < 0
theorem isHurwitzMatrix_def (A : Matrix ι ι ℂ) :
    (IsHurwitzMatrix A) = ∀ μ ∈ spectrum ℂ A, μ.re < 0 := by rfl
@[simp, grind =] theorem isHurwitzMatrix_iff {A : Matrix ι ι ℂ} :
    (IsHurwitzMatrix A) ↔ ∀ μ ∈ spectrum ℂ A, μ.re < 0 := by rfl
/-- Characteristic-polynomial root characterization of `IsHurwitzMatrix`. -/
theorem isHurwitzMatrix_iff_forall_charpoly_eval_eq_zero {A : Matrix ι ι ℂ} :
    (IsHurwitzMatrix A) ↔ ∀ μ : ℂ, A.charpoly.eval μ = 0 → μ.re < 0 := by
  simp only [isHurwitzMatrix_iff, Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot]
/-- A Hurwitz matrix `A` forms a Hurwitz standard pencil `(1, A)`. -/
theorem IsHurwitzMatrix.isHurwitzPencil {A : Matrix ι ι ℂ} (hA : (IsHurwitzMatrix A)) :
    Matrix.IsHurwitzPencil 1 A := by
  rw [Matrix.isHurwitzPencil_iff]; refine ⟨isUnit_one, fun s hs ↦ ?_⟩
  by_contra hnot; exact (hA s (by rwa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one])).not_ge hs
/-- Equivalence between `Matrix.IsHurwitzPencil 1 A` and `(IsHurwitzMatrix A)`. -/
theorem isHurwitzPencil_one_iff_isHurwitzMatrix {A : Matrix ι ι ℂ} :
    Matrix.IsHurwitzPencil 1 A ↔ (IsHurwitzMatrix A) := by
  refine ⟨fun h μ hμ ↦ ?_, IsHurwitzMatrix.isHurwitzPencil⟩
  by_contra hge
  have hunit := ((Matrix.isHurwitzPencil_iff 1 A).mp h).2 μ (not_lt.mp hge)
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ; exact hμ hunit
/-- For a Hurwitz matrix `A`, `(Complex.I * ω) • 1 - A` is nonsingular for every `ω : ℝ`. -/
theorem IsHurwitzMatrix.isUnit_I_mul_sub {A : Matrix ι ι ℂ} (hA : (IsHurwitzMatrix A)) (ω : ℝ) :
    IsUnit ((Complex.I * ω : ℂ) • 1 - A) :=
  ((Matrix.isHurwitzPencil_iff 1 A).mp hA.isHurwitzPencil).2 (Complex.I * ω) (by simp)
private lemma toEuclideanCLM_exp_complex_smul (M : Matrix ι ι ℂ) (z : ℂ) :
    toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp (z • M)) =
      NormedSpace.exp (z • toEuclideanCLM (n := ι) (𝕜 := ℂ) M) := by
  let +nondep : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
    .restrictScalars ℚ ℂ _
  have := FiniteDimensional.completeSpace ℂ (Matrix ι ι ℂ)
  have := FiniteDimensional.completeSpace ℂ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
  have hmap := NormedSpace.map_exp
    (toEuclideanCLM (n := ι) (𝕜 := ℂ)).toAlgEquiv.toRingEquiv.toRingHom
    (continuous_toEuclideanCLM (ι := ι) (𝕜 := ℂ)) (z • M)
  have h1 : (toEuclideanCLM (n := ι) (𝕜 := ℂ)).toAlgEquiv.toRingEquiv.toRingHom
      (NormedSpace.exp (z • M)) = toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp (z • M)) := rfl
  have h2 : (toEuclideanCLM (n := ι) (𝕜 := ℂ)).toAlgEquiv.toRingEquiv.toRingHom (z • M) =
      z • toEuclideanCLM (n := ι) (𝕜 := ℂ) M := map_smul (toEuclideanCLM (n := ι) (𝕜 := ℂ)) z M
  rwa [h1, h2] at hmap
/-- **Exponential semigroup decay of a Hurwitz matrix**: `∃ K α > 0, ∀ t ≥ 0,
‖NormedSpace.exp (t • A)‖ ≤ K * Real.exp (-α * t)`. -/
theorem IsHurwitzMatrix.exists_norm_exp_smul_le {A : Matrix ι ι ℂ} (hA : (IsHurwitzMatrix A)) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ t ≥ 0, ‖NormedSpace.exp (t • A)‖ ≤ K * Real.exp (-α * t) := by
  let T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := toEuclideanCLM (n := ι) (𝕜 := ℂ) A
  have hq : Polynomial.aeval T A.charpoly = 0 := by
    have halg : T = (toEuclideanCLM (n := ι) (𝕜 := ℂ)).toAlgEquiv.toAlgHom A := rfl
    rw [halg, Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]
  obtain ⟨K, α, hK, hα, hdecay⟩ := ContinuousLinearMap.exists_norm_exp_smul_le_of_aeval_eq_zero'
    T hq (isHurwitzMatrix_iff_forall_charpoly_eval_eq_zero.mp hA)
  refine ⟨K, α, hK, hα, fun t ht ↦ ?_⟩
  have hsmul : t • A = (t : ℂ) • A := by ext i j; simp [Complex.real_smul]
  rw [hsmul, ← l2_opNorm_toEuclideanCLM (NormedSpace.exp ((t : ℂ) • A)),
    toEuclideanCLM_exp_complex_smul A (t : ℂ)]
  exact hdecay t ht
/-- A square complex matrix `A` is strictly dissipative if `∀ z ∈ A.numericalRange, z.re < 0`. -/
def IsStrictlyDissipative (A : Matrix ι ι ℂ) : Prop := ∀ z ∈ A.numericalRange, z.re < 0
theorem isStrictlyDissipative_def (A : Matrix ι ι ℂ) :
    (IsStrictlyDissipative A) = ∀ z ∈ A.numericalRange, z.re < 0 := by rfl
@[simp, grind =] theorem isStrictlyDissipative_iff {A : Matrix ι ι ℂ} :
    (IsStrictlyDissipative A) ↔ ∀ z ∈ A.numericalRange, z.re < 0 := by rfl
/-- A parametric matrix family `A` is Hurwitz-stable over `P` if `IsHurwitzMatrix (A p)`
on `P`. -/
def IsParametricHurwitz {param : Type*} (A : param → Matrix ι ι ℂ) (P : Set param) : Prop :=
  ∀ p ∈ P, (IsHurwitzMatrix (A p))
theorem isParametricHurwitz_def {param : Type*} (A : param → Matrix ι ι ℂ) (P : Set param) :
    IsParametricHurwitz A P = ∀ p ∈ P, (IsHurwitzMatrix (A p)) := by rfl
@[simp, grind =] theorem isParametricHurwitz_iff {param : Type*} {A : param → Matrix ι ι ℂ}
    {P : Set param} : IsParametricHurwitz A P ↔ ∀ p ∈ P, (IsHurwitzMatrix (A p)) := by rfl
/-- A parametric matrix family `A` is strictly dissipative over `P` if
`IsStrictlyDissipative (A p)`
for all `p ∈ P`. -/
def IsParametricStrictlyDissipative {param : Type*} (A : param → Matrix ι ι ℂ)
    (P : Set param) : Prop := ∀ p ∈ P, (IsStrictlyDissipative (A p))
theorem isParametricStrictlyDissipative_def {param : Type*} (A : param → Matrix ι ι ℂ)
    (P : Set param) :
    IsParametricStrictlyDissipative A P = ∀ p ∈ P, (IsStrictlyDissipative (A p)) := by rfl
@[simp, grind =] theorem isParametricStrictlyDissipative_iff {param : Type*}
    {A : param → Matrix ι ι ℂ} {P : Set param} :
    IsParametricStrictlyDissipative A P ↔ ∀ p ∈ P, (IsStrictlyDissipative (A p)) := by rfl
/-- `A` is strictly dissipative if and only if `-A` is strictly accretive. -/
theorem isStrictlyDissipative_iff_neg_isStrictlyAccretive {A : Matrix ι ι ℂ} :
    (IsStrictlyDissipative A) ↔ (-A).IsStrictlyAccretive := by
  rw [isStrictlyDissipative_iff, isStrictlyAccretive_iff]; constructor
  · intro hA x hx
    obtain ⟨hnorm, hu, hx_eq⟩ := unit_normalize hx
    let u : EuclideanSpace ℂ ι := (‖x‖ : ℂ)⁻¹ • x
    have hneg_re : (⟪u, A.toEuclideanLin u⟫_ℂ).re < 0 :=
      hA _ (mem_numericalRange_iff.mpr ⟨u, hu, rfl⟩)
    conv_rhs => rw [hx_eq]
    rw [map_neg, LinearMap.neg_apply, inner_neg_right, map_smul, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← sq]
    change 0 < (-(↑(‖x‖ ^ 2) * ⟪u, A.toEuclideanLin u⟫_ℂ)).re
    rw [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith [sq_pos_of_pos hnorm]
  · intro hneg z hz
    obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
    have hpos := hneg x fun h0 ↦ by simp [h0] at hx
    rw [map_neg, LinearMap.neg_apply, inner_neg_right] at hpos
    change 0 < (-⟪x, A.toEuclideanLin x⟫_ℂ).re at hpos
    linarith [Complex.neg_re ⟪x, A.toEuclideanLin x⟫_ℂ]
/-- `A` is strictly dissipative if and only if `-(A + Aᴴ)` is positive definite. -/
theorem isStrictlyDissipative_iff_posDef_neg_add_conjTranspose {A : Matrix ι ι ℂ} :
    (IsStrictlyDissipative A) ↔ (-(A + Aᴴ)).PosDef := by
  rw [isStrictlyDissipative_iff_neg_isStrictlyAccretive,
    isStrictlyAccretive_iff_posDef_add_conjTranspose, conjTranspose_neg, neg_add]
/-- `A` is strictly dissipative if and only if `-(hermitianPart A)` is positive definite. -/
theorem isStrictlyDissipative_iff_neg_hermitianPart_posDef {A : Matrix ι ι ℂ} :
    (IsStrictlyDissipative A) ↔ (-(hermitianPart A)).PosDef := by
  rw [isStrictlyDissipative_iff_posDef_neg_add_conjTranspose]
  have hrel : -(hermitianPart A) = (1 / 2 : ℝ) • (-(A + Aᴴ)) := by
    ext i j; simp [hermitianPart_def, Complex.real_smul]
  rw [hrel]; exact ⟨fun h ↦ h.smul (by positivity : (0 : ℝ) < 1 / 2), fun h ↦ by
    simpa [smul_smul] using h.smul (zero_lt_two : (0 : ℝ) < 2)⟩
/-- On `[Nonempty ι]`, strict dissipativity yields `α > 0` with `z.re ≤ -α` for all `z ∈ W(A)`. -/
theorem IsStrictlyDissipative.exists_re_le_neg [Nonempty ι] {A : Matrix ι ι ℂ}
    (hA : (IsStrictlyDissipative A)) :
    ∃ α > 0, ∀ z ∈ A.numericalRange, z.re ≤ -α := by
  have hacc : (-A).IsStrictlyAccretive := isStrictlyDissipative_iff_neg_isStrictlyAccretive.mp hA
  have hpos : 0 < sInf (RCLike.re '' (-A).numericalRange) :=
    isStrictlyAccretive_iff_sInf_pos.mp hacc
  have hK : IsCompact (RCLike.re '' (-A).numericalRange) :=
    (-A).isCompact_numericalRange.image RCLike.continuous_re
  refine ⟨sInf (RCLike.re '' (-A).numericalRange), hpos, fun z hz ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
  have hmem : -⟪x, A.toEuclideanLin x⟫_ℂ ∈ (-A).numericalRange :=
    mem_numericalRange_iff.mpr ⟨x, hx, by rw [map_neg, LinearMap.neg_apply, inner_neg_right]⟩
  have hle : sInf (RCLike.re '' (-A).numericalRange) ≤ (-⟪x, A.toEuclideanLin x⟫_ℂ).re :=
    csInf_le hK.bddBelow (mem_image_of_mem RCLike.re hmem)
  linarith [Complex.neg_re ⟪x, A.toEuclideanLin x⟫_ℂ]
/-- Every strictly dissipative matrix is Hurwitz-stable. -/
theorem IsStrictlyDissipative.isHurwitzMatrix {A : Matrix ι ι ℂ}
    (hA : (IsStrictlyDissipative A)) : (IsHurwitzMatrix A) :=
  fun μ hμ ↦ hA μ (spectrum_subset_numericalRange A hμ)
/-- Every strictly dissipative matrix `A` forms a Hurwitz standard pencil `(1, A)`. -/
theorem IsStrictlyDissipative.isHurwitzPencil {A : Matrix ι ι ℂ}
    (hA : (IsStrictlyDissipative A)) : Matrix.IsHurwitzPencil 1 A :=
  hA.isHurwitzMatrix.isHurwitzPencil
/-- Every parametrically strictly dissipative family is parametrically Hurwitz-stable. -/
theorem IsParametricStrictlyDissipative.isParametricHurwitz {param : Type*}
    {A : param → Matrix ι ι ℂ} {P : Set param} (hA : IsParametricStrictlyDissipative A P) :
    IsParametricHurwitz A P := fun p hp ↦ (hA p hp).isHurwitzMatrix
omit [DecidableEq ι] in
private lemma norm_exp_smul_le_one_of_re_nonpos {S : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    (hS : ∀ y : EuclideanSpace ℂ ι, (⟪y, S y⟫_ℂ).re ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((t : ℂ) • S)‖ ≤ 1 := by
  have := FiniteDimensional.completeSpace ℂ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
  have hsmul_t : t • S = (t : ℂ) • S := by ext v; simp [Complex.real_smul]
  rw [← hsmul_t]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]; let evx : (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) →L[ℝ] EuclideanSpace ℂ ι :=
    (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ ι) x).restrictScalars ℝ
  let z : ℝ → EuclideanSpace ℂ ι := fun s ↦ NormedSpace.exp (s • S) x
  have hz_deriv (s : ℝ) : HasDerivAt z (S (z s)) s :=
    evx.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' S s)
  let evalCoord (i : ι) : EuclideanSpace ℂ ι →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℂ)).toContinuousLinearMap
  have hz_coord (i : ι) (s : ℝ) : HasDerivAt (fun u ↦ (z u).ofLp i) ((S (z s)).ofLp i) s :=
    (evalCoord i).hasFDerivAt.comp_hasDerivAt s (hz_deriv s)
  let g : ℝ → ℝ := fun s ↦ ∑ i ∈ Finset.univ, (((z s).ofLp i).re ^ 2 + ((z s).ofLp i).im ^ 2)
  have hg_eq (s : ℝ) : g s = ‖z s‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hg_deriv (s : ℝ) : HasDerivAt g (2 * (⟪z s, S (z s)⟫_ℂ).re) s := by
    have hsum : HasDerivAt g (∑ i ∈ Finset.univ, (2 * ((z s).ofLp i).re * ((S (z s)).ofLp i).re +
          2 * ((z s).ofLp i).im * ((S (z s)).ofLp i).im)) s := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hz_coord i s)
      have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hz_coord i s)
      have hsq1 : HasDerivAt (fun u ↦ ((z u).ofLp i).re ^ 2)
          (2 * ((z s).ofLp i).re * ((S (z s)).ofLp i).re) s := by
        simpa [pow_one] using hre.fun_pow 2
      have hsq2 : HasDerivAt (fun u ↦ ((z u).ofLp i).im ^ 2)
          (2 * ((z s).ofLp i).im * ((S (z s)).ofLp i).im) s := by
        simpa [pow_one] using him.fun_pow 2
      exact hsq1.fun_add hsq2
    have hinner : ∑ i ∈ Finset.univ, (2 * ((z s).ofLp i).re * ((S (z s)).ofLp i).re +
          2 * ((z s).ofLp i).im * ((S (z s)).ofLp i).im) = 2 * (⟪z s, S (z s)⟫_ℂ).re := by
      rw [PiLp.inner_apply, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [RCLike.inner_apply, Complex.conj_re, Complex.conj_im, Complex.mul_re]; ring
    rwa [hinner] at hsum
  have hg_anti : Antitone g := antitone_of_deriv_nonpos
    (fun s ↦ (hg_deriv s).differentiableAt)
    (fun s ↦ by rw [(hg_deriv s).deriv]; linarith [hS (z s)])
  have hgt := hg_anti ht; rw [hg_eq t, hg_eq 0] at hgt
  have hz0 : z 0 = x := by
    have h0 : z 0 = NormedSpace.exp ((0 : ℝ) • S) x := rfl
    rw [h0, zero_smul ℝ S, NormedSpace.exp_zero, one_apply_eq_self]
  rw [hz0] at hgt; nlinarith [norm_nonneg (z t), norm_nonneg x]
/-- **Quantitative Lumer–Phillips exponential bound**: if `∀ z ∈ A.numericalRange, z.re ≤ -α`,
then `‖NormedSpace.exp (t • A)‖ ≤ Real.exp (-α * t)` for all `t ≥ 0`. -/
theorem IsStrictlyDissipative.norm_exp_smul_le {A : Matrix ι ι ℂ} {α : ℝ}
    (hα : ∀ z ∈ A.numericalRange, z.re ≤ -α) :
    ∀ t ≥ 0, ‖NormedSpace.exp (t • A)‖ ≤ Real.exp (-α * t) := by
  intro t ht
  let B : Matrix ι ι ℂ := A + (α : ℂ) • 1
  let S : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := toEuclideanCLM (n := ι) (𝕜 := ℂ) B
  have hS : ∀ y : EuclideanSpace ℂ ι, (⟪y, S y⟫_ℂ).re ≤ 0 := by
    intro y; rcases eq_or_ne y 0 with rfl | hy
    · simp
    · obtain ⟨_, hu, hy_eq⟩ := unit_normalize hy
      let u : EuclideanSpace ℂ ι := (‖y‖ : ℂ)⁻¹ • y
      have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow]
      have hSu : ⟪u, S u⟫_ℂ = ⟪u, A.toEuclideanLin u⟫_ℂ + α := by
        have hS_eq : S = toEuclideanCLM (n := ι) (𝕜 := ℂ) A + (α : ℂ) • 1 := by
          have hSd : S = toEuclideanCLM (n := ι) (𝕜 := ℂ) (A + (α : ℂ) • 1) := rfl
          rw [hSd, map_add, map_smul, map_one]
        have hS_app : S u = A.toEuclideanLin u + (α : ℂ) • u := by
          rw [hS_eq, add_apply, smul_apply, one_apply_eq_self, toEuclideanCLM_apply]
        rw [hS_app, inner_add_right, inner_smul_right, huu, mul_one]
      have hre_u : (⟪u, S u⟫_ℂ).re ≤ 0 := by
        rw [hSu, Complex.add_re, Complex.ofReal_re]
        linarith [hα _ (mem_numericalRange_iff.mpr ⟨u, hu, rfl⟩)]
      conv_lhs => rw [hy_eq]
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, ← sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hre_u
  let +nondep : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _
  have := FiniteDimensional.completeSpace ℂ (Matrix ι ι ℂ)
  have hsplit : t • A = ((-α * t : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + (t : ℂ) • B := by
    ext i j; simp only [B, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]; push_cast; ring
  rw [hsplit, NormedSpace.exp_add_of_commute ((Commute.one_left _).smul_left _),
    ← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, norm_smul,
    ← Complex.exp_eq_exp_ℂ, Complex.norm_exp, Complex.ofReal_re,
    ← l2_opNorm_toEuclideanCLM (NormedSpace.exp ((t : ℂ) • B)),
    toEuclideanCLM_exp_complex_smul B (t : ℂ)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (norm_exp_smul_le_one_of_re_nonpos hS ht)
end HurwitzAndDissipative
/-! ### 4. Sectorial Cones and Sectorial Matrices -/
/-- The shifted left half-plane sectorial cone
$\Sigma_m(i\omega) = \{ i\omega + \alpha(-1 + i m) + \beta(-1 - i m) : \alpha, \beta \ge 0 \}$. -/
def sectorialCone (m ω : ℝ) : Set ℂ :=
  { z : ℂ | ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
    z = Complex.I * ω + (α : ℂ) * (-1 + Complex.I * m) + (β : ℂ) * (-1 - Complex.I * m) }
theorem sectorialCone_def (m ω : ℝ) : sectorialCone m ω =
      { z : ℂ | ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
        z = Complex.I * ω + (α : ℂ) * (-1 + Complex.I * m) + (β : ℂ) * (-1 - Complex.I * m) } := by
  rfl
/-- Wedge inequality characterization of `sectorialCone m ω` for `0 ≤ m`. -/
theorem mem_sectorialCone_iff {m ω : ℝ} (hm : 0 ≤ m) {z : ℂ} :
    z ∈ sectorialCone m ω ↔ z.re ≤ 0 ∧ |z.im - ω| ≤ m * (-z.re) := by
  rw [sectorialCone_def, Set.mem_ofPred_eq]; constructor
  · rintro ⟨α, β, hα, hβ, rfl⟩
    have hform : Complex.I * (ω : ℂ) + (α : ℂ) * (-1 + Complex.I * m) +
        (β : ℂ) * (-1 - Complex.I * m) =
        ((-(α + β) : ℝ) : ℂ) + Complex.I * ((ω + m * (α - β) : ℝ) : ℂ) := by push_cast; ring
    have hre : (Complex.I * (ω : ℂ) + (α : ℂ) * (-1 + Complex.I * m) +
        (β : ℂ) * (-1 - Complex.I * m)).re = -(α + β) := by rw [hform]; simp
    have him : (Complex.I * (ω : ℂ) + (α : ℂ) * (-1 + Complex.I * m) +
        (β : ℂ) * (-1 - Complex.I * m)).im - ω = m * (α - β) := by rw [hform]; simp
    rw [hre, him, neg_neg]; refine ⟨by linarith, ?_⟩; rw [abs_mul, abs_of_nonneg hm]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) hm
  · rintro ⟨hre, him⟩
    rcases hm.eq_or_lt with rfl | hm_pos
    · rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at him
      exact ⟨-z.re, 0, by linarith, le_rfl, by apply Complex.ext <;> simp [him]⟩
    · set α : ℝ := (-z.re + (z.im - ω) / m) / 2
      set β : ℝ := (-z.re - (z.im - ω) / m) / 2
      have hα_nn : 0 ≤ α := by
        have h : z.re ≤ (z.im - ω) / m := by rw [le_div_iff₀ hm_pos]; linarith [(abs_le.mp him).1]
        dsimp only [α]; linarith
      have hβ_nn : 0 ≤ β := by
        have h : (z.im - ω) / m ≤ -z.re := by rw [div_le_iff₀ hm_pos]; linarith [(abs_le.mp him).2]
        dsimp only [β]; linarith
      have hsum : -(α + β) = z.re := by dsimp only [α, β]; ring
      have hdiff : ω + m * (α - β) = z.im := by
        have hm_ne : m ≠ 0 := hm_pos.ne'; dsimp only [α, β]; field_simp [hm_ne]; ring
      have hform : Complex.I * (ω : ℂ) + (α : ℂ) * (-1 + Complex.I * m) +
          (β : ℂ) * (-1 - Complex.I * m) =
          ((-(α + β) : ℝ) : ℂ) + Complex.I * ((ω + m * (α - β) : ℝ) : ℂ) := by push_cast; ring
      exact ⟨α, β, hα_nn, hβ_nn, by
        rw [hform, hsum, hdiff]; exact (Complex.re_add_im z).symm.trans (by ring)⟩
/-- The sectorial cone `sectorialCone m ω` is convex over `ℝ`. -/
theorem convex_sectorialCone (m ω : ℝ) : Convex ℝ (sectorialCone m ω) := by
  rintro z₁ ⟨α₁, β₁, hα₁, hβ₁, rfl⟩ z₂ ⟨α₂, β₂, hα₂, hβ₂, rfl⟩ a b ha hb hab
  refine ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, by positivity, by positivity, ?_⟩
  have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination (Complex.I * (ω : ℂ)) * hab_c
/-- Every point of `sectorialCone m ω \ {Complex.I * ω}` (for `0 ≤ m`) has `z.re < 0`. -/
theorem sectorialCone_sdiff_subset_re_neg {m ω : ℝ} (hm : 0 ≤ m) {z : ℂ}
    (hz : z ∈ sectorialCone m ω \ {Complex.I * ω}) : z.re < 0 := by
  rcases hz with ⟨hz_cone, hz_ne⟩
  obtain ⟨hre, him⟩ := (mem_sectorialCone_iff hm).mp hz_cone
  refine lt_of_le_of_ne hre fun hre0 ↦ hz_ne ?_
  rw [hre0, neg_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at him
  apply Complex.ext <;> simp [hre0, him]
section Sectorial
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- A square complex matrix `A` is sectorial with parameters `(m, ω)` if
`A.numericalRange ⊆ sectorialCone m ω \ {Complex.I * ω}`. -/
def IsSectorialMatrix (A : Matrix ι ι ℂ) (m ω : ℝ) : Prop :=
  A.numericalRange ⊆ sectorialCone m ω \ {Complex.I * ω}
theorem isSectorialMatrix_def (A : Matrix ι ι ℂ) (m ω : ℝ) : (IsSectorialMatrix A) m ω =
      (A.numericalRange ⊆ sectorialCone m ω \ {Complex.I * ω}) := by rfl
@[simp, grind =] theorem isSectorialMatrix_iff {A : Matrix ι ι ℂ} {m ω : ℝ} :
    (IsSectorialMatrix A) m ω ↔
      A.numericalRange ⊆ sectorialCone m ω \ {Complex.I * ω} := by rfl
/-- Every sectorial matrix with `0 ≤ m` is strictly dissipative. -/
theorem IsSectorialMatrix.isStrictlyDissipative {A : Matrix ι ι ℂ} {m ω : ℝ} (hm : 0 ≤ m)
    (hA : (IsSectorialMatrix A) m ω) : (IsStrictlyDissipative A) :=
  fun _ hz ↦ sectorialCone_sdiff_subset_re_neg hm (hA hz)
/-- Every sectorial matrix with `0 ≤ m` is Hurwitz-stable. -/
theorem IsSectorialMatrix.isHurwitzMatrix {A : Matrix ι ι ℂ} {m ω : ℝ} (hm : 0 ≤ m)
    (hA : (IsSectorialMatrix A) m ω) : (IsHurwitzMatrix A) :=
  (hA.isStrictlyDissipative hm).isHurwitzMatrix
/-- On `[Nonempty ι]`, strict dissipativity is equivalent to sectoriality for some `m ≥ 0`. -/
theorem isStrictlyDissipative_iff_exists_isSectorialMatrix [Nonempty ι] {A : Matrix ι ι ℂ} :
    (IsStrictlyDissipative A) ↔ ∃ m ≥ 0, ∃ ω : ℝ, (IsSectorialMatrix A) m ω := by
  refine ⟨fun hA ↦ ?_, fun ⟨m, hm, ω, hsec⟩ ↦ hsec.isStrictlyDissipative hm⟩
  obtain ⟨α, hα_pos, hα⟩ := hA.exists_re_le_neg
  have hm : 0 ≤ A.numericalRadius / α := div_nonneg A.numericalRadius_nonneg hα_pos.le
  refine ⟨A.numericalRadius / α, hm, 0, fun z hz ↦ ?_⟩
  have hz_re : z.re ≤ -α := hα z hz
  refine ⟨(mem_sectorialCone_iff hm).mpr ⟨by linarith, ?_⟩, ?_⟩
  · rw [sub_zero]
    calc
      |z.im| ≤ A.numericalRadius :=
        (Complex.abs_im_le_norm z).trans (norm_le_numericalRadius_of_mem hz)
      _ = (A.numericalRadius / α) * α := (div_mul_cancel₀ _ hα_pos.ne').symm
      _ ≤ (A.numericalRadius / α) * (-z.re) := mul_le_mul_of_nonneg_left (by linarith) hm
  · rw [Set.mem_singleton_iff]; intro h0; have hre0 : z.re = 0 := by simp [h0]
    linarith
end Sectorial
/-! ### 5. Galerkin and Petrov–Galerkin Projections -/
section Projections
variable {ι ρ μ ν : Type*} [Fintype ι]
/-- Galerkin-projected state matrix $\widetilde{A} = \Phi^* A \Phi$. -/
def galerkinProjA (Φ : Matrix ι ρ ℂ) (A : Matrix ι ι ℂ) : Matrix ρ ρ ℂ := Φᴴ * A * Φ
theorem galerkinProjA_def (Φ : Matrix ι ρ ℂ) (A : Matrix ι ι ℂ) :
    galerkinProjA Φ A = Φᴴ * A * Φ := by rfl
@[simp, grind =] theorem galerkinProjA_apply (Φ : Matrix ι ρ ℂ) (A : Matrix ι ι ℂ) (i j : ρ) :
    galerkinProjA Φ A i j = (Φᴴ * A * Φ) i j := by rfl
/-- Galerkin-projected input matrix $\widetilde{B} = \Phi^* B$. -/
def galerkinProjB (Φ : Matrix ι ρ ℂ) (B : Matrix ι μ ℂ) : Matrix ρ μ ℂ := Φᴴ * B
theorem galerkinProjB_def (Φ : Matrix ι ρ ℂ) (B : Matrix ι μ ℂ) :
    galerkinProjB Φ B = Φᴴ * B := by rfl
@[simp, grind =] theorem galerkinProjB_apply (Φ : Matrix ι ρ ℂ) (B : Matrix ι μ ℂ) (i : ρ)
    (j : μ) : galerkinProjB Φ B i j = (Φᴴ * B) i j := by rfl
/-- Galerkin-projected output matrix $\widetilde{C} = C \Phi$. -/
def galerkinProjC (Φ : Matrix ι ρ ℂ) (C : Matrix ν ι ℂ) : Matrix ν ρ ℂ := C * Φ
theorem galerkinProjC_def (Φ : Matrix ι ρ ℂ) (C : Matrix ν ι ℂ) :
    galerkinProjC Φ C = C * Φ := by rfl
@[simp, grind =] theorem galerkinProjC_apply (Φ : Matrix ι ρ ℂ) (C : Matrix ν ι ℂ) (i : ν)
    (j : ρ) : galerkinProjC Φ C i j = (C * Φ) i j := by rfl
/-- Petrov–Galerkin-projected state matrix $\widetilde{A} = \Psi^* A \Phi$. -/
def petrovGalerkinProjA (Ψ Φ : Matrix ι ρ ℂ) (A : Matrix ι ι ℂ) : Matrix ρ ρ ℂ := Ψᴴ * A * Φ
theorem petrovGalerkinProjA_def (Ψ Φ : Matrix ι ρ ℂ) (A : Matrix ι ι ℂ) :
    petrovGalerkinProjA Ψ Φ A = Ψᴴ * A * Φ := by rfl
@[simp, grind =] theorem petrovGalerkinProjA_apply (Ψ Φ : Matrix ι ρ ℂ) (A : Matrix ι ι ℂ)
    (i j : ρ) : petrovGalerkinProjA Ψ Φ A i j = (Ψᴴ * A * Φ) i j := by rfl
/-- Petrov–Galerkin-projected input matrix $\widetilde{B} = \Psi^* B$. -/
def petrovGalerkinProjB (Ψ : Matrix ι ρ ℂ) (B : Matrix ι μ ℂ) : Matrix ρ μ ℂ := Ψᴴ * B
theorem petrovGalerkinProjB_def (Ψ : Matrix ι ρ ℂ) (B : Matrix ι μ ℂ) :
    petrovGalerkinProjB Ψ B = Ψᴴ * B := by rfl
@[simp, grind =] theorem petrovGalerkinProjB_apply (Ψ : Matrix ι ρ ℂ) (B : Matrix ι μ ℂ) (i : ρ)
    (j : μ) : petrovGalerkinProjB Ψ B i j = (Ψᴴ * B) i j := by rfl
/-- Petrov–Galerkin-projected output matrix $\widetilde{C} = C \Phi$. -/
def petrovGalerkinProjC (Φ : Matrix ι ρ ℂ) (C : Matrix ν ι ℂ) : Matrix ν ρ ℂ := C * Φ
theorem petrovGalerkinProjC_def (Φ : Matrix ι ρ ℂ) (C : Matrix ν ι ℂ) :
    petrovGalerkinProjC Φ C = C * Φ := by rfl
@[simp, grind =] theorem petrovGalerkinProjC_apply (Φ : Matrix ι ρ ℂ) (C : Matrix ν ι ℂ) (i : ν)
    (j : ρ) : petrovGalerkinProjC Φ C i j = (C * Φ) i j := by rfl
/-- Galerkin projection is the `Ψ = Φ` specialization of Petrov–Galerkin projection. -/
theorem petrovGalerkinProj_self (Φ : Matrix ι ρ ℂ) (A : Matrix ι ι ℂ) (B : Matrix ι μ ℂ)
    (C : Matrix ν ι ℂ) :
    petrovGalerkinProjA Φ Φ A = galerkinProjA Φ A ∧
      petrovGalerkinProjB Φ B = galerkinProjB Φ B ∧
      petrovGalerkinProjC Φ C = galerkinProjC Φ C := by exact ⟨rfl, rfl, rfl⟩
/-- Reduced transfer-function identity for a Petrov–Galerkin reduced model when `Ψᴴ * Φ = 1`. -/
theorem pencilTransfer_petrovGalerkinProj [Fintype ρ] [DecidableEq ρ] [DecidableEq ι]
    {Ψ Φ : Matrix ι ρ ℂ} (hΨΦ : Ψᴴ * Φ = 1) (A : Matrix ι ι ℂ) (B : Matrix ι μ ℂ)
    (C : Matrix ν ι ℂ) (s : ℂ) :
    pencilTransfer 1 (petrovGalerkinProjA Ψ Φ A) (petrovGalerkinProjB Ψ B)
        (petrovGalerkinProjC Φ C) s =
      (C * Φ) * (Ψᴴ * (s • (1 : Matrix ι ι ℂ) - A) * Φ)⁻¹ * (Ψᴴ * B) := by
  have hpencil : s • (1 : Matrix ρ ρ ℂ) - petrovGalerkinProjA Ψ Φ A =
      Ψᴴ * (s • (1 : Matrix ι ι ℂ) - A) * Φ := by
    rw [petrovGalerkinProjA_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hΨΦ]
  rw [pencilTransfer_def, hpencil, petrovGalerkinProjB_def, petrovGalerkinProjC_def]
end Projections
section ProjectionPreservation
variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
/-- Semiunitary Galerkin projection (`Φᴴ * Φ = 1`) preserves strict dissipativity. -/
theorem IsStrictlyDissipative.galerkin {Φ : Matrix ι ρ ℂ} (hΦ : Φᴴ * Φ = 1)
    {A : Matrix ι ι ℂ} (hA : (IsStrictlyDissipative A)) :
    (IsStrictlyDissipative (Φᴴ * A * Φ)) :=
  fun z hz ↦ hA z (numericalRange_conjTranspose_mul_mul_subset hΦ A hz)
/-- Semiunitary Galerkin projection of a strictly dissipative matrix is Hurwitz-stable. -/
theorem IsStrictlyDissipative.isHurwitzMatrix_galerkin {Φ : Matrix ι ρ ℂ} (hΦ : Φᴴ * Φ = 1)
    {A : Matrix ι ι ℂ} (hA : (IsStrictlyDissipative A)) :
    (IsHurwitzMatrix (Φᴴ * A * Φ)) := (hA.galerkin hΦ).isHurwitzMatrix
/-- Semiunitary Galerkin projection (`Φᴴ * Φ = 1`) preserves sectoriality with the same `(m, ω)`. -/
theorem IsSectorialMatrix.galerkin {Φ : Matrix ι ρ ℂ} (hΦ : Φᴴ * Φ = 1)
    {A : Matrix ι ι ℂ} {m ω : ℝ} (hA : (IsSectorialMatrix A) m ω) :
    (IsSectorialMatrix (Φᴴ * A * Φ)) m ω :=
  (numericalRange_conjTranspose_mul_mul_subset hΦ A).trans hA
/-- Semiunitary Galerkin projection preserves parametric strict dissipativity and Hurwitz
stability of `fun p ↦ galerkinProjA Φ (A p)`. -/
theorem IsParametricStrictlyDissipative.galerkin {param : Type*} {Φ : Matrix ι ρ ℂ}
    (hΦ : Φᴴ * Φ = 1) {A : param → Matrix ι ι ℂ} {P : Set param}
    (hA : IsParametricStrictlyDissipative A P) :
    IsParametricStrictlyDissipative (fun p ↦ galerkinProjA Φ (A p)) P ∧
      IsParametricHurwitz (fun p ↦ galerkinProjA Φ (A p)) P := by
  have hdiss : IsParametricStrictlyDissipative (fun p ↦ galerkinProjA Φ (A p)) P :=
    fun p hp ↦ by dsimp only; rw [galerkinProjA_def]; exact (hA p hp).galerkin hΦ
  exact ⟨hdiss, hdiss.isParametricHurwitz⟩
private lemma dotProduct_fin2 (M : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 → ℂ) : star x ⬝ᵥ M *ᵥ x =
      star (x 0) * (M 0 0 * x 0 + M 0 1 * x 1) +
        star (x 1) * (M 1 0 * x 0 + M 1 1 * x 1) := by simp [dotProduct, mulVec, Fin.sum_univ_two]
private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
private lemma star_mul_add_conj (x₀ x₁ : ℂ) :
    star x₀ * x₁ + star x₁ * x₀ = ((2 * (star x₀ * x₁).re : ℝ) : ℂ) := by
  have h : star x₁ * x₀ = star (star x₀ * x₁) := by simp [mul_comm]
  set w : ℂ := star x₀ * x₁; rw [h, Complex.star_def, Complex.add_conj]
/-- **Petrov–Galerkin instability separation witness on `Fin 2`**: explicit strictly dissipative
`A` and semiunitary `Φ, Ψ : Matrix (Fin 2) (Fin 1) ℂ` (`Φᴴ * Φ = 1`, `Ψᴴ * Ψ = 1`) for which
`Ψᴴ * A * Φ` is neither strictly dissipative nor Hurwitz-stable. -/
theorem petrovGalerkin_not_dissipative_not_hurwitz_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (Φ Ψ : Matrix (Fin 2) (Fin 1) ℂ),
      (IsStrictlyDissipative A) ∧ Φᴴ * Φ = 1 ∧ Ψᴴ * Ψ = 1 ∧
        ¬ (IsStrictlyDissipative (Ψᴴ * A * Φ)) ∧ ¬ (IsHurwitzMatrix (Ψᴴ * A * Φ)) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![(-1 : ℂ), -((2 : ℝ) : ℂ)], ![((2 : ℝ) : ℂ), -1]]
  let Φ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let Ψ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  have hA : (IsStrictlyDissipative A) := by
    intro z hz; obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
    have hx_sq : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by
      have h := (EuclideanSpace.norm_sq_eq x).symm; rwa [hx, one_pow, Fin.sum_univ_two] at h
    rw [inner_toEuclideanLin_eq_star_dotProduct, dotProduct_fin2]
    set w : ℂ := star (x.ofLp 1) * x.ofLp 0
    have hq : star (x.ofLp 0) * (A 0 0 * x.ofLp 0 + A 0 1 * x.ofLp 1) +
        star (x.ofLp 1) * (A 1 0 * x.ofLp 0 + A 1 1 * x.ofLp 1) =
        -((star (x.ofLp 0) * x.ofLp 0 + star (x.ofLp 1) * x.ofLp 1)) +
          ((2 : ℝ) : ℂ) * (w - star w) := by
      have h00 : A 0 0 = -1 := rfl; have h01 : A 0 1 = -((2 : ℝ) : ℂ) := rfl
      have h10 : A 1 0 = ((2 : ℝ) : ℂ) := rfl; have h11 : A 1 1 = -1 := rfl
      have hconj : star w = star (x.ofLp 0) * x.ofLp 1 := by simp [w, mul_comm]
      rw [h00, h01, h10, h11, hconj]; dsimp only [w]; ring
    have hsub_re : (((2 : ℝ) : ℂ) * (w - star w)).re = 0 := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.sub_re, Complex.star_def, Complex.conj_re, sub_self, mul_zero]
    have hre1 : (-(((‖x.ofLp 0‖ ^ 2 : ℝ) : ℂ) + ((‖x.ofLp 1‖ ^ 2 : ℝ) : ℂ))).re =
        -(‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
      rw [← Complex.ofReal_add, Complex.neg_re, Complex.ofReal_re]
    rw [hq, star_mul_self_eq_norm_sq, star_mul_self_eq_norm_sq, Complex.add_re, hsub_re,
      add_zero, hre1]
    linarith
  have hΦ : Φᴴ * Φ = 1 := by ext i j; fin_cases i; fin_cases j; simp [Φ, Matrix.mul_apply]
  have hΨ : Ψᴴ * Ψ = 1 := by ext i j; fin_cases i; fin_cases j; simp [Ψ, Matrix.mul_apply]
  have hproj : (Ψᴴ * A * Φ) 0 0 = 2 := by simp [A, Φ, Ψ, Matrix.mul_apply]
  have hnot_diss : ¬ (IsStrictlyDissipative (Ψᴴ * A * Φ)) := fun hd ↦ by
    have hmem := (Ψᴴ * A * Φ).diag_mem_numericalRange 0
    rw [hproj] at hmem; have hlt := hd 2 hmem; norm_num at hlt
  have hnot_hurw : ¬ (IsHurwitzMatrix (Ψᴴ * A * Φ)) := fun hh ↦ by
    have h2_mem : (2 : ℂ) ∈ spectrum ℂ (Ψᴴ * A * Φ) := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det, det_fin_one]
      simp [hproj]
    have hlt := hh 2 h2_mem; norm_num at hlt
  exact ⟨A, Φ, Ψ, hA, hΦ, hΨ, hnot_diss, hnot_hurw⟩
end ProjectionPreservation
/-! ### 6. Extremal Singular Values for Arbitrary Finite Index Types -/
section ExtremalSingularValues
variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
/-- Domain-minimum singular value $\sigma_{\min}(M) = \sigma_{|\iota| - 1}(M)$ of `M`. -/
noncomputable def minSingularValue (M : Matrix κ ι ℂ) : ℝ :=
  (toEuclideanLin M).singularValues (Fintype.card ι - 1)
theorem minSingularValue_def (M : Matrix κ ι ℂ) :
    (minSingularValue M) = (toEuclideanLin M).singularValues (Fintype.card ι - 1) := by rfl
/-- Largest singular value $\sigma_{\max}(M) = \|M\|_2$ under the Euclidean operator norm. -/
noncomputable def maxSingularValue (M : Matrix κ ι ℂ) : ℝ := ‖M‖
theorem maxSingularValue_def (M : Matrix κ ι ℂ) : (maxSingularValue M) = ‖M‖ := by rfl
@[simp, grind =] theorem minSingularValue_zero : (minSingularValue (0 : Matrix κ ι ℂ)) = 0 := by
  simp [minSingularValue_def]
@[simp, grind =] theorem maxSingularValue_zero : (maxSingularValue (0 : Matrix κ ι ℂ)) = 0 := by
  simp [maxSingularValue_def]
/-- `(maxSingularValue M)` agrees with `(toEuclideanLin M).singularValues 0`. -/
theorem maxSingularValue_eq_singularValues_zero (M : Matrix κ ι ℂ) :
    (maxSingularValue M) = (toEuclideanLin M).singularValues 0 :=
  (maxSingularValue_def M).trans (l2_opNorm_eq_singularValues_zero M)
/-- `minSingularValue` is nonnegative. -/
theorem minSingularValue_nonneg (M : Matrix κ ι ℂ) : 0 ≤ (minSingularValue M) :=
  (toEuclideanLin M).singularValues_nonneg _
/-- `maxSingularValue` is nonnegative. -/
theorem maxSingularValue_nonneg (M : Matrix κ ι ℂ) : 0 ≤ (maxSingularValue M) :=
  (maxSingularValue_def M) ▸ norm_nonneg M
/-- `(minSingularValue M)` is bounded above by `(maxSingularValue M)`. -/
theorem minSingularValue_le_maxSingularValue (M : Matrix κ ι ℂ) :
    (minSingularValue M) ≤ (maxSingularValue M) := by
  rw [minSingularValue_def, maxSingularValue_eq_singularValues_zero]
  exact (toEuclideanLin M).singularValues_antitone (Nat.zero_le _)
/-- **Minimum singular value coercivity**: `(minSingularValue M) * ‖v‖ ≤ ‖M.toEuclideanLin v‖`. -/
theorem minSingularValue_mul_norm_le (M : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) :
    (minSingularValue M) * ‖v‖ ≤ ‖M.toEuclideanLin v‖ := by
  rw [minSingularValue_def]; refine (toEuclideanLin M).singularValues_mul_norm_le_norm_apply ?_
  rw [OrthonormalBasis.mem_spanIndices_iff]; intro i hi; exfalso; apply hi
  have hlt : (i : ℕ) < Fintype.card ι := by simpa [finrank_euclideanSpace] using i.isLt
  exact Nat.le_sub_one_of_lt hlt
/-- **Maximum singular value continuity bound**:
`‖M.toEuclideanLin v‖ ≤ (maxSingularValue M) * ‖v‖`. -/
theorem norm_toEuclideanLin_le_maxSingularValue (M : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) :
    ‖M.toEuclideanLin v‖ ≤ (maxSingularValue M) * ‖v‖ := by
  rw [maxSingularValue_def]; have h := M.l2_opNorm_mulVec v
  have heq : (EuclideanSpace.equiv κ ℂ).symm (M *ᵥ v.ofLp) = M.toEuclideanLin v := rfl
  rwa [heq] at h
/-- On `[Nonempty ι]`, `0 < (minSingularValue M) ↔ IsUnit M` for square `M : Matrix ι ι ℂ`. -/
theorem minSingularValue_pos_iff_isUnit [Nonempty ι] {M : Matrix ι ι ℂ} :
    0 < (minSingularValue M) ↔ IsUnit M := by
  rw [minSingularValue_def, LinearMap.singularValues_pos_iff_lt_finrank_range,
    ← M.rank_eq_finrank_range_toEuclideanLin]
  constructor
  · intro hlt
    have hcard : M.rank = Fintype.card ι :=
      le_antisymm M.rank_le_card_width (Nat.le_of_pred_lt hlt)
    have hker : LinearMap.ker M.mulVecLin = ⊥ := by
      have hnull := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
      have hdom : Module.finrank ℂ (ι → ℂ) = Fintype.card ι := Module.finrank_fintype_fun_eq_card ℂ
      have hrk : Module.finrank ℂ (LinearMap.range M.mulVecLin) = M.rank := rfl
      rw [hdom, hrk, hcard] at hnull; exact Submodule.finrank_eq_zero.mp (by omega)
    exact mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp hker)
  · intro hM; rw [M.rank_of_isUnit hM]; exact Nat.sub_lt Fintype.card_pos Nat.one_pos
/-- On `[Nonempty ι]`, `‖M⁻¹‖ = ((minSingularValue M))⁻¹` whenever `IsUnit M`. -/
theorem l2_opNorm_inv_eq_inv_minSingularValue [Nonempty ι] {M : Matrix ι ι ℂ} (hM : IsUnit M) :
    ‖M⁻¹‖ = ((minSingularValue M))⁻¹ := by
  have hσ_pos : 0 < (minSingularValue M) := minSingularValue_pos_iff_isUnit.mpr hM
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM
  have hmul_inv (y : EuclideanSpace ℂ ι) : M.toEuclideanLin (M⁻¹.toEuclideanLin y) = y :=
    WithLp.ofLp_injective 2 (by
      change M *ᵥ (M⁻¹ *ᵥ y.ofLp) = y.ofLp; rw [mulVec_mulVec, mul_nonsing_inv M hdet, one_mulVec])
  have hinv_mul (x : EuclideanSpace ℂ ι) : M⁻¹.toEuclideanLin (M.toEuclideanLin x) = x :=
    WithLp.ofLp_injective 2 (by
      change M⁻¹ *ᵥ (M *ᵥ x.ofLp) = x.ofLp; rw [mulVec_mulVec, nonsing_inv_mul M hdet, one_mulVec])
  refine le_antisymm ?_ ?_
  · rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hσ_pos.le) fun y ↦ ?_
    have hcoerc := (minSingularValue_mul_norm_le M) (M⁻¹.toEuclideanLin y)
    rw [hmul_inv] at hcoerc; exact (le_inv_mul_iff₀ hσ_pos).mpr (by simpa [mul_comm] using hcoerc)
  · have hlt : Fintype.card ι - 1 < Module.finrank ℂ (EuclideanSpace ℂ ι) := by
      rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos Nat.one_pos
    let i_last : Fin (Module.finrank ℂ (EuclideanSpace ℂ ι)) := ⟨Fintype.card ι - 1, hlt⟩
    let v := (toEuclideanLin M).rightSingularBasis i_last
    have hv_norm : ‖v‖ = 1 := (toEuclideanLin M).rightSingularBasis.norm_eq_one i_last
    have hMv_norm : ‖M.toEuclideanLin v‖ = (minSingularValue M) := by
      rw [minSingularValue_def]; exact (toEuclideanLin M).norm_apply_rightSingularBasis i_last
    have hle : ‖v‖ ≤ ‖M⁻¹‖ * ‖M.toEuclideanLin v‖ := by
      conv_lhs => rw [← hinv_mul v]
      rw [← maxSingularValue_def]; exact norm_toEuclideanLin_le_maxSingularValue M⁻¹ _
    rw [hv_norm, hMv_norm, mul_comm] at hle; exact (inv_le_iff_one_le_mul₀' hσ_pos).mpr hle
/-- On `[Nonempty ι]`, `(minSingularValue M) ^ 2` equals the smallest eigenvalue of `Mᴴ * M`. -/
theorem minSingularValue_sq_eq_eigenvalues₀_last [Nonempty ι] (M : Matrix κ ι ℂ) :
    (minSingularValue M) ^ 2 =
      (isHermitian_conjTranspose_mul_self M).eigenvalues₀
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  classical
  rw [minSingularValue_def]; let hG := isHermitian_conjTranspose_mul_self M
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have he (k : Fin (Fintype.card ι)) : hG.eigenvalues (e k) = hG.eigenvalues₀ k := by
    simp [IsHermitian.eigenvalues, e]
  have hadj_comp : LinearMap.adjoint (toEuclideanLin M) ∘ₗ toEuclideanLin M =
      toEuclideanLin (Mᴴ * M) := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]; ext x; simp [toEuclideanLin, toLpLin_mul_same]
  have heig (k : Fin (Fintype.card ι)) : (LinearMap.adjoint (toEuclideanLin M) ∘ₗ toEuclideanLin M)
          ((hG.eigenvectorBasis.reindex e.symm) k) =
        (hG.eigenvalues₀ k : ℂ) • (hG.eigenvectorBasis.reindex e.symm) k := by
    rw [hadj_comp, OrthonormalBasis.reindex_apply, Equiv.symm_symm, ← he k]
    apply WithLp.ofLp_injective 2; ext j
    simpa [Complex.real_smul] using congrFun (hG.mulVec_eigenvectorBasis (e k)) j
  exact (toEuclideanLin M).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    (hG.eigenvectorBasis.reindex e.symm) hG.eigenvalues₀_antitone heig
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
private lemma re_inner_conjTranspose_mul_self_eq_norm_sq (M : Matrix κ ι ℂ)
    (v : EuclideanSpace ℂ ι) :
    (⟪v, (Mᴴ * M).toEuclideanLin v⟫_ℂ).re = ‖M.toEuclideanLin v‖ ^ 2 := by
  rw [inner_conjTranspose_mul_toEuclideanLin, inner_self_eq_norm_sq_to_K]; norm_cast
/-- **Variational Rayleigh-quotient characterization (`IsLeast` form)**: on `[Nonempty ι]`,
`(minSingularValue M) ^ 2` is the least value of `(⟪v, (Mᴴ * M) v⟫_ℂ).re / ‖v‖ ^ 2` for `v ≠ 0`. -/
theorem isLeast_rayleighQuotient_conjTranspose_mul_self [Nonempty ι] (M : Matrix κ ι ℂ) : IsLeast
      ((fun v : EuclideanSpace ℂ ι ↦
        (⟪v, (Mᴴ * M).toEuclideanLin v⟫_ℂ).re / ‖v‖ ^ 2) '' {v : EuclideanSpace ℂ ι | v ≠ 0})
      ((minSingularValue M) ^ 2) := by
  have hlt : Fintype.card ι - 1 < Module.finrank ℂ (EuclideanSpace ℂ ι) := by
    rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos Nat.one_pos
  let i_last : Fin (Module.finrank ℂ (EuclideanSpace ℂ ι)) := ⟨Fintype.card ι - 1, hlt⟩
  let v₀ := (toEuclideanLin M).rightSingularBasis i_last
  have hv₀_norm : ‖v₀‖ = 1 := (toEuclideanLin M).rightSingularBasis.norm_eq_one i_last
  refine ⟨⟨v₀, fun h0 ↦ by simp [h0] at hv₀_norm, ?_⟩, ?_⟩
  · dsimp only; rw [re_inner_conjTranspose_mul_self_eq_norm_sq M v₀,
      (toEuclideanLin M).norm_apply_rightSingularBasis i_last, hv₀_norm, one_pow, div_one,
      minSingularValue_def]
  · rintro _ ⟨v, hv, rfl⟩; dsimp only
    have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    rw [re_inner_conjTranspose_mul_self_eq_norm_sq M v, le_div_iff₀ hv_sq_pos, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (minSingularValue_nonneg M) (norm_nonneg v))
      ((minSingularValue_mul_norm_le M) v) 2
/-- **Exact Rayleigh-quotient infimum formula (`\eqref{eq:stability-variational}`)**: on
`[Nonempty ι]`, `(minSingularValue M) ^ 2` equals the `sInf` of
`(⟪v, (Mᴴ * M).toEuclideanLin v⟫_ℂ).re / ‖v‖ ^ 2` over `{v : EuclideanSpace ℂ ι | v ≠ 0}`. -/
theorem minSingularValue_sq_eq_sInf [Nonempty ι] (M : Matrix κ ι ℂ) : (minSingularValue M) ^ 2 =
      sInf ((fun v : EuclideanSpace ℂ ι ↦
        (⟪v, (Mᴴ * M).toEuclideanLin v⟫_ℂ).re / ‖v‖ ^ 2) '' {v : EuclideanSpace ℂ ι | v ≠ 0}) := by
  have hleast := (isLeast_rayleighQuotient_conjTranspose_mul_self M)
  exact (hleast.isGLB.csInf_eq ⟨_, hleast.1⟩).symm
/-- Equivalent norm-squared Rayleigh-quotient `sInf` formula for `(minSingularValue M) ^ 2`. -/
theorem minSingularValue_sq_eq_sInf_norm_sq [Nonempty ι] (M : Matrix κ ι ℂ) :
    (minSingularValue M) ^ 2 =
      sInf ((fun v : EuclideanSpace ℂ ι ↦ ‖M.toEuclideanLin v‖ ^ 2 / ‖v‖ ^ 2) ''
        {v : EuclideanSpace ℂ ι | v ≠ 0}) := by
  rw [(minSingularValue_sq_eq_sInf M)]
  congr 1; ext r; simp only [re_inner_conjTranspose_mul_self_eq_norm_sq M]
/-- Lower bound `α ≤ minSingularValue (s • 1 - A)` for `0 ≤ s.re` when `W(A) ⊆ {z | z.re ≤ -α}`.
-/
theorem le_minSingularValue_smul_one_sub_of_re_le [Nonempty ι] {A : Matrix ι ι ℂ} {α : ℝ}
    (hα : ∀ z ∈ A.numericalRange, z.re ≤ -α) {s : ℂ} (hs : 0 ≤ s.re) :
    α ≤ minSingularValue (s • (1 : Matrix ι ι ℂ) - A) := by
  let M : Matrix ι ι ℂ := s • 1 - A
  have hlt : Fintype.card ι - 1 < Module.finrank ℂ (EuclideanSpace ℂ ι) := by
    rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos Nat.one_pos
  let i_last : Fin (Module.finrank ℂ (EuclideanSpace ℂ ι)) := ⟨Fintype.card ι - 1, hlt⟩
  let u := (toEuclideanLin M).rightSingularBasis i_last
  have hu : ‖u‖ = 1 := (toEuclideanLin M).rightSingularBasis.norm_eq_one i_last
  have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow]
  have hid : ⟪u, M.toEuclideanLin u⟫_ℂ = s - ⟪u, A.toEuclideanLin u⟫_ℂ := by
    dsimp only [M]; rw [map_sub, map_smul, toEuclideanLin, toLpLin_one, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, inner_sub_right, inner_smul_right, huu, mul_one]
  have hre : α ≤ (⟪u, M.toEuclideanLin u⟫_ℂ).re := by
    rw [hid, Complex.sub_re]; linarith [hα _ (mem_numericalRange_iff.mpr ⟨u, hu, rfl⟩)]
  have hMu : ‖M.toEuclideanLin u‖ = (minSingularValue M) := by
    rw [minSingularValue_def]; exact (toEuclideanLin M).norm_apply_rightSingularBasis i_last
  exact hre.trans ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm _ _).trans_eq (by rw [hu, one_mul, hMu]))))
end ExtremalSingularValues
/-! ### 7. Coupled Non-Diagonal `Fin 2` Non-Vacuity Witness -/
/-- **Coupled non-diagonal `Fin 2` witness**: `A = Matrix.of ![![-2, 1 + I], ![1 + I, -2]]` is
strictly dissipative, sectorial (`m = 1, ω = 0`), Hurwitz-stable, and has distinct singular values
`(minSingularValue A) = Real.sqrt 2` and `(maxSingularValue A) = Real.sqrt 10`. -/
theorem coupled_fin2_dissipative_sectorial_singularValues_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![-((2 : ℝ) : ℂ), 1 + Complex.I], ![1 + Complex.I, -((2 : ℝ) : ℂ)]]
    A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 ∧ ¬ A.IsHermitian ∧
      (IsSectorialMatrix A) 1 0 ∧ (IsStrictlyDissipative A) ∧ (IsHurwitzMatrix A) ∧
      (minSingularValue A) = Real.sqrt 2 ∧ (maxSingularValue A) = Real.sqrt 10 := by
  dsimp only; let A : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![-((2 : ℝ) : ℂ), 1 + Complex.I], ![1 + Complex.I, -((2 : ℝ) : ℂ)]]
  have h01 : A 0 1 ≠ 0 := fun h ↦ by have him := congrArg Complex.im h; simp [A] at him
  have h10 : A 1 0 ≠ 0 := fun h ↦ by have him := congrArg Complex.im h; simp [A] at him
  have hnot_herm : ¬ A.IsHermitian := fun hh ↦ by
    have h := congrArg Complex.im (hh.apply 0 1); simp [A] at h; linarith
  have hcross_bound (x₀ x₁ : ℂ) : |2 * (star x₀ * x₁).re| ≤ ‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 := by
    have h1 : |2 * (star x₀ * x₁).re| = 2 * |(star x₀ * x₁).re| := by rw [abs_mul]; norm_num
    have h2 := (Complex.abs_re_le_norm (star x₀ * x₁)).trans_eq (by rw [norm_mul, norm_star])
    nlinarith [sq_nonneg (‖x₀‖ - ‖x₁‖)]
  have hsec : (IsSectorialMatrix A) 1 0 := by
    intro z hz; obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
    have hx_sq : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by
      have h := (EuclideanSpace.norm_sq_eq x).symm; rwa [hx, one_pow, Fin.sum_univ_two] at h
    rw [inner_toEuclideanLin_eq_star_dotProduct]; set q : ℂ := star x.ofLp ⬝ᵥ A *ᵥ x.ofLp
    set r_re : ℝ := -2 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) + 2 * (star (x 0) * x 1).re
    set r_im : ℝ := 2 * (star (x 0) * x 1).re
    have hq_eq : q = (r_re : ℂ) + Complex.I * (r_im : ℂ) := by
      have h00 : A 0 0 = -((2 : ℝ) : ℂ) := rfl; have h01' : A 0 1 = 1 + Complex.I := rfl
      have h10' : A 1 0 = 1 + Complex.I := rfl; have h11 : A 1 1 = -((2 : ℝ) : ℂ) := rfl
      have halg : q = -((2 : ℝ) : ℂ) * (star (x.ofLp 0) * x.ofLp 0 + star (x.ofLp 1) * x.ofLp 1) +
          (1 + Complex.I) * (star (x.ofLp 0) * x.ofLp 1 + star (x.ofLp 1) * x.ofLp 0) := by
        dsimp only [q]; rw [dotProduct_fin2, h00, h01', h10', h11]; ring
      rw [halg, star_mul_self_eq_norm_sq, star_mul_self_eq_norm_sq, star_mul_add_conj]
      dsimp only [r_re, r_im]
      change -((2 : ℝ) : ℂ) * (((‖x 0‖ ^ 2 : ℝ) : ℂ) + ((‖x 1‖ ^ 2 : ℝ) : ℂ)) +
          (1 + Complex.I) * ((2 * (star (x 0) * x 1).re : ℝ) : ℂ) = _
      push_cast; ring
    have hq_re : q.re = r_re := by
      rw [hq_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    have hq_im : q.im = r_im := by
      rw [hq_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    have hcb := hcross_bound (x 0) (x 1); rw [hx_sq] at hcb
    have hr_re : r_re = -2 + 2 * (star (x 0) * x 1).re := by dsimp only [r_re]; rw [hx_sq]; ring
    have hcb_le := abs_le.mp hcb
    refine ⟨(mem_sectorialCone_iff zero_le_one).mpr ⟨by linarith, ?_⟩, ?_⟩
    · rw [sub_zero, one_mul, hq_im, hq_re, hr_re]; dsimp only [r_im]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [Set.mem_singleton_iff]; intro h0; have hre0 : q.re = 0 := by simp [h0]
      linarith
  have hdiss : (IsStrictlyDissipative A) := hsec.isStrictlyDissipative zero_le_one
  have hgram_eq : Aᴴ * A =
      Matrix.of ![![((6 : ℝ) : ℂ), -((4 : ℝ) : ℂ)], ![-((4 : ℝ) : ℂ), ((6 : ℝ) : ℂ)]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]
  have hnorm_sq (v : EuclideanSpace ℂ (Fin 2)) : ‖A.toEuclideanLin v‖ ^ 2 =
        6 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) - 8 * (star (v 0) * v 1).re := by
    rw [← re_inner_conjTranspose_mul_self_eq_norm_sq A v, inner_toEuclideanLin_eq_star_dotProduct,
      hgram_eq]
    set G : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![((6 : ℝ) : ℂ), -((4 : ℝ) : ℂ)], ![-((4 : ℝ) : ℂ), ((6 : ℝ) : ℂ)]]
    set val : ℝ := 6 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) - 8 * (star (v 0) * v 1).re
    have halg : star v.ofLp ⬝ᵥ G *ᵥ v.ofLp = (val : ℂ) := by
      have hg00 : G 0 0 = ((6 : ℝ) : ℂ) := rfl; have hg01 : G 0 1 = -((4 : ℝ) : ℂ) := rfl
      have hg10 : G 1 0 = -((4 : ℝ) : ℂ) := rfl; have hg11 : G 1 1 = ((6 : ℝ) : ℂ) := rfl
      have h1 : star v.ofLp ⬝ᵥ G *ᵥ v.ofLp =
          ((6 : ℝ) : ℂ) * (star (v.ofLp 0) * v.ofLp 0 + star (v.ofLp 1) * v.ofLp 1) -
            ((4 : ℝ) : ℂ) * (star (v.ofLp 0) * v.ofLp 1 + star (v.ofLp 1) * v.ofLp 0) := by
        rw [dotProduct_fin2, hg00, hg01, hg10, hg11]; ring
      rw [h1, star_mul_self_eq_norm_sq, star_mul_self_eq_norm_sq, star_mul_add_conj]
      dsimp only [val]; change ((6 : ℝ) : ℂ) * (((‖v 0‖ ^ 2 : ℝ) : ℂ) + ((‖v 1‖ ^ 2 : ℝ) : ℂ)) -
          ((4 : ℝ) : ℂ) * ((2 * (star (v 0) * v 1).re : ℝ) : ℂ) = _
      push_cast; ring
    rw [halg, Complex.ofReal_re]
  have hmin : (minSingularValue A) = Real.sqrt 2 := by
    have hsq : (minSingularValue A) ^ 2 = 2 := by
      rw [(minSingularValue_sq_eq_sInf_norm_sq A)]; let vPos : EuclideanSpace ℂ (Fin 2) := !₂[1, 1]
      have hvPos_sq : ‖vPos‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        change ‖(1 : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 = 2; norm_num
      have hvPos_ne : vPos ≠ 0 := fun h0 ↦ by simp [h0] at hvPos_sq
      have hvPos_val : ‖A.toEuclideanLin vPos‖ ^ 2 / ‖vPos‖ ^ 2 = 2 := by
        rw [hnorm_sq vPos, hvPos_sq]
        change (6 * (‖(1 : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2) - 8 * (star (1 : ℂ) * 1).re) / 2 = 2; norm_num
      refine le_antisymm
        (csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ by positivity⟩ ⟨vPos, hvPos_ne, hvPos_val⟩)
        (le_csInf ⟨2, vPos, hvPos_ne, hvPos_val⟩ fun _ ⟨v, hv, hr⟩ ↦ ?_)
      subst hr; dsimp only
      have hv_sum : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      rw [le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hv)), hnorm_sq v, hv_sum]
      linarith [(abs_le.mp (hcross_bound (v 0) (v 1))).2]
    exact (Real.sqrt_sq (minSingularValue_nonneg A)).symm.trans (by rw [hsq])
  have hmax : (maxSingularValue A) = Real.sqrt 10 := by
    rw [maxSingularValue_def]; refine le_antisymm ?_ ?_
    · rw [l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 10) fun v ↦ ?_
      change ‖A.toEuclideanLin v‖ ≤ Real.sqrt 10 * ‖v‖
      have hsq : ‖A.toEuclideanLin v‖ ^ 2 ≤ (Real.sqrt 10 * ‖v‖) ^ 2 := by
        have hv_sum : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        rw [mul_pow, Real.sq_sqrt (by norm_num), hnorm_sq v, hv_sum]
        linarith [(abs_le.mp (hcross_bound (v 0) (v 1))).1]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 10) (norm_nonneg v))).mp hsq
    · let vNeg : EuclideanSpace ℂ (Fin 2) := !₂[(1 : ℂ), -1]
      have hvNeg_sq : ‖vNeg‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        change ‖(1 : ℂ)‖ ^ 2 + ‖(-1 : ℂ)‖ ^ 2 = 2; norm_num
      have hvNeg_pos : 0 < ‖vNeg‖ := by
        by_contra hle; simp [le_antisymm (not_lt.mp hle) (norm_nonneg _)] at hvNeg_sq
      have hvNeg_Av : ‖A.toEuclideanLin vNeg‖ ^ 2 = 10 * ‖vNeg‖ ^ 2 := by
        rw [hnorm_sq vNeg, hvNeg_sq]
        change 6 * (‖(1 : ℂ)‖ ^ 2 + ‖(-1 : ℂ)‖ ^ 2) - 8 * (star (1 : ℂ) * (-1)).re = 10 * 2
        norm_num
      have hbound := (norm_toEuclideanLin_le_maxSingularValue A) vNeg
      rw [maxSingularValue_def] at hbound; have hsq : 10 * ‖vNeg‖ ^ 2 ≤ (‖A‖ * ‖vNeg‖) ^ 2 :=
        hvNeg_Av ▸ pow_le_pow_left₀ (norm_nonneg _) hbound 2
      have h10 : 10 ≤ ‖A‖ ^ 2 := by
        rw [mul_pow] at hsq; exact le_of_mul_le_mul_right hsq (sq_pos_of_pos hvNeg_pos)
      exact (Real.sqrt_le_sqrt h10).trans_eq (Real.sqrt_sq (norm_nonneg A))
  exact ⟨h01, h10, hnot_herm, hsec, hdiss, hdiss.isHurwitzMatrix, hmin, hmax⟩
end Papers.arxiv_2512_23814
end
