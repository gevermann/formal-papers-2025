module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davod Hosseini, Borzou Rostami, Mojtaba
   Araghi, "Service Time Window Design in Last-Mile Delivery", arXiv:2508.01032,
   https://arxiv.org/abs/2508.01032. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_01032.DistributionallyRobust
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Moment Uncertainty Balls, Worst-Case DRO Expectations, and Covariance Generation

Formalizes uncertainty-set geometry, worst-case expectations over $\mathbb{D}$, optimal robust
time windows, and PSD covariance generation for "Service Time Window Design in Last-Mile Delivery"
(`arXiv:2508.01032`): `MeanEllipsoid` (`abs_dotProduct_sub_le_of_mem_meanEllipsoid`,
`sSup_dotProduct_meanEllipsoid`, `sInf_dotProduct_meanEllipsoid`), `CovFrobeniusBall` and
`robustCov` (`posSemidef_robustCov`, `posDef_robustCov`, `frobenius_norm_vecMulVec_self`,
`arrivalVar_le_robustCov`, `exists_mem_covFrobeniusBall_arrivalVar_eq`,
`sSup_arrivalVar_covFrobeniusBall`, `sSup_sqrt_arrivalVar_covFrobeniusBall`), worst-case
expectations and optimal windows over `MomentAmbiguitySet` (`sSup_tourTime_momentAmbiguitySet`,
`sSup_stochEarliness_momentAmbiguitySet`, `sSup_stochTardiness_momentAmbiguitySet`,
`droAmbiguityCost`, `droAmbiguityCost_eq_sSup`, `droAmbiguityOptLower`, `droAmbiguityOptUpper`,
`isMin_droAmbiguityCost_droAmbiguityOpt`, `droAmbiguityCost_droAmbiguityOpt_eq`, `paperGamma`,
`droAmbiguityCost_droAmbiguityOpt_eq_paperGamma_of_zero_alpha1_unit_weights`), Appendix E PSD
covariance generation (`generatedCorrMatrix`, `generatedCovMatrix`, `signFlipMatrix`,
`posSemidef_generatedCorrMatrix`, `posSemidef_generatedCovMatrix`), and
`robustAmbiguity_witness_fin2`. All results are proved under standard Lean axioms.
-/

public section

open MeasureTheory Finset
open scoped Matrix

namespace Papers.arxiv_2508_01032

private lemma sSup_image_eq {α : Type*} {s : Set α} {f : α → ℝ} {b : ℝ}
    (hat : ∃ x ∈ s, f x = b) (hub : ∀ x ∈ s, f x ≤ b) : sSup (f '' s) = b := by
  obtain ⟨x, hx, rfl⟩ := hat
  exact le_antisymm (csSup_le ⟨f x, x, hx, rfl⟩ fun _ ⟨y, hy, h⟩ ↦ h ▸ hub y hy)
    (le_csSup ⟨f x, fun _ ⟨y, hy, h⟩ ↦ h ▸ hub y hy⟩ ⟨x, hx, rfl⟩)

private lemma sInf_image_eq {α : Type*} {s : Set α} {f : α → ℝ} {b : ℝ}
    (hat : ∃ x ∈ s, f x = b) (hlb : ∀ x ∈ s, b ≤ f x) : sInf (f '' s) = b := by
  obtain ⟨x, hx, rfl⟩ := hat
  exact le_antisymm (csInf_le ⟨f x, fun _ ⟨y, hy, h⟩ ↦ h ▸ hlb y hy⟩ ⟨x, hx, rfl⟩)
    (le_csInf ⟨f x, x, hx, rfl⟩ fun _ ⟨y, hy, h⟩ ↦ h ▸ hlb y hy)

/-! ### Section 1: Mean Ellipsoid Extremal Linear Functionals -/

section MeanEllipsoidSec

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Ellipsoidal mean uncertainty set around `μHat` with shape `CHat` and radius `α₁`. -/
@[expose] def MeanEllipsoid (μHat : EuclideanSpace ℝ A) (CHat : Matrix A A ℝ) (α₁ : ℝ) :
    Set (EuclideanSpace ℝ A) :=
  {μ | (μ.ofLp - μHat.ofLp) ⬝ᵥ (CHat⁻¹ *ᵥ (μ.ofLp - μHat.ofLp)) ≤ α₁}

/-- Definitional unfolding of `MeanEllipsoid`. -/
lemma meanEllipsoid_def (μHat : EuclideanSpace ℝ A) (CHat : Matrix A A ℝ) (α₁ : ℝ) :
    MeanEllipsoid μHat CHat α₁ =
      {μ | (μ.ofLp - μHat.ofLp) ⬝ᵥ (CHat⁻¹ *ᵥ (μ.ofLp - μHat.ofLp)) ≤ α₁} := rfl

/-- Membership characterization for `MeanEllipsoid`. -/
@[simp, grind =] theorem mem_meanEllipsoid_iff {μHat μ : EuclideanSpace ℝ A}
    {CHat : Matrix A A ℝ} {α₁ : ℝ} :
    μ ∈ MeanEllipsoid μHat CHat α₁ ↔
      (μ.ofLp - μHat.ofLp) ⬝ᵥ (CHat⁻¹ *ᵥ (μ.ofLp - μHat.ofLp)) ≤ α₁ := .rfl

private lemma inv_mulVec_mulVec_posDef {CHat : Matrix A A ℝ} (hCHat : CHat.PosDef) (y : A → ℝ) :
    CHat⁻¹ *ᵥ (CHat *ᵥ y) = y := by
  let _ := hCHat.isUnit.invertible
  rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible CHat, Matrix.one_mulVec]

/-- Cauchy–Schwarz bound for linear functionals `y ⬝ᵥ (μ - μHat)` over `MeanEllipsoid`. -/
theorem abs_dotProduct_sub_le_of_mem_meanEllipsoid {μHat μ : EuclideanSpace ℝ A}
    {CHat : Matrix A A ℝ} (hCHat : CHat.PosDef) {α₁ : ℝ}
    (hμ : μ ∈ MeanEllipsoid μHat CHat α₁) (y : A → ℝ) :
    |y ⬝ᵥ (μ.ofLp - μHat.ofLp)| ≤ √(α₁ * arrivalVar CHat y) := by
  set δ := μ.ofLp - μHat.ofLp
  have hcs := hCHat.inv.star_dotProduct_mulVec_mul_le (CHat *ᵥ y) δ
  have hcomm : (CHat *ᵥ y) ⬝ᵥ (CHat⁻¹ *ᵥ δ) = δ ⬝ᵥ (CHat⁻¹ *ᵥ (CHat *ᵥ y)) := by
    simpa [star_trivial] using hCHat.inv.isHermitian.star_dotProduct_mulVec_comm (CHat *ᵥ y) δ
  simp only [star_trivial] at hcs
  rw [hcomm, inv_mulVec_mulVec_posDef hCHat y, dotProduct_comm δ y,
    dotProduct_comm (CHat *ᵥ y) y, ← arrivalVar_def, ← sq] at hcs
  have hsq : (y ⬝ᵥ δ) ^ 2 ≤ α₁ * arrivalVar CHat y := by
    calc (y ⬝ᵥ δ) ^ 2 ≤ arrivalVar CHat y * (δ ⬝ᵥ (CHat⁻¹ *ᵥ δ)) := hcs
      _ ≤ arrivalVar CHat y * α₁ := mul_le_mul_of_nonneg_left
          (mem_meanEllipsoid_iff.mp hμ) (arrivalVar_nonneg hCHat.posSemidef y)
      _ = α₁ * arrivalVar CHat y := mul_comm _ _
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq

private lemma dotProduct_bounds_of_mem_meanEllipsoid {μHat μ : EuclideanSpace ℝ A}
    {CHat : Matrix A A ℝ} (hCHat : CHat.PosDef) {α₁ : ℝ}
    (hμ : μ ∈ MeanEllipsoid μHat CHat α₁) (y : A → ℝ) :
    y ⬝ᵥ μHat.ofLp - √(α₁ * arrivalVar CHat y) ≤ y ⬝ᵥ μ.ofLp ∧
      y ⬝ᵥ μ.ofLp ≤ y ⬝ᵥ μHat.ofLp + √(α₁ * arrivalVar CHat y) := by
  have h := abs_le.mp (abs_dotProduct_sub_le_of_mem_meanEllipsoid hCHat hμ y)
  rw [dotProduct_sub] at h; exact ⟨by linarith, by linarith⟩

private lemma exists_mem_meanEllipsoid_dotProduct_eq_signed (μHat : EuclideanSpace ℝ A)
    {CHat : Matrix A A ℝ} (hCHat : CHat.PosDef) {α₁ : ℝ} (hα₁ : 0 ≤ α₁) (y : A → ℝ)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    ∃ μ ∈ MeanEllipsoid μHat CHat α₁,
      y ⬝ᵥ μ.ofLp = y ⬝ᵥ μHat.ofLp + sgn * √(α₁ * arrivalVar CHat y) := by
  set s := arrivalVar CHat y
  have hs : 0 ≤ s := arrivalVar_nonneg hCHat.posSemidef y
  rcases eq_or_lt_of_le hs with hs0 | hs_pos
  · exact ⟨μHat, by simpa [mem_meanEllipsoid_iff] using hα₁, by simp [s, ← hs0]⟩
  · set c := sgn * (√α₁ / √s)
    let μ : EuclideanSpace ℝ A := μHat + c • WithLp.toLp 2 (CHat *ᵥ y)
    have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hμ_mem : μ ∈ MeanEllipsoid μHat CHat α₁ := by
      have hdiff : μ.ofLp - μHat.ofLp = c • (CHat *ᵥ y) := by ext a; simp [μ]
      rw [mem_meanEllipsoid_iff, hdiff, Matrix.mulVec_smul, inv_mulVec_mulVec_posDef hCHat y,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        dotProduct_comm (CHat *ᵥ y) y, ← arrivalVar_def]
      calc c * (c * s) = sgn ^ 2 * (√α₁ ^ 2 / √s ^ 2) * s := by dsimp [c]; ring
        _ = 1 * (α₁ / s) * s := by rw [hsgn2, Real.sq_sqrt hα₁, Real.sq_sqrt hs]
        _ ≤ α₁ := by field_simp [hs_pos.ne']; rfl
    refine ⟨μ, hμ_mem, ?_⟩
    have hof : μ.ofLp = μHat.ofLp + c • (CHat *ᵥ y) := rfl
    rw [hof, dotProduct_add, dotProduct_smul, smul_eq_mul, ← arrivalVar_def, Real.sqrt_mul hα₁]
    dsimp [c]; field_simp [Real.sqrt_pos.mpr hs_pos |>.ne']
    rw [show arrivalVar CHat y = √s * √s from (Real.mul_self_sqrt hs).symm]; ring

/-- Exact supremum of `y ⬝ᵥ μ` over `MeanEllipsoid μHat CHat α₁`. -/
theorem sSup_dotProduct_meanEllipsoid (μHat : EuclideanSpace ℝ A) {CHat : Matrix A A ℝ}
    (hCHat : CHat.PosDef) {α₁ : ℝ} (hα₁ : 0 ≤ α₁) (y : A → ℝ) :
    sSup ((fun μ : EuclideanSpace ℝ A ↦ y ⬝ᵥ μ.ofLp) '' MeanEllipsoid μHat CHat α₁) =
      y ⬝ᵥ μHat.ofLp + √(α₁ * arrivalVar CHat y) :=
  sSup_image_eq (by simpa using
    exists_mem_meanEllipsoid_dotProduct_eq_signed μHat hCHat hα₁ y 1 (Or.inl rfl))
    fun _ hμ ↦ (dotProduct_bounds_of_mem_meanEllipsoid hCHat hμ y).2

/-- Exact infimum of `y ⬝ᵥ μ` over `MeanEllipsoid μHat CHat α₁`. -/
theorem sInf_dotProduct_meanEllipsoid (μHat : EuclideanSpace ℝ A) {CHat : Matrix A A ℝ}
    (hCHat : CHat.PosDef) {α₁ : ℝ} (hα₁ : 0 ≤ α₁) (y : A → ℝ) :
    sInf ((fun μ : EuclideanSpace ℝ A ↦ y ⬝ᵥ μ.ofLp) '' MeanEllipsoid μHat CHat α₁) =
      y ⬝ᵥ μHat.ofLp - √(α₁ * arrivalVar CHat y) :=
  sInf_image_eq (by simpa [sub_eq_add_neg] using
    exists_mem_meanEllipsoid_dotProduct_eq_signed μHat hCHat hα₁ y (-1) (Or.inr rfl))
    fun _ hμ ↦ (dotProduct_bounds_of_mem_meanEllipsoid hCHat hμ y).1

end MeanEllipsoidSec

/-! ### Section 2: Frobenius Covariance Ball & Rank-One Attainment -/

section CovBall

/-- Frobenius-norm ball of positive semidefinite covariance matrices around `CHat`. -/
@[expose] def CovFrobeniusBall {A : Type*} [Fintype A] (CHat : Matrix A A ℝ) (α₂ : ℝ) :
    Set (Matrix A A ℝ) := {C | C.PosSemidef ∧ frobeniusDist C CHat ≤ α₂}

/-- Definitional unfolding of `CovFrobeniusBall`. -/
lemma covFrobeniusBall_def {A : Type*} [Fintype A] (CHat : Matrix A A ℝ) (α₂ : ℝ) :
    CovFrobeniusBall CHat α₂ = {C | C.PosSemidef ∧ frobeniusDist C CHat ≤ α₂} := rfl

/-- Membership characterization for `CovFrobeniusBall`. -/
@[simp, grind =] theorem mem_covFrobeniusBall_iff {A : Type*} [Fintype A]
    {CHat C : Matrix A A ℝ} {α₂ : ℝ} :
    C ∈ CovFrobeniusBall CHat α₂ ↔ C.PosSemidef ∧ frobeniusDist C CHat ≤ α₂ := .rfl

/-- Inflated robust covariance matrix `CHat + α₂ I`. -/
@[expose] def robustCov {A : Type*} [DecidableEq A] (CHat : Matrix A A ℝ) (α₂ : ℝ) :
    Matrix A A ℝ :=
  CHat + α₂ • (1 : Matrix A A ℝ)

/-- Definitional unfolding of `robustCov`. -/
lemma robustCov_def {A : Type*} [DecidableEq A] (CHat : Matrix A A ℝ) (α₂ : ℝ) :
    robustCov CHat α₂ = CHat + α₂ • (1 : Matrix A A ℝ) := rfl

/-- `robustCov CHat α₂` is positive semidefinite when `CHat` is PSD and `0 ≤ α₂`. -/
theorem posSemidef_robustCov {A : Type*} [DecidableEq A] {CHat : Matrix A A ℝ}
    (hCHat : CHat.PosSemidef) {α₂ : ℝ} (hα₂ : 0 ≤ α₂) : (robustCov CHat α₂).PosSemidef :=
  hCHat.add (Matrix.PosSemidef.one.smul hα₂)

/-- `robustCov CHat α₂` is positive definite when `CHat` is positive definite and `0 ≤ α₂`. -/
theorem posDef_robustCov {A : Type*} [DecidableEq A] {CHat : Matrix A A ℝ}
    (hCHat : CHat.PosDef) {α₂ : ℝ} (hα₂ : 0 ≤ α₂) : (robustCov CHat α₂).PosDef :=
  hCHat.add_posSemidef (Matrix.PosSemidef.one.smul hα₂)

/-- Explicit formula `arrivalVar (robustCov CHat α₂) y = arrivalVar CHat y + α₂ * (y ⬝ᵥ y)`. -/
theorem arrivalVar_robustCov {A : Type*} [Fintype A] [DecidableEq A]
    (CHat : Matrix A A ℝ) (α₂ : ℝ) (y : A → ℝ) :
    arrivalVar (robustCov CHat α₂) y = arrivalVar CHat y + α₂ * (y ⬝ᵥ y) := by
  rw [arrivalVar_def, arrivalVar_def, robustCov_def, Matrix.add_mulVec, dotProduct_add,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

section Frobenius

open scoped Matrix.Norms.Frobenius InnerProductSpace

/-- Frobenius norm of the rank-one outer product `y yᵀ` equals `y ⬝ᵥ y`. -/
theorem frobenius_norm_vecMulVec_self {A : Type*} [Fintype A] (y : A → ℝ) :
    ‖Matrix.vecMulVec y y‖ = y ⬝ᵥ y := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hsum : ∑ i : A, ∑ j : A, ‖Matrix.vecMulVec y y i j‖ ^ (2 : ℝ) = (y ⬝ᵥ y) ^ 2 := by
    simp only [Matrix.vecMulVec_apply, Real.norm_eq_abs, Real.rpow_two, sq_abs, mul_pow]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, dotProduct, sq]
  rw [hsum, dotProduct, Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i))]

/-- Variance upper bound over the Frobenius ball: `arrivalVar C y ≤ arrivalVar (robustCov CHat
α₂) y` when `frobeniusDist C CHat ≤ α₂`. -/
theorem arrivalVar_le_robustCov {A : Type*} [Fintype A] [DecidableEq A]
    {C CHat : Matrix A A ℝ} {α₂ : ℝ} (hC : frobeniusDist C CHat ≤ α₂) (y : A → ℝ) :
    arrivalVar C y ≤ arrivalVar (robustCov CHat α₂) y := by
  have hinner : arrivalVar C y - arrivalVar CHat y = ⟪C - CHat, Matrix.vecMulVec y y⟫_ℝ := by
    rw [arrivalVar_def, arrivalVar_def, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.vecMulVec_apply, Finset.mul_sum]
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hcs := real_inner_le_norm (C - CHat) (Matrix.vecMulVec y y)
  have hle : ‖C - CHat‖ * ‖Matrix.vecMulVec y y‖ ≤ α₂ * (y ⬝ᵥ y) := by
    rw [frobenius_norm_vecMulVec_self]
    exact mul_le_mul_of_nonneg_right (frobeniusDist_def C CHat ▸ hC)
      (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i))
  rw [arrivalVar_robustCov]; linarith

/-- Rank-one alignment attainment in `CovFrobeniusBall CHat α₂`. -/
theorem exists_mem_covFrobeniusBall_arrivalVar_eq {A : Type*} [Fintype A] [DecidableEq A]
    {CHat : Matrix A A ℝ} (hCHat : CHat.PosSemidef) {α₂ : ℝ} (hα₂ : 0 ≤ α₂) (y : A → ℝ) :
    ∃ C ∈ CovFrobeniusBall CHat α₂, arrivalVar C y = arrivalVar (robustCov CHat α₂) y := by
  by_cases hy : y = 0
  · exact ⟨CHat, ⟨hCHat, by simpa using hα₂⟩, by simp [hy, arrivalVar_def]⟩
  · have hy_pos : 0 < y ⬝ᵥ y := lt_of_le_of_ne
      (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i)) (Ne.symm fun h0 ↦ hy (funext fun i ↦
        mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          mul_self_nonneg (y j)).mp h0 i (Finset.mem_univ i))))
    set lam := α₂ / (y ⬝ᵥ y)
    let C := CHat + lam • Matrix.vecMulVec y y
    have hlam : 0 ≤ lam := div_nonneg hα₂ hy_pos.le
    have hPSD_yy : (Matrix.vecMulVec y y).PosSemidef := by
      simpa [star_trivial] using Matrix.posSemidef_vecMulVec_self_star y
    have hC_dist : frobeniusDist C CHat ≤ α₂ := by
      rw [frobeniusDist_def, show C - CHat = lam • Matrix.vecMulVec y y by simp [C], norm_smul,
        Real.norm_of_nonneg hlam, frobenius_norm_vecMulVec_self]
      dsimp [lam]; field_simp [hy_pos.ne']; rfl
    refine ⟨C, ⟨hCHat.add (hPSD_yy.smul hlam), hC_dist⟩, ?_⟩
    have hvec_var : y ⬝ᵥ (Matrix.vecMulVec y y *ᵥ y) = (y ⬝ᵥ y) ^ 2 := by
      calc y ⬝ᵥ (Matrix.vecMulVec y y *ᵥ y)
        _ = ∑ i, y i * (y i * ∑ j, y j * y j) := Finset.sum_congr rfl fun i _ ↦ by
            simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
            simp_rw [mul_assoc, ← Finset.mul_sum]
        _ = (y ⬝ᵥ y) ^ 2 := by simp_rw [← mul_assoc, ← Finset.sum_mul, dotProduct, sq]
    rw [arrivalVar_def, arrivalVar_robustCov, arrivalVar_def]
    simp only [C, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, hvec_var]
    dsimp [lam]; field_simp [hy_pos.ne']

end Frobenius

/-- Exact worst-case variance over `CovFrobeniusBall CHat α₂`. -/
theorem sSup_arrivalVar_covFrobeniusBall {A : Type*} [Fintype A] [DecidableEq A]
    {CHat : Matrix A A ℝ} (hCHat : CHat.PosSemidef) {α₂ : ℝ} (hα₂ : 0 ≤ α₂) (y : A → ℝ) :
    sSup ((fun C ↦ arrivalVar C y) '' CovFrobeniusBall CHat α₂) =
      arrivalVar (robustCov CHat α₂) y :=
  sSup_image_eq (exists_mem_covFrobeniusBall_arrivalVar_eq hCHat hα₂ y)
    fun _ hC ↦ arrivalVar_le_robustCov (mem_covFrobeniusBall_iff.mp hC).2 y

/-- Exact worst-case standard deviation over `CovFrobeniusBall CHat α₂`. -/
theorem sSup_sqrt_arrivalVar_covFrobeniusBall {A : Type*} [Fintype A] [DecidableEq A]
    {CHat : Matrix A A ℝ} (hCHat : CHat.PosSemidef) {α₂ : ℝ} (hα₂ : 0 ≤ α₂) (y : A → ℝ) :
    sSup ((fun C ↦ √(arrivalVar C y)) '' CovFrobeniusBall CHat α₂) =
      √(arrivalVar (robustCov CHat α₂) y) := by
  obtain ⟨C₀, hC₀, hC₀_eq⟩ := exists_mem_covFrobeniusBall_arrivalVar_eq hCHat hα₂ y
  exact sSup_image_eq ⟨C₀, hC₀, congrArg Real.sqrt hC₀_eq⟩
    fun _ hC ↦ Real.sqrt_le_sqrt (arrivalVar_le_robustCov (mem_covFrobeniusBall_iff.mp hC).2 y)

end CovBall

/-! ### Section 3: Worst-Case Expectations and Optimal Time Windows over `MomentAmbiguitySet` -/

section MomentAmbiguityDRO

/-- Monotonicity of `scarfBound m s2` in the shift parameter `m` whenever `0 ≤ s2`. -/
theorem scarfBound_mono_left {m₁ m₂ s2 : ℝ} (hm : m₁ ≤ m₂) (hs2 : 0 ≤ s2) :
    scarfBound m₁ s2 ≤ scarfBound m₂ s2 := by
  rw [scarfBound_def, scarfBound_def]
  have hsqrt : √(s2 + m₁ ^ 2) - (m₂ - m₁) ≤ √(s2 + m₂ ^ 2) := by
    by_cases hsign : √(s2 + m₁ ^ 2) ≤ m₂ - m₁
    · exact (sub_nonpos.mpr hsign).trans (Real.sqrt_nonneg _)
    · refine Real.le_sqrt_of_sq_le ?_
      have hneg : -m₁ ≤ √(s2 + m₁ ^ 2) := (neg_le_abs m₁).trans
        (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith))
      nlinarith [mul_nonneg (sub_nonneg.mpr hm) (by linarith : 0 ≤ √(s2 + m₁ ^ 2) + m₁),
        Real.sq_sqrt (by positivity : 0 ≤ s2 + m₁ ^ 2)]
  linarith

/-- Monotonicity of `scarfBound m s2` in the variance parameter `s2`. -/
theorem scarfBound_mono_right (m : ℝ) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    scarfBound m s₁ ≤ scarfBound m s₂ := by
  rw [scarfBound_def, scarfBound_def]
  linarith [Real.sqrt_le_sqrt (by linarith : s₁ + m ^ 2 ≤ s₂ + m ^ 2)]

section AmbiguitySetOpt

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Decomposition of `MomentAmbiguitySet` into `MeanEllipsoid`, `CovFrobeniusBall`, and
`FixedMomentFamily`. -/
theorem mem_momentAmbiguitySet_iff_exists_ellipsoid_ball {μHat : EuclideanSpace ℝ A}
    {CHat : Matrix A A ℝ} {α₁ α₂ : ℝ} {P : Measure (EuclideanSpace ℝ A)} :
    P ∈ MomentAmbiguitySet μHat CHat α₁ α₂ ↔
      ∃ μ ∈ MeanEllipsoid μHat CHat α₁, ∃ C ∈ CovFrobeniusBall CHat α₂,
        P ∈ FixedMomentFamily μ C := by
  rw [mem_momentAmbiguitySet_iff_exists]
  exact ⟨fun ⟨μ, C, hμ, hC, hPSD, hP⟩ ↦ ⟨μ, mem_meanEllipsoid_iff.mpr hμ, C, ⟨hPSD, hC⟩, hP⟩,
    fun ⟨μ, hμ, C, ⟨hPSD, hC⟩, hP⟩ ↦ ⟨μ, C, mem_meanEllipsoid_iff.mp hμ, hC, hPSD, hP⟩⟩

/-- Exact worst-case expected arrival time over `MomentAmbiguitySet`. -/
theorem sSup_tourTime_momentAmbiguitySet (μHat : EuclideanSpace ℝ A) {CHat : Matrix A A ℝ}
    (hCHat : CHat.PosDef) {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (x : A → ℝ) :
    sSup ((fun P ↦ ∫ t, arrivalTime x t ∂P) '' MomentAmbiguitySet μHat CHat α₁ α₂) =
      x ⬝ᵥ μHat.ofLp + √(α₁ * arrivalVar CHat x) := by
  obtain ⟨μ₀, hμ₀, hμ₀_eq⟩ :=
    exists_mem_meanEllipsoid_dotProduct_eq_signed μHat hCHat hα₁ x 1 (Or.inl rfl)
  obtain ⟨P₀, hP₀⟩ := nonempty_fixedMomentFamily_of_posSemidef μ₀ hCHat.posSemidef
  refine sSup_image_eq ⟨P₀, fixedMomentFamily_subset_momentAmbiguitySet
      (mem_meanEllipsoid_iff.mp hμ₀) (by simp [hα₂]) hP₀,
      by rw [arrivalTime_mean_eq hP₀ x, hμ₀_eq, one_mul]⟩ fun P hP ↦ ?_
  obtain ⟨μ, hμ, _, _, hPF⟩ := mem_momentAmbiguitySet_iff_exists_ellipsoid_ball.mp hP
  rw [arrivalTime_mean_eq hPF x]; exact (dotProduct_bounds_of_mem_meanEllipsoid hCHat hμ x).2

/-- Exact worst-case expected earliness over `MomentAmbiguitySet`. -/
theorem sSup_stochEarliness_momentAmbiguitySet (μHat : EuclideanSpace ℝ A)
    {CHat : Matrix A A ℝ} (hCHat : CHat.PosDef) {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (y : A → ℝ) (l : ℝ) :
    sSup ((fun P ↦ ∫ t, earliness (arrivalTime y t) l ∂P) '' MomentAmbiguitySet μHat CHat α₁ α₂) =
      scarfBound (l - (y ⬝ᵥ μHat.ofLp - √(α₁ * arrivalVar CHat y)))
        (arrivalVar (robustCov CHat α₂) y) := by
  obtain ⟨μ₀, hμ₀, hμ₀_eq⟩ :=
    exists_mem_meanEllipsoid_dotProduct_eq_signed μHat hCHat hα₁ y (-1) (Or.inr rfl)
  obtain ⟨C₀, hC₀, hC₀_eq⟩ := exists_mem_covFrobeniusBall_arrivalVar_eq hCHat.posSemidef hα₂ y
  obtain ⟨P₀, hP₀, hP₀_eq⟩ := exists_mem_fixedMomentFamily_earliness_eq μ₀ hC₀.1 y l
  refine sSup_image_eq ⟨P₀, fixedMomentFamily_subset_momentAmbiguitySet
      (mem_meanEllipsoid_iff.mp hμ₀) (mem_covFrobeniusBall_iff.mp hC₀).2 hP₀,
      by rw [hP₀_eq, hμ₀_eq, hC₀_eq, neg_one_mul, ← sub_eq_add_neg]⟩ fun P hP ↦ ?_
  obtain ⟨μ, hμ, C, hC, hPF⟩ := mem_momentAmbiguitySet_iff_exists_ellipsoid_ball.mp hP
  have hμ_lo := (dotProduct_bounds_of_mem_meanEllipsoid hCHat hμ y).1
  exact (integral_earliness_le_scarfBound hPF y l).trans
    ((scarfBound_mono_left (by linarith) (arrivalVar_nonneg hC.1 y)).trans
      (scarfBound_mono_right _ (arrivalVar_le_robustCov hC.2 y)))

/-- Exact worst-case expected tardiness over `MomentAmbiguitySet`. -/
theorem sSup_stochTardiness_momentAmbiguitySet (μHat : EuclideanSpace ℝ A)
    {CHat : Matrix A A ℝ} (hCHat : CHat.PosDef) {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (y : A → ℝ) (u : ℝ) :
    sSup ((fun P ↦ ∫ t, tardiness (arrivalTime y t) u ∂P) '' MomentAmbiguitySet μHat CHat α₁ α₂) =
      scarfBound ((y ⬝ᵥ μHat.ofLp + √(α₁ * arrivalVar CHat y)) - u)
        (arrivalVar (robustCov CHat α₂) y) := by
  obtain ⟨μ₀, hμ₀, hμ₀_eq⟩ :=
    exists_mem_meanEllipsoid_dotProduct_eq_signed μHat hCHat hα₁ y 1 (Or.inl rfl)
  obtain ⟨C₀, hC₀, hC₀_eq⟩ := exists_mem_covFrobeniusBall_arrivalVar_eq hCHat.posSemidef hα₂ y
  obtain ⟨P₀, hP₀, hP₀_eq⟩ := exists_mem_fixedMomentFamily_tardiness_eq μ₀ hC₀.1 y u
  refine sSup_image_eq ⟨P₀, fixedMomentFamily_subset_momentAmbiguitySet
      (mem_meanEllipsoid_iff.mp hμ₀) (mem_covFrobeniusBall_iff.mp hC₀).2 hP₀,
      by rw [hP₀_eq, hμ₀_eq, hC₀_eq, one_mul]⟩ fun P hP ↦ ?_
  obtain ⟨μ, hμ, C, hC, hPF⟩ := mem_momentAmbiguitySet_iff_exists_ellipsoid_ball.mp hP
  have hμ_hi := (dotProduct_bounds_of_mem_meanEllipsoid hCHat hμ y).2
  exact (integral_tardiness_le_scarfBound hPF y u).trans
    ((scarfBound_mono_left (by linarith) (arrivalVar_nonneg hC.1 y)).trans
      (scarfBound_mono_right _ (arrivalVar_le_robustCov hC.2 y)))

/-- Closed-form worst-case time window cost over `MomentAmbiguitySet`. -/
@[expose] noncomputable def droAmbiguityCost (w : TimeWindowWeights) (μHat : EuclideanSpace ℝ A)
    (CHat : Matrix A A ℝ) (α₁ α₂ : ℝ) (y : A → ℝ) (l u : ℝ) : ℝ :=
  w.aW * (u - l) +
    w.aL * scarfBound (l - (y ⬝ᵥ μHat.ofLp - √(α₁ * arrivalVar CHat y)))
      (arrivalVar (robustCov CHat α₂) y) +
    w.aU * scarfBound ((y ⬝ᵥ μHat.ofLp + √(α₁ * arrivalVar CHat y)) - u)
      (arrivalVar (robustCov CHat α₂) y)

/-- Definitional unfolding of `droAmbiguityCost`. -/
lemma droAmbiguityCost_def (w : TimeWindowWeights) (μHat : EuclideanSpace ℝ A)
    (CHat : Matrix A A ℝ) (α₁ α₂ : ℝ) (y : A → ℝ) (l u : ℝ) :
    droAmbiguityCost w μHat CHat α₁ α₂ y l u = w.aW * (u - l) +
      w.aL * scarfBound (l - (y ⬝ᵥ μHat.ofLp - √(α₁ * arrivalVar CHat y)))
        (arrivalVar (robustCov CHat α₂) y) +
      w.aU * scarfBound ((y ⬝ᵥ μHat.ofLp + √(α₁ * arrivalVar CHat y)) - u)
        (arrivalVar (robustCov CHat α₂) y) := rfl

/-- Evaluation lemma for `droAmbiguityCost`. -/
@[simp] theorem droAmbiguityCost_apply (w : TimeWindowWeights) (μHat : EuclideanSpace ℝ A)
    (CHat : Matrix A A ℝ) (α₁ α₂ : ℝ) (y : A → ℝ) (l u : ℝ) :
    droAmbiguityCost w μHat CHat α₁ α₂ y l u = w.aW * (u - l) +
      w.aL * scarfBound (l - (y ⬝ᵥ μHat.ofLp - √(α₁ * arrivalVar CHat y)))
        (arrivalVar (robustCov CHat α₂) y) +
      w.aU * scarfBound ((y ⬝ᵥ μHat.ofLp + √(α₁ * arrivalVar CHat y)) - u)
        (arrivalVar (robustCov CHat α₂) y) := rfl

/-- Equality between `droAmbiguityCost` and `windowCost` at the worst-case expectations over
`MomentAmbiguitySet`. -/
theorem droAmbiguityCost_eq_sSup (w : TimeWindowWeights) (μHat : EuclideanSpace ℝ A)
    {CHat : Matrix A A ℝ} (hCHat : CHat.PosDef) {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (y : A → ℝ) (l u : ℝ) :
    droAmbiguityCost w μHat CHat α₁ α₂ y l u =
      windowCost w.aW w.aL w.aU
        (fun l' ↦ sSup ((fun P ↦ ∫ t, earliness (arrivalTime y t) l' ∂P) ''
          MomentAmbiguitySet μHat CHat α₁ α₂))
        (fun u' ↦ sSup ((fun P ↦ ∫ t, tardiness (arrivalTime y t) u' ∂P) ''
          MomentAmbiguitySet μHat CHat α₁ α₂)) l u := by
  rw [windowCost_apply, sSup_stochEarliness_momentAmbiguitySet μHat hCHat hα₁ hα₂,
    sSup_stochTardiness_momentAmbiguitySet μHat hCHat hα₁ hα₂, droAmbiguityCost_def w]

/-- Optimal lower window bound minimizing `droAmbiguityCost`. -/
@[expose] noncomputable def droAmbiguityOptLower (w : TimeWindowWeights)
    (μHat : EuclideanSpace ℝ A) (CHat : Matrix A A ℝ) (α₁ α₂ : ℝ) (y : A → ℝ) : ℝ :=
  y ⬝ᵥ μHat.ofLp - √(α₁ * arrivalVar CHat y) -
    droWingCoeff w.aW w.aL * √(arrivalVar (robustCov CHat α₂) y)

/-- Definitional unfolding of `droAmbiguityOptLower`. -/
lemma droAmbiguityOptLower_def (w : TimeWindowWeights) (μHat : EuclideanSpace ℝ A)
    (CHat : Matrix A A ℝ) (α₁ α₂ : ℝ) (y : A → ℝ) :
    droAmbiguityOptLower w μHat CHat α₁ α₂ y = y ⬝ᵥ μHat.ofLp - √(α₁ * arrivalVar CHat y) -
      droWingCoeff w.aW w.aL * √(arrivalVar (robustCov CHat α₂) y) := rfl

/-- Optimal upper window bound minimizing `droAmbiguityCost`. -/
@[expose] noncomputable def droAmbiguityOptUpper (w : TimeWindowWeights) (μHat : EuclideanSpace ℝ A)
    (CHat : Matrix A A ℝ) (α₁ α₂ : ℝ) (y : A → ℝ) : ℝ :=
  y ⬝ᵥ μHat.ofLp + √(α₁ * arrivalVar CHat y) +
    droWingCoeff w.aW w.aU * √(arrivalVar (robustCov CHat α₂) y)

/-- Definitional unfolding of `droAmbiguityOptUpper`. -/
lemma droAmbiguityOptUpper_def (w : TimeWindowWeights) (μHat : EuclideanSpace ℝ A)
    (CHat : Matrix A A ℝ) (α₁ α₂ : ℝ) (y : A → ℝ) :
    droAmbiguityOptUpper w μHat CHat α₁ α₂ y = y ⬝ᵥ μHat.ofLp + √(α₁ * arrivalVar CHat y) +
      droWingCoeff w.aW w.aU * √(arrivalVar (robustCov CHat α₂) y) := rfl

/-- Ordering `droAmbiguityOptLower ≤ droAmbiguityOptUpper` whenever `w.ratioSum ≤ 1`. -/
theorem droAmbiguityOptLower_le_droAmbiguityOptUpper {w : TimeWindowWeights}
    (hsum : w.ratioSum ≤ 1) (μHat : EuclideanSpace ℝ A) (CHat : Matrix A A ℝ)
    (α₁ α₂ : ℝ) (y : A → ℝ) :
    droAmbiguityOptLower w μHat CHat α₁ α₂ y ≤ droAmbiguityOptUpper w μHat CHat α₁ α₂ y := by
  have hcoeff := droWingCoeff_add_nonneg w.aW_pos (ratioSum_le_one_imp_lt_left hsum)
    (ratioSum_le_one_imp_lt_right hsum) hsum
  have hsub : droAmbiguityOptUpper w μHat CHat α₁ α₂ y -
      droAmbiguityOptLower w μHat CHat α₁ α₂ y = 2 * √(α₁ * arrivalVar CHat y) +
        (droWingCoeff w.aW w.aL + droWingCoeff w.aW w.aU) *
          √(arrivalVar (robustCov CHat α₂) y) := by
    simp only [droAmbiguityOptUpper_def, droAmbiguityOptLower_def]; ring
  exact sub_nonneg.mp (hsub ▸ add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (mul_nonneg hcoeff (Real.sqrt_nonneg _)))

end AmbiguitySetOpt

private lemma dro_ambiguity_one_side_min {aW aP s d : ℝ} (hW : 0 < aW) (hP : aW < aP) :
    √(aW * (aP - aW)) * s ≤ (aP - 2 * aW) / 2 * d + aP / 2 * √(s ^ 2 + d ^ 2) := by
  let p := √(aW * (aP - aW)); let q := (aP - 2 * aW) / 2
  have hp2 : p ^ 2 = aW * (aP - aW) := Real.sq_sqrt (mul_nonneg hW.le (sub_nonneg.mpr hP.le))
  have hid : p ^ 2 + q ^ 2 = (aP / 2) ^ 2 := by rw [hp2]; dsimp [q]; ring
  have hcs : (p * s - q * d) ^ 2 ≤ (aP / 2 * √(s ^ 2 + d ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← hid]; linarith [sq_nonneg (p * d + q * s)]
  have hle := (abs_le_of_sq_le_sq' hcs (mul_nonneg (by linarith) (Real.sqrt_nonneg _))).2
  dsimp [p, q] at hle; linarith

private lemma dro_ambiguity_one_side_val {aW aP s : ℝ} (hW : 0 < aW) (hP : aW < aP) (hs : 0 ≤ s) :
    (aP - 2 * aW) / 2 * (-droWingCoeff aW aP * s) +
      aP / 2 * √(s ^ 2 + (-droWingCoeff aW aP * s) ^ 2) = √(aW * (aP - aW)) * s := by
  let u := √(aW * (aP - aW))
  have hu : 0 < u := Real.sqrt_pos.mpr (mul_pos hW (sub_pos.mpr hP))
  have hu2 : u ^ 2 = aW * (aP - aW) := Real.sq_sqrt (mul_nonneg hW.le (sub_nonneg.mpr hP.le))
  have hinside : s ^ 2 + (-droWingCoeff aW aP * s) ^ 2 = (aP / (2 * u) * s) ^ 2 := by
    rw [droWingCoeff_def]; field_simp [hu.ne']; rw [hu2]; ring
  rw [hinside, Real.sqrt_sq (mul_nonneg (div_nonneg (by linarith) (by positivity)) hs),
    droWingCoeff_def]
  change (aP - 2 * aW) / 2 * (-((aP - 2 * aW) / (2 * u)) * s) + aP / 2 * (aP / (2 * u) * s) = u * s
  field_simp [hu.ne']; rw [hu2]; ring

section AmbiguitySetMin

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Exact optimal cost value of `droAmbiguityCost` at
`(droAmbiguityOptLower, droAmbiguityOptUpper)`. -/
theorem droAmbiguityCost_droAmbiguityOpt_eq {w : TimeWindowWeights} (hL : w.aW < w.aL)
    (hU : w.aW < w.aU) (μHat : EuclideanSpace ℝ A) {CHat : Matrix A A ℝ}
    (hCHat : CHat.PosSemidef) {α₁ α₂ : ℝ} (hα₂ : 0 ≤ α₂) (y : A → ℝ) :
    droAmbiguityCost w μHat CHat α₁ α₂ y (droAmbiguityOptLower w μHat CHat α₁ α₂ y)
        (droAmbiguityOptUpper w μHat CHat α₁ α₂ y) = 2 * w.aW * √(α₁ * arrivalVar CHat y) +
        (√(w.aW * (w.aL - w.aW)) + √(w.aW * (w.aU - w.aW))) *
          √(arrivalVar (robustCov CHat α₂) y) := by
  set s := √(arrivalVar (robustCov CHat α₂) y) with hs_def
  have hs_sq : s ^ 2 = arrivalVar (robustCov CHat α₂) y :=
    Real.sq_sqrt (arrivalVar_nonneg (posSemidef_robustCov hCHat hα₂) y)
  have hsplit : droAmbiguityCost w μHat CHat α₁ α₂ y (droAmbiguityOptLower w μHat CHat α₁ α₂ y)
      (droAmbiguityOptUpper w μHat CHat α₁ α₂ y) = 2 * w.aW * √(α₁ * arrivalVar CHat y) +
        ((w.aL - 2 * w.aW) / 2 * (-droWingCoeff w.aW w.aL * s) +
          w.aL / 2 * √(s ^ 2 + (-droWingCoeff w.aW w.aL * s) ^ 2)) +
        ((w.aU - 2 * w.aW) / 2 * (-droWingCoeff w.aW w.aU * s) +
          w.aU / 2 * √(s ^ 2 + (-droWingCoeff w.aW w.aU * s) ^ 2)) := by
    simp only [droAmbiguityCost_def, droAmbiguityOptLower_def, droAmbiguityOptUpper_def,
      scarfBound_def, ← hs_def, hs_sq]; ring_nf
  rw [hsplit, dro_ambiguity_one_side_val w.aW_pos hL (Real.sqrt_nonneg _),
    dro_ambiguity_one_side_val w.aW_pos hU (Real.sqrt_nonneg _)]; ring

/-- Global optimality of `(droAmbiguityOptLower, droAmbiguityOptUpper)` over `ℝ × ℝ`. -/
theorem isMin_droAmbiguityCost_droAmbiguityOpt {w : TimeWindowWeights} (hL : w.aW < w.aL)
    (hU : w.aW < w.aU) (μHat : EuclideanSpace ℝ A) {CHat : Matrix A A ℝ}
    (hCHat : CHat.PosSemidef) {α₁ α₂ : ℝ} (hα₂ : 0 ≤ α₂) (y : A → ℝ) (l u : ℝ) :
    droAmbiguityCost w μHat CHat α₁ α₂ y (droAmbiguityOptLower w μHat CHat α₁ α₂ y)
        (droAmbiguityOptUpper w μHat CHat α₁ α₂ y) ≤
      droAmbiguityCost w μHat CHat α₁ α₂ y l u := by
  rw [droAmbiguityCost_droAmbiguityOpt_eq hL hU μHat hCHat hα₂ y]
  set s := √(arrivalVar (robustCov CHat α₂) y)
  have hs_sq : s ^ 2 = arrivalVar (robustCov CHat α₂) y :=
    Real.sq_sqrt (arrivalVar_nonneg (posSemidef_robustCov hCHat hα₂) y)
  set mL := y ⬝ᵥ μHat.ofLp - √(α₁ * arrivalVar CHat y)
  set mU := y ⬝ᵥ μHat.ofLp + √(α₁ * arrivalVar CHat y)
  have hsplit : droAmbiguityCost w μHat CHat α₁ α₂ y l u = 2 * w.aW * √(α₁ * arrivalVar CHat y) +
      (((w.aL - 2 * w.aW) / 2 * (l - mL) + w.aL / 2 * √(s ^ 2 + (l - mL) ^ 2)) +
      ((w.aU - 2 * w.aW) / 2 * (mU - u) + w.aU / 2 * √(s ^ 2 + (mU - u) ^ 2))) := by
    simp only [droAmbiguityCost_def, scarfBound_def, hs_sq, mL, mU]; ring_nf
  rw [hsplit, add_mul]
  exact add_le_add_right (add_le_add (dro_ambiguity_one_side_min w.aW_pos hL)
    (dro_ambiguity_one_side_min w.aW_pos hU)) _

/-- Feasibility and optimality of `(droAmbiguityOptLower, droAmbiguityOptUpper)` under
`w.ratioSum ≤ 1` and `0 ≤ droAmbiguityOptLower`. -/
theorem isMin_droAmbiguityCost_droAmbiguityOpt_feasible {w : TimeWindowWeights}
    (hsum : w.ratioSum ≤ 1) (μHat : EuclideanSpace ℝ A) {CHat : Matrix A A ℝ}
    (hCHat : CHat.PosSemidef) {α₁ α₂ : ℝ} (hα₂ : 0 ≤ α₂) (y : A → ℝ)
    (hnonneg : 0 ≤ droAmbiguityOptLower w μHat CHat α₁ α₂ y) :
    IsWindowFeasible (droAmbiguityOptLower w μHat CHat α₁ α₂ y)
        (droAmbiguityOptUpper w μHat CHat α₁ α₂ y) ∧
      ∀ l u, droAmbiguityCost w μHat CHat α₁ α₂ y (droAmbiguityOptLower w μHat CHat α₁ α₂ y)
          (droAmbiguityOptUpper w μHat CHat α₁ α₂ y) ≤
        droAmbiguityCost w μHat CHat α₁ α₂ y l u :=
  ⟨⟨hnonneg, droAmbiguityOptLower_le_droAmbiguityOptUpper hsum μHat CHat α₁ α₂ y⟩,
    fun l u ↦ isMin_droAmbiguityCost_droAmbiguityOpt (ratioSum_le_one_imp_lt_left hsum)
      (ratioSum_le_one_imp_lt_right hsum) μHat hCHat hα₂ y l u⟩

end AmbiguitySetMin

/-- Wing-cost coefficient `(aP - (aP - 2 aW)²) / (2 √(1 - (aP - 2 aW)²))`. -/
@[expose] noncomputable def paperGamma (aW aP : ℝ) : ℝ :=
  (aP - (aP - 2 * aW) ^ 2) / (2 * √(1 - (aP - 2 * aW) ^ 2))

/-- Definitional unfolding of `paperGamma`. -/
lemma paperGamma_def (aW aP : ℝ) :
    paperGamma aW aP = (aP - (aP - 2 * aW) ^ 2) / (2 * √(1 - (aP - 2 * aW) ^ 2)) := rfl

/-- For unit penalty `aP = 1` and `0 < aW < 1`, `paperGamma aW 1 = √(aW * (1 - aW))`. -/
theorem paperGamma_one {aW : ℝ} (hW0 : 0 < aW) (hW1 : aW < 1) :
    paperGamma aW 1 = √(aW * (1 - aW)) := by
  have hu : 0 < √(aW * (1 - aW)) := Real.sqrt_pos.mpr (mul_pos hW0 (sub_pos.mpr hW1))
  have hid : 1 - (1 - 2 * aW) ^ 2 = 2 ^ 2 * (aW * (1 - aW)) := by ring
  rw [paperGamma_def, hid, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq
    (by norm_num)]
  have hnum : 2 ^ 2 * (aW * (1 - aW)) = 4 * √(aW * (1 - aW)) ^ 2 := by
    rw [Real.sq_sqrt (mul_pos hW0 (sub_pos.mpr hW1)).le]; ring
  rw [hnum]; field_simp [hu.ne']; ring

/-- Specialization of `droAmbiguityCost_droAmbiguityOpt_eq` to `α₁ = 0` and `aL = aU = 1`. -/
theorem droAmbiguityCost_droAmbiguityOpt_eq_paperGamma_of_zero_alpha1_unit_weights
    {A : Type*} [Fintype A] [DecidableEq A] {w : TimeWindowWeights} (hW : w.aW < 1)
    (hL : w.aL = 1) (hU : w.aU = 1) (μHat : EuclideanSpace ℝ A) {CHat : Matrix A A ℝ}
    (hCHat : CHat.PosSemidef) {α₁ α₂ : ℝ} (hα₁ : α₁ = 0) (hα₂ : 0 ≤ α₂) (y : A → ℝ) :
    droAmbiguityCost w μHat CHat α₁ α₂ y (droAmbiguityOptLower w μHat CHat α₁ α₂ y)
        (droAmbiguityOptUpper w μHat CHat α₁ α₂ y) =
      (paperGamma w.aW w.aL + paperGamma w.aW w.aU) * √(arrivalVar (robustCov CHat α₂) y) := by
  rw [droAmbiguityCost_droAmbiguityOpt_eq (hL ▸ hW) (hU ▸ hW) μHat hCHat hα₂ y,
    hα₁, zero_mul, Real.sqrt_zero, mul_zero, zero_add, hL, hU, paperGamma_one w.aW_pos hW]

end MomentAmbiguityDRO

/-! ### Section 4: Positive Semidefinite Covariance Matrix Construction -/

section CovarianceGeneration

/-- Correlation matrix `R = E * Eᵀ` generated from row-normalized embeddings `E`. -/
@[expose]
noncomputable def generatedCorrMatrix {A V : Type*} [Fintype V] (E : Matrix A V ℝ) :
    Matrix A A ℝ := E * Eᵀ

/-- Definitional unfolding of `generatedCorrMatrix`. -/
lemma generatedCorrMatrix_def {A V : Type*} [Fintype V] (E : Matrix A V ℝ) :
    generatedCorrMatrix E = E * Eᵀ := rfl

/-- Entrywise formula for `generatedCorrMatrix`. -/
@[simp] theorem generatedCorrMatrix_apply {A V : Type*} [Fintype V] (E : Matrix A V ℝ) (a b : A) :
    generatedCorrMatrix E a b = ∑ v : V, E a v * E b v := by
  simp [generatedCorrMatrix_def, Matrix.mul_apply]

/-- Covariance matrix `R ⊙ (D Dᵀ)` constructed via the Hadamard product with `D Dᵀ`. -/
@[expose] def generatedCovMatrix {A : Type*} (R : Matrix A A ℝ) (D : A → ℝ) : Matrix A A ℝ :=
  R.hadamard (Matrix.vecMulVec D D)

/-- Definitional unfolding of `generatedCovMatrix`. -/
lemma generatedCovMatrix_def {A : Type*} (R : Matrix A A ℝ) (D : A → ℝ) :
    generatedCovMatrix R D = R.hadamard (Matrix.vecMulVec D D) := rfl

/-- Entrywise formula `R a b * D a * D b` for `generatedCovMatrix`. -/
@[simp] theorem generatedCovMatrix_apply {A : Type*} (R : Matrix A A ℝ) (D : A → ℝ) (a b : A) :
    generatedCovMatrix R D a b = R a b * D a * D b := by
  simp [generatedCovMatrix_def, Matrix.hadamard_apply, Matrix.vecMulVec_apply, mul_assoc]

/-- Sign-flipped matrix obtained by multiplying each entry `(a, v)` by `s a v ∈ {1, -1}`. -/
@[expose] def signFlipMatrix {A V : Type*} (s : A → V → ℝ) (E : Matrix A V ℝ) : Matrix A V ℝ :=
  Matrix.of fun a v ↦ s a v * E a v

/-- Definitional unfolding of `signFlipMatrix`. -/
lemma signFlipMatrix_def {A V : Type*} (s : A → V → ℝ) (E : Matrix A V ℝ) :
    signFlipMatrix s E = Matrix.of fun a v ↦ s a v * E a v := rfl

/-- Entrywise evaluation for `signFlipMatrix`. -/
@[simp] theorem signFlipMatrix_apply {A V : Type*} (s : A → V → ℝ) (E : Matrix A V ℝ) (a : A)
    (v : V) : signFlipMatrix s E a v = s a v * E a v := rfl

/-- `generatedCorrMatrix E = E * Eᵀ` is always positive semidefinite. -/
theorem posSemidef_generatedCorrMatrix {A V : Type*} [Fintype V]
    (E : Matrix A V ℝ) : (generatedCorrMatrix E).PosSemidef := by
  rw [generatedCorrMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose E

/-- Unit-norm rows give unit diagonal entries `(generatedCorrMatrix E) a a = 1`. -/
theorem generatedCorrMatrix_diag_eq_one {A V : Type*} [Fintype V] {E : Matrix A V ℝ}
    (hrow : ∀ a, ∑ v : V, (E a v) ^ 2 = 1) (a : A) : generatedCorrMatrix E a a = 1 := by
  simpa only [generatedCorrMatrix_apply, sq] using hrow a

/-- Unit-norm rows bound all correlation entries by `|(generatedCorrMatrix E) a b| ≤ 1`. -/
theorem abs_generatedCorrMatrix_le_one {A V : Type*} [Fintype V] {E : Matrix A V ℝ}
    (hrow : ∀ a, ∑ v : V, (E a v) ^ 2 = 1) (a b : A) : |generatedCorrMatrix E a b| ≤ 1 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (E a) (E b)
  rw [hrow a, hrow b, mul_one, ← generatedCorrMatrix_apply] at hcs
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using hcs⟩

/-- Unit-norm rows place every correlation entry in `Set.Icc (-1) 1`. -/
theorem generatedCorrMatrix_mem_Icc {A V : Type*} [Fintype V] {E : Matrix A V ℝ}
    (hrow : ∀ a, ∑ v : V, (E a v) ^ 2 = 1) (a b : A) :
    generatedCorrMatrix E a b ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_generatedCorrMatrix_le_one hrow a b)

/-- Nonnegative unit-norm rows place every correlation entry in `Set.Icc 0 1`. -/
theorem generatedCorrMatrix_mem_Icc_nonneg {A V : Type*} [Fintype V] {E : Matrix A V ℝ}
    (hrow : ∀ a, ∑ v : V, (E a v) ^ 2 = 1) (hnonneg : ∀ a v, 0 ≤ E a v) (a b : A) :
    generatedCorrMatrix E a b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by rw [generatedCorrMatrix_apply]
      exact Finset.sum_nonneg fun v _ ↦ mul_nonneg (hnonneg a v) (hnonneg b v),
    (generatedCorrMatrix_mem_Icc hrow a b).2⟩

/-- Random sign flips `s a v ∈ {1, -1}` preserve row unit norms. -/
theorem signFlipMatrix_row_sq_sum_eq_one {A V : Type*} [Fintype V] {s : A → V → ℝ}
    (hs : ∀ a v, s a v = 1 ∨ s a v = -1) {E : Matrix A V ℝ}
    (hrow : ∀ a, ∑ v : V, (E a v) ^ 2 = 1) (a : A) :
    ∑ v : V, (signFlipMatrix s E a v) ^ 2 = 1 := by
  have hsq : ∀ v : V, (signFlipMatrix s E a v) ^ 2 = (E a v) ^ 2 := fun v ↦ by
    rw [signFlipMatrix_apply, mul_pow]; rcases hs a v with h1 | h1 <;> simp [h1]
  simp_rw [hsq]; exact hrow a

/-- Schur product theorem: `generatedCovMatrix R D` is PSD when `R.PosSemidef`. -/
theorem posSemidef_generatedCovMatrix {A : Type*} {R : Matrix A A ℝ}
    (hR : R.PosSemidef) (D : A → ℝ) : (generatedCovMatrix R D).PosSemidef := by
  rw [generatedCovMatrix_def]
  exact hR.hadamard (by simpa [star_trivial] using Matrix.posSemidef_vecMulVec_self_star D)

/-- Diagonal entries of `generatedCovMatrix R D` equal `D a ^ 2` when `R a a = 1`. -/
theorem generatedCovMatrix_diag_of_diag_eq_one {A : Type*} {R : Matrix A A ℝ}
    (hdiag : ∀ a, R a a = 1) (D : A → ℝ) (a : A) : generatedCovMatrix R D a a = D a ^ 2 := by
  rw [generatedCovMatrix_apply, hdiag a, one_mul, sq]

end CovarianceGeneration

/-! ### Section 5: Intended-Domain Non-Vacuity Witness -/

section Witnesses

/-- Concrete `Fin 2` witness combining covariance generation of `witnessCov`, ambiguity sets,
worst-case arrival time, and feasible optimal time window under `droWitnessWeights`. -/
theorem robustAmbiguity_witness_fin2 :
    let E : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1 / 2, √3 / 2]
    let D : Fin 2 → ℝ := fun _ ↦ √2
    let μHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 10]
    let y : Fin 2 → ℝ := ![1, 1]
    (∀ a, ∑ v : Fin 2, (E a v) ^ 2 = 1) ∧
      generatedCovMatrix (generatedCorrMatrix E) D = witnessCov ∧
      (generatedCovMatrix (generatedCorrMatrix E) D).PosSemidef ∧
      sSup ((fun P ↦ ∫ t, arrivalTime y t ∂P) '' MomentAmbiguitySet μHat witnessCov 1 1) =
        20 + √6 ∧
      sSup ((fun C ↦ arrivalVar C y) '' CovFrobeniusBall witnessCov 1) = 8 ∧
      IsWindowFeasible (droAmbiguityOptLower droWitnessWeights μHat witnessCov 1 1 y)
        (droAmbiguityOptUpper droWitnessWeights μHat witnessCov 1 1 y) := by
  intro E D μHat y
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3m : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h2m : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hrow : ∀ a, ∑ v : Fin 2, (E a v) ^ 2 = 1 := fun a ↦ by
    fin_cases a <;> simp [E, Fin.sum_univ_two, div_pow, h3]; norm_num
  have hw00 : witnessCov 0 0 = 2 := rfl; have hw01 : witnessCov 0 1 = 1 := rfl
  have hw10 : witnessCov 1 0 = 1 := rfl; have hw11 : witnessCov 1 1 = 2 := rfl
  have h01 : (2 : ℝ)⁻¹ * √2 * √2 = 1 := by rw [mul_assoc, h2m]; norm_num
  have h11 : ((2 : ℝ)⁻¹ * 2⁻¹ + √3 / 2 * (√3 / 2)) * √2 * √2 = 2 := by
    calc ((2 : ℝ)⁻¹ * 2⁻¹ + √3 / 2 * (√3 / 2)) * √2 * √2
      _ = (1 / 4 + (√3 * √3) / 4) * (√2 * √2) := by ring
      _ = 2 := by rw [h3m, h2m]; norm_num
  have hcov_eq : generatedCovMatrix (generatedCorrMatrix E) D = witnessCov := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E, D, generatedCovMatrix_apply, generatedCorrMatrix_apply, Fin.sum_univ_two,
        hw00, hw01, hw10, hw11, h01, h11]
  have hmean : y ⬝ᵥ μHat.ofLp = 20 := by simp [y, μHat, dotProduct, Fin.sum_univ_two]; norm_num
  have hvar : arrivalVar witnessCov y = 6 := by
    simp [arrivalVar_def, y, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      hw00, hw01, hw10, hw11]; norm_num
  have haW : droWitnessWeights.aW = 1 / 4 := rfl
  have haL : droWitnessWeights.aL = 1 / 2 := rfl
  have haU : droWitnessWeights.aU = 1 := rfl
  have hsum : droWitnessWeights.ratioSum ≤ 1 := by
    rw [TimeWindowWeights.ratioSum_def, haW, haL, haU]; norm_num
  have hnonneg : 0 ≤ droAmbiguityOptLower droWitnessWeights μHat witnessCov 1 1 y := by
    have hwingL : droWingCoeff droWitnessWeights.aW droWitnessWeights.aL = 0 := by
      rw [droWingCoeff_def, haW, haL]; norm_num
    rw [droAmbiguityOptLower_def, hmean, hvar, one_mul, hwingL, zero_mul, sub_zero]
    exact sub_nonneg.mpr ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)).le
  refine ⟨hrow, hcov_eq,
    posSemidef_generatedCovMatrix (posSemidef_generatedCorrMatrix E) D, ?_, ?_,
    (isMin_droAmbiguityCost_droAmbiguityOpt_feasible hsum μHat witnessCov_posDef.posSemidef
      (by norm_num : (0 : ℝ) ≤ 1) y hnonneg).1⟩
  · rw [sSup_tourTime_momentAmbiguitySet μHat witnessCov_posDef (by norm_num) (by norm_num) y,
      hmean, hvar, one_mul]
  · rw [sSup_arrivalVar_covFrobeniusBall witnessCov_posDef.posSemidef (by norm_num) y,
      arrivalVar_robustCov, hvar]; simp [y, dotProduct, Fin.sum_univ_two]; norm_num

end Witnesses

end Papers.arxiv_2508_01032
