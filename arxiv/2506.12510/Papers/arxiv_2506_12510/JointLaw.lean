module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Ramponi, Sergio Scarlatti,
   "Credit risk for large portfolios of green and brown loans: extending the ASRF model",
   arXiv:2506.12510 (v1), https://arxiv.org/abs/2506.12510. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MultivariateSkewNormal
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2506_12510.Defs

import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.SkewNormal.Construction

/-!
# Joint and Marginal Return Laws in the Vasicek and Green–Brown Credit Models

Joint and marginal probability distributions of borrower logarithmic returns in the single-factor
Vasicek model and the two-factor green–brown skew-normal model, default-threshold quantile
calibration, admissible counterexamples for the misprinted dispersion and shape formulas in the
source text, and a canonical infinite-product probability space realizing all model assumptions.

## Main declarations

* `Papers.arxiv_2506_12510.posDef_vasicekCovMatrix`,
  `Papers.arxiv_2506_12510.hasLaw_vasicekReturnVec`: positive definiteness of `vasicekCovMatrix`
  and joint multivariate Gaussian law of single-factor Vasicek returns.
* `Papers.arxiv_2506_12510.greenBrownReturnVec_eq_convolution`,
  `Papers.arxiv_2506_12510.posDef_latentCorrMatrix`,
  `Papers.arxiv_2506_12510.posDef_scale_latent_scale`,
  `Papers.arxiv_2506_12510.posDef_totalCorrMatrix`: convolution decomposition and positive
  definiteness of $\boldsymbol{\Sigma}$, $\mathbf{D}\boldsymbol{\Sigma}\mathbf{D}$, and
  $\boldsymbol{\Omega}$, together with explicit block entries of `totalCorrMatrix`.
* `Papers.arxiv_2506_12510.hasLaw_latentGaussianVec`,
  `Papers.arxiv_2506_12510.hasLaw_greenBrownReturnVec`,
  `Papers.arxiv_2506_12510.hasLaw_greenBrownReturnVec_abs`: joint Gaussian law of
  $\mathbf{V}^{(N)}$ and joint multivariate skew-normal law of $\mathbf{Y}^{(N_b, N_g)}$.
* `Papers.arxiv_2506_12510.multivariateSkewNormalMeasure_greenBrown_zero_zero`,
  `Papers.arxiv_2506_12510.totalCorrMatrix_same_zero_submatrix`,
  `Papers.arxiv_2506_12510.hasLaw_greenBrownReturnVec_zero_skew`,
  `Papers.arxiv_2506_12510.hasLaw_greenBrownReturnVec_zero_skew_same_reindex`: zero-skewness
  Gaussian reduction and single-factor Vasicek equicorrelation recovery.
* `Papers.arxiv_2506_12510.printedScaleMatrix_errata_counterexample`,
  `Papers.arxiv_2506_12510.printedShapeRadicand_neg_counterexample`,
  `Papers.arxiv_2506_12510.printedShapeRadicand_neg_both_nonempty_counterexample`: admissible
  counterexamples for the misprinted scale matrix and shape radicand.
* `Papers.arxiv_2506_12510.hasLaw_borrowerReturn`,
  `Papers.arxiv_2506_12510.cdf_borrowerReturn_eq_two_mul_gaussian_integral`,
  `Papers.arxiv_2506_12510.prob_borrowerReturn_le_defaultThreshold`,
  `Papers.arxiv_2506_12510.prob_borrowerReturn_le_eq_iff_eq_defaultThreshold`: univariate
  marginal skew-normal law, integral cumulative distribution formula, and default calibration.
* `Papers.arxiv_2506_12510.canonicalSampleSpace`,
  `Papers.arxiv_2506_12510.canonicalMeasure`,
  `Papers.arxiv_2506_12510.canonical_greenBrown_model_inhabited`: canonical infinite-product
  probability space simultaneously inhabiting all shock laws across every `(N_b, N_g)`.

## Source correspondence

* `arXiv:2506.12510v1` (`green_skewVas_LHP_v1_GEN_2025.tex`),
  Section 2 (lines 225–286, labels `basic`, `gaussian1`, `skew-gaussian`, `snorm_cdf`) and
  Appendix 1 (lines 768–804, labels `skew-normal`, `conv`).

## Formalization Notes

* In `arXiv:2506.12510v1`, labels `skew-gaussian` (line 273) and `skew-normal` (line 772) display
  the scale matrix as $\mathbf{b}\mathbf{b}' + \mathbf{D}\boldsymbol{\Sigma}$ (omitting the right
  factor $\mathbf{D}$) and write $\boldsymbol{\Sigma}^{-1}$ in place of $\boldsymbol{\Omega}^{-1}$
  in the slant vector, where
  $\boldsymbol{\Omega} = \mathbf{b}\mathbf{b}' + \mathbf{D}\boldsymbol{\Sigma}\mathbf{D}$. The
  theorems `printedScaleMatrix_errata_counterexample`,
  `printedShapeRadicand_neg_counterexample`, and
  `printedShapeRadicand_neg_both_nonempty_counterexample` verify on admissible parameters that
  $\mathbf{b}\mathbf{b}' + \mathbf{D}\boldsymbol{\Sigma}$ neither has unit diagonal nor is
  symmetric in general and that $1 - \mathbf{b}'\boldsymbol{\Sigma}^{-1}\mathbf{b}$ can be
  strictly negative (including when both segments are nonempty), while `hasLaw_greenBrownReturnVec`
  proves the repaired joint skew-normal law.
-/

public section

namespace Papers.arxiv_2506_12510

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace

/-! ### Internal Gaussian Pushforward and Parameter Helpers -/

private theorem hasLaw_stdMultivariateGaussian_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {W : ι → Ω → ℝ}
    (hW : ∀ i, HasLaw (W i) (gaussianReal 0 1) P) (hindep : iIndepFun W P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ W i ω)
      (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) P := by
  have hmap : HasLaw (WithLp.toLp 2) (multivariateGaussian 0 (1 : Matrix ι ι ℝ))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
    ⟨(PiLp.continuous_toLp 2 _).measurable.aemeasurable,
      (TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0).symm⟩
  exact hmap.fun_comp (hindep.hasLaw_pi hW)

private theorem hasLaw_linear_multivariateGaussian {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {P : Measure Ω}
    {U : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hU : HasLaw U (multivariateGaussian 0 S) P) (L : Matrix κ ι ℝ) :
    HasLaw (fun ω ↦ L.toEuclideanLin (U ω))
      (multivariateGaussian 0 (L * S * L.transpose)) P := by
  have hmap : HasLaw (fun x ↦ L.toEuclideanLin x + 0)
      (multivariateGaussian (L.toEuclideanLin 0 + 0) (L * S * L.transpose))
      (multivariateGaussian 0 S) :=
    ⟨by fun_prop, TauCeti.Probability.map_affine_multivariateGaussian 0 hS L 0⟩
  simpa using hmap.fun_comp hU

private lemma sq_lt_one_of_mem_Ico {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) : ρ ^ 2 < 1 := by
  nlinarith [hρ.1, hρ.2]

private lemma sq_lt_one_of_mem_Ioo {δ : ℝ} (hδ : δ ∈ Set.Ioo (-1 : ℝ) 1) : δ ^ 2 < 1 := by
  nlinarith [hδ.1, hδ.2]

private lemma mul_sq_lt_one {ρ δ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ioo (-1 : ℝ) 1) : (ρ * δ) ^ 2 < 1 := by
  calc (ρ * δ) ^ 2 = ρ ^ 2 * δ ^ 2 := by ring
    _ ≤ 1 * δ ^ 2 := mul_le_mul_of_nonneg_right (sq_lt_one_of_mem_Ico hρ).le (sq_nonneg δ)
    _ < 1 := by linarith [sq_lt_one_of_mem_Ioo hδ]

private lemma latentFactorCoeff_sq {ρ δ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ioo (-1 : ℝ) 1) :
    (latentFactorCoeff ρ δ) ^ 2 = (ρ ^ 2 - (ρ * δ) ^ 2) / (1 - (ρ * δ) ^ 2) := by
  have hβ : 0 < 1 - (ρ * δ) ^ 2 := sub_pos.mpr (mul_sq_lt_one hρ hδ)
  have hnum : 0 ≤ ρ ^ 2 - (ρ * δ) ^ 2 := by
    calc 0 ≤ ρ ^ 2 * (1 - δ ^ 2) :=
          mul_nonneg (sq_nonneg ρ) (sub_nonneg.mpr (sq_lt_one_of_mem_Ioo hδ).le)
      _ = ρ ^ 2 - (ρ * δ) ^ 2 := by ring
  rw [latentFactorCoeff_apply, Real.sq_sqrt (div_nonneg hnum hβ.le)]

private lemma latentIdioCoeff_sq {ρ δ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ioo (-1 : ℝ) 1) :
    (latentIdioCoeff ρ δ) ^ 2 = (1 - ρ ^ 2) / (1 - (ρ * δ) ^ 2) := by
  have hβ : 0 < 1 - (ρ * δ) ^ 2 := sub_pos.mpr (mul_sq_lt_one hρ hδ)
  have hnum : 0 ≤ 1 - ρ ^ 2 := sub_nonneg.mpr (sq_lt_one_of_mem_Ico hρ).le
  rw [latentIdioCoeff_apply, Real.sq_sqrt (div_nonneg hnum hβ.le)]

private lemma latentFactorCoeff_sq_add_latentIdioCoeff_sq {ρ δ : ℝ}
    (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (-1 : ℝ) 1) :
    (latentFactorCoeff ρ δ) ^ 2 + (latentIdioCoeff ρ δ) ^ 2 = 1 := by
  have hβ : 1 - (ρ * δ) ^ 2 ≠ 0 := (sub_pos.mpr (mul_sq_lt_one hρ hδ)).ne'
  rw [latentFactorCoeff_sq hρ hδ, latentIdioCoeff_sq hρ hδ, ← add_div,
    show ρ ^ 2 - (ρ * δ) ^ 2 + (1 - ρ ^ 2) = 1 - (ρ * δ) ^ 2 by ring, div_self hβ]

private lemma scale_mul_latentFactorCoeff {ρ δ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ioo (-1 : ℝ) 1) :
    √(1 - (ρ * δ) ^ 2) * √((ρ ^ 2 - (ρ * δ) ^ 2) / (1 - (ρ * δ) ^ 2)) = ρ * √(1 - δ ^ 2) := by
  have hb : 0 < 1 - (ρ * δ) ^ 2 := sub_pos.mpr (mul_sq_lt_one hρ hδ)
  rw [← Real.sqrt_mul hb.le, mul_div_cancel₀ _ hb.ne',
    show ρ ^ 2 - (ρ * δ) ^ 2 = ρ ^ 2 * (1 - δ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ.1]

/-! ### Classical Single-Factor Vasicek Joint Gaussian Law -/

/-- The classical single-factor Vasicek equicorrelation matrix `vasicekCovMatrix N ρ` is positive
definite whenever `0 ≤ ρ` and `ρ < 1`. -/
theorem posDef_vasicekCovMatrix {N : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (vasicekCovMatrix N ρ).PosDef := by
  have hdiag : (Matrix.diagonal fun _ : Fin N ↦ 1 - ρ ^ 2).PosDef :=
    Matrix.PosDef.diagonal fun _ ↦ by nlinarith [hρ0, hρ1]
  have heq : vasicekCovMatrix N ρ = Matrix.diagonal (fun _ : Fin N ↦ 1 - ρ ^ 2) +
      Matrix.vecMulVec (fun _ : Fin N ↦ ρ) (fun _ : Fin N ↦ ρ) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp only [vasicekCovMatrix_apply_same, Matrix.add_apply, Matrix.diagonal_apply_eq,
        Matrix.vecMulVec_apply]; ring
    · simp only [vasicekCovMatrix_apply_ne ρ hij, Matrix.add_apply,
        Matrix.diagonal_apply_ne _ hij, Matrix.vecMulVec_apply]; ring
  rw [heq]
  exact ProbabilityTheory.posDef_add_vecMulVec hdiag (fun _ : Fin N ↦ ρ)

/-- Under standard Gaussian systematic factor `X` and mutually independent standard Gaussian
idiosyncratic shocks `Z h`, the classical Vasicek return vector `vasicekReturnVec ρ X Z` has joint
law `multivariateGaussian 0 (vasicekCovMatrix N ρ)` for `0 ≤ ρ < 1`. -/
theorem hasLaw_vasicekReturnVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {X : Ω → ℝ} {Z : Fin N → Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hZ : ∀ h : Fin N, HasLaw (Z h) (gaussianReal 0 1) P)
    (hindep : iIndepFun (fun o : Option (Fin N) ↦ Option.elim o X Z) P) :
    HasLaw (vasicekReturnVec ρ X Z) (multivariateGaussian 0 (vasicekCovMatrix N ρ)) P := by
  let W : Option (Fin N) → Ω → ℝ := fun o ↦ Option.elim o X Z
  have hW : ∀ o : Option (Fin N), HasLaw (W o) (gaussianReal 0 1) P := by
    rintro (_ | h); exacts [hX, hZ h]
  have hstd := hasLaw_stdMultivariateGaussian_of_iIndepFun hW hindep
  let L : Matrix (Fin N) (Option (Fin N)) ℝ :=
    Matrix.of fun i o ↦ Option.elim o ρ fun j ↦ if i = j then √(1 - ρ ^ 2) else 0
  have hlin := hasLaw_linear_multivariateGaussian Matrix.PosSemidef.one hstd L
  have hvec : (fun ω ↦ L.toEuclideanLin (WithLp.toLp 2 fun o ↦ W o ω)) =
      vasicekReturnVec ρ X Z := by
    ext ω i; simp [L, W, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_option]
  have hcov : L * (1 : Matrix (Option (Fin N)) (Option (Fin N)) ℝ) * L.transpose =
      vasicekCovMatrix N ρ := by
    have hρ2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ0, hρ1]
    ext i j
    simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_option, L,
      Matrix.of_apply, Option.elim_none, Option.elim_some]
    rcases eq_or_ne i j with rfl | hij
    · simp only [vasicekCovMatrix_apply_same, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      linarith [Real.mul_self_sqrt hρ2]
    · have hsum : (∑ x : Fin N, (if i = x then √(1 - ρ ^ 2) else 0) *
          (if j = x then √(1 - ρ ^ 2) else 0)) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          by_cases hix : i = x
          · subst hix; simp [hij.symm]
          · simp [hix]
      rw [hsum, add_zero, vasicekCovMatrix_apply_ne ρ hij]; ring
  rwa [hvec, hcov] at hlin

/-! ### Two-Factor Green–Brown Convolution, Positive Definiteness, and Joint Skew-Normal Law -/

/-- Vector convolution decomposition
$\mathbf{Y}^{(N_b, N_g)}(\omega) = X_2(\omega)\mathbf{b} + \mathbf{D}\mathbf{V}^{(N)}(\omega)$
for $\rho_b, \rho_g \in [0, 1)$ and $\delta_b, \delta_g \in (-1, 1)$. -/
theorem greenBrownReturnVec_eq_convolution {Ω : Type*} {N_b N_g : ℕ} {ρ_b ρ_g δ_b δ_g : ℝ}
    (hρb : ρ_b ∈ Set.Ico (0 : ℝ) 1) (hρg : ρ_g ∈ Set.Ico (0 : ℝ) 1)
    (hδb : δ_b ∈ Set.Ioo (-1 : ℝ) 1) (hδg : δ_g ∈ Set.Ioo (-1 : ℝ) 1)
    (X₁ X₂ : Ω → ℝ) (Z_b : Fin N_b → Ω → ℝ) (Z_g : Fin N_g → Ω → ℝ) (ω : Ω) :
    greenBrownReturnVec ρ_b ρ_g δ_b δ_g X₁ X₂ Z_b Z_g ω =
      X₂ ω • skewVec N_b N_g ρ_b ρ_g δ_b δ_g +
        (scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g).toEuclideanLin
          (latentGaussianVec ρ_b ρ_g δ_b δ_g X₁ Z_b Z_g ω) := by
  have hb := borrowerReturn_eq_skewLoading_add_latentGaussianVar hρb.1
    (mul_sq_lt_one hρb hδb) X₁ X₂
  have hg := borrowerReturn_eq_skewLoading_add_latentGaussianVar hρg.1
    (mul_sq_lt_one hρg hδg) X₁ X₂
  ext (i | j)
  · have hi := hb (Z_b i) ω
    simp only [borrowerReturn_apply, skewLoading_apply, latentGaussianVar_apply] at hi
    simp only [greenBrownReturnVec_apply_inl, hi, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      skewVec_apply_inl, scaleDiagMatrix_def, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal, Sum.elim_inl, skewLoading_apply, latentGaussianVec_apply_inl]
    ring
  · have hj := hg (Z_g j) ω
    simp only [borrowerReturn_apply, skewLoading_apply, latentGaussianVar_apply] at hj
    simp only [greenBrownReturnVec_apply_inr, hj, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      skewVec_apply_inr, scaleDiagMatrix_def, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal, Sum.elim_inr, skewLoading_apply, latentGaussianVec_apply_inr]
    ring

/-- The partitioned latent Gaussian correlation matrix $\boldsymbol{\Sigma}$ is positive definite
whenever $\rho_b, \rho_g \in [0, 1)$ and $\delta_b, \delta_g \in (-1, 1)$. -/
theorem posDef_latentCorrMatrix {N_b N_g : ℕ} {ρ_b ρ_g δ_b δ_g : ℝ}
    (hρb : ρ_b ∈ Set.Ico (0 : ℝ) 1) (hρg : ρ_g ∈ Set.Ico (0 : ℝ) 1)
    (hδb : δ_b ∈ Set.Ioo (-1 : ℝ) 1) (hδg : δ_g ∈ Set.Ioo (-1 : ℝ) 1) :
    (latentCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g).PosDef := by
  let d : Fin N_b ⊕ Fin N_g → ℝ :=
    Sum.elim (fun _ ↦ (1 - ρ_b ^ 2) / (1 - (ρ_b * δ_b) ^ 2))
      (fun _ ↦ (1 - ρ_g ^ 2) / (1 - (ρ_g * δ_g) ^ 2))
  let c : Fin N_b ⊕ Fin N_g → ℝ :=
    Sum.elim (fun _ ↦ latentFactorCoeff ρ_b δ_b) (fun _ ↦ latentFactorCoeff ρ_g δ_g)
  have hd_pos : ∀ p : Fin N_b ⊕ Fin N_g, 0 < d p := by
    rintro (i | j)
    · exact div_pos (sub_pos.mpr (sq_lt_one_of_mem_Ico hρb))
        (sub_pos.mpr (mul_sq_lt_one hρb hδb))
    · exact div_pos (sub_pos.mpr (sq_lt_one_of_mem_Ico hρg))
        (sub_pos.mpr (mul_sq_lt_one hρg hδg))
  have hcfb := latentFactorCoeff_sq hρb hδb
  have hcfg := latentFactorCoeff_sq hρg hδg
  have hβb : 1 - (ρ_b * δ_b) ^ 2 ≠ 0 := (sub_pos.mpr (mul_sq_lt_one hρb hδb)).ne'
  have hβg : 1 - (ρ_g * δ_g) ^ 2 ≠ 0 := (sub_pos.mpr (mul_sq_lt_one hρg hδg)).ne'
  have heq : latentCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g =
      Matrix.diagonal d + Matrix.vecMulVec c c := by
    ext (i | i) (j | j)
    · rcases eq_or_ne i j with rfl | hij
      · simp only [latentCorrMatrix_apply_inl_same, Matrix.add_apply, Matrix.diagonal_apply_eq,
          Matrix.vecMulVec_apply, d, c, Sum.elim_inl, ← sq, hcfb, ← add_div]
        rw [show 1 - ρ_b ^ 2 + (ρ_b ^ 2 - (ρ_b * δ_b) ^ 2) = 1 - (ρ_b * δ_b) ^ 2 by ring,
          div_self hβb]
      · simp only [latentCorrMatrix_apply_inl_ne _ _ _ _ hij, Matrix.add_apply,
          Matrix.diagonal_apply_ne _ (Sum.inl_injective.ne hij), Matrix.vecMulVec_apply, c,
          Sum.elim_inl, zero_add, ← sq, hcfb]
    · simp [d, c, Matrix.vecMulVec_apply]
    · simp [d, c, Matrix.vecMulVec_apply, mul_comm]
    · rcases eq_or_ne i j with rfl | hij
      · simp only [latentCorrMatrix_apply_inr_same, Matrix.add_apply, Matrix.diagonal_apply_eq,
          Matrix.vecMulVec_apply, d, c, Sum.elim_inr, ← sq, hcfg, ← add_div]
        rw [show 1 - ρ_g ^ 2 + (ρ_g ^ 2 - (ρ_g * δ_g) ^ 2) = 1 - (ρ_g * δ_g) ^ 2 by ring,
          div_self hβg]
      · simp only [latentCorrMatrix_apply_inr_ne _ _ _ _ hij, Matrix.add_apply,
          Matrix.diagonal_apply_ne _ (Sum.inr_injective.ne hij), Matrix.vecMulVec_apply, c,
          Sum.elim_inr, zero_add, ← sq, hcfg]
  rw [heq]
  exact ProbabilityTheory.posDef_add_vecMulVec (Matrix.PosDef.diagonal hd_pos) c

/-- The residual Gaussian covariance matrix $\mathbf{D}\boldsymbol{\Sigma}\mathbf{D}$ is positive
definite whenever $\rho_b, \rho_g \in [0, 1)$ and $\delta_b, \delta_g \in (-1, 1)$. -/
theorem posDef_scale_latent_scale {N_b N_g : ℕ} {ρ_b ρ_g δ_b δ_g : ℝ}
    (hρb : ρ_b ∈ Set.Ico (0 : ℝ) 1) (hρg : ρ_g ∈ Set.Ico (0 : ℝ) 1)
    (hδb : δ_b ∈ Set.Ioo (-1 : ℝ) 1) (hδg : δ_g ∈ Set.Ioo (-1 : ℝ) 1) :
    (scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g *
      latentCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g *
      scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g).PosDef := by
  set D := scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g
  have hdet : 0 < D.det := by
    rw [show D = scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g from rfl, scaleDiagMatrix_def,
      Matrix.det_diagonal]
    refine Finset.prod_pos fun p _ ↦ ?_
    rcases p with i | j
    · simp only [Sum.elim_inl, skewLoading_apply]
      exact Real.sqrt_pos.mpr (sub_pos.mpr (mul_sq_lt_one hρb hδb))
    · simp only [Sum.elim_inr, skewLoading_apply]
      exact Real.sqrt_pos.mpr (sub_pos.mpr (mul_sq_lt_one hρg hδg))
  have hU : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr hdet.ne')
  have hstar : star D = D := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      (isSymm_scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g).eq]
  have hpos := (hU.posDef_star_left_conjugate_iff).mpr (posDef_latentCorrMatrix hρb hρg hδb hδg)
  rwa [hstar] at hpos

/-- The full skew-normal scale-correlation matrix
$\boldsymbol{\Omega} = \mathbf{b}\mathbf{b}' + \mathbf{D}\boldsymbol{\Sigma}\mathbf{D}$ is
positive definite whenever $\rho_b, \rho_g \in [0, 1)$ and $\delta_b, \delta_g \in (-1, 1)$. -/
theorem posDef_totalCorrMatrix {N_b N_g : ℕ} {ρ_b ρ_g δ_b δ_g : ℝ}
    (hρb : ρ_b ∈ Set.Ico (0 : ℝ) 1) (hρg : ρ_g ∈ Set.Ico (0 : ℝ) 1)
    (hδb : δ_b ∈ Set.Ioo (-1 : ℝ) 1) (hδg : δ_g ∈ Set.Ioo (-1 : ℝ) 1) :
    (totalCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g).PosDef := by
  rw [totalCorrMatrix_def, add_comm]
  exact ProbabilityTheory.posDef_add_vecMulVec (posDef_scale_latent_scale hρb hρg hδb hδg) _

/-- Distinct brown-segment borrowers have off-diagonal entry $\rho_b^2$ in `totalCorrMatrix`
whenever $(\rho_b \delta_b)^2 < 1$. -/
theorem totalCorrMatrix_apply_inl_ne {N_b N_g : ℕ} {ρ_b ρ_g δ_b δ_g : ℝ}
    (hβb : (ρ_b * δ_b) ^ 2 < 1) {i j : Fin N_b} (hij : i ≠ j) :
    totalCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g (Sum.inl i) (Sum.inl j) = ρ_b ^ 2 := by
  have hb : 0 < 1 - (ρ_b * δ_b) ^ 2 := sub_pos.mpr hβb
  rw [totalCorrMatrix_def]
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply, skewVec_apply_inl, scaleDiagMatrix_def,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Sum.elim_inl, skewLoading_apply,
    latentCorrMatrix_apply_inl_ne _ _ _ _ hij]
  rw [mul_right_comm √(1 - (ρ_b * δ_b) ^ 2), Real.mul_self_sqrt hb.le, mul_div_cancel₀ _ hb.ne']
  ring

/-- Distinct green-segment borrowers have off-diagonal entry $\rho_g^2$ in `totalCorrMatrix`
whenever $(\rho_g \delta_g)^2 < 1$. -/
theorem totalCorrMatrix_apply_inr_ne {N_b N_g : ℕ} {ρ_b ρ_g δ_b δ_g : ℝ}
    (hβg : (ρ_g * δ_g) ^ 2 < 1) {i j : Fin N_g} (hij : i ≠ j) :
    totalCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g (Sum.inr i) (Sum.inr j) = ρ_g ^ 2 := by
  have hg : 0 < 1 - (ρ_g * δ_g) ^ 2 := sub_pos.mpr hβg
  rw [totalCorrMatrix_def]
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply, skewVec_apply_inr, scaleDiagMatrix_def,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Sum.elim_inr, skewLoading_apply,
    latentCorrMatrix_apply_inr_ne _ _ _ _ hij]
  rw [mul_right_comm √(1 - (ρ_g * δ_g) ^ 2), Real.mul_self_sqrt hg.le, mul_div_cancel₀ _ hg.ne']
  ring

/-- Cross-segment brown–green entry of `totalCorrMatrix` equals
$\rho_b \rho_g (\sqrt{1 - \delta_b^2}\sqrt{1 - \delta_g^2} + \delta_b \delta_g)$ for
$\rho_b, \rho_g \in [0, 1)$ and $\delta_b, \delta_g \in (-1, 1)$. -/
theorem totalCorrMatrix_apply_inl_inr {N_b N_g : ℕ} {ρ_b ρ_g δ_b δ_g : ℝ}
    (hρb : ρ_b ∈ Set.Ico (0 : ℝ) 1) (hρg : ρ_g ∈ Set.Ico (0 : ℝ) 1)
    (hδb : δ_b ∈ Set.Ioo (-1 : ℝ) 1) (hδg : δ_g ∈ Set.Ioo (-1 : ℝ) 1)
    (i : Fin N_b) (j : Fin N_g) :
    totalCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g (Sum.inl i) (Sum.inr j) =
      ρ_b * ρ_g * (√(1 - δ_b ^ 2) * √(1 - δ_g ^ 2) + δ_b * δ_g) := by
  rw [totalCorrMatrix_def]
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply, skewVec_apply_inl, skewVec_apply_inr,
    scaleDiagMatrix_def, Matrix.diagonal_mul, Matrix.mul_diagonal, Sum.elim_inl, Sum.elim_inr,
    skewLoading_apply, latentCorrMatrix_apply_inl_inr]
  calc ρ_b * δ_b * (ρ_g * δ_g) +
        √(1 - (ρ_b * δ_b) ^ 2) *
          (√((ρ_b ^ 2 - (ρ_b * δ_b) ^ 2) / (1 - (ρ_b * δ_b) ^ 2)) *
            √((ρ_g ^ 2 - (ρ_g * δ_g) ^ 2) / (1 - (ρ_g * δ_g) ^ 2))) * √(1 - (ρ_g * δ_g) ^ 2)
      = ρ_b * δ_b * (ρ_g * δ_g) +
          (√(1 - (ρ_b * δ_b) ^ 2) * √((ρ_b ^ 2 - (ρ_b * δ_b) ^ 2) / (1 - (ρ_b * δ_b) ^ 2))) *
          (√(1 - (ρ_g * δ_g) ^ 2) * √((ρ_g ^ 2 - (ρ_g * δ_g) ^ 2) / (1 - (ρ_g * δ_g) ^ 2))) := by
        ring
    _ = ρ_b * ρ_g * (√(1 - δ_b ^ 2) * √(1 - δ_g ^ 2) + δ_b * δ_g) := by
        rw [scale_mul_latentFactorCoeff hρb hδb, scale_mul_latentFactorCoeff hρg hδg]; ring

/-- Cross-segment green–brown entry of `totalCorrMatrix` equals
$\rho_b \rho_g (\sqrt{1 - \delta_b^2}\sqrt{1 - \delta_g^2} + \delta_b \delta_g)$ for
$\rho_b, \rho_g \in [0, 1)$ and $\delta_b, \delta_g \in (-1, 1)$. -/
theorem totalCorrMatrix_apply_inr_inl {N_b N_g : ℕ} {ρ_b ρ_g δ_b δ_g : ℝ}
    (hρb : ρ_b ∈ Set.Ico (0 : ℝ) 1) (hρg : ρ_g ∈ Set.Ico (0 : ℝ) 1)
    (hδb : δ_b ∈ Set.Ioo (-1 : ℝ) 1) (hδg : δ_g ∈ Set.Ioo (-1 : ℝ) 1)
    (j : Fin N_g) (i : Fin N_b) :
    totalCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g (Sum.inr j) (Sum.inl i) =
      ρ_b * ρ_g * (√(1 - δ_b ^ 2) * √(1 - δ_g ^ 2) + δ_b * δ_g) := by
  rw [← (isSymm_totalCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g).apply,
    totalCorrMatrix_apply_inl_inr hρb hρg hδb hδg i j]

/-- Under mutually independent standard Gaussian shocks $X_1$, $Z_b$, and $Z_g$, the partitioned
latent vector $\mathbf{V}^{(N)}$ has joint law `multivariateGaussian 0 Sigma` where
`Sigma = latentCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g`. -/
theorem hasLaw_latentGaussianVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N_b N_g : ℕ}
    {ρ_b ρ_g δ_b δ_g : ℝ} (hρb : ρ_b ∈ Set.Ico (0 : ℝ) 1) (hρg : ρ_g ∈ Set.Ico (0 : ℝ) 1)
    (hδb : δ_b ∈ Set.Ioo (-1 : ℝ) 1) (hδg : δ_g ∈ Set.Ioo (-1 : ℝ) 1)
    {X₁ : Ω → ℝ} {Z_b : Fin N_b → Ω → ℝ} {Z_g : Fin N_g → Ω → ℝ}
    (hX₁ : HasLaw X₁ (gaussianReal 0 1) P)
    (hZb : ∀ i : Fin N_b, HasLaw (Z_b i) (gaussianReal 0 1) P)
    (hZg : ∀ j : Fin N_g, HasLaw (Z_g j) (gaussianReal 0 1) P)
    (hindep : iIndepFun (Sum.elim (fun _ : Unit ↦ X₁) (Sum.elim Z_b Z_g)) P) :
    HasLaw (latentGaussianVec ρ_b ρ_g δ_b δ_g X₁ Z_b Z_g)
      (multivariateGaussian 0 (latentCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g)) P := by
  let W : Unit ⊕ (Fin N_b ⊕ Fin N_g) → Ω → ℝ := Sum.elim (fun _ : Unit ↦ X₁) (Sum.elim Z_b Z_g)
  have hW : ∀ q, HasLaw (W q) (gaussianReal 0 1) P := by
    rintro (⟨⟩ | (i | j)); exacts [hX₁, hZb i, hZg j]
  have hstd := hasLaw_stdMultivariateGaussian_of_iIndepFun hW hindep
  let c : Fin N_b ⊕ Fin N_g → ℝ :=
    Sum.elim (fun _ ↦ latentFactorCoeff ρ_b δ_b) (fun _ ↦ latentFactorCoeff ρ_g δ_g)
  let s : Fin N_b ⊕ Fin N_g → ℝ :=
    Sum.elim (fun _ ↦ latentIdioCoeff ρ_b δ_b) (fun _ ↦ latentIdioCoeff ρ_g δ_g)
  let L : Matrix (Fin N_b ⊕ Fin N_g) (Unit ⊕ (Fin N_b ⊕ Fin N_g)) ℝ :=
    Matrix.of fun p q ↦ Sum.elim (fun _ ↦ c p) (fun r ↦ if p = r then s p else 0) q
  have hlin := hasLaw_linear_multivariateGaussian Matrix.PosSemidef.one hstd L
  have hvec : (fun ω ↦ L.toEuclideanLin (WithLp.toLp 2 fun q ↦ W q ω)) =
      latentGaussianVec ρ_b ρ_g δ_b δ_g X₁ Z_b Z_g := by
    ext ω (i | j) <;>
      simp [L, W, c, s, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hcov : L * (1 : Matrix (Unit ⊕ (Fin N_b ⊕ Fin N_g)) (Unit ⊕ (Fin N_b ⊕ Fin N_g)) ℝ) *
      L.transpose = latentCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g := by
    ext p₁ p₂
    rw [Matrix.mul_one, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [Matrix.transpose_apply, L, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    rcases eq_or_ne p₁ p₂ with rfl | hp
    · simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [← sq, ← sq]
      rcases p₁ with i | j
      · simp only [c, s, Sum.elim_inl, latentCorrMatrix_apply_inl_same]
        exact latentFactorCoeff_sq_add_latentIdioCoeff_sq hρb hδb
      · simp only [c, s, Sum.elim_inr, latentCorrMatrix_apply_inr_same]
        exact latentFactorCoeff_sq_add_latentIdioCoeff_sq hρg hδg
    · have hsum : (∑ r : Fin N_b ⊕ Fin N_g, (if p₁ = r then s p₁ else 0) *
          (if p₂ = r then s p₂ else 0)) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          by_cases h1 : p₁ = r
          · subst h1; simp [hp.symm]
          · simp [h1]
      rw [hsum, add_zero]
      rcases p₁ with i₁ | j₁ <;> rcases p₂ with i₂ | j₂
      · simp only [c, Sum.elim_inl, ← sq, latentFactorCoeff_sq hρb hδb,
          latentCorrMatrix_apply_inl_ne _ _ _ _ (fun h ↦ hp (congrArg Sum.inl h))]
      · simp [c]
      · simp [c, mul_comm]
      · simp only [c, Sum.elim_inr, ← sq, latentFactorCoeff_sq hρg hδg,
          latentCorrMatrix_apply_inr_ne _ _ _ _ (fun h ↦ hp (congrArg Sum.inr h))]
  rwa [hvec, hcov] at hlin

/-- Rescaling `latentGaussianVec` by `scaleDiagMatrix` yields a centered multivariate Gaussian
random vector with covariance matrix $\mathbf{D}\boldsymbol{\Sigma}\mathbf{D}$. -/
theorem hasLaw_scaleDiagMatrix_latentGaussianVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N_b N_g : ℕ} {ρ_b ρ_g δ_b δ_g : ℝ}
    (hρb : ρ_b ∈ Set.Ico (0 : ℝ) 1) (hρg : ρ_g ∈ Set.Ico (0 : ℝ) 1)
    (hδb : δ_b ∈ Set.Ioo (-1 : ℝ) 1) (hδg : δ_g ∈ Set.Ioo (-1 : ℝ) 1)
    {X₁ : Ω → ℝ} {Z_b : Fin N_b → Ω → ℝ} {Z_g : Fin N_g → Ω → ℝ}
    (hX₁ : HasLaw X₁ (gaussianReal 0 1) P)
    (hZb : ∀ i : Fin N_b, HasLaw (Z_b i) (gaussianReal 0 1) P)
    (hZg : ∀ j : Fin N_g, HasLaw (Z_g j) (gaussianReal 0 1) P)
    (hindep : iIndepFun (Sum.elim (fun _ : Unit ↦ X₁) (Sum.elim Z_b Z_g)) P) :
    HasLaw
      (fun ω ↦ (scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g).toEuclideanLin
        (latentGaussianVec ρ_b ρ_g δ_b δ_g X₁ Z_b Z_g ω))
      (multivariateGaussian 0
        (scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g *
          latentCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g *
          scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g)) P := by
  have hV := hasLaw_latentGaussianVec hρb hρg hδb hδg hX₁ hZb hZg hindep
  have hS := (posDef_latentCorrMatrix (N_b := N_b) (N_g := N_g) hρb hρg hδb hδg).posSemidef
  have hlin := hasLaw_linear_multivariateGaussian hS hV (scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g)
  rwa [(isSymm_scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g).eq] at hlin

/-- Under mutually independent standard Gaussian $X_1$, standard half-normal $X_2$, and standard
Gaussian idiosyncratic shocks $(Z_b, Z_g)$, the partitioned green–brown return vector has joint
multivariate skew-normal law with location $0$, dispersion `totalCorrMatrix`, and slant
`jointSkewShape`. -/
theorem hasLaw_greenBrownReturnVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N_b N_g : ℕ}
    {ρ_b ρ_g δ_b δ_g : ℝ} (hρb : ρ_b ∈ Set.Ico (0 : ℝ) 1) (hρg : ρ_g ∈ Set.Ico (0 : ℝ) 1)
    (hδb : δ_b ∈ Set.Ioo (-1 : ℝ) 1) (hδg : δ_g ∈ Set.Ioo (-1 : ℝ) 1)
    {X₁ X₂ : Ω → ℝ} {Z_b : Fin N_b → Ω → ℝ} {Z_g : Fin N_g → Ω → ℝ}
    (hX₁ : HasLaw X₁ (gaussianReal 0 1) P)
    (hX₂ : HasLaw X₂ (TauCeti.Probability.foldedNormalMeasure 0 1) P)
    (hZb : ∀ i : Fin N_b, HasLaw (Z_b i) (gaussianReal 0 1) P)
    (hZg : ∀ j : Fin N_g, HasLaw (Z_g j) (gaussianReal 0 1) P)
    (hindep : iIndepFun
      (Sum.elim (Sum.elim (fun _ : Unit ↦ X₁) (fun _ : Unit ↦ X₂)) (Sum.elim Z_b Z_g)) P) :
    HasLaw (greenBrownReturnVec ρ_b ρ_g δ_b δ_g X₁ X₂ Z_b Z_g)
      (ProbabilityTheory.multivariateSkewNormalMeasure 0
        (totalCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g)
        (jointSkewShape N_b N_g ρ_b ρ_g δ_b δ_g)) P := by
  let ι := (Unit ⊕ Unit) ⊕ (Fin N_b ⊕ Fin N_g)
  let f : ι → Ω → ℝ :=
    Sum.elim (Sum.elim (fun _ : Unit ↦ X₁) (fun _ : Unit ↦ X₂)) (Sum.elim Z_b Z_g)
  let g : Unit ⊕ (Fin N_b ⊕ Fin N_g) → ι :=
    Sum.elim (fun _ : Unit ↦ Sum.inl (Sum.inl ())) Sum.inr
  have hg_inj : Function.Injective g := by
    rintro (⟨⟩ | p) (⟨⟩ | q) h
    · rfl
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inr.inj h)
  have hindep_V : iIndepFun (Sum.elim (fun _ : Unit ↦ X₁) (Sum.elim Z_b Z_g)) P := by
    convert hindep.precomp hg_inj using 1
    ext (⟨⟩ | p) ω <;> rfl
  have hU := hasLaw_scaleDiagMatrix_latentGaussianVec hρb hρg hδb hδg hX₁ hZb hZg hindep_V
  have hf_meas : ∀ q : ι, AEMeasurable (f q) P := by
    rintro ((⟨⟩ | ⟨⟩) | (i | j))
    exacts [hX₁.aemeasurable, hX₂.aemeasurable, (hZb i).aemeasurable, (hZg j).aemeasurable]
  let S : Finset ι := {Sum.inl (Sum.inr ())}
  let T : Finset ι := Finset.univ \ S
  have hST_indep := hindep.indepFun_finset₀ S T Finset.disjoint_sdiff hf_meas
  let sIdx : S := ⟨Sum.inl (Sum.inr ()), Finset.mem_singleton_self _⟩
  have hX₁_mem : (Sum.inl (Sum.inl ()) : ι) ∈ T := by simp [T, S]
  have hZ_mem (p : Fin N_b ⊕ Fin N_g) : (Sum.inr p : ι) ∈ T := by simp [T, S]
  let rawV : (T → ℝ) → Fin N_b ⊕ Fin N_g → ℝ := fun v ↦
    Sum.elim
      (fun i ↦ latentFactorCoeff ρ_b δ_b * v ⟨Sum.inl (Sum.inl ()), hX₁_mem⟩ +
        latentIdioCoeff ρ_b δ_b * v ⟨Sum.inr (Sum.inl i), hZ_mem (Sum.inl i)⟩)
      (fun j ↦ latentFactorCoeff ρ_g δ_g * v ⟨Sum.inl (Sum.inl ()), hX₁_mem⟩ +
        latentIdioCoeff ρ_g δ_g * v ⟨Sum.inr (Sum.inr j), hZ_mem (Sum.inr j)⟩)
  let ψ : (T → ℝ) → EuclideanSpace ℝ (Fin N_b ⊕ Fin N_g) := fun v ↦
    (scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g).toEuclideanLin (WithLp.toLp 2 (rawV v))
  have hψ_meas : Measurable ψ := by
    have hraw : Continuous rawV := continuous_pi fun p ↦ by
      rcases p with i | j <;> simp only [rawV, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
    have hcont : Continuous ψ := by
      simp_rw [ψ, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)]
      exact (ContinuousLinearMap.continuous _).comp ((PiLp.continuous_toLp 2 _).comp hraw)
    exact hcont.measurable
  have hX₂U_indep : X₂ ⟂ᵢ[P] (fun ω ↦ (scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g).toEuclideanLin
      (latentGaussianVec ρ_b ρ_g δ_b δ_g X₁ Z_b Z_g ω)) := by
    convert hST_indep.comp (measurable_pi_apply sIdx) hψ_meas using 1
    · ext ω; rfl
    · ext ω : 1
      simp only [Function.comp_apply, ψ]
      congr 1
      ext (i | j) <;> simp [rawV]
  set Ψ := scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g *
    latentCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g * scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g
  set b := skewVec N_b N_g ρ_b ρ_g δ_b δ_g
  have hΩ_eq : Ψ + Matrix.vecMulVec b.ofLp b.ofLp = totalCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g := by
    rw [add_comm, ← totalCorrMatrix_def]
  have hdiag : ∀ p, (Ψ + Matrix.vecMulVec b.ofLp b.ofLp) p p = 1 := fun p ↦ by
    rw [hΩ_eq]
    exact totalCorrMatrix_apply_same (mul_sq_lt_one hρb hδb).le (mul_sq_lt_one hρg hδg).le p
  have hconv := ProbabilityTheory.hasLaw_multivariateSkewNormalMeasure_of_indepFun_of_diag_one
    (posDef_scale_latent_scale hρb hρg hδb hδg) hdiag hX₂ hU hX₂U_indep 0
  have hfun : (fun ω ↦ (0 : EuclideanSpace ℝ (Fin N_b ⊕ Fin N_g)) + X₂ ω • b +
      (scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g).toEuclideanLin
        (latentGaussianVec ρ_b ρ_g δ_b δ_g X₁ Z_b Z_g ω)) =
      greenBrownReturnVec ρ_b ρ_g δ_b δ_g X₁ X₂ Z_b Z_g := by
    ext ω p
    rw [greenBrownReturnVec_eq_convolution hρb hρg hδb hδg X₁ X₂ Z_b Z_g ω, zero_add]
  rwa [hfun, hΩ_eq, ← jointSkewShape_def] at hconv

/-- Specialization of `hasLaw_greenBrownReturnVec` when $X_2(\omega) = |W(\omega)|$ is the
absolute value of an independent standard Gaussian factor $W$. -/
theorem hasLaw_greenBrownReturnVec_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N_b N_g : ℕ} {ρ_b ρ_g δ_b δ_g : ℝ}
    (hρb : ρ_b ∈ Set.Ico (0 : ℝ) 1) (hρg : ρ_g ∈ Set.Ico (0 : ℝ) 1)
    (hδb : δ_b ∈ Set.Ioo (-1 : ℝ) 1) (hδg : δ_g ∈ Set.Ioo (-1 : ℝ) 1)
    {X₁ W : Ω → ℝ} {Z_b : Fin N_b → Ω → ℝ} {Z_g : Fin N_g → Ω → ℝ}
    (hX₁ : HasLaw X₁ (gaussianReal 0 1) P) (hW : HasLaw W (gaussianReal 0 1) P)
    (hZb : ∀ i : Fin N_b, HasLaw (Z_b i) (gaussianReal 0 1) P)
    (hZg : ∀ j : Fin N_g, HasLaw (Z_g j) (gaussianReal 0 1) P)
    (hindep : iIndepFun
      (Sum.elim (Sum.elim (fun _ : Unit ↦ X₁) (fun _ : Unit ↦ W)) (Sum.elim Z_b Z_g)) P) :
    HasLaw (greenBrownReturnVec ρ_b ρ_g δ_b δ_g X₁ (fun ω ↦ |W ω|) Z_b Z_g)
      (ProbabilityTheory.multivariateSkewNormalMeasure 0
        (totalCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g)
        (jointSkewShape N_b N_g ρ_b ρ_g δ_b δ_g)) P := by
  have hfn_eq : TauCeti.Probability.foldedNormalMeasure 0 1 = (gaussianReal 0 1).map (|·|) := by
    simpa using TauCeti.Probability.foldedNormalMeasure_of_scale_pos (m := 0) zero_lt_one
  have hX₂ : HasLaw (fun ω ↦ |W ω|) (TauCeti.Probability.foldedNormalMeasure 0 1) P :=
    (HasLaw.mk continuous_abs.measurable.aemeasurable hfn_eq.symm).fun_comp hW
  let g : ((Unit ⊕ Unit) ⊕ (Fin N_b ⊕ Fin N_g)) → ℝ → ℝ :=
    Sum.elim (Sum.elim (fun _ ↦ id) (fun _ ↦ (|·|))) (fun _ ↦ id)
  have hg : ∀ q, Measurable (g q) := by
    rintro ((⟨⟩ | ⟨⟩) | _); exacts [measurable_id, continuous_abs.measurable, measurable_id]
  refine hasLaw_greenBrownReturnVec hρb hρg hδb hδg hX₁ hX₂ hZb hZg ?_
  convert hindep.comp g hg using 1
  ext ((⟨⟩ | ⟨⟩) | (i | j)) ω <;> rfl

/-! ### Zero-Skewness Gaussian Reduction and Vasicek Equicorrelation Recovery -/

/-- At zero skewness ($\delta_b = \delta_g = 0$), `skewVec` vanishes. -/
@[simp]
theorem skewVec_zero_zero (N_b N_g : ℕ) (ρ_b ρ_g : ℝ) : skewVec N_b N_g ρ_b ρ_g 0 0 = 0 := by
  ext (i | j) <;> simp

/-- At zero skewness ($\delta_b = \delta_g = 0$), `scaleDiagMatrix` is the identity matrix. -/
@[simp]
theorem scaleDiagMatrix_zero_zero (N_b N_g : ℕ) (ρ_b ρ_g : ℝ) :
    scaleDiagMatrix N_b N_g ρ_b ρ_g 0 0 = 1 := by
  ext p q
  rcases eq_or_ne p q with rfl | hpq
  · rcases p with i | j <;> simp
  · simp [hpq]

/-- At zero skewness ($\delta_b = \delta_g = 0$), `totalCorrMatrix` equals `latentCorrMatrix`. -/
@[simp]
theorem totalCorrMatrix_zero_zero (N_b N_g : ℕ) (ρ_b ρ_g : ℝ) :
    totalCorrMatrix N_b N_g ρ_b ρ_g 0 0 = latentCorrMatrix N_b N_g ρ_b ρ_g 0 0 := by
  rw [totalCorrMatrix_def, skewVec_zero_zero, scaleDiagMatrix_zero_zero, Matrix.one_mul,
    Matrix.mul_one]
  have h0 : Matrix.vecMulVec (0 : EuclideanSpace ℝ (Fin N_b ⊕ Fin N_g)).ofLp
      (0 : EuclideanSpace ℝ (Fin N_b ⊕ Fin N_g)).ofLp = 0 := by
    ext p q; simp [Matrix.vecMulVec_apply]
  rw [h0, zero_add]

/-- At zero skewness ($\delta_b = \delta_g = 0$), `jointSkewShape` vanishes. -/
@[simp]
theorem jointSkewShape_zero_zero (N_b N_g : ℕ) (ρ_b ρ_g : ℝ) :
    jointSkewShape N_b N_g ρ_b ρ_g 0 0 = 0 := by
  rw [jointSkewShape_def]; simp

/-- When $\delta_b = \delta_g = 0$ and $\rho_b, \rho_g \in [0, 1)$, the joint multivariate
skew-normal return distribution reduces to `multivariateGaussian 0 (latentCorrMatrix ...)`. -/
theorem multivariateSkewNormalMeasure_greenBrown_zero_zero (N_b N_g : ℕ) {ρ_b ρ_g : ℝ}
    (hρb : ρ_b ∈ Set.Ico (0 : ℝ) 1) (hρg : ρ_g ∈ Set.Ico (0 : ℝ) 1) :
    ProbabilityTheory.multivariateSkewNormalMeasure 0
        (totalCorrMatrix N_b N_g ρ_b ρ_g 0 0) (jointSkewShape N_b N_g ρ_b ρ_g 0 0) =
      multivariateGaussian 0 (latentCorrMatrix N_b N_g ρ_b ρ_g 0 0) := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [totalCorrMatrix_zero_zero, jointSkewShape_zero_zero]
  exact ProbabilityTheory.multivariateSkewNormalMeasure_zero_shape
    (posDef_latentCorrMatrix hρb hρg h0 h0) 0

/-- Under zero skewness ($\delta_b = \delta_g = 0$) and common correlation $\rho_b = \rho_g = \rho$,
reindexing `latentCorrMatrix` along `finSumFinEquiv.symm` recovers `vasicekCovMatrix`. -/
theorem latentCorrMatrix_same_zero_submatrix (N_b N_g : ℕ) (ρ : ℝ) :
    (latentCorrMatrix N_b N_g ρ ρ 0 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
      vasicekCovMatrix (N_b + N_g) ρ := by
  ext k₁ k₂
  simp only [Matrix.submatrix_apply]
  rcases eq_or_ne k₁ k₂ with rfl | hk
  · rw [vasicekCovMatrix_apply_same]; rcases finSumFinEquiv.symm k₁ with i | j <;> simp
  · rw [vasicekCovMatrix_apply_ne ρ hk]
    have hp : finSumFinEquiv.symm k₁ ≠ finSumFinEquiv.symm k₂ :=
      finSumFinEquiv.symm.injective.ne hk
    rcases h1 : finSumFinEquiv.symm k₁ with i₁ | j₁ <;>
      rcases h2 : finSumFinEquiv.symm k₂ with i₂ | j₂
    · rw [h1, h2] at hp; simp [show i₁ ≠ i₂ from fun h ↦ hp (congrArg Sum.inl h)]
    · simp [Real.mul_self_sqrt (sq_nonneg ρ)]
    · simp [Real.mul_self_sqrt (sq_nonneg ρ)]
    · rw [h1, h2] at hp; simp [show j₁ ≠ j₂ from fun h ↦ hp (congrArg Sum.inr h)]

/-- Under zero skewness ($\delta_b = \delta_g = 0$) and common correlation $\rho_b = \rho_g = \rho$,
reindexing `totalCorrMatrix` along `finSumFinEquiv.symm` recovers `vasicekCovMatrix`. -/
theorem totalCorrMatrix_same_zero_submatrix (N_b N_g : ℕ) (ρ : ℝ) :
    (totalCorrMatrix N_b N_g ρ ρ 0 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
      vasicekCovMatrix (N_b + N_g) ρ := by
  rw [totalCorrMatrix_zero_zero, latentCorrMatrix_same_zero_submatrix]

/-- Under zero skewness ($\delta_b = \delta_g = 0$) and $\rho_b, \rho_g \in [0, 1)$, the
partitioned green–brown return vector has centered multivariate Gaussian law with covariance
matrix `latentCorrMatrix N_b N_g ρ_b ρ_g 0 0`. -/
theorem hasLaw_greenBrownReturnVec_zero_skew {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N_b N_g : ℕ} {ρ_b ρ_g : ℝ} (hρb : ρ_b ∈ Set.Ico (0 : ℝ) 1) (hρg : ρ_g ∈ Set.Ico (0 : ℝ) 1)
    {X₁ X₂ : Ω → ℝ} {Z_b : Fin N_b → Ω → ℝ} {Z_g : Fin N_g → Ω → ℝ}
    (hX₁ : HasLaw X₁ (gaussianReal 0 1) P)
    (hX₂ : HasLaw X₂ (TauCeti.Probability.foldedNormalMeasure 0 1) P)
    (hZb : ∀ i : Fin N_b, HasLaw (Z_b i) (gaussianReal 0 1) P)
    (hZg : ∀ j : Fin N_g, HasLaw (Z_g j) (gaussianReal 0 1) P)
    (hindep : iIndepFun
      (Sum.elim (Sum.elim (fun _ : Unit ↦ X₁) (fun _ : Unit ↦ X₂)) (Sum.elim Z_b Z_g)) P) :
    HasLaw (greenBrownReturnVec ρ_b ρ_g 0 0 X₁ X₂ Z_b Z_g)
      (multivariateGaussian 0 (latentCorrMatrix N_b N_g ρ_b ρ_g 0 0)) P := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlaw := hasLaw_greenBrownReturnVec hρb hρg h0 h0 hX₁ hX₂ hZb hZg hindep
  rwa [multivariateSkewNormalMeasure_greenBrown_zero_zero N_b N_g hρb hρg] at hlaw

/-- Under zero skewness ($\delta_b = \delta_g = 0$) and common correlation $\rho_b = \rho_g = \rho
\in [0, 1)$, reindexing `greenBrownReturnVec` along `finSumFinEquiv.symm` recovers the classical
single-factor Vasicek multivariate Gaussian law `multivariateGaussian 0 (vasicekCovMatrix ...)`. -/
theorem hasLaw_greenBrownReturnVec_zero_skew_same_reindex {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N_b N_g : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    {X₁ X₂ : Ω → ℝ} {Z_b : Fin N_b → Ω → ℝ} {Z_g : Fin N_g → Ω → ℝ}
    (hX₁ : HasLaw X₁ (gaussianReal 0 1) P)
    (hX₂ : HasLaw X₂ (TauCeti.Probability.foldedNormalMeasure 0 1) P)
    (hZb : ∀ i : Fin N_b, HasLaw (Z_b i) (gaussianReal 0 1) P)
    (hZg : ∀ j : Fin N_g, HasLaw (Z_g j) (gaussianReal 0 1) P)
    (hindep : iIndepFun
      (Sum.elim (Sum.elim (fun _ : Unit ↦ X₁) (fun _ : Unit ↦ X₂)) (Sum.elim Z_b Z_g)) P) :
    HasLaw
      (fun ω ↦ WithLp.toLp 2 (fun k : Fin (N_b + N_g) ↦
        greenBrownReturnVec ρ ρ 0 0 X₁ X₂ Z_b Z_g ω (finSumFinEquiv.symm k)))
      (multivariateGaussian 0 (vasicekCovMatrix (N_b + N_g) ρ)) P := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hgauss := hasLaw_greenBrownReturnVec_zero_skew hρ hρ hX₁ hX₂ hZb hZg hindep
  have hS := (posDef_latentCorrMatrix (N_b := N_b) (N_g := N_g) hρ hρ h0 h0).posSemidef
  let M : Matrix (Fin (N_b + N_g)) (Fin N_b ⊕ Fin N_g) ℝ :=
    Matrix.of fun k p ↦ if finSumFinEquiv.symm k = p then 1 else 0
  have hlin := hasLaw_linear_multivariateGaussian hS hgauss M
  have hvec : (fun ω ↦ M.toEuclideanLin (greenBrownReturnVec ρ ρ 0 0 X₁ X₂ Z_b Z_g ω)) =
      (fun ω ↦ WithLp.toLp 2 (fun k : Fin (N_b + N_g) ↦
        greenBrownReturnVec ρ ρ 0 0 X₁ X₂ Z_b Z_g ω (finSumFinEquiv.symm k))) := by
    ext ω k
    simp [M, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hcov : M * latentCorrMatrix N_b N_g ρ ρ 0 0 * M.transpose =
      vasicekCovMatrix (N_b + N_g) ρ := by
    rw [← latentCorrMatrix_same_zero_submatrix N_b N_g ρ]
    ext k₁ k₂
    simp [M, Matrix.mul_apply, Matrix.submatrix_apply]
  rwa [hvec, hcov] at hlin

/-! ### Admissible-Parameter Counterexamples to the Printed Scale and Shape Formulas -/

/-- Admissible-parameter counterexamples showing that the misprinted matrix
$\mathbf{b}\mathbf{b}' + \mathbf{D}\boldsymbol{\Sigma}$ has diagonal entry $29 / 25 \ne 1$ at
$(N_b, N_g, \rho_b, \delta_b) = (1, 0, 4/5, 3/4)$ and fails to be symmetric at
$(N_b, N_g, \rho_b, \delta_b, \rho_g, \delta_g) = (1, 1, 1/2, 3/5, 1/2, 0)$. -/
theorem printedScaleMatrix_errata_counterexample :
    ((4 / 5 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧ (3 / 4 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 ∧
      (Matrix.vecMulVec (skewVec 1 0 (4 / 5) 0 (3 / 4) 0).ofLp
          (skewVec 1 0 (4 / 5) 0 (3 / 4) 0).ofLp +
        scaleDiagMatrix 1 0 (4 / 5) 0 (3 / 4) 0 *
          latentCorrMatrix 1 0 (4 / 5) 0 (3 / 4) 0) (Sum.inl 0) (Sum.inl 0) = 29 / 25) ∧
    ((1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧ (3 / 5 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 ∧
      (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 ∧
      ¬ (Matrix.vecMulVec (skewVec 1 1 (1 / 2) (1 / 2) (3 / 5) 0).ofLp
          (skewVec 1 1 (1 / 2) (1 / 2) (3 / 5) 0).ofLp +
        scaleDiagMatrix 1 1 (1 / 2) (1 / 2) (3 / 5) 0 *
          latentCorrMatrix 1 1 (1 / 2) (1 / 2) (3 / 5) 0).IsSymm) := by
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, ⟨by norm_num, by norm_num, by norm_num, ?_⟩⟩
  · simp only [Matrix.add_apply, Matrix.vecMulVec_apply, skewVec_apply_inl, scaleDiagMatrix_def,
      Matrix.diagonal_mul, Sum.elim_inl, skewLoading_apply, latentCorrMatrix_apply_inl_same]
    have hsqrt : √(1 - (4 / 5 * (3 / 4) : ℝ) ^ 2) = 4 / 5 := by
      rw [show (1 - (4 / 5 * (3 / 4) : ℝ) ^ 2) = (4 / 5 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt]; norm_num
  · intro hsymm
    have hentry := hsymm.apply (Sum.inl 0) (Sum.inr 0)
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, skewVec_apply_inl, skewVec_apply_inr,
      scaleDiagMatrix_def, Matrix.diagonal_mul, Sum.elim_inl, Sum.elim_inr, skewLoading_apply,
      latentCorrMatrix_apply_inl_inr, latentCorrMatrix_apply_inr_inl, mul_zero, zero_mul,
      zero_add] at hentry
    have hc1 : 0 < √(((1 / 2 : ℝ) ^ 2 - (1 / 2 * (3 / 5)) ^ 2) / (1 - (1 / 2 * (3 / 5)) ^ 2)) :=
      Real.sqrt_pos.mpr (by norm_num)
    have hc2 : 0 < √(((1 / 2 : ℝ) ^ 2 - 0 ^ 2) / (1 - 0 ^ 2)) := Real.sqrt_pos.mpr (by norm_num)
    have hD1 : √(1 - (0 : ℝ) ^ 2) = 1 := by norm_num
    have hD2 : √(1 - (1 / 2 * (3 / 5) : ℝ) ^ 2) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [hD1, one_mul] at hentry
    nlinarith [mul_pos hc1 hc2]

/-- Admissible-parameter counterexample showing that at
$(N_b, N_g, \rho_b, \delta_b) = (3, 0, 4/5, 9/10)$, the misprinted shape radicand
$1 - \mathbf{b}'\boldsymbol{\Sigma}^{-1}\mathbf{b}$ is strictly negative. -/
theorem printedShapeRadicand_neg_counterexample :
    (4 / 5 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧ (9 / 10 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 ∧
      let b := skewVec 3 0 (4 / 5) 0 (9 / 10) 0
      let Sigma := latentCorrMatrix 3 0 (4 / 5) 0 (9 / 10) 0
      1 - ⟪b, Sigma⁻¹.toEuclideanLin b⟫_ℝ < 0 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  set b := skewVec 3 0 (4 / 5) 0 (9 / 10) 0
  set Sigma := latentCorrMatrix 3 0 (4 / 5) 0 (9 / 10) 0
  let u : EuclideanSpace ℝ (Fin 3 ⊕ Fin 0) := WithLp.toLp 2 (fun _ ↦ 1)
  have hb : b = (18 / 25 : ℝ) • u := by
    ext (i | j)
    · simp only [b, u, skewVec_apply_inl, PiLp.smul_apply, smul_eq_mul]; norm_num
    · exact Fin.elim0 j
  have hSu : Sigma.toEuclideanLin u = (453 / 301 : ℝ) • u := by
    ext (i | j)
    · fin_cases i <;>
      · simp only [Sigma, u, latentCorrMatrix_def, skewLoading_apply, Matrix.toLpLin_apply,
          WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.sum_univ_three, Fin.isValue,
          Matrix.of_apply, mul_one, PiLp.smul_apply, smul_eq_mul]
        norm_num
    · exact Fin.elim0 j
  have hPos : Sigma.PosDef := posDef_latentCorrMatrix ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hinv_mul : Sigma⁻¹ * Sigma = 1 :=
    Matrix.nonsing_inv_mul Sigma (isUnit_iff_ne_zero.mpr hPos.det_pos.ne')
  have hSinv_u : Sigma⁻¹.toEuclideanLin u = (301 / 453 : ℝ) • u := by
    have hstep : Sigma⁻¹.toEuclideanLin (Sigma.toEuclideanLin u) = u := by
      calc Sigma⁻¹.toEuclideanLin (Sigma.toEuclideanLin u)
          = (Sigma⁻¹ * Sigma).toEuclideanLin u := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
        _ = u := by simp [hinv_mul]
    rw [hSu, map_smul] at hstep
    ext p
    have hp := congrArg (fun v : EuclideanSpace ℝ (Fin 3 ⊕ Fin 0) ↦ v p) hstep
    simp only [PiLp.smul_apply, smul_eq_mul] at hp ⊢
    linarith
  have huu : ⟪u, u⟫_ℝ = 3 := by
    simp only [u, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
      Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.sum_univ_three]
    norm_num
  change 1 - ⟪b, Sigma⁻¹.toEuclideanLin b⟫_ℝ < 0
  rw [hb, map_smul, inner_smul_left, inner_smul_right, hSinv_u, inner_smul_right, huu,
    RCLike.conj_to_real]
  norm_num

/-- Admissible-parameter counterexample with strictly nonempty brown and green segments
$(N_b, N_g) = (3, 1)$ and strictly positive interior parameters $\rho_b = \rho_g = 4/5$,
$\delta_b = \delta_g = 9/10$ showing that the misprinted shape radicand
$1 - \mathbf{b}'\boldsymbol{\Sigma}^{-1}\mathbf{b}$ is strictly negative. -/
theorem printedShapeRadicand_neg_both_nonempty_counterexample :
    0 < (3 : ℕ) ∧ 0 < (1 : ℕ) ∧
      (4 / 5 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧ (9 / 10 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 ∧
      let b := skewVec 3 1 (4 / 5) (4 / 5) (9 / 10) (9 / 10)
      let Sigma := latentCorrMatrix 3 1 (4 / 5) (4 / 5) (9 / 10) (9 / 10)
      1 - ⟪b, Sigma⁻¹.toEuclideanLin b⟫_ℝ < 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  set b := skewVec 3 1 (4 / 5) (4 / 5) (9 / 10) (9 / 10)
  set Sigma := latentCorrMatrix 3 1 (4 / 5) (4 / 5) (9 / 10) (9 / 10)
  let u : EuclideanSpace ℝ (Fin 3 ⊕ Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  have hb : b = (18 / 25 : ℝ) • u := by
    ext (i | j)
    · simp only [b, u, skewVec_apply_inl, PiLp.smul_apply, smul_eq_mul]; norm_num
    · simp only [b, u, skewVec_apply_inr, PiLp.smul_apply, smul_eq_mul]; norm_num
  have hsqrt : √(76 : ℝ) / √301 * (√76 / √301) = 76 / 301 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt (by norm_num)]
  have hSu : Sigma.toEuclideanLin u = (529 / 301 : ℝ) • u := by
    ext (i | j)
    · fin_cases i <;>
      · simp only [Sigma, u, latentCorrMatrix_def, skewLoading_apply, Matrix.toLpLin_apply,
          WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
          Fin.sum_univ_one, Fin.isValue, Matrix.of_apply, mul_one, PiLp.smul_apply, smul_eq_mul]
        norm_num
        rw [hsqrt]
        norm_num
    · fin_cases j
      simp only [Sigma, u, latentCorrMatrix_def, skewLoading_apply, Matrix.toLpLin_apply,
        WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
        Fin.sum_univ_one, Fin.isValue, Matrix.of_apply, mul_one, PiLp.smul_apply, smul_eq_mul]
      norm_num
      rw [hsqrt]
      norm_num
  have hPos : Sigma.PosDef := posDef_latentCorrMatrix ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hinv_mul : Sigma⁻¹ * Sigma = 1 :=
    Matrix.nonsing_inv_mul Sigma (isUnit_iff_ne_zero.mpr hPos.det_pos.ne')
  have hSinv_u : Sigma⁻¹.toEuclideanLin u = (301 / 529 : ℝ) • u := by
    have hstep : Sigma⁻¹.toEuclideanLin (Sigma.toEuclideanLin u) = u := by
      calc Sigma⁻¹.toEuclideanLin (Sigma.toEuclideanLin u)
          = (Sigma⁻¹ * Sigma).toEuclideanLin u := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
        _ = u := by simp [hinv_mul]
    rw [hSu, map_smul] at hstep
    ext p
    have hp := congrArg (fun v : EuclideanSpace ℝ (Fin 3 ⊕ Fin 1) ↦ v p) hstep
    simp only [PiLp.smul_apply, smul_eq_mul] at hp ⊢
    linarith
  have huu : ⟪u, u⟫_ℝ = 4 := by
    simp only [u, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
      Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_one]
    norm_num
  change 1 - ⟪b, Sigma⁻¹.toEuclideanLin b⟫_ℝ < 0
  rw [hb, map_smul, inner_smul_left, inner_smul_right, hSinv_u, inner_smul_right, huu,
    RCLike.conj_to_real]
  norm_num

/-! ### Univariate Marginal Skew-Normal Law, Integral CDF, and Default Calibration -/

/-- For independent standard Gaussian $X_1$ and $Z$, the standardized latent Gaussian component
`latentGaussianVar ρ δ X₁ Z` has law `gaussianReal 0 1` whenever $\rho \in [0, 1)$ and
$\delta \in (-1, 1)$. -/
theorem hasLaw_latentGaussianVar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ρ δ : ℝ}
    (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (-1 : ℝ) 1) {X₁ Z : Ω → ℝ}
    (hX₁ : HasLaw X₁ (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P)
    (hindep : X₁ ⟂ᵢ[P] Z) :
    HasLaw (latentGaussianVar ρ δ X₁ Z) (gaussianReal 0 1) P := by
  have := hX₁.isProbabilityMeasure
  have hsq := latentFactorCoeff_sq_add_latentIdioCoeff_sq hρ hδ
  have hmap : HasLaw (fun p : ℝ × ℝ ↦ latentFactorCoeff ρ δ * p.1 + latentIdioCoeff ρ δ * p.2)
      (gaussianReal 0 1) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ⟨by fun_prop, TauCeti.Probability.gaussianReal_map_linear_combination _ _ hsq⟩
  rw [latentGaussianVar_def]
  exact hmap.fun_comp (hindep.hasLaw_prod hX₁ hZ)

/-- Under mutually independent standard Gaussian $X_1$, standard half-normal $X_2$, and standard
Gaussian $Z$, the two-factor borrower return `borrowerReturn ρ δ X₁ X₂ Z` has univariate
skew-normal law `skewNormalMeasure 0 1 (marginalSkewShape ρ δ)` for $\rho \in [0, 1)$ and
$\delta \in (-1, 1)$. -/
theorem hasLaw_borrowerReturn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ρ δ : ℝ}
    (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (-1 : ℝ) 1) {X₁ X₂ Z : Ω → ℝ}
    (hX₁ : HasLaw X₁ (gaussianReal 0 1) P)
    (hX₂ : HasLaw X₂ (TauCeti.Probability.foldedNormalMeasure 0 1) P)
    (hZ : HasLaw Z (gaussianReal 0 1) P)
    (hindep : iIndepFun ![X₁, X₂, Z] P) :
    HasLaw (borrowerReturn ρ δ X₁ X₂ Z)
      (TauCeti.Probability.skewNormalMeasure 0 1 (marginalSkewShape ρ δ)) P := by
  have := hX₁.isProbabilityMeasure
  have hβ_lt : (ρ * δ) ^ 2 < 1 := mul_sq_lt_one hρ hδ
  have hβ_pos : 0 < 1 - (ρ * δ) ^ 2 := sub_pos.mpr hβ_lt
  have hV := hasLaw_latentGaussianVar hρ hδ hX₁ hZ
    (hindep.indepFun (show (0 : Fin 3) ≠ 2 by decide))
  have hf_meas : ∀ k : Fin 3, AEMeasurable (![X₁, X₂, Z] k) P := fun k ↦ by
    fin_cases k; exacts [hX₁.aemeasurable, hX₂.aemeasurable, hZ.aemeasurable]
  have hpair : IndepFun (fun ω ↦ (X₁ ω, Z ω)) X₂ P :=
    hindep.indepFun_prodMk₀ hf_meas 0 2 1 (by decide) (by decide)
  have hX₂V : X₂ ⟂ᵢ[P] latentGaussianVar ρ δ X₁ Z := by
    rw [latentGaussianVar_def]
    exact (hpair.comp (φ := fun p : ℝ × ℝ ↦
      latentFactorCoeff ρ δ * p.1 + latentIdioCoeff ρ δ * p.2) (ψ := id)
      (by fun_prop) measurable_id).symm
  set α := marginalSkewShape ρ δ
  have hα_div : α / √(1 + α ^ 2) = ρ * δ := by
    set s := √(1 - (ρ * δ) ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hβ_pos
    have hs_sq : s ^ 2 = 1 - ρ ^ 2 * δ ^ 2 := by rw [Real.sq_sqrt hβ_pos.le]; ring
    have hα_eq : α = ρ * δ / s := by
      rw [show α = marginalSkewShape ρ δ from rfl, marginalSkewShape_apply]; congr 2; ring
    have h1 : 1 + α ^ 2 = (s⁻¹) ^ 2 := by
      have hs_ne : 1 - ρ ^ 2 * δ ^ 2 ≠ 0 := by nlinarith [hβ_pos]
      rw [hα_eq, div_pow, hs_sq, inv_pow, hs_sq]
      field_simp [hs_ne]
      ring
    rw [h1, Real.sqrt_sq (inv_nonneg.mpr hs_pos.le), hα_eq, div_inv_eq_mul,
      div_mul_cancel₀ _ hs_pos.ne']
  have hfn : TauCeti.Probability.foldedNormalMeasure 0 1 = (gaussianReal 0 1).map (|·|) := by
    simpa using TauCeti.Probability.foldedNormalMeasure_of_scale_pos (m := 0) zero_lt_one
  have habs : Measurable (|·| : ℝ → ℝ) := continuous_abs.measurable
  have hmap_sn : ((TauCeti.Probability.foldedNormalMeasure 0 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ (ρ * δ) * p.1 + √(1 - (ρ * δ) ^ 2) * p.2) =
      TauCeti.Probability.skewNormalMeasure 0 1 α := by
    have hprod : ((gaussianReal 0 1).map (|·|)).prod (gaussianReal 0 1) =
        ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (Prod.map (|·|) id) := by
      simpa only [Measure.map_id] using
        Measure.map_prod_map (gaussianReal 0 1) (gaussianReal 0 1) habs measurable_id
    rw [hfn, hprod, Measure.map_map (by fun_prop) (habs.prodMap measurable_id)]
    have hbase := TauCeti.Probability.map_prod_gaussianReal_eq_skewNormalMeasure zero_lt_one 0 α
    rw [hα_div] at hbase
    simpa [Function.comp_def] using hbase
  have hlaw := (HasLaw.mk (by fun_prop) hmap_sn).fun_comp (hX₂V.hasLaw_prod hX₂ hV)
  have hfun : (fun ω ↦ (ρ * δ) * X₂ ω + √(1 - (ρ * δ) ^ 2) * latentGaussianVar ρ δ X₁ Z ω) =
      borrowerReturn ρ δ X₁ X₂ Z := by
    ext ω
    rw [borrowerReturn_eq_skewLoading_add_latentGaussianVar hρ.1 hβ_lt X₁ X₂ Z ω,
      skewLoading_apply]
  rwa [hfun] at hlaw

/-- Lebesgue-density integral representation of the marginal borrower return cumulative
distribution function:
$\mathbb{P}(Y_h^a \le x) = \int_{-\infty}^x 2 \Phi(\alpha_a y) \phi(y)\,dy$. -/
theorem cdf_borrowerReturn_eq_integral_pdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ρ δ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (-1 : ℝ) 1)
    {X₁ X₂ Z : Ω → ℝ} (hX₁ : HasLaw X₁ (gaussianReal 0 1) P)
    (hX₂ : HasLaw X₂ (TauCeti.Probability.foldedNormalMeasure 0 1) P)
    (hZ : HasLaw Z (gaussianReal 0 1) P) (hindep : iIndepFun ![X₁, X₂, Z] P) (x : ℝ) :
    P.real {ω | borrowerReturn ρ δ X₁ X₂ Z ω ≤ x} =
      ∫ y in Set.Iic x,
        2 * cdf (gaussianReal 0 1) (marginalSkewShape ρ δ * y) * gaussianPDFReal 0 1 y := by
  have hY := hasLaw_borrowerReturn hρ hδ hX₁ hX₂ hZ hindep
  set α := marginalSkewShape ρ δ
  rw [hY.measureReal_eq measurableSet_Iic, show {y : ℝ | y ≤ x} = Set.Iic x from rfl,
    Measure.real, TauCeti.Probability.skewNormalMeasure_apply 0 1 α (Set.Iic x),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun y _ ↦
      TauCeti.Probability.skewNormalPDFReal_nonneg 0 1 α y)]
  refine setIntegral_congr_fun measurableSet_Iic fun y _ ↦ ?_
  rw [TauCeti.Probability.skewNormalPDFReal_of_pos zero_lt_one 0 α y]
  simp only [sub_zero, div_one]
  ring

/-- Standard Gaussian measure integral representation of the marginal borrower return cumulative
distribution function:
$\mathbb{P}(Y_h^a \le x) = 2 \int_{(-\infty, x]} \Phi(\alpha_a y)\,d\mathcal{N}(0, 1)(y)$. -/
theorem cdf_borrowerReturn_eq_two_mul_gaussian_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ρ δ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (-1 : ℝ) 1)
    {X₁ X₂ Z : Ω → ℝ} (hX₁ : HasLaw X₁ (gaussianReal 0 1) P)
    (hX₂ : HasLaw X₂ (TauCeti.Probability.foldedNormalMeasure 0 1) P)
    (hZ : HasLaw Z (gaussianReal 0 1) P) (hindep : iIndepFun ![X₁, X₂, Z] P) (x : ℝ) :
    P.real {ω | borrowerReturn ρ δ X₁ X₂ Z ω ≤ x} =
      2 * ∫ y in Set.Iic x,
        cdf (gaussianReal 0 1) (marginalSkewShape ρ δ * y) ∂(gaussianReal 0 1) := by
  rw [cdf_borrowerReturn_eq_integral_pdf hρ hδ hX₁ hX₂ hZ hindep x]
  set α := marginalSkewShape ρ δ
  have hind : ∫ y in Set.Iic x, cdf (gaussianReal 0 1) (α * y) ∂(gaussianReal 0 1) =
      ∫ y in Set.Iic x, cdf (gaussianReal 0 1) (α * y) * gaussianPDFReal 0 1 y := by
    rw [← integral_indicator measurableSet_Iic,
      integral_gaussianReal_eq_integral_smul (E := ℝ) one_ne_zero,
      ← integral_indicator measurableSet_Iic]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Set.Iic x <;> simp [hy, mul_comm]
  rw [hind, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Iic fun y _ ↦ by ring

/-- At the quantile threshold `defaultThreshold ρ δ p`, the default probability of a borrower
return equals `p` for every interior probability level `p ∈ Set.Ioo 0 1`. -/
theorem prob_borrowerReturn_le_defaultThreshold {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ρ δ p : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (-1 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {X₁ X₂ Z : Ω → ℝ}
    (hX₁ : HasLaw X₁ (gaussianReal 0 1) P)
    (hX₂ : HasLaw X₂ (TauCeti.Probability.foldedNormalMeasure 0 1) P)
    (hZ : HasLaw Z (gaussianReal 0 1) P) (hindep : iIndepFun ![X₁, X₂, Z] P) :
    P.real {ω | borrowerReturn ρ δ X₁ X₂ Z ω ≤ defaultThreshold ρ δ p} = p := by
  set μ := TauCeti.Probability.skewNormalMeasure 0 1 (marginalSkewShape ρ δ)
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_skewNormalMeasure zero_lt_one 0 _
  have hY := hasLaw_borrowerReturn hρ hδ hX₁ hX₂ hZ hindep
  rw [hY.measureReal_eq measurableSet_Iic,
    show {y : ℝ | y ≤ defaultThreshold ρ δ p} = Set.Iic (defaultThreshold ρ δ p) from rfl,
    ← cdf_eq_real, defaultThreshold_def]
  exact Measure.cdf_quantile μ
    (TauCeti.Probability.continuous_cdf_skewNormalMeasure zero_lt_one 0 _) hp.1 hp.2

/-- For an interior probability level `p ∈ Set.Ioo 0 1`, a threshold `K` yields borrower default
probability `p` if and only if `K = defaultThreshold ρ δ p`. -/
theorem prob_borrowerReturn_le_eq_iff_eq_defaultThreshold {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ρ δ p K : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ioo (-1 : ℝ) 1) (hp : p ∈ Set.Ioo (0 : ℝ) 1) {X₁ X₂ Z : Ω → ℝ}
    (hX₁ : HasLaw X₁ (gaussianReal 0 1) P)
    (hX₂ : HasLaw X₂ (TauCeti.Probability.foldedNormalMeasure 0 1) P)
    (hZ : HasLaw Z (gaussianReal 0 1) P) (hindep : iIndepFun ![X₁, X₂, Z] P) :
    P.real {ω | borrowerReturn ρ δ X₁ X₂ Z ω ≤ K} = p ↔ K = defaultThreshold ρ δ p := by
  set μ := TauCeti.Probability.skewNormalMeasure 0 1 (marginalSkewShape ρ δ)
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_skewNormalMeasure zero_lt_one 0 _
  have hY := hasLaw_borrowerReturn hρ hδ hX₁ hX₂ hZ hindep
  have hcal : cdf μ (defaultThreshold ρ δ p) = p := by
    rw [defaultThreshold_def]
    exact Measure.cdf_quantile μ
      (TauCeti.Probability.continuous_cdf_skewNormalMeasure zero_lt_one 0 _) hp.1 hp.2
  conv_lhs =>
    rw [hY.measureReal_eq measurableSet_Iic, show {y : ℝ | y ≤ K} = Set.Iic K from rfl,
      ← cdf_eq_real, ← hcal]
  exact (TauCeti.Probability.strictMono_cdf_skewNormalMeasure zero_lt_one 0 _).injective.eq_iff

/-! ### Canonical Infinite-Product Probability Space Simultaneous Realization -/

/-- Countable product sample space carrying two common systematic coordinates and two infinite
sequences of brown and green idiosyncratic shock coordinates. -/
abbrev canonicalSampleSpace : Type := ((Unit ⊕ Unit) ⊕ (ℕ ⊕ ℕ)) → ℝ

/-- Infinite product of standard Gaussian measures on `canonicalSampleSpace`. -/
noncomputable def canonicalMeasure : Measure canonicalSampleSpace :=
  Measure.infinitePi fun _ : (Unit ⊕ Unit) ⊕ (ℕ ⊕ ℕ) ↦ gaussianReal 0 1

theorem canonicalMeasure_def :
    canonicalMeasure = Measure.infinitePi fun _ : (Unit ⊕ Unit) ⊕ (ℕ ⊕ ℕ) ↦ gaussianReal 0 1 := by
  rfl

/-- `canonicalMeasure` is a probability measure on `canonicalSampleSpace`. -/
instance instIsProbabilityMeasureCanonicalMeasure : IsProbabilityMeasure canonicalMeasure := by
  rw [canonicalMeasure_def]; infer_instance

/-- First common Gaussian systematic risk factor $X_1$ on `canonicalSampleSpace`. -/
def canonicalX₁ (ω : canonicalSampleSpace) : ℝ := ω (Sum.inl (Sum.inl ()))

theorem canonicalX₁_def :
    canonicalX₁ = fun ω : canonicalSampleSpace ↦ ω (Sum.inl (Sum.inl ())) := by rfl

@[simp] theorem canonicalX₁_apply (ω : canonicalSampleSpace) :
    canonicalX₁ ω = ω (Sum.inl (Sum.inl ())) := by rfl

/-- Underlying Gaussian factor $W$ generating the half-normal shock $X_2 = |W|$ on
`canonicalSampleSpace`. -/
def canonicalW (ω : canonicalSampleSpace) : ℝ := ω (Sum.inl (Sum.inr ()))

theorem canonicalW_def :
    canonicalW = fun ω : canonicalSampleSpace ↦ ω (Sum.inl (Sum.inr ())) := by rfl

@[simp] theorem canonicalW_apply (ω : canonicalSampleSpace) :
    canonicalW ω = ω (Sum.inl (Sum.inr ())) := by rfl

/-- Half-normal common systematic risk factor $X_2 = |W|$ on `canonicalSampleSpace`. -/
def canonicalX₂ (ω : canonicalSampleSpace) : ℝ := |canonicalW ω|

theorem canonicalX₂_def : canonicalX₂ = fun ω : canonicalSampleSpace ↦ |canonicalW ω| := by rfl

@[simp] theorem canonicalX₂_apply (ω : canonicalSampleSpace) :
    canonicalX₂ ω = |ω (Sum.inl (Sum.inr ()))| := by rfl

/-- Sequence of brown-segment idiosyncratic Gaussian shocks on `canonicalSampleSpace`. -/
def canonicalZb (i : ℕ) (ω : canonicalSampleSpace) : ℝ := ω (Sum.inr (Sum.inl i))

theorem canonicalZb_def (i : ℕ) :
    canonicalZb i = fun ω : canonicalSampleSpace ↦ ω (Sum.inr (Sum.inl i)) := by rfl

@[simp] theorem canonicalZb_apply (i : ℕ) (ω : canonicalSampleSpace) :
    canonicalZb i ω = ω (Sum.inr (Sum.inl i)) := by rfl

/-- Sequence of green-segment idiosyncratic Gaussian shocks on `canonicalSampleSpace`. -/
def canonicalZg (j : ℕ) (ω : canonicalSampleSpace) : ℝ := ω (Sum.inr (Sum.inr j))

theorem canonicalZg_def (j : ℕ) :
    canonicalZg j = fun ω : canonicalSampleSpace ↦ ω (Sum.inr (Sum.inr j)) := by rfl

@[simp] theorem canonicalZg_apply (j : ℕ) (ω : canonicalSampleSpace) :
    canonicalZg j ω = ω (Sum.inr (Sum.inr j)) := by rfl

private theorem hasLaw_canonical_eval (idx : (Unit ⊕ Unit) ⊕ (ℕ ⊕ ℕ)) :
    HasLaw (fun ω : canonicalSampleSpace ↦ ω idx) (gaussianReal 0 1) canonicalMeasure :=
  ⟨(measurable_pi_apply idx).aemeasurable,
    by rw [canonicalMeasure_def, Measure.infinitePi_map_eval]⟩

/-- `canonicalX₁` has standard Gaussian law under `canonicalMeasure`. -/
theorem hasLaw_canonicalX₁ : HasLaw canonicalX₁ (gaussianReal 0 1) canonicalMeasure :=
  hasLaw_canonical_eval (Sum.inl (Sum.inl ()))

/-- `canonicalW` has standard Gaussian law under `canonicalMeasure`. -/
theorem hasLaw_canonicalW : HasLaw canonicalW (gaussianReal 0 1) canonicalMeasure :=
  hasLaw_canonical_eval (Sum.inl (Sum.inr ()))

/-- `canonicalX₂` has standard half-normal (`foldedNormalMeasure 0 1`) law under
`canonicalMeasure`. -/
theorem hasLaw_canonicalX₂ :
    HasLaw canonicalX₂ (TauCeti.Probability.foldedNormalMeasure 0 1) canonicalMeasure := by
  have hfn_eq : TauCeti.Probability.foldedNormalMeasure 0 1 = (gaussianReal 0 1).map (|·|) := by
    simpa using TauCeti.Probability.foldedNormalMeasure_of_scale_pos (m := 0) zero_lt_one
  exact (HasLaw.mk continuous_abs.measurable.aemeasurable hfn_eq.symm).fun_comp hasLaw_canonicalW

/-- Every brown idiosyncratic shock `canonicalZb i` has standard Gaussian law under
`canonicalMeasure`. -/
theorem hasLaw_canonicalZb (i : ℕ) : HasLaw (canonicalZb i) (gaussianReal 0 1) canonicalMeasure :=
  hasLaw_canonical_eval (Sum.inr (Sum.inl i))

/-- Every green idiosyncratic shock `canonicalZg j` has standard Gaussian law under
`canonicalMeasure`. -/
theorem hasLaw_canonicalZg (j : ℕ) : HasLaw (canonicalZg j) (gaussianReal 0 1) canonicalMeasure :=
  hasLaw_canonical_eval (Sum.inr (Sum.inr j))

/-- Full mutual independence of `(canonicalX₁, canonicalX₂, canonicalZb, canonicalZg)` across all
countably many coordinates on `(canonicalSampleSpace, canonicalMeasure)`. -/
theorem iIndepFun_canonical :
    iIndepFun (Sum.elim (Sum.elim (fun _ : Unit ↦ canonicalX₁) (fun _ : Unit ↦ canonicalX₂))
      (Sum.elim canonicalZb canonicalZg)) canonicalMeasure := by
  let g : ((Unit ⊕ Unit) ⊕ (ℕ ⊕ ℕ)) → ℝ → ℝ :=
    Sum.elim (Sum.elim (fun _ ↦ id) (fun _ ↦ (|·|))) (fun _ ↦ id)
  have hg : ∀ idx, Measurable (g idx) := by
    rintro ((⟨⟩ | ⟨⟩) | _); exacts [measurable_id, continuous_abs.measurable, measurable_id]
  rw [canonicalMeasure_def]
  have hind := iIndepFun_infinitePi
    (P := fun _ : (Unit ⊕ Unit) ⊕ (ℕ ⊕ ℕ) ↦ gaussianReal 0 1) hg
  convert hind using 1
  ext ((⟨⟩ | ⟨⟩) | (i | j)) ω <;> rfl

/-- Simultaneous mutual independence of `(canonicalX₁, canonicalX₂)` and the finite prefixes
`(fun i : Fin N_b ↦ canonicalZb i, fun j : Fin N_g ↦ canonicalZg j)` for every pair of segment
sizes `(N_b, N_g)`. -/
theorem iIndepFun_canonical_fin (N_b N_g : ℕ) :
    iIndepFun (Sum.elim (Sum.elim (fun _ : Unit ↦ canonicalX₁) (fun _ : Unit ↦ canonicalX₂))
      (Sum.elim (fun i : Fin N_b ↦ canonicalZb i) (fun j : Fin N_g ↦ canonicalZg j)))
      canonicalMeasure := by
  let emb : ((Unit ⊕ Unit) ⊕ (Fin N_b ⊕ Fin N_g)) → ((Unit ⊕ Unit) ⊕ (ℕ ⊕ ℕ)) :=
    Sum.map id (Sum.map Fin.val Fin.val)
  have hemb : Function.Injective emb :=
    Function.Injective.sumMap Function.injective_id
      (Function.Injective.sumMap Fin.val_injective Fin.val_injective)
  convert iIndepFun_canonical.precomp hemb using 1
  ext ((⟨⟩ | ⟨⟩) | (i | j)) ω <;> rfl

private theorem iIndepFun_canonical_triple (q : ℕ ⊕ ℕ) :
    iIndepFun ![canonicalX₁, canonicalX₂, Sum.elim canonicalZb canonicalZg q]
      canonicalMeasure := by
  let emb : Fin 3 → (Unit ⊕ Unit) ⊕ (ℕ ⊕ ℕ) :=
    ![Sum.inl (Sum.inl ()), Sum.inl (Sum.inr ()), Sum.inr q]
  have hemb : Function.Injective emb := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [emb] at hab ⊢
  convert iIndepFun_canonical.precomp hemb using 1
  ext k ω; fin_cases k <;> rfl

/-- On the single probability space `(canonicalSampleSpace, canonicalMeasure)`, every portfolio
size pair `(N_b, N_g)` simultaneously realizes the joint multivariate skew-normal return law, the
univariate skew-normal marginal laws, and the calibrated segment default probabilities `p_b` and
`p_g`. -/
theorem canonical_greenBrown_model_inhabited {ρ_b ρ_g δ_b δ_g p_b p_g : ℝ}
    (hρb : ρ_b ∈ Set.Ico (0 : ℝ) 1) (hρg : ρ_g ∈ Set.Ico (0 : ℝ) 1)
    (hδb : δ_b ∈ Set.Ioo (-1 : ℝ) 1) (hδg : δ_g ∈ Set.Ioo (-1 : ℝ) 1)
    (hpb : p_b ∈ Set.Ioo (0 : ℝ) 1) (hpg : p_g ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ N_b N_g : ℕ,
      HasLaw
        (greenBrownReturnVec ρ_b ρ_g δ_b δ_g canonicalX₁ canonicalX₂
          (fun i : Fin N_b ↦ canonicalZb i) (fun j : Fin N_g ↦ canonicalZg j))
        (ProbabilityTheory.multivariateSkewNormalMeasure 0
          (totalCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g)
          (jointSkewShape N_b N_g ρ_b ρ_g δ_b δ_g))
        canonicalMeasure) ∧
    (∀ i : ℕ,
      HasLaw (borrowerReturn ρ_b δ_b canonicalX₁ canonicalX₂ (canonicalZb i))
        (TauCeti.Probability.skewNormalMeasure 0 1 (marginalSkewShape ρ_b δ_b))
        canonicalMeasure ∧
      canonicalMeasure.real (defaultEvent (defaultThreshold ρ_b δ_b p_b)
        (borrowerReturn ρ_b δ_b canonicalX₁ canonicalX₂ (canonicalZb i))) = p_b) ∧
    (∀ j : ℕ,
      HasLaw (borrowerReturn ρ_g δ_g canonicalX₁ canonicalX₂ (canonicalZg j))
        (TauCeti.Probability.skewNormalMeasure 0 1 (marginalSkewShape ρ_g δ_g))
        canonicalMeasure ∧
      canonicalMeasure.real (defaultEvent (defaultThreshold ρ_g δ_g p_g)
        (borrowerReturn ρ_g δ_g canonicalX₁ canonicalX₂ (canonicalZg j))) = p_g) := by
  refine ⟨fun N_b N_g ↦ hasLaw_greenBrownReturnVec hρb hρg hδb hδg hasLaw_canonicalX₁
    hasLaw_canonicalX₂ (fun i ↦ hasLaw_canonicalZb i) (fun j ↦ hasLaw_canonicalZg j)
    (iIndepFun_canonical_fin N_b N_g), fun i ↦ ?_, fun j ↦ ?_⟩
  · have hind := iIndepFun_canonical_triple (Sum.inl i)
    refine ⟨hasLaw_borrowerReturn hρb hδb hasLaw_canonicalX₁ hasLaw_canonicalX₂
      (hasLaw_canonicalZb i) hind, ?_⟩
    rw [defaultEvent_def]
    exact prob_borrowerReturn_le_defaultThreshold hρb hδb hpb hasLaw_canonicalX₁
      hasLaw_canonicalX₂ (hasLaw_canonicalZb i) hind
  · have hind := iIndepFun_canonical_triple (Sum.inr j)
    refine ⟨hasLaw_borrowerReturn hρg hδg hasLaw_canonicalX₁ hasLaw_canonicalX₂
      (hasLaw_canonicalZg j) hind, ?_⟩
    rw [defaultEvent_def]
    exact prob_borrowerReturn_le_defaultThreshold hρg hδg hpg hasLaw_canonicalX₁
      hasLaw_canonicalX₂ (hasLaw_canonicalZg j) hind

end Papers.arxiv_2506_12510
