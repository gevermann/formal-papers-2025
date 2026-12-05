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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Probability.Distributions.SkewNormal.Basic

/-!
# Core Vasicek and Green–Brown Portfolio Definitions

This module defines the credit-portfolio carriers, return processes, covariance and skewness
arrays, asymptotic loss curves, limiting loss densities, and power-law exposure weights for a
credit portfolio partitioned into brown and green loan segments under a two-factor skew-normal
return specification.

## Main declarations

* `Papers.arxiv_2506_12510.vasicekReturn`, `Papers.arxiv_2506_12510.vasicekReturnVec`,
  `Papers.arxiv_2506_12510.vasicekCovMatrix`: classical single-factor Vasicek borrower returns
  and equicorrelation covariance matrix.
* `Papers.arxiv_2506_12510.defaultEvent`, `Papers.arxiv_2506_12510.portfolioLossWithRecovery`,
  `Papers.arxiv_2506_12510.singlePortfolioLoss`: Merton structural default events and finite
  portfolio loss with and without recovery.
* `Papers.arxiv_2506_12510.segmentExposure`, `Papers.arxiv_2506_12510.greenBrownLoss`,
  `Papers.arxiv_2506_12510.herfindahlIndex`: per-segment total exposure, two-segment portfolio
  loss, and Herfindahl–Hirschman concentration index.
* `Papers.arxiv_2506_12510.borrowerReturn`, `Papers.arxiv_2506_12510.greenBrownReturnVec`,
  `Papers.arxiv_2506_12510.skewLoading`, `Papers.arxiv_2506_12510.marginalSkewShape`,
  `Papers.arxiv_2506_12510.factorSkewShape`, `Papers.arxiv_2506_12510.defaultThreshold`:
  two-factor skew-normal borrower returns, skewness parameters, and quantile default thresholds.
* `Papers.arxiv_2506_12510.skewVec`, `Papers.arxiv_2506_12510.scaleDiagMatrix`,
  `Papers.arxiv_2506_12510.latentGaussianVar`, `Papers.arxiv_2506_12510.latentGaussianVec`,
  `Papers.arxiv_2506_12510.latentCorrMatrix`, `Papers.arxiv_2506_12510.totalCorrMatrix`,
  `Papers.arxiv_2506_12510.jointSkewShape`: block vectors and matrices governing the joint
  multivariate skew-normal return law.
* `Papers.arxiv_2506_12510.systematicFactor`, `Papers.arxiv_2506_12510.condDefaultThreshold`,
  `Papers.arxiv_2506_12510.condLossCurve`, `Papers.arxiv_2506_12510.mixedLimitLoss`,
  `Papers.arxiv_2506_12510.commonLimitCurve`, `Papers.arxiv_2506_12510.commonLimitInv`,
  `Papers.arxiv_2506_12510.mixedLimitDensity`, `Papers.arxiv_2506_12510.homogLimitInv`,
  `Papers.arxiv_2506_12510.homogLimitDensity`: asymptotic portfolio loss random variables and
  semi-analytical / closed-form limiting loss densities.
* `Papers.arxiv_2506_12510.powerLawNorm`, `Papers.arxiv_2506_12510.powerLawExposure`,
  `Papers.arxiv_2506_12510.powerLawHHI`: power-law exposure weights and concentration index.

## Source correspondence

* `arXiv:2506.12510v1` (`green_skewVas_LHP_v1_GEN_2025.tex`),
  Section 2 (lines 222–436, labels `basic`, `gaussian1`, `loss`, `g_b_Loss`, `skew-gaussian`,
  `snorm_cdf`, `asymp1`, `asymp2`, `dens`, `asympSN`) and Appendix 1 (lines 768–804, labels
  `skew-normal`, `conv`).

## Formalization Notes

* In `arXiv:2506.12510v1`, labels `skew-gaussian` (line 273) and `skew-normal` (line 772) print
  the covariance matrix as $\mathbf{b}\mathbf{b}' + \mathbf{D}\boldsymbol{\Sigma}$ (omitting the
  right factor $\mathbf{D}$) and the shape vector with $\boldsymbol{\Sigma}^{-1}$ in place of
  $\boldsymbol{\Omega}^{-1}$ where
  $\boldsymbol{\Omega} = \mathbf{b}\mathbf{b}' + \mathbf{D}\boldsymbol{\Sigma}\mathbf{D}$. The
  definitions `totalCorrMatrix` and `jointSkewShape` formalize the true covariance matrix
  $\mathbf{b}\mathbf{b}' + \mathbf{D}\boldsymbol{\Sigma}\mathbf{D}$ and shape vector
  $\boldsymbol{\Omega}^{-1}\mathbf{b} / \sqrt{1 - \mathbf{b}'\boldsymbol{\Omega}^{-1}\mathbf{b}}$
  implied by the convolution decomposition `conv` (line 798).
-/

public section

namespace Papers.arxiv_2506_12510

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace

/-! ### Classical Vasicek One-Factor Model -/

/-- Logarithmic borrower return $\rho X(\omega) + \sqrt{1 - \rho^2} Z(\omega)$ in the classical
single-factor Vasicek credit model. -/
noncomputable def vasicekReturn {Ω : Type*} (ρ : ℝ) (X Z : Ω → ℝ) (ω : Ω) : ℝ :=
  ρ * X ω + √(1 - ρ ^ 2) * Z ω

theorem vasicekReturn_def {Ω : Type*} (ρ : ℝ) (X Z : Ω → ℝ) :
    vasicekReturn ρ X Z = fun ω ↦ ρ * X ω + √(1 - ρ ^ 2) * Z ω := by rfl

@[simp, grind =]
theorem vasicekReturn_apply {Ω : Type*} (ρ : ℝ) (X Z : Ω → ℝ) (ω : Ω) :
    vasicekReturn ρ X Z ω = ρ * X ω + √(1 - ρ ^ 2) * Z ω := by rfl

/-- Joint Euclidean return vector of $N$ borrowers in the single-factor Vasicek model. -/
noncomputable def vasicekReturnVec {Ω : Type*} {N : ℕ} (ρ : ℝ) (X : Ω → ℝ)
    (Z : Fin N → Ω → ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun h ↦ vasicekReturn ρ X (Z h) ω

theorem vasicekReturnVec_def {Ω : Type*} {N : ℕ} (ρ : ℝ) (X : Ω → ℝ) (Z : Fin N → Ω → ℝ) :
    vasicekReturnVec ρ X Z = fun ω ↦ WithLp.toLp 2 fun h ↦ vasicekReturn ρ X (Z h) ω := by rfl

@[simp, grind =]
theorem vasicekReturnVec_apply {Ω : Type*} {N : ℕ} (ρ : ℝ) (X : Ω → ℝ) (Z : Fin N → Ω → ℝ)
    (ω : Ω) (h : Fin N) :
    vasicekReturnVec ρ X Z ω h = ρ * X ω + √(1 - ρ ^ 2) * Z h ω := by rfl

/-- Equicorrelation $N \times N$ covariance matrix with unit diagonal and off-diagonal
$\rho^2$. -/
noncomputable def vasicekCovMatrix (N : ℕ) (ρ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else ρ ^ 2

theorem vasicekCovMatrix_def (N : ℕ) (ρ : ℝ) :
    vasicekCovMatrix N ρ = Matrix.of fun i j ↦ if i = j then 1 else ρ ^ 2 := by rfl

@[simp, grind =]
theorem vasicekCovMatrix_apply_same (N : ℕ) (ρ : ℝ) (i : Fin N) :
    vasicekCovMatrix N ρ i i = 1 := by simp [vasicekCovMatrix]

@[simp, grind =]
theorem vasicekCovMatrix_apply_ne {N : ℕ} (ρ : ℝ) {i j : Fin N} (hij : i ≠ j) :
    vasicekCovMatrix N ρ i j = ρ ^ 2 := by simp [vasicekCovMatrix, hij]

/-- The single-factor Vasicek covariance matrix is symmetric. -/
@[simp]
theorem isSymm_vasicekCovMatrix (N : ℕ) (ρ : ℝ) : (vasicekCovMatrix N ρ).IsSymm := by
  ext i j; simp [vasicekCovMatrix, eq_comm]

/-- Merton structural default event $\{\omega \mid Y(\omega) \le K\}$. -/
def defaultEvent {Ω : Type*} (K : ℝ) (Y : Ω → ℝ) : Set Ω :=
  {ω | Y ω ≤ K}

theorem defaultEvent_def {Ω : Type*} (K : ℝ) (Y : Ω → ℝ) :
    defaultEvent K Y = {ω | Y ω ≤ K} := by rfl

@[simp, grind =]
theorem mem_defaultEvent_iff {Ω : Type*} {K : ℝ} {Y : Ω → ℝ} {ω : Ω} :
    ω ∈ defaultEvent K Y ↔ Y ω ≤ K := by rfl

/-- The structural default event is measurable whenever the borrower return is measurable. -/
theorem measurableSet_defaultEvent {Ω : Type*} [MeasurableSpace Ω] (K : ℝ) {Y : Ω → ℝ}
    (hY : Measurable Y) : MeasurableSet (defaultEvent K Y) := by
  exact hY measurableSet_Iic

/-- Relative credit portfolio loss $\sum_{i=1}^N u_i (1 - R_i) \mathbf{1}_{\{Y_i \le K_i\}}$
incorporating borrower-specific recovery rates $R_i$. -/
noncomputable def portfolioLossWithRecovery {Ω : Type*} {N : ℕ} (u R K : Fin N → ℝ)
    (Y : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin N, u i * (1 - R i) * (defaultEvent (K i) (Y i)).indicator 1 ω

theorem portfolioLossWithRecovery_def {Ω : Type*} {N : ℕ} (u R K : Fin N → ℝ)
    (Y : Fin N → Ω → ℝ) :
    portfolioLossWithRecovery u R K Y =
      fun ω ↦ ∑ i : Fin N, u i * (1 - R i) * (defaultEvent (K i) (Y i)).indicator 1 ω := by rfl

@[simp, grind =]
theorem portfolioLossWithRecovery_apply {Ω : Type*} {N : ℕ} (u R K : Fin N → ℝ)
    (Y : Fin N → Ω → ℝ) (ω : Ω) :
    portfolioLossWithRecovery u R K Y ω =
      ∑ i : Fin N, u i * (1 - R i) * (defaultEvent (K i) (Y i)).indicator 1 ω := by rfl

/-- Zero-recovery credit portfolio loss $\sum_{i=1}^N u_i \mathbf{1}_{\{Y_i \le K_i\}}$. -/
noncomputable def singlePortfolioLoss {Ω : Type*} {N : ℕ} (u K : Fin N → ℝ)
    (Y : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin N, u i * (defaultEvent (K i) (Y i)).indicator 1 ω

theorem singlePortfolioLoss_def {Ω : Type*} {N : ℕ} (u K : Fin N → ℝ) (Y : Fin N → Ω → ℝ) :
    singlePortfolioLoss u K Y =
      fun ω ↦ ∑ i : Fin N, u i * (defaultEvent (K i) (Y i)).indicator 1 ω := by rfl

@[simp, grind =]
theorem singlePortfolioLoss_apply {Ω : Type*} {N : ℕ} (u K : Fin N → ℝ)
    (Y : Fin N → Ω → ℝ) (ω : Ω) :
    singlePortfolioLoss u K Y ω =
      ∑ i : Fin N, u i * (defaultEvent (K i) (Y i)).indicator 1 ω := by rfl

/-- Portfolio loss with identically zero recovery rates reduces to `singlePortfolioLoss`. -/
@[simp]
theorem portfolioLossWithRecovery_zero {Ω : Type*} {N : ℕ} (u K : Fin N → ℝ)
    (Y : Fin N → Ω → ℝ) :
    portfolioLossWithRecovery u 0 K Y = singlePortfolioLoss u K Y := by
  ext ω; simp

/-! ### Two-Class Green–Brown Partition and Herfindahl–Hirschman Index -/

/-- Total exposure share $\omega_a = \sum_{i=1}^N u_i$ of a loan segment. -/
def segmentExposure {N : ℕ} (u : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, u i

@[grind =]
theorem segmentExposure_def {N : ℕ} (u : Fin N → ℝ) :
    segmentExposure u = ∑ i : Fin N, u i := by rfl

/-- Uniform exposure weights $\omega_a / N$ over $N > 0$ obligors sum to $\omega_a$. -/
@[simp]
theorem segmentExposure_const {N : ℕ} (hN : 0 < N) (ω_a : ℝ) :
    segmentExposure (fun _ : Fin N ↦ ω_a / (N : ℝ)) = ω_a := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [segmentExposure, mul_div_cancel₀ _ hN0]

/-- Total portfolio loss $\sum_{i=1}^{N_b} u_i^b \mathbf{1}_{D_i^b} +
\sum_{j=1}^{N_g} u_j^g \mathbf{1}_{D_j^g}$ across brown and green loan segments. -/
noncomputable def greenBrownLoss {Ω : Type*} {N_b N_g : ℕ} (u_b : Fin N_b → ℝ)
    (u_g : Fin N_g → ℝ) (D_b : Fin N_b → Set Ω) (D_g : Fin N_g → Set Ω) (ω : Ω) : ℝ :=
  (∑ i : Fin N_b, u_b i * (D_b i).indicator 1 ω) +
    ∑ j : Fin N_g, u_g j * (D_g j).indicator 1 ω

theorem greenBrownLoss_def {Ω : Type*} {N_b N_g : ℕ} (u_b : Fin N_b → ℝ) (u_g : Fin N_g → ℝ)
    (D_b : Fin N_b → Set Ω) (D_g : Fin N_g → Set Ω) :
    greenBrownLoss u_b u_g D_b D_g =
      fun ω ↦ (∑ i : Fin N_b, u_b i * (D_b i).indicator 1 ω) +
        ∑ j : Fin N_g, u_g j * (D_g j).indicator 1 ω := by rfl

@[simp, grind =]
theorem greenBrownLoss_apply {Ω : Type*} {N_b N_g : ℕ} (u_b : Fin N_b → ℝ) (u_g : Fin N_g → ℝ)
    (D_b : Fin N_b → Set Ω) (D_g : Fin N_g → Set Ω) (ω : Ω) :
    greenBrownLoss u_b u_g D_b D_g ω =
      (∑ i : Fin N_b, u_b i * (D_b i).indicator 1 ω) +
        ∑ j : Fin N_g, u_g j * (D_g j).indicator 1 ω := by rfl

/-- Reindexing the partitioned brown and green losses as a single sum over `Fin N_b ⊕ Fin N_g`. -/
theorem greenBrownLoss_eq_sum_sum {Ω : Type*} {N_b N_g : ℕ} (u_b : Fin N_b → ℝ)
    (u_g : Fin N_g → ℝ) (D_b : Fin N_b → Set Ω) (D_g : Fin N_g → Set Ω) (ω : Ω) :
    greenBrownLoss u_b u_g D_b D_g ω =
      ∑ p : Fin N_b ⊕ Fin N_g, Sum.elim u_b u_g p * (Sum.elim D_b D_g p).indicator 1 ω := by
  simp [Fintype.sum_sum_type]

/-- Herfindahl–Hirschman concentration index $\mathrm{HHI}_N(\mathbf{u}) = \sum_{i=1}^N u_i^2$. -/
def herfindahlIndex {N : ℕ} (u : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (u i) ^ 2

@[grind =]
theorem herfindahlIndex_def {N : ℕ} (u : Fin N → ℝ) :
    herfindahlIndex u = ∑ i : Fin N, (u i) ^ 2 := by rfl

/-- The Herfindahl–Hirschman concentration index is nonnegative. -/
theorem herfindahlIndex_nonneg {N : ℕ} (u : Fin N → ℝ) : 0 ≤ herfindahlIndex u := by
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i)

/-- The Herfindahl–Hirschman index of concatenated brown and green exposure vectors splits as the
sum of the per-segment indices. -/
@[simp]
theorem herfindahlIndex_sum_elim {N_b N_g : ℕ} (u_b : Fin N_b → ℝ) (u_g : Fin N_g → ℝ) :
    herfindahlIndex (Sum.elim u_b u_g ∘ finSumFinEquiv.symm) =
      herfindahlIndex u_b + herfindahlIndex u_g := by
  rw [herfindahlIndex_def, ← finSumFinEquiv.sum_comp]
  simp [herfindahlIndex_def, Fintype.sum_sum_type]

/-- Sum of squared exposures over `Fin N_b ⊕ Fin N_g` equals the sum of per-segment indices. -/
theorem sum_sq_sum_elim {N_b N_g : ℕ} (u_b : Fin N_b → ℝ) (u_g : Fin N_g → ℝ) :
    (∑ p : Fin N_b ⊕ Fin N_g, (Sum.elim u_b u_g p) ^ 2) =
      herfindahlIndex u_b + herfindahlIndex u_g := by
  simp [herfindahlIndex_def, Fintype.sum_sum_type]

/-- Uniform segment exposure weights $\omega_a / N$ over $N > 0$ obligors have
Herfindahl–Hirschman index $\omega_a^2 / N$. -/
@[simp]
theorem herfindahlIndex_const {N : ℕ} (hN : 0 < N) (ω_a : ℝ) :
    herfindahlIndex (fun _ : Fin N ↦ ω_a / (N : ℝ)) = ω_a ^ 2 / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [herfindahlIndex_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-! ### Two-Factor Skew-Normal Return Model and Joint Covariance Structure -/

/-- Two-factor logarithmic borrower return
$\rho \sqrt{1 - \delta^2} X_1(\omega) + \rho \delta X_2(\omega) + \sqrt{1 - \rho^2} Z(\omega)$. -/
noncomputable def borrowerReturn {Ω : Type*} (ρ δ : ℝ) (X₁ X₂ Z : Ω → ℝ) (ω : Ω) : ℝ :=
  ρ * √(1 - δ ^ 2) * X₁ ω + ρ * δ * X₂ ω + √(1 - ρ ^ 2) * Z ω

theorem borrowerReturn_def {Ω : Type*} (ρ δ : ℝ) (X₁ X₂ Z : Ω → ℝ) :
    borrowerReturn ρ δ X₁ X₂ Z =
      fun ω ↦ ρ * √(1 - δ ^ 2) * X₁ ω + ρ * δ * X₂ ω + √(1 - ρ ^ 2) * Z ω := by rfl

@[simp, grind =]
theorem borrowerReturn_apply {Ω : Type*} (ρ δ : ℝ) (X₁ X₂ Z : Ω → ℝ) (ω : Ω) :
    borrowerReturn ρ δ X₁ X₂ Z ω =
      ρ * √(1 - δ ^ 2) * X₁ ω + ρ * δ * X₂ ω + √(1 - ρ ^ 2) * Z ω := by rfl

/-- Partitioned Euclidean return vector $\mathbf{Y}^{(N_b, N_g)}$ across $N_b$ brown and $N_g$
green borrowers. -/
noncomputable def greenBrownReturnVec {Ω : Type*} {N_b N_g : ℕ} (ρ_b ρ_g δ_b δ_g : ℝ)
    (X₁ X₂ : Ω → ℝ) (Z_b : Fin N_b → Ω → ℝ) (Z_g : Fin N_g → Ω → ℝ) (ω : Ω) :
    EuclideanSpace ℝ (Fin N_b ⊕ Fin N_g) :=
  WithLp.toLp 2 (Sum.elim (fun i ↦ borrowerReturn ρ_b δ_b X₁ X₂ (Z_b i) ω)
    (fun j ↦ borrowerReturn ρ_g δ_g X₁ X₂ (Z_g j) ω))

theorem greenBrownReturnVec_def {Ω : Type*} {N_b N_g : ℕ} (ρ_b ρ_g δ_b δ_g : ℝ)
    (X₁ X₂ : Ω → ℝ) (Z_b : Fin N_b → Ω → ℝ) (Z_g : Fin N_g → Ω → ℝ) :
    greenBrownReturnVec ρ_b ρ_g δ_b δ_g X₁ X₂ Z_b Z_g =
      fun ω ↦ WithLp.toLp 2 (Sum.elim (fun i ↦ borrowerReturn ρ_b δ_b X₁ X₂ (Z_b i) ω)
        (fun j ↦ borrowerReturn ρ_g δ_g X₁ X₂ (Z_g j) ω)) := by rfl

@[simp, grind =]
theorem greenBrownReturnVec_apply_inl {Ω : Type*} {N_b N_g : ℕ} (ρ_b ρ_g δ_b δ_g : ℝ)
    (X₁ X₂ : Ω → ℝ) (Z_b : Fin N_b → Ω → ℝ) (Z_g : Fin N_g → Ω → ℝ) (ω : Ω) (i : Fin N_b) :
    greenBrownReturnVec ρ_b ρ_g δ_b δ_g X₁ X₂ Z_b Z_g ω (Sum.inl i) =
      ρ_b * √(1 - δ_b ^ 2) * X₁ ω + ρ_b * δ_b * X₂ ω + √(1 - ρ_b ^ 2) * Z_b i ω := by rfl

@[simp, grind =]
theorem greenBrownReturnVec_apply_inr {Ω : Type*} {N_b N_g : ℕ} (ρ_b ρ_g δ_b δ_g : ℝ)
    (X₁ X₂ : Ω → ℝ) (Z_b : Fin N_b → Ω → ℝ) (Z_g : Fin N_g → Ω → ℝ) (ω : Ω) (j : Fin N_g) :
    greenBrownReturnVec ρ_b ρ_g δ_b δ_g X₁ X₂ Z_b Z_g ω (Sum.inr j) =
      ρ_g * √(1 - δ_g ^ 2) * X₁ ω + ρ_g * δ_g * X₂ ω + √(1 - ρ_g ^ 2) * Z_g j ω := by rfl

/-- Half-normal factor loading $\beta_a = \rho_a \delta_a$ of borrower segment $a$. -/
noncomputable def skewLoading (ρ δ : ℝ) : ℝ := ρ * δ

theorem skewLoading_def : skewLoading = fun ρ δ ↦ ρ * δ := by rfl

@[simp, grind =]
theorem skewLoading_apply (ρ δ : ℝ) : skewLoading ρ δ = ρ * δ := by rfl

/-- Marginal skew-normal shape parameter
$\alpha_a = \rho_a \delta_a / \sqrt{1 - \rho_a^2 \delta_a^2}$. -/
noncomputable def marginalSkewShape (ρ δ : ℝ) : ℝ := ρ * δ / √(1 - ρ ^ 2 * δ ^ 2)

theorem marginalSkewShape_def :
    marginalSkewShape = fun ρ δ ↦ ρ * δ / √(1 - ρ ^ 2 * δ ^ 2) := by rfl

@[simp, grind =]
theorem marginalSkewShape_apply (ρ δ : ℝ) :
    marginalSkewShape ρ δ = ρ * δ / √(1 - ρ ^ 2 * δ ^ 2) := by rfl

/-- Systematic factor skew-normal shape parameter
$\gamma_a = \delta_a / \sqrt{1 - \delta_a^2}$. -/
noncomputable def factorSkewShape (δ : ℝ) : ℝ := δ / √(1 - δ ^ 2)

theorem factorSkewShape_def : factorSkewShape = fun δ ↦ δ / √(1 - δ ^ 2) := by rfl

@[simp, grind =]
theorem factorSkewShape_apply (δ : ℝ) : factorSkewShape δ = δ / √(1 - δ ^ 2) := by rfl

/-- Implied default threshold $\hat{K}^{(a)} = F_{Y^a}^{-1}(\hat{p}^{(a)})$ from default
probability $p$ under the segment skew-normal return law. -/
noncomputable def defaultThreshold (ρ δ p : ℝ) : ℝ :=
  (TauCeti.Probability.skewNormalMeasure 0 1 (marginalSkewShape ρ δ)).quantile p

theorem defaultThreshold_def :
    defaultThreshold = fun ρ δ p ↦
      (TauCeti.Probability.skewNormalMeasure 0 1 (marginalSkewShape ρ δ)).quantile p := by rfl

@[simp, grind =]
theorem defaultThreshold_apply (ρ δ p : ℝ) :
    defaultThreshold ρ δ p =
      (TauCeti.Probability.skewNormalMeasure 0 1 (ρ * δ / √(1 - ρ ^ 2 * δ ^ 2))).quantile p := by
  rfl

/-- Block half-normal loading vector
$\mathbf{b} = (\beta_b \mathbf{1}^b, \beta_g \mathbf{1}^g)$. -/
noncomputable def skewVec (N_b N_g : ℕ) (ρ_b ρ_g δ_b δ_g : ℝ) :
    EuclideanSpace ℝ (Fin N_b ⊕ Fin N_g) :=
  WithLp.toLp 2 (Sum.elim (fun _ ↦ skewLoading ρ_b δ_b) (fun _ ↦ skewLoading ρ_g δ_g))

theorem skewVec_def (N_b N_g : ℕ) (ρ_b ρ_g δ_b δ_g : ℝ) :
    skewVec N_b N_g ρ_b ρ_g δ_b δ_g =
      WithLp.toLp 2 (Sum.elim (fun _ ↦ skewLoading ρ_b δ_b) (fun _ ↦ skewLoading ρ_g δ_g)) := by
  rfl

@[simp, grind =]
theorem skewVec_apply_inl (N_b N_g : ℕ) (ρ_b ρ_g δ_b δ_g : ℝ) (i : Fin N_b) :
    skewVec N_b N_g ρ_b ρ_g δ_b δ_g (Sum.inl i) = ρ_b * δ_b := by rfl

@[simp, grind =]
theorem skewVec_apply_inr (N_b N_g : ℕ) (ρ_b ρ_g δ_b δ_g : ℝ) (j : Fin N_g) :
    skewVec N_b N_g ρ_b ρ_g δ_b δ_g (Sum.inr j) = ρ_g * δ_g := by rfl

/-- Diagonal residual scale matrix
$\mathbf{D} = \mathrm{diag}(\sqrt{1 - \beta_b^2} \mathbf{1}^b,
\sqrt{1 - \beta_g^2} \mathbf{1}^g)$. -/
noncomputable def scaleDiagMatrix (N_b N_g : ℕ) (ρ_b ρ_g δ_b δ_g : ℝ) :
    Matrix (Fin N_b ⊕ Fin N_g) (Fin N_b ⊕ Fin N_g) ℝ :=
  Matrix.diagonal (Sum.elim (fun _ ↦ √(1 - (skewLoading ρ_b δ_b) ^ 2))
    (fun _ ↦ √(1 - (skewLoading ρ_g δ_g) ^ 2)))

theorem scaleDiagMatrix_def (N_b N_g : ℕ) (ρ_b ρ_g δ_b δ_g : ℝ) :
    scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g =
      Matrix.diagonal (Sum.elim (fun _ ↦ √(1 - (skewLoading ρ_b δ_b) ^ 2))
        (fun _ ↦ √(1 - (skewLoading ρ_g δ_g) ^ 2))) := by rfl

@[simp, grind =]
theorem scaleDiagMatrix_apply_inl_same (N_b N_g : ℕ) (ρ_b ρ_g δ_b δ_g : ℝ) (i : Fin N_b) :
    scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g (Sum.inl i) (Sum.inl i) = √(1 - (ρ_b * δ_b) ^ 2) := by
  simp [scaleDiagMatrix]

@[simp, grind =]
theorem scaleDiagMatrix_apply_inr_same (N_b N_g : ℕ) (ρ_b ρ_g δ_b δ_g : ℝ) (j : Fin N_g) :
    scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g (Sum.inr j) (Sum.inr j) = √(1 - (ρ_g * δ_g) ^ 2) := by
  simp [scaleDiagMatrix]

@[simp, grind =]
theorem scaleDiagMatrix_apply_ne {N_b N_g : ℕ} (ρ_b ρ_g δ_b δ_g : ℝ)
    {p q : Fin N_b ⊕ Fin N_g} (hpq : p ≠ q) :
    scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g p q = 0 := by
  exact Matrix.diagonal_apply_ne _ hpq

/-- The diagonal residual scale matrix $\mathbf{D}$ is symmetric. -/
@[simp]
theorem isSymm_scaleDiagMatrix (N_b N_g : ℕ) (ρ_b ρ_g δ_b δ_g : ℝ) :
    (scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g).IsSymm := by
  exact Matrix.isSymm_diagonal _

/-- Systematic Gaussian coefficient $\sqrt{(\rho^2 - \beta^2) / (1 - \beta^2)}$ of
$V_h^{(N_a)}$. -/
noncomputable def latentFactorCoeff (ρ δ : ℝ) : ℝ :=
  √((ρ ^ 2 - (skewLoading ρ δ) ^ 2) / (1 - (skewLoading ρ δ) ^ 2))

theorem latentFactorCoeff_def :
    latentFactorCoeff =
      fun ρ δ ↦ √((ρ ^ 2 - (skewLoading ρ δ) ^ 2) / (1 - (skewLoading ρ δ) ^ 2)) := by rfl

@[simp, grind =]
theorem latentFactorCoeff_apply (ρ δ : ℝ) :
    latentFactorCoeff ρ δ = √((ρ ^ 2 - (ρ * δ) ^ 2) / (1 - (ρ * δ) ^ 2)) := by rfl

/-- Idiosyncratic Gaussian coefficient $\sqrt{(1 - \rho^2) / (1 - \beta^2)}$ of $V_h^{(N_a)}$. -/
noncomputable def latentIdioCoeff (ρ δ : ℝ) : ℝ :=
  √((1 - ρ ^ 2) / (1 - (skewLoading ρ δ) ^ 2))

theorem latentIdioCoeff_def :
    latentIdioCoeff = fun ρ δ ↦ √((1 - ρ ^ 2) / (1 - (skewLoading ρ δ) ^ 2)) := by rfl

@[simp, grind =]
theorem latentIdioCoeff_apply (ρ δ : ℝ) :
    latentIdioCoeff ρ δ = √((1 - ρ ^ 2) / (1 - (ρ * δ) ^ 2)) := by rfl

/-- Standardized Gaussian component $V_h^{(N_a)}$ in the convolution decomposition. -/
noncomputable def latentGaussianVar {Ω : Type*} (ρ δ : ℝ) (X₁ Z : Ω → ℝ) (ω : Ω) : ℝ :=
  latentFactorCoeff ρ δ * X₁ ω + latentIdioCoeff ρ δ * Z ω

theorem latentGaussianVar_def {Ω : Type*} (ρ δ : ℝ) (X₁ Z : Ω → ℝ) :
    latentGaussianVar ρ δ X₁ Z =
      fun ω ↦ latentFactorCoeff ρ δ * X₁ ω + latentIdioCoeff ρ δ * Z ω := by rfl

@[simp, grind =]
theorem latentGaussianVar_apply {Ω : Type*} (ρ δ : ℝ) (X₁ Z : Ω → ℝ) (ω : Ω) :
    latentGaussianVar ρ δ X₁ Z ω =
      √((ρ ^ 2 - (ρ * δ) ^ 2) / (1 - (ρ * δ) ^ 2)) * X₁ ω +
        √((1 - ρ ^ 2) / (1 - (ρ * δ) ^ 2)) * Z ω := by rfl

/-- Partitioned latent Gaussian vector $\mathbf{V}^{(N)} = (\mathbf{V}^{(N_b)},
\mathbf{V}^{(N_g)})$. -/
noncomputable def latentGaussianVec {Ω : Type*} {N_b N_g : ℕ} (ρ_b ρ_g δ_b δ_g : ℝ)
    (X₁ : Ω → ℝ) (Z_b : Fin N_b → Ω → ℝ) (Z_g : Fin N_g → Ω → ℝ) (ω : Ω) :
    EuclideanSpace ℝ (Fin N_b ⊕ Fin N_g) :=
  WithLp.toLp 2 (Sum.elim (fun i ↦ latentGaussianVar ρ_b δ_b X₁ (Z_b i) ω)
    (fun j ↦ latentGaussianVar ρ_g δ_g X₁ (Z_g j) ω))

theorem latentGaussianVec_def {Ω : Type*} {N_b N_g : ℕ} (ρ_b ρ_g δ_b δ_g : ℝ)
    (X₁ : Ω → ℝ) (Z_b : Fin N_b → Ω → ℝ) (Z_g : Fin N_g → Ω → ℝ) :
    latentGaussianVec ρ_b ρ_g δ_b δ_g X₁ Z_b Z_g =
      fun ω ↦ WithLp.toLp 2 (Sum.elim (fun i ↦ latentGaussianVar ρ_b δ_b X₁ (Z_b i) ω)
        (fun j ↦ latentGaussianVar ρ_g δ_g X₁ (Z_g j) ω)) := by rfl

@[simp, grind =]
theorem latentGaussianVec_apply_inl {Ω : Type*} {N_b N_g : ℕ} (ρ_b ρ_g δ_b δ_g : ℝ)
    (X₁ : Ω → ℝ) (Z_b : Fin N_b → Ω → ℝ) (Z_g : Fin N_g → Ω → ℝ) (ω : Ω) (i : Fin N_b) :
    latentGaussianVec ρ_b ρ_g δ_b δ_g X₁ Z_b Z_g ω (Sum.inl i) =
      √((ρ_b ^ 2 - (ρ_b * δ_b) ^ 2) / (1 - (ρ_b * δ_b) ^ 2)) * X₁ ω +
        √((1 - ρ_b ^ 2) / (1 - (ρ_b * δ_b) ^ 2)) * Z_b i ω := by rfl

@[simp, grind =]
theorem latentGaussianVec_apply_inr {Ω : Type*} {N_b N_g : ℕ} (ρ_b ρ_g δ_b δ_g : ℝ)
    (X₁ : Ω → ℝ) (Z_b : Fin N_b → Ω → ℝ) (Z_g : Fin N_g → Ω → ℝ) (ω : Ω) (j : Fin N_g) :
    latentGaussianVec ρ_b ρ_g δ_b δ_g X₁ Z_b Z_g ω (Sum.inr j) =
      √((ρ_g ^ 2 - (ρ_g * δ_g) ^ 2) / (1 - (ρ_g * δ_g) ^ 2)) * X₁ ω +
        √((1 - ρ_g ^ 2) / (1 - (ρ_g * δ_g) ^ 2)) * Z_g j ω := by rfl

/-- Partitioned correlation matrix $\boldsymbol{\Sigma}$ of $\mathbf{V}^{(N)}$. -/
noncomputable def latentCorrMatrix (N_b N_g : ℕ) (ρ_b ρ_g δ_b δ_g : ℝ) :
    Matrix (Fin N_b ⊕ Fin N_g) (Fin N_b ⊕ Fin N_g) ℝ :=
  Matrix.of fun p q ↦
    match p, q with
    | Sum.inl i, Sum.inl j =>
        if i = j then 1
        else (ρ_b ^ 2 - (skewLoading ρ_b δ_b) ^ 2) / (1 - (skewLoading ρ_b δ_b) ^ 2)
    | Sum.inr i, Sum.inr j =>
        if i = j then 1
        else (ρ_g ^ 2 - (skewLoading ρ_g δ_g) ^ 2) / (1 - (skewLoading ρ_g δ_g) ^ 2)
    | Sum.inl _, Sum.inr _ => latentFactorCoeff ρ_b δ_b * latentFactorCoeff ρ_g δ_g
    | Sum.inr _, Sum.inl _ => latentFactorCoeff ρ_b δ_b * latentFactorCoeff ρ_g δ_g

theorem latentCorrMatrix_def (N_b N_g : ℕ) (ρ_b ρ_g δ_b δ_g : ℝ) :
    latentCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g =
      Matrix.of fun p q ↦
        match p, q with
        | Sum.inl i, Sum.inl j =>
            if i = j then 1
            else (ρ_b ^ 2 - (skewLoading ρ_b δ_b) ^ 2) / (1 - (skewLoading ρ_b δ_b) ^ 2)
        | Sum.inr i, Sum.inr j =>
            if i = j then 1
            else (ρ_g ^ 2 - (skewLoading ρ_g δ_g) ^ 2) / (1 - (skewLoading ρ_g δ_g) ^ 2)
        | Sum.inl _, Sum.inr _ => latentFactorCoeff ρ_b δ_b * latentFactorCoeff ρ_g δ_g
        | Sum.inr _, Sum.inl _ => latentFactorCoeff ρ_b δ_b * latentFactorCoeff ρ_g δ_g := by rfl

@[simp, grind =]
theorem latentCorrMatrix_apply_inl_same (N_b N_g : ℕ) (ρ_b ρ_g δ_b δ_g : ℝ) (i : Fin N_b) :
    latentCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g (Sum.inl i) (Sum.inl i) = 1 := by
  simp [latentCorrMatrix]

@[simp, grind =]
theorem latentCorrMatrix_apply_inl_ne {N_b N_g : ℕ} (ρ_b ρ_g δ_b δ_g : ℝ)
    {i j : Fin N_b} (hij : i ≠ j) :
    latentCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g (Sum.inl i) (Sum.inl j) =
      (ρ_b ^ 2 - (ρ_b * δ_b) ^ 2) / (1 - (ρ_b * δ_b) ^ 2) := by
  simp [latentCorrMatrix, hij]

@[simp, grind =]
theorem latentCorrMatrix_apply_inr_same (N_b N_g : ℕ) (ρ_b ρ_g δ_b δ_g : ℝ) (i : Fin N_g) :
    latentCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g (Sum.inr i) (Sum.inr i) = 1 := by
  simp [latentCorrMatrix]

@[simp, grind =]
theorem latentCorrMatrix_apply_inr_ne {N_b N_g : ℕ} (ρ_b ρ_g δ_b δ_g : ℝ)
    {i j : Fin N_g} (hij : i ≠ j) :
    latentCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g (Sum.inr i) (Sum.inr j) =
      (ρ_g ^ 2 - (ρ_g * δ_g) ^ 2) / (1 - (ρ_g * δ_g) ^ 2) := by
  simp [latentCorrMatrix, hij]

@[simp, grind =]
theorem latentCorrMatrix_apply_inl_inr (N_b N_g : ℕ) (ρ_b ρ_g δ_b δ_g : ℝ)
    (i : Fin N_b) (j : Fin N_g) :
    latentCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g (Sum.inl i) (Sum.inr j) =
      √((ρ_b ^ 2 - (ρ_b * δ_b) ^ 2) / (1 - (ρ_b * δ_b) ^ 2)) *
        √((ρ_g ^ 2 - (ρ_g * δ_g) ^ 2) / (1 - (ρ_g * δ_g) ^ 2)) := by rfl

@[simp, grind =]
theorem latentCorrMatrix_apply_inr_inl (N_b N_g : ℕ) (ρ_b ρ_g δ_b δ_g : ℝ)
    (j : Fin N_g) (i : Fin N_b) :
    latentCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g (Sum.inr j) (Sum.inl i) =
      √((ρ_b ^ 2 - (ρ_b * δ_b) ^ 2) / (1 - (ρ_b * δ_b) ^ 2)) *
        √((ρ_g ^ 2 - (ρ_g * δ_g) ^ 2) / (1 - (ρ_g * δ_g) ^ 2)) := by rfl

/-- The partitioned latent Gaussian correlation matrix $\boldsymbol{\Sigma}$ is symmetric. -/
@[simp]
theorem isSymm_latentCorrMatrix (N_b N_g : ℕ) (ρ_b ρ_g δ_b δ_g : ℝ) :
    (latentCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g).IsSymm := by
  ext p q; cases p <;> cases q <;> simp [latentCorrMatrix, eq_comm]

/-- Full skew-normal scale-correlation matrix
$\boldsymbol{\Omega} = \mathbf{b}\mathbf{b}' + \mathbf{D}\boldsymbol{\Sigma}\mathbf{D}$. -/
noncomputable def totalCorrMatrix (N_b N_g : ℕ) (ρ_b ρ_g δ_b δ_g : ℝ) :
    Matrix (Fin N_b ⊕ Fin N_g) (Fin N_b ⊕ Fin N_g) ℝ :=
  Matrix.vecMulVec (skewVec N_b N_g ρ_b ρ_g δ_b δ_g).ofLp (skewVec N_b N_g ρ_b ρ_g δ_b δ_g).ofLp +
    scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g * latentCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g *
      scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g

@[grind =]
theorem totalCorrMatrix_def (N_b N_g : ℕ) (ρ_b ρ_g δ_b δ_g : ℝ) :
    totalCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g =
      Matrix.vecMulVec (skewVec N_b N_g ρ_b ρ_g δ_b δ_g).ofLp
          (skewVec N_b N_g ρ_b ρ_g δ_b δ_g).ofLp +
        scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g * latentCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g *
          scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g := by rfl

/-- The full scale-correlation matrix $\boldsymbol{\Omega}$ is symmetric. -/
@[simp]
theorem isSymm_totalCorrMatrix (N_b N_g : ℕ) (ρ_b ρ_g δ_b δ_g : ℝ) :
    (totalCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g).IsSymm := by
  have hvec : (Matrix.vecMulVec (skewVec N_b N_g ρ_b ρ_g δ_b δ_g).ofLp
      (skewVec N_b N_g ρ_b ρ_g δ_b δ_g).ofLp).IsSymm := by
    ext p q; simp [Matrix.vecMulVec_apply, mul_comm]
  have hD := isSymm_scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g
  have hS := isSymm_latentCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g
  rw [Matrix.IsSymm, totalCorrMatrix_def, Matrix.transpose_add, hvec.eq]
  congr 1
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hD.eq, hS.eq, Matrix.mul_assoc]

/-- Every diagonal entry of $\boldsymbol{\Omega}$ equals $1$ when $|\rho_b \delta_b| \le 1$ and
$|\rho_g \delta_g| \le 1$. -/
theorem totalCorrMatrix_apply_same {N_b N_g : ℕ} {ρ_b ρ_g δ_b δ_g : ℝ}
    (hβb : (ρ_b * δ_b) ^ 2 ≤ 1) (hβg : (ρ_g * δ_g) ^ 2 ≤ 1) (p : Fin N_b ⊕ Fin N_g) :
    totalCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g p p = 1 := by
  have hmul : (scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g *
      latentCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g *
      scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g) p p =
        scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g p p *
          latentCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g p p *
          scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g p p := by
    simp [scaleDiagMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hadd : totalCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g p p =
      skewVec N_b N_g ρ_b ρ_g δ_b δ_g p * skewVec N_b N_g ρ_b ρ_g δ_b δ_g p +
        (scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g *
          latentCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g *
          scaleDiagMatrix N_b N_g ρ_b ρ_g δ_b δ_g) p p := by
    simp [totalCorrMatrix_def, Matrix.vecMulVec_apply]
  rw [hadd, hmul]
  cases p with
  | inl i =>
      simp only [skewVec_apply_inl, scaleDiagMatrix_apply_inl_same,
        latentCorrMatrix_apply_inl_same, mul_one]
      linarith [Real.mul_self_sqrt (sub_nonneg.mpr hβb)]
  | inr j =>
      simp only [skewVec_apply_inr, scaleDiagMatrix_apply_inr_same,
        latentCorrMatrix_apply_inr_same, mul_one]
      linarith [Real.mul_self_sqrt (sub_nonneg.mpr hβg)]

/-- Convolution decomposition $Y_h^{(a)} = \beta_a X_2 + \sqrt{1 - \beta_a^2} V_h^{(a)}$ for
$\rho \ge 0$ and $(\rho \delta)^2 < 1$. -/
theorem borrowerReturn_eq_skewLoading_add_latentGaussianVar {Ω : Type*} {ρ δ : ℝ}
    (hρ0 : 0 ≤ ρ) (hβ : (ρ * δ) ^ 2 < 1) (X₁ X₂ Z : Ω → ℝ) (ω : Ω) :
    borrowerReturn ρ δ X₁ X₂ Z ω =
      skewLoading ρ δ * X₂ ω + √(1 - (skewLoading ρ δ) ^ 2) * latentGaussianVar ρ δ X₁ Z ω := by
  have hb : 0 < 1 - (ρ * δ) ^ 2 := sub_pos.mpr hβ
  have h1 : √(1 - (ρ * δ) ^ 2) * √((ρ ^ 2 - (ρ * δ) ^ 2) / (1 - (ρ * δ) ^ 2)) =
      ρ * √(1 - δ ^ 2) := by
    rw [← Real.sqrt_mul hb.le, mul_div_cancel₀ _ hb.ne']
    have hfac : ρ ^ 2 - (ρ * δ) ^ 2 = ρ ^ 2 * (1 - δ ^ 2) := by ring
    rw [hfac, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ0]
  have h2 : √(1 - (ρ * δ) ^ 2) * √((1 - ρ ^ 2) / (1 - (ρ * δ) ^ 2)) = √(1 - ρ ^ 2) := by
    rw [← Real.sqrt_mul hb.le, mul_div_cancel₀ _ hb.ne']
  simp only [borrowerReturn_apply, skewLoading_apply, latentGaussianVar_apply]
  calc ρ * √(1 - δ ^ 2) * X₁ ω + ρ * δ * X₂ ω + √(1 - ρ ^ 2) * Z ω
      = ρ * δ * X₂ ω +
          ((√(1 - (ρ * δ) ^ 2) * √((ρ ^ 2 - (ρ * δ) ^ 2) / (1 - (ρ * δ) ^ 2))) * X₁ ω +
            (√(1 - (ρ * δ) ^ 2) * √((1 - ρ ^ 2) / (1 - (ρ * δ) ^ 2))) * Z ω) := by
        rw [h1, h2]; ring
    _ = ρ * δ * X₂ ω + √(1 - (ρ * δ) ^ 2) *
          (√((ρ ^ 2 - (ρ * δ) ^ 2) / (1 - (ρ * δ) ^ 2)) * X₁ ω +
            √((1 - ρ ^ 2) / (1 - (ρ * δ) ^ 2)) * Z ω) := by ring

/-- Joint multivariate skew-normal shape vector
$\boldsymbol{\alpha} = \boldsymbol{\Omega}^{-1}\mathbf{b} /
\sqrt{1 - \mathbf{b}'\boldsymbol{\Omega}^{-1}\mathbf{b}}$. -/
noncomputable def jointSkewShape (N_b N_g : ℕ) (ρ_b ρ_g δ_b δ_g : ℝ) :
    EuclideanSpace ℝ (Fin N_b ⊕ Fin N_g) :=
  let b := skewVec N_b N_g ρ_b ρ_g δ_b δ_g
  let Ω := totalCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g
  (√(1 - ⟪b, Ω⁻¹.toEuclideanLin b⟫_ℝ))⁻¹ • (Ω⁻¹.toEuclideanLin b)

@[grind =]
theorem jointSkewShape_def (N_b N_g : ℕ) (ρ_b ρ_g δ_b δ_g : ℝ) :
    jointSkewShape N_b N_g ρ_b ρ_g δ_b δ_g =
      let b := skewVec N_b N_g ρ_b ρ_g δ_b δ_g
      let Ω := totalCorrMatrix N_b N_g ρ_b ρ_g δ_b δ_g
      (√(1 - ⟪b, Ω⁻¹.toEuclideanLin b⟫_ℝ))⁻¹ • (Ω⁻¹.toEuclideanLin b) := by rfl

/-! ### Asymptotic Limit Loss, Limiting Densities, and Power-Law Exposures -/

/-- Composite systematic risk factor $X^a(\omega) = \sqrt{1 - \delta_a^2} X_1(\omega) +
\delta_a X_2(\omega)$. -/
noncomputable def systematicFactor {Ω : Type*} (δ : ℝ) (X₁ X₂ : Ω → ℝ) (ω : Ω) : ℝ :=
  √(1 - δ ^ 2) * X₁ ω + δ * X₂ ω

theorem systematicFactor_def {Ω : Type*} (δ : ℝ) (X₁ X₂ : Ω → ℝ) :
    systematicFactor δ X₁ X₂ = fun ω ↦ √(1 - δ ^ 2) * X₁ ω + δ * X₂ ω := by rfl

@[simp, grind =]
theorem systematicFactor_apply {Ω : Type*} (δ : ℝ) (X₁ X₂ : Ω → ℝ) (ω : Ω) :
    systematicFactor δ X₁ X₂ ω = √(1 - δ ^ 2) * X₁ ω + δ * X₂ ω := by rfl

/-- Single-factor representation $Y_h^{(a)} = \rho_a X^a + \sqrt{1 - \rho_a^2} Z_h^{(a)}$ in terms
of the composite systematic factor $X^a$. -/
theorem borrowerReturn_eq_systematicFactor {Ω : Type*} (ρ δ : ℝ) (X₁ X₂ Z : Ω → ℝ) (ω : Ω) :
    borrowerReturn ρ δ X₁ X₂ Z ω = ρ * systematicFactor δ X₁ X₂ ω + √(1 - ρ ^ 2) * Z ω := by
  simp only [borrowerReturn_apply, systematicFactor_apply]
  ring

/-- Conditional standardized default threshold $h^a(x) = (K - \rho x) / \sqrt{1 - \rho^2}$. -/
noncomputable def condDefaultThreshold (K ρ x : ℝ) : ℝ := (K - ρ * x) / √(1 - ρ ^ 2)

theorem condDefaultThreshold_def :
    condDefaultThreshold = fun K ρ x ↦ (K - ρ * x) / √(1 - ρ ^ 2) := by rfl

@[simp, grind =]
theorem condDefaultThreshold_apply (K ρ x : ℝ) :
    condDefaultThreshold K ρ x = (K - ρ * x) / √(1 - ρ ^ 2) := by rfl

/-- Conditional expected segment default rate $L_a(x) = \Phi(h^a(x))$. -/
noncomputable def condLossCurve (K ρ x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (condDefaultThreshold K ρ x)

theorem condLossCurve_def :
    condLossCurve = fun K ρ x ↦
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
        (condDefaultThreshold K ρ x) := by
  rfl

@[simp, grind =]
theorem condLossCurve_apply (K ρ x : ℝ) :
    condLossCurve K ρ x =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
        ((K - ρ * x) / √(1 - ρ ^ 2)) := by
  rfl

/-- Asymptotic mixed green–brown portfolio loss random variable
$L^{\mathrm{mix}}_{\omega_b, \omega_g} = \omega_b L_b(X^b) + \omega_g L_g(X^g)$. -/
noncomputable def mixedLimitLoss {Ω : Type*} (ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g : ℝ)
    (X₁ X₂ : Ω → ℝ) (ω : Ω) : ℝ :=
  ω_b * condLossCurve K_b ρ_b (systematicFactor δ_b X₁ X₂ ω) +
    ω_g * condLossCurve K_g ρ_g (systematicFactor δ_g X₁ X₂ ω)

theorem mixedLimitLoss_def {Ω : Type*} (ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g : ℝ) (X₁ X₂ : Ω → ℝ) :
    mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂ = fun ω ↦
      ω_b * condLossCurve K_b ρ_b (systematicFactor δ_b X₁ X₂ ω) +
        ω_g * condLossCurve K_g ρ_g (systematicFactor δ_g X₁ X₂ ω) := by rfl

@[simp, grind =]
theorem mixedLimitLoss_apply {Ω : Type*} (ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g : ℝ)
    (X₁ X₂ : Ω → ℝ) (ω : Ω) :
    mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ_b δ_g X₁ X₂ ω =
      ω_b * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          ((K_b - ρ_b * (√(1 - δ_b ^ 2) * X₁ ω + δ_b * X₂ ω)) / √(1 - ρ_b ^ 2)) +
        ω_g * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          ((K_g - ρ_g * (√(1 - δ_g ^ 2) * X₁ ω + δ_g * X₂ ω)) / √(1 - ρ_g ^ 2)) := by rfl

/-- Deterministic portfolio loss curve $v_{\omega_b, \omega_g}(x) = \omega_b L_b(x) +
\omega_g L_g(x)$ under a common systematic skewness parameter. -/
noncomputable def commonLimitCurve (ω_b ω_g K_b K_g ρ_b ρ_g x : ℝ) : ℝ :=
  ω_b * condLossCurve K_b ρ_b x + ω_g * condLossCurve K_g ρ_g x

theorem commonLimitCurve_def (ω_b ω_g K_b K_g ρ_b ρ_g : ℝ) :
    commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g =
      fun x ↦ ω_b * condLossCurve K_b ρ_b x + ω_g * condLossCurve K_g ρ_g x := by rfl

@[simp, grind =]
theorem commonLimitCurve_apply (ω_b ω_g K_b K_g ρ_b ρ_g x : ℝ) :
    commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g x =
      ω_b * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          ((K_b - ρ_b * x) / √(1 - ρ_b ^ 2)) +
        ω_g * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          ((K_g - ρ_g * x) / √(1 - ρ_g ^ 2)) := by rfl

/-- Under a common systematic skewness parameter $\delta_b = \delta_g = \delta$, the mixed limit
loss equals $v_{\omega_b, \omega_g}(X)$. -/
theorem mixedLimitLoss_same_skew {Ω : Type*} (ω_b ω_g K_b K_g ρ_b ρ_g δ : ℝ)
    (X₁ X₂ : Ω → ℝ) (ω : Ω) :
    mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ δ X₁ X₂ ω =
      commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g (systematicFactor δ X₁ X₂ ω) := by
  simp

/-- Inverse systematic factor value $x^*(\ell) = v_{\omega_b, \omega_g}^{-1}(\ell)$. -/
noncomputable def commonLimitInv (ω_b ω_g K_b K_g ρ_b ρ_g ℓ : ℝ) : ℝ :=
  Function.invFun (commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g) ℓ

theorem commonLimitInv_def (ω_b ω_g K_b K_g ρ_b ρ_g : ℝ) :
    commonLimitInv ω_b ω_g K_b K_g ρ_b ρ_g =
      Function.invFun (commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g) := by rfl

@[grind =]
theorem commonLimitInv_apply (ω_b ω_g K_b K_g ρ_b ρ_g ℓ : ℝ) :
    commonLimitInv ω_b ω_g K_b K_g ρ_b ρ_g ℓ =
      Function.invFun (commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g) ℓ := by rfl

/-- Semi-analytical density $f^{\mathrm{mix}}_{\omega_b, \omega_g}(\ell)$ of the limiting mixed
portfolio loss on $(0, 1)$ under common skewness parameter $\delta$, vanishing outside
$(0, 1)$. -/
noncomputable def mixedLimitDensity (ω_b ω_g K_b K_g ρ_b ρ_g δ ℓ : ℝ) : ℝ :=
  if ℓ ∈ Set.Ioo (0 : ℝ) 1 then
    let x := commonLimitInv ω_b ω_g K_b K_g ρ_b ρ_g ℓ
    2 * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (factorSkewShape δ * x) *
      ProbabilityTheory.gaussianPDFReal 0 1 x /
      ((ω_b * ρ_b / √(1 - ρ_b ^ 2)) *
          ProbabilityTheory.gaussianPDFReal 0 1 (condDefaultThreshold K_b ρ_b x) +
        (ω_g * ρ_g / √(1 - ρ_g ^ 2)) *
          ProbabilityTheory.gaussianPDFReal 0 1 (condDefaultThreshold K_g ρ_g x))
  else 0

theorem mixedLimitDensity_def (ω_b ω_g K_b K_g ρ_b ρ_g δ : ℝ) :
    mixedLimitDensity ω_b ω_g K_b K_g ρ_b ρ_g δ = fun ℓ ↦
      if ℓ ∈ Set.Ioo (0 : ℝ) 1 then
        let x := commonLimitInv ω_b ω_g K_b K_g ρ_b ρ_g ℓ
        2 * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (factorSkewShape δ * x) *
          ProbabilityTheory.gaussianPDFReal 0 1 x /
          ((ω_b * ρ_b / √(1 - ρ_b ^ 2)) *
              ProbabilityTheory.gaussianPDFReal 0 1 (condDefaultThreshold K_b ρ_b x) +
            (ω_g * ρ_g / √(1 - ρ_g ^ 2)) *
              ProbabilityTheory.gaussianPDFReal 0 1 (condDefaultThreshold K_g ρ_g x))
      else 0 := by rfl

@[simp, grind =]
theorem mixedLimitDensity_of_mem_Ioo (ω_b ω_g K_b K_g ρ_b ρ_g δ : ℝ) {ℓ : ℝ}
    (hℓ : ℓ ∈ Set.Ioo (0 : ℝ) 1) :
    mixedLimitDensity ω_b ω_g K_b K_g ρ_b ρ_g δ ℓ =
      let x := commonLimitInv ω_b ω_g K_b K_g ρ_b ρ_g ℓ
      2 * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (δ / √(1 - δ ^ 2) * x) *
        ProbabilityTheory.gaussianPDFReal 0 1 x /
        ((ω_b * ρ_b / √(1 - ρ_b ^ 2)) *
            ProbabilityTheory.gaussianPDFReal 0 1 ((K_b - ρ_b * x) / √(1 - ρ_b ^ 2)) +
          (ω_g * ρ_g / √(1 - ρ_g ^ 2)) *
            ProbabilityTheory.gaussianPDFReal 0 1 ((K_g - ρ_g * x) / √(1 - ρ_g ^ 2))) := by
  simp [mixedLimitDensity, hℓ]

@[simp, grind =]
theorem mixedLimitDensity_of_not_mem_Ioo (ω_b ω_g K_b K_g ρ_b ρ_g δ : ℝ) {ℓ : ℝ}
    (hℓ : ℓ ∉ Set.Ioo (0 : ℝ) 1) :
    mixedLimitDensity ω_b ω_g K_b K_g ρ_b ρ_g δ ℓ = 0 := by simp [mixedLimitDensity, hℓ]

/-- Closed-form inverse loss curve $v^{-1}(\ell) = (K - \sqrt{1 - \rho^2} \Phi^{-1}(\ell)) / \rho$
for a single homogeneous skew-normal credit portfolio. -/
noncomputable def homogLimitInv (K ρ ℓ : ℝ) : ℝ :=
  (K - √(1 - ρ ^ 2) * (ProbabilityTheory.gaussianReal 0 1).quantile ℓ) / ρ

theorem homogLimitInv_def (K ρ : ℝ) :
    homogLimitInv K ρ =
      fun ℓ ↦ (K - √(1 - ρ ^ 2) * (ProbabilityTheory.gaussianReal 0 1).quantile ℓ) / ρ := by rfl

@[grind =]
theorem homogLimitInv_apply (K ρ ℓ : ℝ) :
    homogLimitInv K ρ ℓ =
      (K - √(1 - ρ ^ 2) * (ProbabilityTheory.gaussianReal 0 1).quantile ℓ) / ρ := by rfl

/-- Closed-form limiting loss density $f_L(\ell)$ on $(0, 1)$ for a homogeneous skew-normal
single-factor credit portfolio, vanishing outside $(0, 1)$. -/
noncomputable def homogLimitDensity (K ρ α ℓ : ℝ) : ℝ :=
  if ℓ ∈ Set.Ioo (0 : ℝ) 1 then
    2 * (√(1 - ρ ^ 2) / ρ) *
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (α * homogLimitInv K ρ ℓ) *
      Real.exp (-(1 / 2) *
        ((homogLimitInv K ρ ℓ) ^ 2 - ((ProbabilityTheory.gaussianReal 0 1).quantile ℓ) ^ 2))
  else 0

theorem homogLimitDensity_def (K ρ α : ℝ) :
    homogLimitDensity K ρ α = fun ℓ ↦
      if ℓ ∈ Set.Ioo (0 : ℝ) 1 then
        2 * (√(1 - ρ ^ 2) / ρ) *
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (α * homogLimitInv K ρ ℓ) *
          Real.exp (-(1 / 2) *
            ((homogLimitInv K ρ ℓ) ^ 2 - ((ProbabilityTheory.gaussianReal 0 1).quantile ℓ) ^ 2))
      else 0 := by rfl

@[simp, grind =]
theorem homogLimitDensity_of_mem_Ioo (K ρ α : ℝ) {ℓ : ℝ} (hℓ : ℓ ∈ Set.Ioo (0 : ℝ) 1) :
    homogLimitDensity K ρ α ℓ =
      2 * (√(1 - ρ ^ 2) / ρ) *
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (α * homogLimitInv K ρ ℓ) *
        Real.exp
          (-(1 / 2) *
            ((homogLimitInv K ρ ℓ) ^ 2 -
              ((ProbabilityTheory.gaussianReal 0 1).quantile ℓ) ^ 2)) := by
  simp [homogLimitDensity, hℓ]

@[simp, grind =]
theorem homogLimitDensity_of_not_mem_Ioo (K ρ α : ℝ) {ℓ : ℝ} (hℓ : ℓ ∉ Set.Ioo (0 : ℝ) 1) :
    homogLimitDensity K ρ α ℓ = 0 := by simp [homogLimitDensity, hℓ]

/-- Normalization constant $C_N = \sum_{i=1}^N i^{-a}$ for power-law exposure weights. -/
noncomputable def powerLawNorm (N : ℕ) (a : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ a)⁻¹

@[grind =]
theorem powerLawNorm_def (N : ℕ) (a : ℝ) :
    powerLawNorm N a = ∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ a)⁻¹ := by rfl

/-- Normalized power-law exposure weight $u_i = (i + 1)^{-a} / C_N$. -/
noncomputable def powerLawExposure (N : ℕ) (a : ℝ) (i : Fin N) : ℝ :=
  (((i.val + 1 : ℕ) : ℝ) ^ a)⁻¹ / powerLawNorm N a

theorem powerLawExposure_def (N : ℕ) (a : ℝ) :
    powerLawExposure N a = fun i : Fin N ↦ (((i.val + 1 : ℕ) : ℝ) ^ a)⁻¹ / powerLawNorm N a := by
  rfl

@[simp, grind =]
theorem powerLawExposure_apply (N : ℕ) (a : ℝ) (i : Fin N) :
    powerLawExposure N a i = (((i.val + 1 : ℕ) : ℝ) ^ a)⁻¹ / powerLawNorm N a := by rfl

/-- Closed-form Herfindahl–Hirschman index
$\mathrm{HHI}_N(a) = (\sum_{i=1}^N i^{-2a}) / C_N^2$ for power-law exposure weights. -/
noncomputable def powerLawHHI (N : ℕ) (a : ℝ) : ℝ :=
  (∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ (2 * a))⁻¹) / (powerLawNorm N a) ^ 2

@[grind =]
theorem powerLawHHI_def (N : ℕ) (a : ℝ) :
    powerLawHHI N a =
      (∑ i ∈ Finset.Icc 1 N, ((i : ℝ) ^ (2 * a))⁻¹) / (powerLawNorm N a) ^ 2 := by rfl

private lemma sum_fin_succ_eq_sum_Icc (N : ℕ) (f : ℕ → ℝ) :
    (∑ i : Fin N, f (i.val + 1)) = ∑ k ∈ Finset.Icc 1 N, f k := by
  refine Finset.sum_nbij (fun i : Fin N ↦ i.val + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i _ j _ h; dsimp only at h; exact Fin.ext (by omega)
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩

/-- The power-law normalization constant $C_N$ is strictly positive whenever $N > 0$. -/
theorem powerLawNorm_pos {N : ℕ} (hN : 0 < N) (a : ℝ) : 0 < powerLawNorm N a := by
  rw [powerLawNorm_def]
  refine Finset.sum_pos (fun k hk ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  have hk0 : 0 < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
  exact inv_pos.mpr (Real.rpow_pos_of_pos hk0 a)

/-- Normalized power-law exposures sum to $1$ whenever $N > 0$. -/
@[simp]
theorem segmentExposure_powerLawExposure {N : ℕ} (hN : 0 < N) (a : ℝ) :
    segmentExposure (powerLawExposure N a) = 1 := by
  rw [segmentExposure_def]
  simp only [powerLawExposure_apply, ← Finset.sum_div]
  rw [sum_fin_succ_eq_sum_Icc N (fun k ↦ ((k : ℝ) ^ a)⁻¹), ← powerLawNorm_def]
  exact div_self (powerLawNorm_pos hN a).ne'

/-- The Herfindahl–Hirschman index of `powerLawExposure N a` equals `powerLawHHI N a`. -/
@[simp]
theorem herfindahlIndex_powerLawExposure (N : ℕ) (a : ℝ) :
    herfindahlIndex (powerLawExposure N a) = powerLawHHI N a := by
  rw [herfindahlIndex_def, powerLawHHI_def]
  simp only [powerLawExposure_apply, div_pow, ← Finset.sum_div]
  rw [sum_fin_succ_eq_sum_Icc N (fun k ↦ (((k : ℝ) ^ a)⁻¹) ^ 2)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inv_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg k)]
  norm_num [mul_comm]

end Papers.arxiv_2506_12510
