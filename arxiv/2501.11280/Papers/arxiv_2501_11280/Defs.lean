module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsukasa Yoshida, Kazuho Watanabe,
   "Empirical Bayes Estimation for Lasso-Type Regularizers: Analysis of Automatic Relevance
   Determination", arXiv:2501.11280v2, https://arxiv.org/abs/2501.11280v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Empirical Bayes Linear Regression Model Definitions and Marginal Likelihood

Canonical Euclidean and matrix definitions for the empirical Bayes regularized linear regression
model of Yoshida and Watanabe, *Empirical Bayes Estimation for Lasso-Type Regularizers: Analysis of
Automatic Relevance Determination* (`main.tex`, Section 2,
Section 3, and Section 4.1).

## Main declarations

- `Papers.arxiv_2501_11280.IsAbsHomogeneous`: absolute homogeneity of degree $\kappa > 0$,
  $\forall a \in \mathbb{R},\, h(a \cdot w) = |a|^\kappa h(w)$.
- `Papers.arxiv_2501_11280.IsHomogeneousReg`: homogeneous regularization function
  (`IsAbsHomogeneous`, Borel measurability, and Lebesgue integrability of $e^{-h}$ on
  `EuclideanSpace ℝ (Fin m)`).
- `Papers.arxiv_2501_11280.priorNormConst`, `Papers.arxiv_2501_11280.priorDensity`,
  `Papers.arxiv_2501_11280.priorMean`, `Papers.arxiv_2501_11280.priorSecondMoment`: prior
  normalizing constant $C(\lambda)$, prior density $p(w \mid \lambda)$, first moment
  $E_{p(w \mid \lambda)}[w]$, and second-moment matrix $E_{p(w \mid \lambda)}[w w^\top]$.
- `Papers.arxiv_2501_11280.gaussianLikelihood`, `Papers.arxiv_2501_11280.iidGaussianLikelihood`,
  `Papers.arxiv_2501_11280.marginalLikelihood`, `Papers.arxiv_2501_11280.mapLoss`:
  single-sample and i.i.d. Gaussian regression likelihoods, marginal likelihood $Z(\lambda)$
  (Eq. (3)), and MAP loss $L(w)$ (Eq. (4)).
- `Papers.arxiv_2501_11280.ridgeReg`, `Papers.arxiv_2501_11280.lassoReg`,
  `Papers.arxiv_2501_11280.groupLassoReg`,
  `Papers.arxiv_2501_11280.marginalLikelihoodRidge`,
  `Papers.arxiv_2501_11280.marginalLikelihoodLasso`,
  `Papers.arxiv_2501_11280.marginalLikelihoodGL`: canonical ridge, lasso, and group-lasso
  regularizers and specialized marginal likelihoods $Z_{\mathrm{ridge}}, Z_{\mathrm{lasso}},
  Z_{\mathrm{GL}}$.
- `Papers.arxiv_2501_11280.IsWhitened`, `Papers.arxiv_2501_11280.whitenedResponse`:
  whitening condition $\Phi^\top \Phi = n I_m$ (Eq. (9)) and whitened
  response $\tilde{y} = n^{-1/2}\Phi^\top y$, together with canonical Frobenius-norm identities via
  `Matrix.Norms.Frobenius`.
- `Papers.arxiv_2501_11280.IsEBUniqueMaximizer`, `Papers.arxiv_2501_11280.IsEBDivergentMax`:
  unique finite global maximizer on $(0, \infty)$ versus divergence of the empirical Bayes
  maximizer to $+\infty$ (ARD regime).
- `Papers.arxiv_2501_11280.ConjQuasiconcavityRidge`,
  `Papers.arxiv_2501_11280.ConjQuasiconcavityLasso`,
  `Papers.arxiv_2501_11280.ConjQuasiconcavityGroupLasso`,
  `Papers.arxiv_2501_11280.ConjZQuasiconcavity`: model-wise and combined statements of
  Conjecture 1 (`\label{conj: Z quasiconcavity}`).

## Source correspondence (`main.tex`)

- Eq. (1) (`\label{eq: model}`): `gaussianLikelihood`, `iidGaussianLikelihood`, `priorNormConst`,
  `priorDensity`.
- Conditions 1–2 (lines 169–175): `IsAbsHomogeneous`, `IsHomogeneousReg`.
- Eq. (3) (`\label{eq: marginal likelihood}`): `marginalLikelihood`.
- Eq. (4) (`\label{eq: linear regression loss function}`): `mapLoss`,
  `iidGaussianLikelihood_mul_priorDensity_eq`, `isLeast_mapLoss_zero_of_nonneg`.
- Ridge, lasso, group lasso models (lines 176–201): `ridgeReg`, `lassoReg`, `groupLassoReg`,
  `marginalLikelihoodRidge`, `marginalLikelihoodLasso`, `marginalLikelihoodGL`.
- Eq. (9) (`\label{eq: whitening condition}`): `IsWhitened`, `whitenedResponse`.
- Conjecture 1 (`\label{conj: Z quasiconcavity}`): `ConjQuasiconcavityRidge`,
  `ConjQuasiconcavityLasso`, `ConjQuasiconcavityGroupLasso`, `ConjZQuasiconcavity`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Matrix Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Papers.arxiv_2501_11280

/-! ### Homogeneous regularization functions -/

/-- Absolute homogeneity of degree `κ > 0`: for every scalar `a : ℝ` and parameter vector
`w : EuclideanSpace ℝ (Fin m)`, `h (a • w) = |a| ^ κ * h w`. -/
def IsAbsHomogeneous {m : ℕ} (κ : ℝ) (h : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  0 < κ ∧ ∀ (a : ℝ) (w : EuclideanSpace ℝ (Fin m)), h (a • w) = |a| ^ κ * h w

/-- Unfolding formula for `IsAbsHomogeneous`. -/
theorem isAbsHomogeneous_def {m : ℕ} (κ : ℝ) (h : EuclideanSpace ℝ (Fin m) → ℝ) :
    IsAbsHomogeneous κ h =
      (0 < κ ∧ ∀ (a : ℝ) (w : EuclideanSpace ℝ (Fin m)), h (a • w) = |a| ^ κ * h w) := by
  rw [IsAbsHomogeneous]

/-- Characterization of `IsAbsHomogeneous`. -/
@[simp, grind =]
theorem isAbsHomogeneous_iff {m : ℕ} {κ : ℝ} {h : EuclideanSpace ℝ (Fin m) → ℝ} :
    IsAbsHomogeneous κ h ↔
      0 < κ ∧ ∀ (a : ℝ) (w : EuclideanSpace ℝ (Fin m)), h (a • w) = |a| ^ κ * h w := by
  rw [isAbsHomogeneous_def]

/-- Homogeneous regularization function (Model (1), conditions 1–2): `h` is Borel measurable,
absolutely homogeneous of degree `κ > 0`, and `exp (-h w)` is Lebesgue integrable on
`EuclideanSpace ℝ (Fin m)`. -/
def IsHomogeneousReg {m : ℕ} (κ : ℝ) (h : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  IsAbsHomogeneous κ h ∧ Measurable h ∧
    Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-h w)) volume

/-- Unfolding formula for `IsHomogeneousReg`. -/
theorem isHomogeneousReg_def {m : ℕ} (κ : ℝ) (h : EuclideanSpace ℝ (Fin m) → ℝ) :
    IsHomogeneousReg κ h =
      (IsAbsHomogeneous κ h ∧ Measurable h ∧
        Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-h w)) volume) := by
  rw [IsHomogeneousReg]

/-- Characterization of `IsHomogeneousReg`. -/
@[simp, grind =]
theorem isHomogeneousReg_iff {m : ℕ} {κ : ℝ} {h : EuclideanSpace ℝ (Fin m) → ℝ} :
    IsHomogeneousReg κ h ↔
      IsAbsHomogeneous κ h ∧ Measurable h ∧
        Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-h w)) volume := by
  rw [isHomogeneousReg_def]

/-- Positivity of the homogeneity degree `κ`. -/
theorem IsAbsHomogeneous.kappa_pos {m : ℕ} {κ : ℝ} {h : EuclideanSpace ℝ (Fin m) → ℝ}
    (hh : IsAbsHomogeneous κ h) : 0 < κ :=
  (isAbsHomogeneous_iff.mp hh).1

/-- Scalar homogeneity law `h (a • w) = |a| ^ κ * h w`. -/
theorem IsAbsHomogeneous.map_smul {m : ℕ} {κ : ℝ} {h : EuclideanSpace ℝ (Fin m) → ℝ}
    (hh : IsAbsHomogeneous κ h) (a : ℝ) (w : EuclideanSpace ℝ (Fin m)) :
    h (a • w) = |a| ^ κ * h w :=
  (isAbsHomogeneous_iff.mp hh).2 a w

/-- An absolutely homogeneous function of positive degree vanishes at `0`. -/
theorem IsAbsHomogeneous.map_zero {m : ℕ} {κ : ℝ} {h : EuclideanSpace ℝ (Fin m) → ℝ}
    (hh : IsAbsHomogeneous κ h) : h 0 = 0 := by
  have hz := hh.map_smul 0 0
  rw [zero_smul, abs_zero, Real.zero_rpow hh.kappa_pos.ne', zero_mul] at hz
  exact hz

/-- An absolutely homogeneous function is even: `h (-w) = h w`. -/
theorem IsAbsHomogeneous.map_neg {m : ℕ} {κ : ℝ} {h : EuclideanSpace ℝ (Fin m) → ℝ}
    (hh : IsAbsHomogeneous κ h) (w : EuclideanSpace ℝ (Fin m)) : h (-w) = h w := by
  have h1 := hh.map_smul (-1) w
  simpa using h1

/-- Absolute homogeneity extracted from `IsHomogeneousReg`. -/
theorem IsHomogeneousReg.hom {m : ℕ} {κ : ℝ} {h : EuclideanSpace ℝ (Fin m) → ℝ}
    (hh : IsHomogeneousReg κ h) : IsAbsHomogeneous κ h :=
  (isHomogeneousReg_iff.mp hh).1

/-- Measurability extracted from `IsHomogeneousReg`. -/
theorem IsHomogeneousReg.measurable {m : ℕ} {κ : ℝ} {h : EuclideanSpace ℝ (Fin m) → ℝ}
    (hh : IsHomogeneousReg κ h) : Measurable h :=
  (isHomogeneousReg_iff.mp hh).2.1

/-- Integrability of `exp (-h w)` extracted from `IsHomogeneousReg`. -/
theorem IsHomogeneousReg.integrable_exp_neg {m : ℕ} {κ : ℝ} {h : EuclideanSpace ℝ (Fin m) → ℝ}
    (hh : IsHomogeneousReg κ h) :
    Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-h w)) volume :=
  (isHomogeneousReg_iff.mp hh).2.2

/-- Integrability of `exp (-λ * h w)` for every `λ > 0`. -/
theorem IsHomogeneousReg.integrable_exp_neg_mul {m : ℕ} {κ : ℝ} {h : EuclideanSpace ℝ (Fin m) → ℝ}
    (hh : IsHomogeneousReg κ h) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-lam * h w)) volume := by
  have hκ : 0 < κ := hh.hom.kappa_pos
  set c : ℝ := lam ^ (1 / κ)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hlam _
  have hc : c ≠ 0 := hc_pos.ne'
  have hc_pow : |c| ^ κ = lam := by
    rw [abs_of_pos hc_pos, ← Real.rpow_mul hlam.le, one_div_mul_cancel hκ.ne', Real.rpow_one]
  have heq : (fun w : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-lam * h w)) =
      fun w : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-h (c • w)) := by
    ext w
    rw [hh.hom.map_smul, hc_pow]
    ring_nf
  rw [heq]
  exact hh.integrable_exp_neg.comp_smul hc

/-! ### Prior normalizing constant, density, and moments -/

/-- Normalizing constant `C(λ) = ∫ w, exp (-λ * h w)` of the prior distribution `p(w | λ)`. -/
def priorNormConst {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ) (lam : ℝ) : ℝ :=
  ∫ w : EuclideanSpace ℝ (Fin m), Real.exp (-lam * h w)

/-- Unfolding formula for `priorNormConst`. -/
theorem priorNormConst_def {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ) (lam : ℝ) :
    priorNormConst h lam = ∫ w : EuclideanSpace ℝ (Fin m), Real.exp (-lam * h w) := by
  rw [priorNormConst]

/-- Value of `priorNormConst h 1`. -/
@[simp, grind =]
theorem priorNormConst_one {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ) :
    priorNormConst h 1 = ∫ w : EuclideanSpace ℝ (Fin m), Real.exp (-h w) := by
  simp [priorNormConst_def]

/-- Strict positivity of `priorNormConst h λ` for every `λ > 0` and any `IsHomogeneousReg`
regularizer. -/
theorem IsHomogeneousReg.priorNormConst_pos {m : ℕ} {κ : ℝ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hh : IsHomogeneousReg κ h) {lam : ℝ} (hlam : 0 < lam) :
    0 < priorNormConst h lam := by
  rw [priorNormConst_def]
  exact (MeasureTheory.integral_pos_iff_support_of_nonneg
    (fun _ ↦ (Real.exp_pos _).le) (hh.integrable_exp_neg_mul hlam)).mpr (by
      have hsupp : Function.support (fun w : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-lam * h w)) =
          univ := Set.eq_univ_of_forall fun _ ↦ (Real.exp_pos _).ne'
      rw [hsupp]
      exact isOpen_univ.measure_pos volume univ_nonempty)

/-- Strict positivity of `priorNormConst h 1` for any `IsHomogeneousReg` regularizer. -/
theorem IsHomogeneousReg.priorNormConst_one_pos {m : ℕ} {κ : ℝ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hh : IsHomogeneousReg κ h) :
    0 < priorNormConst h 1 :=
  hh.priorNormConst_pos one_pos

/-- Scaling law `C(λ) = λ ^ (-(m : ℝ) / κ) * C(1)` for `λ > 0` and an `IsHomogeneousReg`
regularizer of degree `κ > 0`. -/
theorem priorNormConst_eq_rpow_mul {m : ℕ} {κ : ℝ} {h : EuclideanSpace ℝ (Fin m) → ℝ}
    (hh : IsHomogeneousReg κ h) {lam : ℝ} (hlam : 0 < lam) :
    priorNormConst h lam = lam ^ (-(m : ℝ) / κ) * priorNormConst h 1 := by
  have hκ : 0 < κ := hh.hom.kappa_pos
  set c : ℝ := lam ^ (1 / κ)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hlam _
  have hc_pow : c ^ κ = lam := by
    dsimp only [c]
    rw [← Real.rpow_mul hlam.le, one_div_mul_cancel hκ.ne', Real.rpow_one]
  have h_smul : (fun u : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-lam * h (c⁻¹ • u))) =
      fun u : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-h u) := by
    ext u
    have hc_inv : |c⁻¹| ^ κ = lam⁻¹ := by
      rw [abs_of_pos (inv_pos.mpr hc_pos), Real.inv_rpow hc_pos.le, hc_pow]
    rw [hh.hom.map_smul, hc_inv]
    congr 1
    field_simp [hlam.ne']
  have hvol := Measure.integral_comp_inv_smul_of_nonneg
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))
    (fun w : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-lam * h w)) hc_pos.le
  rw [h_smul, finrank_euclideanSpace_fin, smul_eq_mul, ← priorNormConst_one,
    ← priorNormConst_def] at hvol
  have hcm : (c ^ m)⁻¹ = lam ^ (-(m : ℝ) / κ) := by
    rw [← Real.rpow_natCast c m, ← Real.rpow_neg hc_pos.le]
    dsimp only [c]
    rw [← Real.rpow_mul hlam.le]
    congr 1
    ring
  have hcm_ne : c ^ m ≠ 0 := pow_ne_zero m hc_pos.ne'
  calc
    priorNormConst h lam = (c ^ m)⁻¹ * (c ^ m * priorNormConst h lam) := by
      field_simp [hcm_ne]
    _ = lam ^ (-(m : ℝ) / κ) * priorNormConst h 1 := by
      rw [← hvol, hcm]

/-- Prior density `p(w | λ) = exp (-λ * h w) / C(λ)` on `EuclideanSpace ℝ (Fin m)`. -/
def priorDensity {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ) (lam : ℝ)
    (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.exp (-lam * h w) / priorNormConst h lam

/-- Unfolding formula for `priorDensity`. -/
theorem priorDensity_def {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ) (lam : ℝ)
    (w : EuclideanSpace ℝ (Fin m)) :
    priorDensity h lam w = Real.exp (-lam * h w) / priorNormConst h lam := by
  rw [priorDensity]

/-- Normalization `∫ w, priorDensity h λ w = 1` for every `λ > 0` and `IsHomogeneousReg` `h`. -/
theorem IsHomogeneousReg.integral_priorDensity {m : ℕ} {κ : ℝ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hh : IsHomogeneousReg κ h) {lam : ℝ} (hlam : 0 < lam) :
    (∫ w : EuclideanSpace ℝ (Fin m), priorDensity h lam w) = 1 := by
  simp only [priorDensity_def, div_eq_mul_inv, MeasureTheory.integral_mul_const]
  exact mul_inv_cancel₀ (hh.priorNormConst_pos hlam).ne'

/-- Strict positivity of `priorDensity h λ w` for `λ > 0` and `IsHomogeneousReg` `h`. -/
theorem IsHomogeneousReg.priorDensity_pos {m : ℕ} {κ : ℝ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hh : IsHomogeneousReg κ h) {lam : ℝ} (hlam : 0 < lam)
    (w : EuclideanSpace ℝ (Fin m)) :
    0 < priorDensity h lam w :=
  div_pos (Real.exp_pos _) (hh.priorNormConst_pos hlam)

/-- Integrability of `priorDensity h λ` for `λ > 0` and `IsHomogeneousReg` `h`. -/
theorem IsHomogeneousReg.integrable_priorDensity {m : ℕ} {κ : ℝ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hh : IsHomogeneousReg κ h) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (priorDensity h lam) volume :=
  (hh.integrable_exp_neg_mul hlam).div_const _

/-- Prior expectation `E_{p(w | λ)}[w] = ∫ w, priorDensity h λ w • w`. -/
def priorMean {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ) (lam : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  ∫ w : EuclideanSpace ℝ (Fin m), priorDensity h lam w • w

/-- Unfolding formula for `priorMean`. -/
theorem priorMean_def {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ) (lam : ℝ) :
    priorMean h lam = ∫ w : EuclideanSpace ℝ (Fin m), priorDensity h lam w • w := by
  rw [priorMean]

/-- Prior second-moment matrix `E_{p(w | λ)}[w wᵀ]` with `(i, j)`-entry
`∫ w, priorDensity h λ w * (w i * w j)`. -/
def priorSecondMoment {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ) (lam : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ∫ w : EuclideanSpace ℝ (Fin m), priorDensity h lam w * (w.ofLp i * w.ofLp j)

/-- Unfolding formula for `priorSecondMoment`. -/
theorem priorSecondMoment_def {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ) (lam : ℝ) :
    priorSecondMoment h lam =
      Matrix.of fun i j ↦
        ∫ w : EuclideanSpace ℝ (Fin m), priorDensity h lam w * (w.ofLp i * w.ofLp j) := by
  rw [priorSecondMoment]

/-- Entrywise evaluation of `priorSecondMoment`. -/
@[simp, grind =]
theorem priorSecondMoment_apply {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ) (lam : ℝ)
    (i j : Fin m) :
    priorSecondMoment h lam i j =
      ∫ w : EuclideanSpace ℝ (Fin m), priorDensity h lam w * (w.ofLp i * w.ofLp j) := by
  rw [priorSecondMoment_def, Matrix.of_apply]

/-! ### Gaussian regression likelihood, MAP loss, and marginal likelihood -/

/-- Single-observation Gaussian likelihood `p(y | φ, w) = (2π)^(-1/2) * exp (-(y - ⟪w, φ⟫)^2 / 2)`
(Eq. (1), `\label{eq: model}`). -/
def gaussianLikelihood {m : ℕ} (y : ℝ) (phi w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * (y - ⟪w, phi⟫) ^ 2)

/-- Unfolding formula for `gaussianLikelihood`. -/
theorem gaussianLikelihood_def {m : ℕ} (y : ℝ) (phi w : EuclideanSpace ℝ (Fin m)) :
    gaussianLikelihood y phi w =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * (y - ⟪w, phi⟫) ^ 2) := by
  rw [gaussianLikelihood]

/-- Joint i.i.d. Gaussian likelihood `p(y^n | Φ, w) = (2π)^(-n/2) * exp (-‖y - Φ w‖_2^2 / 2)`
for response `y : EuclideanSpace ℝ (Fin n)` and design matrix `Phi : Matrix (Fin n) (Fin m) ℝ`. -/
def iidGaussianLikelihood {n m : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (Phi : Matrix (Fin n) (Fin m) ℝ) (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (2 * Real.pi) ^ (-(n : ℝ) / 2) *
    Real.exp (-(1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin Phi w‖ ^ 2)

/-- Unfolding formula for `iidGaussianLikelihood`. -/
theorem iidGaussianLikelihood_def {n m : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (Phi : Matrix (Fin n) (Fin m) ℝ) (w : EuclideanSpace ℝ (Fin m)) :
    iidGaussianLikelihood y Phi w =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin Phi w‖ ^ 2) := by
  rw [iidGaussianLikelihood]

/-- Linear regression MAP loss function `L(w) = (1/2) * ‖y - Φ w‖_2^2 + λ * h w`
(Eq. (4), `\label{eq: linear regression loss function}`). -/
def mapLoss {n m : ℕ} (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (lam : ℝ) (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin Phi w‖ ^ 2 + lam * h w

/-- Unfolding formula for `mapLoss`. -/
theorem mapLoss_def {n m : ℕ} (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (lam : ℝ) (w : EuclideanSpace ℝ (Fin m)) :
    mapLoss y Phi h lam w =
      (1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin Phi w‖ ^ 2 + lam * h w := by
  rw [mapLoss]

/-- Marginal likelihood `Z(λ) = ∫ w, iidGaussianLikelihood y Phi w * priorDensity h λ w`
(Eq. (3), `\label{eq: marginal likelihood}`). -/
def marginalLikelihood {n m : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (Phi : Matrix (Fin n) (Fin m) ℝ) (h : EuclideanSpace ℝ (Fin m) → ℝ) (lam : ℝ) : ℝ :=
  ∫ w : EuclideanSpace ℝ (Fin m), iidGaussianLikelihood y Phi w * priorDensity h lam w

/-- Unfolding formula for `marginalLikelihood`. -/
theorem marginalLikelihood_def {n m : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (Phi : Matrix (Fin n) (Fin m) ℝ) (h : EuclideanSpace ℝ (Fin m) → ℝ) (lam : ℝ) :
    marginalLikelihood y Phi h lam =
      ∫ w : EuclideanSpace ℝ (Fin m), iidGaussianLikelihood y Phi w * priorDensity h lam w := by
  rw [marginalLikelihood]

/-- Equivalence between the product of i.i.d. single-sample Gaussian likelihoods and
`iidGaussianLikelihood`. -/
theorem prod_gaussianLikelihood_eq_iidGaussianLikelihood {n m : ℕ}
    (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ)
    (w : EuclideanSpace ℝ (Fin m)) :
    (∏ i : Fin n, gaussianLikelihood (y.ofLp i) (WithLp.toLp 2 (Phi i)) w) =
      iidGaussianLikelihood y Phi w := by
  simp only [gaussianLikelihood_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
    ← Real.exp_sum, iidGaussianLikelihood_def]
  congr 1
  · rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity),
      ← Real.rpow_neg (by positivity)]
    congr 1
    ring
  · congr 1
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlin : (Matrix.toEuclideanLin Phi w).ofLp i = ⟪w, WithLp.toLp 2 (Phi i)⟫ := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        PiLp.inner_apply]
    rw [hlin]

/-- Correspondence between the joint density `p(y^n | Φ, w) p(w | λ)` and `exp (-L(w))`
(Eqs. (1)–(4)). -/
theorem iidGaussianLikelihood_mul_priorDensity_eq {n m : ℕ}
    (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (lam : ℝ) (w : EuclideanSpace ℝ (Fin m)) :
    iidGaussianLikelihood y Phi w * priorDensity h lam w =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) / priorNormConst h lam *
        Real.exp (-mapLoss y Phi h lam w) := by
  rw [iidGaussianLikelihood_def, priorDensity_def, mapLoss_def]
  rw [show -((1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin Phi w‖ ^ 2 + lam * h w) =
    -(1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin Phi w‖ ^ 2 + (-lam * h w) by ring, Real.exp_add]
  ring

/-- Integral representation `Z(λ) = (2π)^(-n/2) / C(λ) * ∫ w, exp (-L(w))`. -/
theorem marginalLikelihood_eq_div_mul_integral_exp_neg_mapLoss {n m : ℕ}
    (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (lam : ℝ) :
    marginalLikelihood y Phi h lam =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) / priorNormConst h lam *
        ∫ w : EuclideanSpace ℝ (Fin m), Real.exp (-mapLoss y Phi h lam w) := by
  rw [marginalLikelihood_def, ← MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_congr_ae
    (Eventually.of_forall fun w ↦ iidGaussianLikelihood_mul_priorDensity_eq y Phi h lam w)

/-- Strict positivity of `marginalLikelihood` for any `IsHomogeneousReg` regularizer and `λ > 0`. -/
theorem IsHomogeneousReg.marginalLikelihood_pos {n m : ℕ} {κ : ℝ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hh : IsHomogeneousReg κ h)
    (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    0 < marginalLikelihood y Phi h lam := by
  rw [marginalLikelihood_eq_div_mul_integral_exp_neg_mapLoss]
  have hC : 0 < priorNormConst h lam := hh.priorNormConst_pos hlam
  refine mul_pos (div_pos (Real.rpow_pos_of_pos (by positivity) _) hC) ?_
  have hint : Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-mapLoss y Phi h lam w))
      volume := by
    refine (hh.integrable_exp_neg_mul hlam).mono' ?_ (Eventually.of_forall fun w ↦ ?_)
    · have hmeas : Measurable (fun w : EuclideanSpace ℝ (Fin m) ↦
          (1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin Phi w‖ ^ 2) := by
        have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin m) ↦
            (1 / 2 : ℝ) * ‖y - (Matrix.toEuclideanLin Phi).toContinuousLinearMap w‖ ^ 2) := by
          fun_prop
        exact hcont.measurable
      exact ((hmeas.add (hh.measurable.const_mul lam)).neg.exp).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, mapLoss_def]
      nlinarith [sq_nonneg ‖y - Matrix.toEuclideanLin Phi w‖]
  exact (MeasureTheory.integral_pos_iff_support_of_nonneg
    (fun _ ↦ (Real.exp_pos _).le) hint).mpr (by
      have hsupp : Function.support
          (fun w : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-mapLoss y Phi h lam w)) = univ :=
        Set.eq_univ_of_forall fun _ ↦ (Real.exp_pos _).ne'
      rw [hsupp]
      exact isOpen_univ.measure_pos volume univ_nonempty)

/-- ARD MAP sparsity property: for any homogeneous regularizer with `h w > 0` for `w ≠ 0`,
any `w ≠ 0` has `mapLoss y Phi h lam w > mapLoss y Phi h lam 0` for all sufficiently large `lam`. -/
theorem eventually_mapLoss_zero_lt_of_pos {n m : ℕ} {κ : ℝ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hh : IsAbsHomogeneous κ h)
    (hpos : ∀ w ≠ 0, 0 < h w) (y : EuclideanSpace ℝ (Fin n))
    (Phi : Matrix (Fin n) (Fin m) ℝ) {w : EuclideanSpace ℝ (Fin m)} (hw : w ≠ 0) :
    ∀ᶠ lam in atTop, mapLoss y Phi h lam 0 < mapLoss y Phi h lam w := by
  have hhw : 0 < h w := hpos w hw
  filter_upwards [eventually_gt_atTop ((1 / 2 : ℝ) * ‖y‖ ^ 2 / h w)] with lam hlam
  rw [mapLoss_def, mapLoss_def, map_zero, sub_zero, hh.map_zero, mul_zero, add_zero]
  have hmul : (1 / 2 : ℝ) * ‖y‖ ^ 2 < lam * h w := (div_lt_iff₀ hhw).mp hlam
  nlinarith [sq_nonneg ‖y - Matrix.toEuclideanLin Phi w‖]

/-- Exact finite-threshold ARD MAP sparsity for `κ = 1` norm regularizers (`‖w‖ ≤ h w`): when
`‖Φᵀ y‖_2 ≤ lam`, `0` is a global minimizer of `mapLoss`. -/
theorem isLeast_mapLoss_zero_of_nonneg {n m : ℕ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (hz : h 0 = 0)
    (hcoerc : ∀ w : EuclideanSpace ℝ (Fin m), ‖w‖ ≤ h w)
    (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ)
    {lam : ℝ} (hlam : ‖Matrix.toEuclideanLin Phiᵀ y‖ ≤ lam) :
    IsLeast (range (mapLoss y Phi h lam)) (mapLoss y Phi h lam 0) := by
  refine ⟨⟨0, rfl⟩, ?_⟩
  rintro _ ⟨w, rfl⟩
  rw [mapLoss_def, mapLoss_def, map_zero, sub_zero, hz, mul_zero, add_zero]
  have h_adj : ⟪y, Matrix.toEuclideanLin Phi w⟫ = ⟪Matrix.toEuclideanLin Phiᵀ y, w⟫ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    have h1 : ∑ i : Fin n, (Matrix.toEuclideanLin Phi w).ofLp i * y.ofLp i =
        ∑ i : Fin n, ∑ j : Fin m, Phi i j * w.ofLp j * y.ofLp i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul]
    have h2 : ∑ j : Fin m, w.ofLp j * (Matrix.toEuclideanLin Phiᵀ y).ofLp j =
        ∑ j : Fin m, ∑ i : Fin n, Phi i j * w.ofLp j * y.ofLp i := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [RCLike.inner_apply, conj_trivial]
    rw [h1, h2, Finset.sum_comm]
  have h_cs : ⟪y, Matrix.toEuclideanLin Phi w⟫ ≤ ‖Matrix.toEuclideanLin Phiᵀ y‖ * ‖w‖ := by
    rw [h_adj]
    exact real_inner_le_norm _ _
  have h_exp : ‖y - Matrix.toEuclideanLin Phi w‖ ^ 2 =
      ‖y‖ ^ 2 - 2 * ⟪y, Matrix.toEuclideanLin Phi w⟫ + ‖Matrix.toEuclideanLin Phi w‖ ^ 2 :=
    norm_sub_sq_real y (Matrix.toEuclideanLin Phi w)
  have h_lam_nonneg : 0 ≤ lam := (norm_nonneg _).trans hlam
  have h_prod : ‖Matrix.toEuclideanLin Phiᵀ y‖ * ‖w‖ ≤ lam * h w :=
    le_trans (mul_le_mul_of_nonneg_right hlam (norm_nonneg w))
      (mul_le_mul_of_nonneg_left (hcoerc w) h_lam_nonneg)
  nlinarith [sq_nonneg ‖Matrix.toEuclideanLin Phi w‖]

/-! ### Canonical regularizers: Ridge, Lasso, and Group Lasso -/

/-- Ridge regularizer `h(w) = (1/2) * ‖w‖_2^2` on `EuclideanSpace ℝ (Fin m)`. -/
def ridgeReg {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ‖w‖ ^ 2

/-- Unfolding formula for `ridgeReg`. -/
theorem ridgeReg_def {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) :
    ridgeReg w = (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
  rw [ridgeReg]

/-- Lasso regularizer `h(w) = ‖w‖_1 = ∑ i, |w_i|` on `EuclideanSpace ℝ (Fin m)`. -/
def lassoReg {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin m, |w.ofLp i|

/-- Unfolding formula for `lassoReg`. -/
theorem lassoReg_def {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) :
    lassoReg w = ∑ i : Fin m, |w.ofLp i| := by
  rw [lassoReg]

/-- Group-lasso regularizer (single group / no overlap) `h(w) = ‖w‖_2` on
`EuclideanSpace ℝ (Fin m)`. -/
def groupLassoReg {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖w‖

/-- Unfolding formula for `groupLassoReg`. -/
theorem groupLassoReg_def {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) :
    groupLassoReg w = ‖w‖ := by
  rw [groupLassoReg]

/-- Specialized marginal likelihood `Z_ridge(λ)` for the ridge regularizer
(`h(w) = ‖w‖_2^2 / 2`). -/
def marginalLikelihoodRidge {n m : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (Phi : Matrix (Fin n) (Fin m) ℝ) (lam : ℝ) : ℝ :=
  marginalLikelihood y Phi ridgeReg lam

/-- Unfolding formula for `marginalLikelihoodRidge`. -/
theorem marginalLikelihoodRidge_def {n m : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (Phi : Matrix (Fin n) (Fin m) ℝ) (lam : ℝ) :
    marginalLikelihoodRidge y Phi lam = marginalLikelihood y Phi ridgeReg lam := by
  rw [marginalLikelihoodRidge]

/-- Specialized marginal likelihood `Z_lasso(λ)` for the lasso regularizer (`h(w) = ‖w‖_1`). -/
def marginalLikelihoodLasso {n m : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (Phi : Matrix (Fin n) (Fin m) ℝ) (lam : ℝ) : ℝ :=
  marginalLikelihood y Phi lassoReg lam

/-- Unfolding formula for `marginalLikelihoodLasso`. -/
theorem marginalLikelihoodLasso_def {n m : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (Phi : Matrix (Fin n) (Fin m) ℝ) (lam : ℝ) :
    marginalLikelihoodLasso y Phi lam = marginalLikelihood y Phi lassoReg lam := by
  rw [marginalLikelihoodLasso]

/-- Specialized marginal likelihood `Z_GL(λ)` for the group-lasso regularizer (`h(w) = ‖w‖_2`). -/
def marginalLikelihoodGL {n m : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (Phi : Matrix (Fin n) (Fin m) ℝ) (lam : ℝ) : ℝ :=
  marginalLikelihood y Phi groupLassoReg lam

/-- Unfolding formula for `marginalLikelihoodGL`. -/
theorem marginalLikelihoodGL_def {n m : ℕ} (y : EuclideanSpace ℝ (Fin n))
    (Phi : Matrix (Fin n) (Fin m) ℝ) (lam : ℝ) :
    marginalLikelihoodGL y Phi lam = marginalLikelihood y Phi groupLassoReg lam := by
  rw [marginalLikelihoodGL]

/-! ### Whitening, Frobenius norm bridges, empirical Bayes optimality, and Conjecture 1 -/

/-- Feature-vector whitening condition `Φᵀ Φ = n I_m`
(Eq. (9), `\label{eq: whitening condition}`). -/
def IsWhitened {n m : ℕ} (Phi : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  Phiᵀ * Phi = (n : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)

/-- Unfolding formula for `IsWhitened`. -/
theorem isWhitened_def {n m : ℕ} (Phi : Matrix (Fin n) (Fin m) ℝ) :
    IsWhitened Phi = (Phiᵀ * Phi = (n : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
  rw [IsWhitened]

/-- Characterization of `IsWhitened`. -/
@[simp, grind =]
theorem isWhitened_iff {n m : ℕ} {Phi : Matrix (Fin n) (Fin m) ℝ} :
    IsWhitened Phi ↔ Phiᵀ * Phi = (n : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  rw [isWhitened_def]

/-- Whitened response vector `ỹ = n^(-1/2) * Φᵀ y` on `EuclideanSpace ℝ (Fin m)` (Theorem 1). -/
def whitenedResponse {n m : ℕ} (Phi : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  (Real.sqrt (n : ℝ))⁻¹ • Matrix.toEuclideanLin Phiᵀ y

/-- Unfolding formula for `whitenedResponse`. -/
theorem whitenedResponse_def {n m : ℕ} (Phi : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    whitenedResponse Phi y = (Real.sqrt (n : ℝ))⁻¹ • Matrix.toEuclideanLin Phiᵀ y := by
  rw [whitenedResponse]

/-- Squared canonical Frobenius norm `‖Φ‖_F^2 = ∑ i, ∑ j, Φ_{ij}^2`. -/
theorem frobenius_norm_sq_eq_sum {n m : ℕ} (Phi : Matrix (Fin n) (Fin m) ℝ) :
    ‖Phi‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin m, Phi i j ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin m, ‖Phi i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num

/-- Trace identity `‖Φ‖_F^2 = tr(Φᵀ Φ)`. -/
theorem frobenius_norm_sq_eq_trace_transpose_mul {n m : ℕ} (Phi : Matrix (Fin n) (Fin m) ℝ) :
    ‖Phi‖ ^ 2 = Matrix.trace (Phiᵀ * Phi) := by
  rw [frobenius_norm_sq_eq_sum]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

/-- Under the whitening condition `Φᵀ Φ = n I_m`, `‖Φ‖_F^2 = m * n`. -/
theorem IsWhitened.frobenius_norm_sq_eq {n m : ℕ} {Phi : Matrix (Fin n) (Fin m) ℝ}
    (hPhi : IsWhitened Phi) : ‖Phi‖ ^ 2 = (m : ℝ) * (n : ℝ) := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, isWhitened_iff.mp hPhi]
  simp [Matrix.trace, Matrix.diag, mul_comm]

/-- Under `IsWhitened Phi` with `0 < n` and `0 < m`, `0 < ‖Phi‖`. -/
theorem IsWhitened.frobenius_norm_pos {n m : ℕ} {Phi : Matrix (Fin n) (Fin m) ℝ}
    (hPhi : IsWhitened Phi) (hn : 0 < n) (hm : 0 < m) : 0 < ‖Phi‖ := by
  have hsq : 0 < ‖Phi‖ ^ 2 := by
    rw [hPhi.frobenius_norm_sq_eq]
    positivity
  exact lt_of_le_of_ne (norm_nonneg Phi) fun heq ↦ by simp [← heq] at hsq

/-- `lamStar` is the unique global maximizer of `Z` on `(0, ∞)`
(`argmax_{λ > 0} Z(λ) = {lamStar}`). -/
def IsEBUniqueMaximizer (Z : ℝ → ℝ) (lamStar : ℝ) : Prop :=
  lamStar ∈ Ioi (0 : ℝ) ∧ (∀ lam ∈ Ioi (0 : ℝ), Z lam ≤ Z lamStar) ∧
    ∀ lam ∈ Ioi (0 : ℝ), Z lamStar ≤ Z lam → lam = lamStar

/-- Unfolding formula for `IsEBUniqueMaximizer`. -/
theorem isEBUniqueMaximizer_def (Z : ℝ → ℝ) (lamStar : ℝ) :
    IsEBUniqueMaximizer Z lamStar =
      (lamStar ∈ Ioi (0 : ℝ) ∧ (∀ lam ∈ Ioi (0 : ℝ), Z lam ≤ Z lamStar) ∧
        ∀ lam ∈ Ioi (0 : ℝ), Z lamStar ≤ Z lam → lam = lamStar) := by
  rw [IsEBUniqueMaximizer]

/-- Characterization of `IsEBUniqueMaximizer`. -/
@[simp, grind =]
theorem isEBUniqueMaximizer_iff {Z : ℝ → ℝ} {lamStar : ℝ} :
    IsEBUniqueMaximizer Z lamStar ↔
      0 < lamStar ∧ (∀ lam > 0, Z lam ≤ Z lamStar) ∧
        ∀ lam > 0, Z lamStar ≤ Z lam → lam = lamStar := by
  rw [isEBUniqueMaximizer_def]
  rfl

/-- Divergent empirical Bayes maximizer (`λ̂ = ∞`, ARD regime): `Z` has no finite global maximizer
on `(0, ∞)` and converges as `λ → +∞` to a finite limit strictly dominating `Z(λ)` for all `λ > 0`
(so every maximizing sequence on `(0, ∞)` diverges to `+∞`). -/
def IsEBDivergentMax (Z : ℝ → ℝ) : Prop :=
  ∃ L : ℝ, Tendsto Z atTop (𝓝 L) ∧ ∀ lam > 0, Z lam < L

/-- Unfolding formula for `IsEBDivergentMax`. -/
theorem isEBDivergentMax_def (Z : ℝ → ℝ) :
    IsEBDivergentMax Z = (∃ L : ℝ, Tendsto Z atTop (𝓝 L) ∧ ∀ lam > 0, Z lam < L) := by
  rw [IsEBDivergentMax]

/-- Characterization of `IsEBDivergentMax`. -/
@[simp, grind =]
theorem isEBDivergentMax_iff {Z : ℝ → ℝ} :
    IsEBDivergentMax Z ↔ ∃ L : ℝ, Tendsto Z atTop (𝓝 L) ∧ ∀ lam > 0, Z lam < L := by
  rw [isEBDivergentMax_def]

/-- If `IsEBDivergentMax Z` holds, `Z` attains no global maximum on `(0, ∞)`. -/
theorem IsEBDivergentMax.not_exists_maximizer {Z : ℝ → ℝ} (hZ : IsEBDivergentMax Z) :
    ¬ ∃ lamStar > 0, ∀ lam > 0, Z lam ≤ Z lamStar := by
  rintro ⟨lamStar, hpos, hmax⟩
  rcases isEBDivergentMax_iff.mp hZ with ⟨L, hlim, hlt⟩
  have hle : L ≤ Z lamStar := le_of_tendsto hlim
    (eventually_gt_atTop (0 : ℝ) |>.mono fun lam hlam ↦ hmax lam hlam)
  exact (hlt lamStar hpos).not_ge hle

/-- Conjecture 1 (`\label{conj: Z quasiconcavity}`) specialized to the ridge model: for all
positive dimensions `n, m ≥ 1`, design matrices `Φ`, and responses `y`, `Z_ridge` is quasiconcave
on `(0, ∞)`. -/
def ConjQuasiconcavityRidge : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ),
    QuasiconcaveOn ℝ (Ioi (0 : ℝ)) (marginalLikelihoodRidge y Phi)

/-- Unfolding formula for `ConjQuasiconcavityRidge`. -/
theorem conjQuasiconcavityRidge_def :
    ConjQuasiconcavityRidge =
      (∀ (n m : ℕ), 0 < n → 0 < m →
        ∀ (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ),
          QuasiconcaveOn ℝ (Ioi (0 : ℝ)) (marginalLikelihoodRidge y Phi)) := by
  rw [ConjQuasiconcavityRidge]

/-- Characterization of `ConjQuasiconcavityRidge`. -/
@[simp, grind =]
theorem conjQuasiconcavityRidge_iff :
    ConjQuasiconcavityRidge ↔
      ∀ (n m : ℕ), 0 < n → 0 < m →
        ∀ (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ),
          QuasiconcaveOn ℝ (Ioi (0 : ℝ)) (marginalLikelihoodRidge y Phi) := by
  rw [conjQuasiconcavityRidge_def]

/-- Conjecture 1 (`\label{conj: Z quasiconcavity}`) specialized to the lasso model: for all
positive dimensions `n, m ≥ 1`, design matrices `Φ`, and responses `y`, `Z_lasso` is quasiconcave
on `(0, ∞)`. -/
def ConjQuasiconcavityLasso : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ),
    QuasiconcaveOn ℝ (Ioi (0 : ℝ)) (marginalLikelihoodLasso y Phi)

/-- Unfolding formula for `ConjQuasiconcavityLasso`. -/
theorem conjQuasiconcavityLasso_def :
    ConjQuasiconcavityLasso =
      (∀ (n m : ℕ), 0 < n → 0 < m →
        ∀ (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ),
          QuasiconcaveOn ℝ (Ioi (0 : ℝ)) (marginalLikelihoodLasso y Phi)) := by
  rw [ConjQuasiconcavityLasso]

/-- Characterization of `ConjQuasiconcavityLasso`. -/
@[simp, grind =]
theorem conjQuasiconcavityLasso_iff :
    ConjQuasiconcavityLasso ↔
      ∀ (n m : ℕ), 0 < n → 0 < m →
        ∀ (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ),
          QuasiconcaveOn ℝ (Ioi (0 : ℝ)) (marginalLikelihoodLasso y Phi) := by
  rw [conjQuasiconcavityLasso_def]

/-- Conjecture 1 (`\label{conj: Z quasiconcavity}`) specialized to the group-lasso model: for all
positive dimensions `n, m ≥ 1`, design matrices `Φ`, and responses `y`, `Z_GL` is quasiconcave on
`(0, ∞)`. -/
def ConjQuasiconcavityGroupLasso : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ),
    QuasiconcaveOn ℝ (Ioi (0 : ℝ)) (marginalLikelihoodGL y Phi)

/-- Unfolding formula for `ConjQuasiconcavityGroupLasso`. -/
theorem conjQuasiconcavityGroupLasso_def :
    ConjQuasiconcavityGroupLasso =
      (∀ (n m : ℕ), 0 < n → 0 < m →
        ∀ (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ),
          QuasiconcaveOn ℝ (Ioi (0 : ℝ)) (marginalLikelihoodGL y Phi)) := by
  rw [ConjQuasiconcavityGroupLasso]

/-- Characterization of `ConjQuasiconcavityGroupLasso`. -/
@[simp, grind =]
theorem conjQuasiconcavityGroupLasso_iff :
    ConjQuasiconcavityGroupLasso ↔
      ∀ (n m : ℕ), 0 < n → 0 < m →
        ∀ (y : EuclideanSpace ℝ (Fin n)) (Phi : Matrix (Fin n) (Fin m) ℝ),
          QuasiconcaveOn ℝ (Ioi (0 : ℝ)) (marginalLikelihoodGL y Phi) := by
  rw [conjQuasiconcavityGroupLasso_def]

/-- Combined Conjecture 1 (`\label{conj: Z quasiconcavity}`): the marginal likelihood `Z(λ)` on
`(0, ∞)` is quasiconcave for ridge, lasso, and group lasso. -/
def ConjZQuasiconcavity : Prop :=
  ConjQuasiconcavityRidge ∧ ConjQuasiconcavityLasso ∧ ConjQuasiconcavityGroupLasso

/-- Unfolding formula for `ConjZQuasiconcavity`. -/
theorem conjZQuasiconcavity_def :
    ConjZQuasiconcavity =
      (ConjQuasiconcavityRidge ∧ ConjQuasiconcavityLasso ∧ ConjQuasiconcavityGroupLasso) := by
  rw [ConjZQuasiconcavity]

/-- Characterization of `ConjZQuasiconcavity`. -/
@[simp, grind =]
theorem conjZQuasiconcavity_iff :
    ConjZQuasiconcavity ↔
      ConjQuasiconcavityRidge ∧ ConjQuasiconcavityLasso ∧ ConjQuasiconcavityGroupLasso := by
  rw [conjZQuasiconcavity_def]

end Papers.arxiv_2501_11280

end
