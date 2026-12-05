module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Pacheco-Pozo, Igor M. Sokolov, Ralf
   Metzler, Diego Krapf, "Heterogeneous diffusion in an harmonic potential: the role of the
   interpretation", arXiv:2505.13363 (v1), https://arxiv.org/abs/2505.13363. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_13363.PiecewiseConstantOU

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Probability Conservation and Moments for Piecewise-Constant Heterogeneous OU

Formalizes the normalization, negative half-line probability conservation, and exact first and
second moments (mean and MSD) of the piecewise-constant heterogeneous Ornstein–Uhlenbeck process
from Section 4 (`adrian_ou.tex`, lines 308–310 and 396–422,
Eqs. (21)–(24)) of `arXiv:2505.13363v1`.

## Main declarations

- `integrable_gaussianPDFReal_zero`, `integrable_mul_gaussianPDFReal_zero`,
  `integrable_sq_mul_gaussianPDFReal_zero`, `ouVar_pos`, `ouVar_coe`: Gaussian integrability
  and Ornstein–Uhlenbeck variance helpers.
- `integral_Iio_piecewiseTimePdf_eq_beta`, `integral_piecewiseTimePdf_eq_one`,
  `integral_Iio_piecewiseStationaryPdf_eq_beta`, `integral_piecewiseStationaryPdf_eq_one`:
  total normalization and $\tau$- and $t$-independent negative half-line probability $\beta(\alpha)$
  for both time-dependent and stationary distributions.
- `piecewiseMeanCoeff`, `piecewiseMeanCoeff_ito`, `piecewiseMeanCoeff_pos_iff`:
  mean prefactor $A(\alpha) = \sqrt{2/\pi}[\sqrt{D_+} - \beta(\alpha)(\sqrt{D_+} + \sqrt{D_-})]$
  (Eq. (23)), vanishing Itô drift $A(0) = 0$, and direction of initial drift toward the larger
  diffusivity for $\alpha > 0$.
- `piecewiseMsdCoeff`, `piecewiseMsdCoeff_pos`: MSD prefactor
  $B(\alpha) = D_+ + \beta(\alpha)(D_- - D_+)$ (Eq. (24)) and strict positivity.
- `integral_mul_piecewiseTimePdf`, `integral_sq_mul_piecewiseTimePdf`,
  `tendsto_piecewiseTimePdf_mean_atTop`, `tendsto_piecewiseTimePdf_msd_atTop`:
  exact time-dependent mean $\langle x(t) \rangle_{x_0=0} = A(\alpha)[\tau S(t)]^{1/2}$ (Eq. (21)),
  MSD $\langle x^2(t) \rangle_{x_0=0} = B(\alpha)\tau S(t)$ (Eq. (22)), and steady-state limits.

## Source correspondence

- `adrian_ou.tex` Section 4 (lines 308–310, 396–422), Eqs. (21)–(24).
-/

@[expose] public section

namespace Papers.arxiv_2505_13363

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal ENNReal

/-- Integrability of `gaussianPDFReal 0 v` on `ℝ` for `0 < v`. -/
theorem integrable_gaussianPDFReal_zero {v : ℝ≥0} (hv : 0 < v) :
    Integrable (gaussianPDFReal 0 v) := by
  have hv' : (0 : ℝ) < v := hv
  have hb : 0 < (2 * (v : ℝ))⁻¹ := inv_pos.mpr (by positivity)
  have h := (integrable_exp_neg_mul_sq hb).const_mul (√(2 * Real.pi * v))⁻¹
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  rw [gaussianPDFReal_def]
  simp only [sub_zero]
  congr 2
  ring

/-- Integrability of `x ↦ x * gaussianPDFReal 0 v x` on `ℝ` for `0 < v`. -/
theorem integrable_mul_gaussianPDFReal_zero {v : ℝ≥0} (hv : 0 < v) :
    Integrable (fun x ↦ x * gaussianPDFReal 0 v x) := by
  have hv' : (0 : ℝ) < v := hv
  have hb : 0 < (2 * (v : ℝ))⁻¹ := inv_pos.mpr (by positivity)
  have h := (integrable_mul_exp_neg_mul_sq hb).const_mul (√(2 * Real.pi * v))⁻¹
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  rw [gaussianPDFReal_def]
  simp only [sub_zero]
  have harg : -(2 * (v : ℝ))⁻¹ * x ^ 2 = -(x ^ 2) / (2 * (v : ℝ)) := by ring
  rw [harg]
  ring

/-- Integrability of `x ↦ x ^ 2 * gaussianPDFReal 0 v x` on `ℝ` for `0 < v`. -/
theorem integrable_sq_mul_gaussianPDFReal_zero {v : ℝ≥0} (hv : 0 < v) :
    Integrable (fun x ↦ x ^ 2 * gaussianPDFReal 0 v x) := by
  have hv' : (0 : ℝ) < v := hv
  have hb : 0 < (2 * (v : ℝ))⁻¹ := inv_pos.mpr (by positivity)
  have h := (integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)).const_mul
    (√(2 * Real.pi * v))⁻¹
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  rw [gaussianPDFReal_def]
  simp only [sub_zero, Real.rpow_two]
  have harg : -(2 * (v : ℝ))⁻¹ * x ^ 2 = -(x ^ 2) / (2 * (v : ℝ)) := by ring
  rw [harg]
  ring

/-- Variance parameter positivity for the homogeneous OU components. -/
theorem ouVar_pos {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (ht : 0 < t) :
    0 < ornsteinUhlenbeckVar (1 / τ) (Real.sqrt (2 * D)) t := by
  rw [← NNReal.coe_pos, coe_ornsteinUhlenbeckVar (one_div_pos.mpr hτ) ht.le,
    Real.sq_sqrt (by positivity)]
  have hS := ouTimeScale_pos hτ ht
  rw [ouTimeScale_apply] at hS
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hval : 2 * D / (2 * (1 / τ)) * (1 - Real.exp (-2 * (1 / τ) * t)) =
      D * τ * (1 - Real.exp (-2 * t / τ)) := by
    have hexp : -2 * (1 / τ) * t = -2 * t / τ := by ring
    rw [hexp]
    field_simp [hτ0]
  rw [hval]
  positivity

/-- Variance parameter coercion for the homogeneous OU components. -/
theorem ouVar_coe {D τ t : ℝ} (hD : 0 < D) (hτ : 0 < τ) (ht : 0 ≤ t) :
    (ornsteinUhlenbeckVar (1 / τ) (Real.sqrt (2 * D)) t : ℝ) = D * τ * ouTimeScale τ t := by
  rw [coe_ornsteinUhlenbeckVar (one_div_pos.mpr hτ) ht, Real.sq_sqrt (by positivity),
    ouTimeScale_apply]
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hexp : -2 * (1 / τ) * t = -2 * t / τ := by ring
  rw [hexp]
  field_simp [hτ0]

/-- Probability of finding the particle in $x < 0$ equals $\beta(\alpha)$ for all $t > 0$ and
$\tau > 0$ (Section 4). -/
theorem integral_Iio_piecewiseTimePdf_eq_beta {DMinus DPlus τ t : ℝ} (hDm : 0 < DMinus)
    (hτ : 0 < τ) (ht : 0 < t) (α : ℝ) :
    ∫ x in Iio (0 : ℝ), piecewiseTimePdf DMinus DPlus τ α t x =
      negHalfLineProbConstTau DMinus DPlus α := by
  have heq : EqOn (piecewiseTimePdf DMinus DPlus τ α t)
      (fun x ↦ 2 * negHalfLineProbConstTau DMinus DPlus α *
        gaussianPDFReal 0 (ornsteinUhlenbeckVar (1 / τ) (Real.sqrt (2 * DMinus)) t) x)
      (Iio 0) := by
    intro x hx
    rw [piecewiseTimePdf_of_neg hx, homogeneousOUPdf_eq_gaussianPDFReal hDm hτ ht.le x]
  rw [setIntegral_congr_fun measurableSet_Iio heq,
    MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_Iic_eq_integral_Iio,
    integral_Iic_gaussianPDFReal_zero (ouVar_pos hDm hτ ht)]
  ring

/-- Total normalization $\int_{-\infty}^\infty p_{x_0=0}(x,t)\,dx = 1$ for $D_\pm > 0, \tau > 0,
t > 0$. -/
theorem integral_piecewiseTimePdf_eq_one {DMinus DPlus τ t : ℝ} (hDm : 0 < DMinus)
    (hDp : 0 < DPlus) (hτ : 0 < τ) (ht : 0 < t) (α : ℝ) :
    ∫ x, piecewiseTimePdf DMinus DPlus τ α t x = 1 := by
  have heq_m : EqOn (piecewiseTimePdf DMinus DPlus τ α t)
      (fun x ↦ 2 * negHalfLineProbConstTau DMinus DPlus α *
        gaussianPDFReal 0 (ornsteinUhlenbeckVar (1 / τ) (Real.sqrt (2 * DMinus)) t) x)
      (Iio 0) := by
    intro x hx
    rw [piecewiseTimePdf_of_neg hx, homogeneousOUPdf_eq_gaussianPDFReal hDm hτ ht.le x]
  have heq_pos : EqOn (piecewiseTimePdf DMinus DPlus τ α t)
      (fun x ↦ 2 * (1 - negHalfLineProbConstTau DMinus DPlus α) *
        gaussianPDFReal 0 (ornsteinUhlenbeckVar (1 / τ) (Real.sqrt (2 * DPlus)) t) x)
      (Ioi 0) := by
    intro x hx
    rw [piecewiseTimePdf_of_nonneg hx.le, homogeneousOUPdf_eq_gaussianPDFReal hDp hτ ht.le x]
  have hint_pos : ∫ x in Ioi (0 : ℝ), piecewiseTimePdf DMinus DPlus τ α t x =
      1 - negHalfLineProbConstTau DMinus DPlus α := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq_pos,
      MeasureTheory.integral_const_mul,
      integral_Ioi_gaussianPDFReal_zero (ouVar_pos hDp hτ ht)]
    ring
  have hint_m_io : IntegrableOn (piecewiseTimePdf DMinus DPlus τ α t) (Iio 0) :=
    ((integrable_gaussianPDFReal_zero (ouVar_pos hDm hτ ht)).const_mul _).integrableOn.congr_fun
      heq_m.symm measurableSet_Iio
  have hint_m : IntegrableOn (piecewiseTimePdf DMinus DPlus τ α t) (Iic 0) := by
    have hunion : Iic (0 : ℝ) = Iio 0 ∪ {0} := Iio_union_right.symm
    rw [hunion]
    exact hint_m_io.union (integrableOn_singleton (hfx := eNorm_ne_top)
      (hx := by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top))
  have hint_p : IntegrableOn (piecewiseTimePdf DMinus DPlus τ α t) (Ioi 0) :=
    ((integrable_gaussianPDFReal_zero (ouVar_pos hDp hτ ht)).const_mul _).integrableOn.congr_fun
      heq_pos.symm measurableSet_Ioi
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi,
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_m hint_p,
    MeasureTheory.integral_Iic_eq_integral_Iio,
    integral_Iio_piecewiseTimePdf_eq_beta hDm hτ ht α, hint_pos]
  ring

/-- Stationary negative half-line probability $\int_{-\infty}^0 p_{\mathrm{st}}(x)\,dx =
\beta(\alpha)$ (Section 4, line 308). -/
theorem integral_Iio_piecewiseStationaryPdf_eq_beta {DMinus DPlus τ : ℝ} (hDm : 0 < DMinus)
    (hτ : 0 < τ) (α : ℝ) :
    ∫ x in Iio (0 : ℝ), piecewiseStationaryPdf DMinus DPlus τ α x =
      negHalfLineProbConstTau DMinus DPlus α := by
  have hv_pos : 0 < Real.toNNReal (DMinus * τ) := by
    rw [← NNReal.coe_pos, Real.coe_toNNReal _ (by positivity)]
    positivity
  have heq : EqOn (piecewiseStationaryPdf DMinus DPlus τ α)
      (fun x ↦ 2 * negHalfLineProbConstTau DMinus DPlus α *
        gaussianPDFReal 0 (Real.toNNReal (DMinus * τ)) x) (Iio 0) := by
    intro x hx
    rw [piecewiseStationaryPdf_of_neg hx, homogeneousOUStationaryPdf_eq_gaussianPDFReal hDm hτ x]
  rw [setIntegral_congr_fun measurableSet_Iio heq,
    MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_Iic_eq_integral_Iio,
    integral_Iic_gaussianPDFReal_zero hv_pos]
  ring

/-- Total normalization $\int_{-\infty}^\infty p_{\mathrm{st}}(x)\,dx = 1$ for $D_\pm > 0,
\tau > 0$ (Eq. (17)). -/
theorem integral_piecewiseStationaryPdf_eq_one {DMinus DPlus τ : ℝ} (hDm : 0 < DMinus)
    (hDp : 0 < DPlus) (hτ : 0 < τ) (α : ℝ) :
    ∫ x, piecewiseStationaryPdf DMinus DPlus τ α x = 1 := by
  have hvm : 0 < Real.toNNReal (DMinus * τ) := by
    rw [← NNReal.coe_pos, Real.coe_toNNReal _ (by positivity)]; positivity
  have hvp : 0 < Real.toNNReal (DPlus * τ) := by
    rw [← NNReal.coe_pos, Real.coe_toNNReal _ (by positivity)]; positivity
  have heq_m : EqOn (piecewiseStationaryPdf DMinus DPlus τ α)
      (fun x ↦ 2 * negHalfLineProbConstTau DMinus DPlus α *
        gaussianPDFReal 0 (Real.toNNReal (DMinus * τ)) x) (Iio 0) := by
    intro x hx
    rw [piecewiseStationaryPdf_of_neg hx, homogeneousOUStationaryPdf_eq_gaussianPDFReal hDm hτ x]
  have heq_p : EqOn (piecewiseStationaryPdf DMinus DPlus τ α)
      (fun x ↦ 2 * (1 - negHalfLineProbConstTau DMinus DPlus α) *
        gaussianPDFReal 0 (Real.toNNReal (DPlus * τ)) x) (Ioi 0) := by
    intro x hx
    rw [piecewiseStationaryPdf_of_nonneg hx.le,
      homogeneousOUStationaryPdf_eq_gaussianPDFReal hDp hτ x]
  have hint_pos : ∫ x in Ioi (0 : ℝ), piecewiseStationaryPdf DMinus DPlus τ α x =
      1 - negHalfLineProbConstTau DMinus DPlus α := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq_p,
      MeasureTheory.integral_const_mul,
      integral_Ioi_gaussianPDFReal_zero hvp]
    ring
  have hint_m_io : IntegrableOn (piecewiseStationaryPdf DMinus DPlus τ α) (Iio 0) :=
    ((integrable_gaussianPDFReal_zero hvm).const_mul _).integrableOn.congr_fun
      heq_m.symm measurableSet_Iio
  have hint_m : IntegrableOn (piecewiseStationaryPdf DMinus DPlus τ α) (Iic 0) := by
    have hunion : Iic (0 : ℝ) = Iio 0 ∪ {0} := Iio_union_right.symm
    rw [hunion]
    exact hint_m_io.union (integrableOn_singleton (hfx := eNorm_ne_top)
      (hx := by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top))
  have hint_p : IntegrableOn (piecewiseStationaryPdf DMinus DPlus τ α) (Ioi 0) :=
    ((integrable_gaussianPDFReal_zero hvp).const_mul _).integrableOn.congr_fun
      heq_p.symm measurableSet_Ioi
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi,
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_m hint_p,
    MeasureTheory.integral_Iic_eq_integral_Iio,
    integral_Iio_piecewiseStationaryPdf_eq_beta hDm hτ α, hint_pos]
  ring

/-- Mean prefactor $A(\alpha) = \sqrt{2/\pi}[\sqrt{D_+} - \beta(\alpha)(\sqrt{D_+} + \sqrt{D_-})]$
(Eq. (23)). -/
noncomputable def piecewiseMeanCoeff (DMinus DPlus α : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) *
    (Real.sqrt DPlus - negHalfLineProbConstTau DMinus DPlus α *
      (Real.sqrt DPlus + Real.sqrt DMinus))

lemma piecewiseMeanCoeff_def (DMinus DPlus : ℝ) :
    piecewiseMeanCoeff DMinus DPlus = fun α ↦
      Real.sqrt (2 / Real.pi) *
        (Real.sqrt DPlus - negHalfLineProbConstTau DMinus DPlus α *
          (Real.sqrt DPlus + Real.sqrt DMinus)) := rfl

lemma piecewiseMeanCoeff_apply (DMinus DPlus α : ℝ) :
    piecewiseMeanCoeff DMinus DPlus α =
      Real.sqrt (2 / Real.pi) *
        (Real.sqrt DPlus - negHalfLineProbConstTau DMinus DPlus α *
          (Real.sqrt DPlus + Real.sqrt DMinus)) := rfl

/-- In the Itô interpretation ($\alpha = 0$), the drift prefactor $A(0)$ vanishes identically
(Section 4, line 418). -/
@[simp]
theorem piecewiseMeanCoeff_ito {DMinus DPlus : ℝ} (hDm : 0 < DMinus) (hDp : 0 < DPlus) :
    piecewiseMeanCoeff DMinus DPlus 0 = 0 := by
  rw [piecewiseMeanCoeff_apply, negHalfLineProbConstTau_ito hDm hDp]
  have hsum_ne : Real.sqrt DPlus + Real.sqrt DMinus ≠ 0 := by positivity
  field_simp [hsum_ne]
  ring

/-- Rational form of the mean prefactor:
$A(\alpha) = \sqrt{2/\pi}\,[\sqrt{D_+}(D_- / D_+)^{1/2-\alpha} - \sqrt{D_-}] /
[1 + (D_- / D_+)^{1/2-\alpha}]$. -/
theorem piecewiseMeanCoeff_eq_ratio {DMinus DPlus : ℝ} (hDm : 0 < DMinus) (hDp : 0 < DPlus)
    (α : ℝ) :
    piecewiseMeanCoeff DMinus DPlus α =
      Real.sqrt (2 / Real.pi) *
        ((Real.sqrt DPlus * (DMinus / DPlus) ^ (1 / 2 - α) - Real.sqrt DMinus) /
          (1 + (DMinus / DPlus) ^ (1 / 2 - α))) := by
  have hr : 0 < (DMinus / DPlus) ^ (1 / 2 - α) := Real.rpow_pos_of_pos (div_pos hDm hDp) _
  have hne : 1 + (DMinus / DPlus) ^ (1 / 2 - α) ≠ 0 := by linarith
  rw [piecewiseMeanCoeff_apply, negHalfLineProbConstTau_apply]
  congr 1
  field_simp [hne]
  ring

/-- Sign of the mean prefactor $A(\alpha)$ for $\alpha > 0$: the particle drifts toward the
region with larger diffusivity ($A(\alpha) > 0 \iff D_+ > D_-$, Section 4, line 417). -/
theorem piecewiseMeanCoeff_pos_iff {DMinus DPlus α : ℝ} (hDm : 0 < DMinus) (hDp : 0 < DPlus)
    (hα : 0 < α) :
    0 < piecewiseMeanCoeff DMinus DPlus α ↔ DMinus < DPlus := by
  rw [piecewiseMeanCoeff_eq_ratio hDm hDp α]
  have hc : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hr_pos : 0 < DMinus / DPlus := div_pos hDm hDp
  have hden : 0 < 1 + (DMinus / DPlus) ^ (1 / 2 - α) := by
    linarith [Real.rpow_pos_of_pos hr_pos (1 / 2 - α)]
  rw [mul_pos_iff_of_pos_left hc, div_pos_iff_of_pos_right hden, sub_pos]
  have hsplit : (DMinus / DPlus) ^ (1 / 2 - α) =
      (Real.sqrt DMinus / Real.sqrt DPlus) * (DMinus / DPlus) ^ (-α) := by
    have hexp : (1 : ℝ) / 2 - α = 1 / 2 + (-α) := by ring
    rw [hexp, Real.rpow_add hr_pos, ← Real.sqrt_eq_rpow, Real.sqrt_div hDm.le]
  have hDp_s : 0 < Real.sqrt DPlus := Real.sqrt_pos.mpr hDp
  have hDm_s : 0 < Real.sqrt DMinus := Real.sqrt_pos.mpr hDm
  rw [hsplit]
  have hcancel : Real.sqrt DPlus * (Real.sqrt DMinus / Real.sqrt DPlus * (DMinus / DPlus) ^ (-α)) =
      Real.sqrt DMinus * (DMinus / DPlus) ^ (-α) := by
    field_simp [hDp_s.ne']
  rw [hcancel, lt_mul_iff_one_lt_right hDm_s]
  constructor
  · intro hpow
    by_contra hle
    push Not at hle
    have h1 : DMinus / DPlus ≥ 1 := (one_le_div hDp).mpr hle
    have h2 : (DMinus / DPlus) ^ (-α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
    linarith
  · intro hlt
    have h1 : DMinus / DPlus < 1 := (div_lt_one hDp).mpr hlt
    exact Real.one_lt_rpow_of_pos_of_lt_one_of_neg hr_pos h1 (by linarith)

/-- MSD prefactor $B(\alpha) = D_+ + \beta(\alpha)(D_- - D_+)$ (Eq. (24)). -/
noncomputable def piecewiseMsdCoeff (DMinus DPlus α : ℝ) : ℝ :=
  DPlus + negHalfLineProbConstTau DMinus DPlus α * (DMinus - DPlus)

lemma piecewiseMsdCoeff_def (DMinus DPlus : ℝ) :
    piecewiseMsdCoeff DMinus DPlus = fun α ↦
      DPlus + negHalfLineProbConstTau DMinus DPlus α * (DMinus - DPlus) := rfl

lemma piecewiseMsdCoeff_apply (DMinus DPlus α : ℝ) :
    piecewiseMsdCoeff DMinus DPlus α =
      DPlus + negHalfLineProbConstTau DMinus DPlus α * (DMinus - DPlus) := rfl

/-- Strict positivity $B(\alpha) > 0$ for $D_- > 0$ and $D_+ > 0$. -/
theorem piecewiseMsdCoeff_pos {DMinus DPlus : ℝ} (hDm : 0 < DMinus) (hDp : 0 < DPlus) (α : ℝ) :
    0 < piecewiseMsdCoeff DMinus DPlus α := by
  have hmem := negHalfLineProbConstTau_mem_Ioo hDm hDp α
  rw [piecewiseMsdCoeff_apply]
  have hconv : DPlus + negHalfLineProbConstTau DMinus DPlus α * (DMinus - DPlus) =
      (1 - negHalfLineProbConstTau DMinus DPlus α) * DPlus +
        negHalfLineProbConstTau DMinus DPlus α * DMinus := by ring
  rw [hconv]
  have h1 : 0 < 1 - negHalfLineProbConstTau DMinus DPlus α := by linarith [hmem.2]
  have h2 : 0 < negHalfLineProbConstTau DMinus DPlus α := hmem.1
  positivity

/-- Exact time-dependent mean
$\langle x(t) \rangle_{x_0=0} = A(\alpha)[\tau(1 - e^{-2t/\tau})]^{1/2}$ (Eq. (21)). -/
theorem integral_mul_piecewiseTimePdf {DMinus DPlus τ t : ℝ} (hDm : 0 < DMinus) (hDp : 0 < DPlus)
    (hτ : 0 < τ) (ht : 0 < t) (α : ℝ) :
    ∫ x, x * piecewiseTimePdf DMinus DPlus τ α t x =
      piecewiseMeanCoeff DMinus DPlus α * Real.sqrt (τ * ouTimeScale τ t) := by
  have hS : 0 < ouTimeScale τ t := ouTimeScale_pos hτ ht
  let vm := ornsteinUhlenbeckVar (1 / τ) (Real.sqrt (2 * DMinus)) t
  let vp := ornsteinUhlenbeckVar (1 / τ) (Real.sqrt (2 * DPlus)) t
  let β := negHalfLineProbConstTau DMinus DPlus α
  have heq_m : EqOn (fun x ↦ x * piecewiseTimePdf DMinus DPlus τ α t x)
      (fun x ↦ (2 * β) * (x * gaussianPDFReal 0 vm x)) (Iio 0) := by
    intro x hx
    dsimp only
    rw [piecewiseTimePdf_of_neg hx, homogeneousOUPdf_eq_gaussianPDFReal hDm hτ ht.le x]
    ring
  have heq_p : EqOn (fun x ↦ x * piecewiseTimePdf DMinus DPlus τ α t x)
      (fun x ↦ (2 * (1 - β)) * (x * gaussianPDFReal 0 vp x)) (Ioi 0) := by
    intro x hx
    dsimp only
    rw [piecewiseTimePdf_of_nonneg hx.le, homogeneousOUPdf_eq_gaussianPDFReal hDp hτ ht.le x]
    ring
  have hint_m_io : IntegrableOn (fun x ↦ x * piecewiseTimePdf DMinus DPlus τ α t x) (Iio 0) :=
    ((integrable_mul_gaussianPDFReal_zero (ouVar_pos hDm hτ ht)).const_mul
      _).integrableOn.congr_fun heq_m.symm measurableSet_Iio
  have hint_m : IntegrableOn (fun x ↦ x * piecewiseTimePdf DMinus DPlus τ α t x) (Iic 0) := by
    have hunion : Iic (0 : ℝ) = Iio 0 ∪ {0} := Iio_union_right.symm
    rw [hunion]
    exact hint_m_io.union (integrableOn_singleton (hfx := eNorm_ne_top)
      (hx := by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top))
  have hint_p : IntegrableOn (fun x ↦ x * piecewiseTimePdf DMinus DPlus τ α t x) (Ioi 0) :=
    ((integrable_mul_gaussianPDFReal_zero (ouVar_pos hDp hτ ht)).const_mul
      _).integrableOn.congr_fun heq_p.symm measurableSet_Ioi
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi,
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_m hint_p,
    MeasureTheory.integral_Iic_eq_integral_Iio,
    setIntegral_congr_fun measurableSet_Iio heq_m,
    setIntegral_congr_fun measurableSet_Ioi heq_p,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_Iic_eq_integral_Iio,
    integral_Iic_mul_gaussianPDFReal_zero (ouVar_pos hDm hτ ht),
    integral_Ioi_mul_gaussianPDFReal_zero (ouVar_pos hDp hτ ht),
    ouVar_coe hDm hτ ht.le, ouVar_coe hDp hτ ht.le, piecewiseMeanCoeff_apply]
  have hsm : Real.sqrt (DMinus * τ * ouTimeScale τ t / (2 * Real.pi)) =
      Real.sqrt DMinus * Real.sqrt (2 / Real.pi) * Real.sqrt (τ * ouTimeScale τ t) / 2 := by
    rw [Real.sqrt_div (by positivity), mul_assoc, Real.sqrt_mul hDm.le,
      Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    calc
      Real.sqrt DMinus * Real.sqrt (τ * ouTimeScale τ t) / (Real.sqrt 2 * Real.sqrt Real.pi)
        = Real.sqrt DMinus * (Real.sqrt 2 / Real.sqrt Real.pi) *
            Real.sqrt (τ * ouTimeScale τ t) / (Real.sqrt 2 ^ 2) := by
          field_simp [h2ne]
      _ = Real.sqrt DMinus * (Real.sqrt 2 / Real.sqrt Real.pi) *
            Real.sqrt (τ * ouTimeScale τ t) / 2 := by rw [h2]
  have hsp : Real.sqrt (DPlus * τ * ouTimeScale τ t / (2 * Real.pi)) =
      Real.sqrt DPlus * Real.sqrt (2 / Real.pi) * Real.sqrt (τ * ouTimeScale τ t) / 2 := by
    rw [Real.sqrt_div (by positivity), mul_assoc, Real.sqrt_mul hDp.le,
      Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    calc
      Real.sqrt DPlus * Real.sqrt (τ * ouTimeScale τ t) / (Real.sqrt 2 * Real.sqrt Real.pi)
        = Real.sqrt DPlus * (Real.sqrt 2 / Real.sqrt Real.pi) *
            Real.sqrt (τ * ouTimeScale τ t) / (Real.sqrt 2 ^ 2) := by
          field_simp [h2ne]
      _ = Real.sqrt DPlus * (Real.sqrt 2 / Real.sqrt Real.pi) *
            Real.sqrt (τ * ouTimeScale τ t) / 2 := by rw [h2]
  rw [hsm, hsp]
  dsimp [β]
  ring

/-- Exact time-dependent MSD $\langle x^2(t) \rangle_{x_0=0} = B(\alpha)\tau(1 - e^{-2t/\tau})$
(Eq. (22)). -/
theorem integral_sq_mul_piecewiseTimePdf {DMinus DPlus τ t : ℝ} (hDm : 0 < DMinus)
    (hDp : 0 < DPlus) (hτ : 0 < τ) (ht : 0 < t) (α : ℝ) :
    ∫ x, x ^ 2 * piecewiseTimePdf DMinus DPlus τ α t x =
      piecewiseMsdCoeff DMinus DPlus α * (τ * ouTimeScale τ t) := by
  let vm := ornsteinUhlenbeckVar (1 / τ) (Real.sqrt (2 * DMinus)) t
  let vp := ornsteinUhlenbeckVar (1 / τ) (Real.sqrt (2 * DPlus)) t
  let β := negHalfLineProbConstTau DMinus DPlus α
  have heq_m : EqOn (fun x ↦ x ^ 2 * piecewiseTimePdf DMinus DPlus τ α t x)
      (fun x ↦ (2 * β) * (x ^ 2 * gaussianPDFReal 0 vm x)) (Iio 0) := by
    intro x hx
    dsimp only
    rw [piecewiseTimePdf_of_neg hx, homogeneousOUPdf_eq_gaussianPDFReal hDm hτ ht.le x]
    ring
  have heq_p : EqOn (fun x ↦ x ^ 2 * piecewiseTimePdf DMinus DPlus τ α t x)
      (fun x ↦ (2 * (1 - β)) * (x ^ 2 * gaussianPDFReal 0 vp x)) (Ioi 0) := by
    intro x hx
    dsimp only
    rw [piecewiseTimePdf_of_nonneg hx.le, homogeneousOUPdf_eq_gaussianPDFReal hDp hτ ht.le x]
    ring
  have hint_m_io : IntegrableOn (fun x ↦ x ^ 2 * piecewiseTimePdf DMinus DPlus τ α t x) (Iio 0) :=
    ((integrable_sq_mul_gaussianPDFReal_zero (ouVar_pos hDm hτ ht)).const_mul
      _).integrableOn.congr_fun heq_m.symm measurableSet_Iio
  have hint_m : IntegrableOn (fun x ↦ x ^ 2 * piecewiseTimePdf DMinus DPlus τ α t x) (Iic 0) := by
    have hunion : Iic (0 : ℝ) = Iio 0 ∪ {0} := Iio_union_right.symm
    rw [hunion]
    exact hint_m_io.union (integrableOn_singleton (hfx := eNorm_ne_top)
      (hx := by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top))
  have hint_p : IntegrableOn (fun x ↦ x ^ 2 * piecewiseTimePdf DMinus DPlus τ α t x) (Ioi 0) :=
    ((integrable_sq_mul_gaussianPDFReal_zero (ouVar_pos hDp hτ ht)).const_mul
      _).integrableOn.congr_fun heq_p.symm measurableSet_Ioi
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi,
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_m hint_p,
    MeasureTheory.integral_Iic_eq_integral_Iio,
    setIntegral_congr_fun measurableSet_Iio heq_m,
    setIntegral_congr_fun measurableSet_Ioi heq_p,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_Iic_eq_integral_Iio,
    integral_Iic_sq_mul_gaussianPDFReal_zero (ouVar_pos hDm hτ ht),
    integral_Ioi_sq_mul_gaussianPDFReal_zero (ouVar_pos hDp hτ ht),
    ouVar_coe hDm hτ ht.le, ouVar_coe hDp hτ ht.le, piecewiseMsdCoeff_apply]
  dsimp [β]
  ring

/-- Steady-state limit of the mean $\lim_{t \to \infty} \langle x(t) \rangle_{x_0=0} =
A(\alpha)\tau^{1/2}$ (Section 4, line 420). -/
theorem tendsto_piecewiseTimePdf_mean_atTop {DMinus DPlus τ : ℝ} (hDm : 0 < DMinus)
    (hDp : 0 < DPlus) (hτ : 0 < τ) (α : ℝ) :
    Tendsto (fun t ↦ ∫ x, x * piecewiseTimePdf DMinus DPlus τ α t x) atTop
      (𝓝 (piecewiseMeanCoeff DMinus DPlus α * Real.sqrt τ)) := by
  have hS : Tendsto (fun t ↦ τ * ouTimeScale τ t) atTop (𝓝 τ) := by
    simpa using (tendsto_ouTimeScale_atTop hτ).const_mul τ
  have hlim : Tendsto (fun t ↦ piecewiseMeanCoeff DMinus DPlus α *
      Real.sqrt (τ * ouTimeScale τ t)) atTop
      (𝓝 (piecewiseMeanCoeff DMinus DPlus α * Real.sqrt τ)) :=
    hS.sqrt.const_mul _
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (integral_mul_piecewiseTimePdf hDm hDp hτ ht α).symm

/-- Steady-state limit of the MSD $\lim_{t \to \infty} \langle x^2(t) \rangle_{x_0=0} =
B(\alpha)\tau$ (Section 4, line 421). -/
theorem tendsto_piecewiseTimePdf_msd_atTop {DMinus DPlus τ : ℝ} (hDm : 0 < DMinus)
    (hDp : 0 < DPlus) (hτ : 0 < τ) (α : ℝ) :
    Tendsto (fun t ↦ ∫ x, x ^ 2 * piecewiseTimePdf DMinus DPlus τ α t x) atTop
      (𝓝 (piecewiseMsdCoeff DMinus DPlus α * τ)) := by
  have hS : Tendsto (fun t ↦ τ * ouTimeScale τ t) atTop (𝓝 τ) := by
    simpa using (tendsto_ouTimeScale_atTop hτ).const_mul τ
  have hlim : Tendsto (fun t ↦ piecewiseMsdCoeff DMinus DPlus α * (τ * ouTimeScale τ t)) atTop
      (𝓝 (piecewiseMsdCoeff DMinus DPlus α * τ)) :=
    hS.const_mul _
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (integral_sq_mul_piecewiseTimePdf hDm hDp hτ ht α).symm

end Papers.arxiv_2505_13363
