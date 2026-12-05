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

public import Papers.arxiv_2505_13363.ConstantTemperatureOU
public import Papers.arxiv_2505_13363.PiecewiseConstantMoments

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Probability Conservation and Appendix D Moments at Constant Temperature

Formalizes the negative half-line probability, total normalization, and exact first and second
moments (mean and MSD) of the constant-temperature piecewise-constant heterogeneous
Ornstein–Uhlenbeck distribution from Section 5 (line 605) and Appendix D
(`adrian_ou.tex`, lines 906–923, Eqs. (D.1)–(D.2)) of
`arXiv:2505.13363v1`.

## Main declarations

- `integral_Iio_constTempTimePdf_eq_weight`: negative half-line probability
  $\int_{-\infty}^0 p^{\mathrm{T}}_{x_0=0}(x,t)\,dx = \eta(\alpha, t)$ (Section 5, line 605).
- `integral_constTempTimePdf_eq_one`: total normalization
  $\int_{-\infty}^\infty p^{\mathrm{T}}_{x_0=0}(x,t)\,dx = 1$.
- `constTempMeanFormula`, `integral_mul_constTempTimePdf`: exact time-dependent mean
  $\langle x(t) \rangle$ (Appendix D, Eq. (D.1)).
- `constTempMeanFormula_hanggiKlimontovich`: Hänggi–Klimontovich ($\alpha = 1$) simplification
  $\langle x(t) \rangle = \sqrt{2 D^* \tau^* / \pi}\,(\sqrt{S_+(t)} - \sqrt{S_-(t)})$.
- `constTempMsdFormula`, `integral_sq_mul_constTempTimePdf`: exact time-dependent MSD
  $\langle x^2(t) \rangle$ (Appendix D, Eq. (D.2)).
- `tendsto_constTempMeanFormula_atTop`, `tendsto_constTempMsdFormula_atTop`: long-time
  ($t \to \infty$) equilibrium limits of the mean and MSD.

## Source correspondence

- `adrian_ou.tex` Section 5 (line 605) and Appendix D
  (lines 906–923), Eqs. (D.1)–(D.2), `\label{ap:mean}`.
-/

@[expose] public section

namespace Papers.arxiv_2505_13363

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal ENNReal

private noncomputable def constTempVar (D DStarTauStar t : ℝ) : ℝ≥0 :=
  Real.toNNReal (DStarTauStar * constTempTimeScale D DStarTauStar t)

private lemma constTempVar_pos {D DStarTauStar t : ℝ} (hD : 0 < D) (hDT : 0 < DStarTauStar)
    (ht : 0 < t) :
    0 < constTempVar D DStarTauStar t := by
  have hS := constTempTimeScale_pos hD hDT ht
  rw [← NNReal.coe_pos, constTempVar, Real.coe_toNNReal _ (by positivity)]
  positivity

private lemma constTempVar_coe {D DStarTauStar t : ℝ} (hD : 0 < D) (hDT : 0 < DStarTauStar)
    (ht : 0 < t) :
    (constTempVar D DStarTauStar t : ℝ) = DStarTauStar * constTempTimeScale D DStarTauStar t := by
  have hS := constTempTimeScale_pos hD hDT ht
  rw [constTempVar, Real.coe_toNNReal _ (by positivity)]

private lemma constTempBranch_eq_gaussian {D DStarTauStar t : ℝ} (hD : 0 < D)
    (hDT : 0 < DStarTauStar) (ht : 0 < t) (x : ℝ) :
    (1 / Real.sqrt (2 * Real.pi * DStarTauStar * constTempTimeScale D DStarTauStar t)) *
        Real.exp (-(x ^ 2) / (2 * DStarTauStar * constTempTimeScale D DStarTauStar t)) =
      gaussianPDFReal 0 (constTempVar D DStarTauStar t) x := by
  rw [gaussianPDFReal_def, constTempVar_coe hD hDT ht]
  simp only [sub_zero, one_div, mul_assoc]

/-- Negative half-line probability
$\int_{-\infty}^0 p^{\mathrm{T}}_{x_0=0}(x,t)\,dx = \eta(\alpha, t)$
for $D_\pm > 0, D^*\tau^* > 0, t > 0$ (Section 5, line 605). -/
theorem integral_Iio_constTempTimePdf_eq_weight {DMinus DPlus DStarTauStar t : ℝ}
    (hDm : 0 < DMinus) (hDT : 0 < DStarTauStar) (ht : 0 < t) (α : ℝ) :
    ∫ x in Iio (0 : ℝ), constTempTimePdf DMinus DPlus DStarTauStar α t x =
      constTempTimeWeight DMinus DPlus DStarTauStar α t := by
  have heq : EqOn (constTempTimePdf DMinus DPlus DStarTauStar α t)
      (fun x ↦ 2 * constTempTimeWeight DMinus DPlus DStarTauStar α t *
        gaussianPDFReal 0 (constTempVar DMinus DStarTauStar t) x) (Iio 0) := by
    intro x hx
    dsimp only
    rw [constTempTimePdf_of_neg hx, ← constTempBranch_eq_gaussian hDm hDT ht x]
    ring
  rw [setIntegral_congr_fun measurableSet_Iio heq,
    MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_Iic_eq_integral_Iio,
    integral_Iic_gaussianPDFReal_zero (constTempVar_pos hDm hDT ht)]
  ring

/-- Total normalization $\int_{-\infty}^\infty p^{\mathrm{T}}_{x_0=0}(x,t)\,dx = 1$ for
$D_\pm > 0, D^*\tau^* > 0, t > 0$. -/
theorem integral_constTempTimePdf_eq_one {DMinus DPlus DStarTauStar t : ℝ} (hDm : 0 < DMinus)
    (hDp : 0 < DPlus) (hDT : 0 < DStarTauStar) (ht : 0 < t) (α : ℝ) :
    ∫ x, constTempTimePdf DMinus DPlus DStarTauStar α t x = 1 := by
  have heq_m : EqOn (constTempTimePdf DMinus DPlus DStarTauStar α t)
      (fun x ↦ 2 * constTempTimeWeight DMinus DPlus DStarTauStar α t *
        gaussianPDFReal 0 (constTempVar DMinus DStarTauStar t) x) (Iio 0) := by
    intro x hx
    dsimp only
    rw [constTempTimePdf_of_neg hx, ← constTempBranch_eq_gaussian hDm hDT ht x]
    ring
  have heq_p : EqOn (constTempTimePdf DMinus DPlus DStarTauStar α t)
      (fun x ↦ 2 * (1 - constTempTimeWeight DMinus DPlus DStarTauStar α t) *
        gaussianPDFReal 0 (constTempVar DPlus DStarTauStar t) x) (Ioi 0) := by
    intro x hx
    dsimp only
    rw [constTempTimePdf_of_nonneg hx.le, ← constTempBranch_eq_gaussian hDp hDT ht x]
    ring
  have hint_p_val : ∫ x in Ioi (0 : ℝ), constTempTimePdf DMinus DPlus DStarTauStar α t x =
      1 - constTempTimeWeight DMinus DPlus DStarTauStar α t := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq_p,
      MeasureTheory.integral_const_mul,
      integral_Ioi_gaussianPDFReal_zero (constTempVar_pos hDp hDT ht)]
    ring
  have hint_m_io : IntegrableOn (constTempTimePdf DMinus DPlus DStarTauStar α t) (Iio 0) :=
    ((integrable_gaussianPDFReal_zero (constTempVar_pos hDm hDT ht)).const_mul
      _).integrableOn.congr_fun heq_m.symm measurableSet_Iio
  have hint_m : IntegrableOn (constTempTimePdf DMinus DPlus DStarTauStar α t) (Iic 0) := by
    have hunion : Iic (0 : ℝ) = Iio 0 ∪ {0} := Iio_union_right.symm
    rw [hunion]
    exact hint_m_io.union (integrableOn_singleton (hfx := eNorm_ne_top)
      (hx := by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top))
  have hint_p : IntegrableOn (constTempTimePdf DMinus DPlus DStarTauStar α t) (Ioi 0) :=
    ((integrable_gaussianPDFReal_zero (constTempVar_pos hDp hDT ht)).const_mul
      _).integrableOn.congr_fun heq_p.symm measurableSet_Ioi
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi,
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_m hint_p,
    MeasureTheory.integral_Iic_eq_integral_Iio,
    integral_Iio_constTempTimePdf_eq_weight hDm hDT ht α, hint_p_val]
  ring

/-- Analytical first moment formula from Appendix D (Eq. (D.1)):
$$\langle x(t) \rangle = \sqrt{\frac{2 D^* \tau^*}{\pi}} \frac{D_-^{1-\alpha} S_+(t) -
D_+^{1-\alpha} S_-(t)}{D_+^{1-\alpha} S_-(t)^{1/2} + D_-^{1-\alpha} S_+(t)^{1/2}}.$$ -/
noncomputable def constTempMeanFormula (DMinus DPlus DStarTauStar α t : ℝ) : ℝ :=
  Real.sqrt (2 * DStarTauStar / Real.pi) *
    ((DMinus ^ (1 - α) * constTempTimeScale DPlus DStarTauStar t -
        DPlus ^ (1 - α) * constTempTimeScale DMinus DStarTauStar t) /
      (DPlus ^ (1 - α) * Real.sqrt (constTempTimeScale DMinus DStarTauStar t) +
        DMinus ^ (1 - α) * Real.sqrt (constTempTimeScale DPlus DStarTauStar t)))

lemma constTempMeanFormula_def (DMinus DPlus DStarTauStar α : ℝ) :
    constTempMeanFormula DMinus DPlus DStarTauStar α = fun t ↦
      Real.sqrt (2 * DStarTauStar / Real.pi) *
        ((DMinus ^ (1 - α) * constTempTimeScale DPlus DStarTauStar t -
            DPlus ^ (1 - α) * constTempTimeScale DMinus DStarTauStar t) /
          (DPlus ^ (1 - α) * Real.sqrt (constTempTimeScale DMinus DStarTauStar t) +
            DMinus ^ (1 - α) * Real.sqrt (constTempTimeScale DPlus DStarTauStar t))) := rfl

lemma constTempMeanFormula_apply (DMinus DPlus DStarTauStar α t : ℝ) :
    constTempMeanFormula DMinus DPlus DStarTauStar α t =
      Real.sqrt (2 * DStarTauStar / Real.pi) *
        ((DMinus ^ (1 - α) * constTempTimeScale DPlus DStarTauStar t -
            DPlus ^ (1 - α) * constTempTimeScale DMinus DStarTauStar t) /
          (DPlus ^ (1 - α) * Real.sqrt (constTempTimeScale DMinus DStarTauStar t) +
            DMinus ^ (1 - α) * Real.sqrt (constTempTimeScale DPlus DStarTauStar t))) := rfl

/-- In the Hänggi–Klimontovich interpretation ($\alpha = 1$), the time-dependent mean simplifies to
$\sqrt{2 D^* \tau^* / \pi}\,(\sqrt{S_+(t)} - \sqrt{S_-(t)})$ for $D_\pm > 0, D^*\tau^* > 0, t > 0$,
which vanishes as $t \to \infty$ since $S_\pm(t) \to 1$. -/
theorem constTempMeanFormula_hanggiKlimontovich {DMinus DPlus DStarTauStar t : ℝ} (hDm : 0 < DMinus)
    (hDp : 0 < DPlus) (hDT : 0 < DStarTauStar) (ht : 0 < t) :
    constTempMeanFormula DMinus DPlus DStarTauStar 1 t =
      Real.sqrt (2 * DStarTauStar / Real.pi) *
        (Real.sqrt (constTempTimeScale DPlus DStarTauStar t) -
          Real.sqrt (constTempTimeScale DMinus DStarTauStar t)) := by
  have hSm := constTempTimeScale_pos hDm hDT ht
  have hSp := constTempTimeScale_pos hDp hDT ht
  have hden : Real.sqrt (constTempTimeScale DMinus DStarTauStar t) +
      Real.sqrt (constTempTimeScale DPlus DStarTauStar t) ≠ 0 := by positivity
  rw [constTempMeanFormula_apply, sub_self, Real.rpow_zero, Real.rpow_zero, one_mul, one_mul,
    one_mul, one_mul]
  field_simp [hden]
  ring_nf
  rw [Real.sq_sqrt hSp.le, Real.sq_sqrt hSm.le]
  ring

/-- Analytical mean-squared displacement formula from Appendix D (Eq. (D.2)):
$$\langle x^2(t) \rangle = D^* \tau^* \frac{D_-^{1-\alpha} S_+(t)^{3/2} +
D_+^{1-\alpha} S_-(t)^{3/2}}{D_+^{1-\alpha} S_-(t)^{1/2} + D_-^{1-\alpha} S_+(t)^{1/2}}.$$ -/
noncomputable def constTempMsdFormula (DMinus DPlus DStarTauStar α t : ℝ) : ℝ :=
  DStarTauStar *
    ((DMinus ^ (1 - α) * (constTempTimeScale DPlus DStarTauStar t) ^ (3 / 2 : ℝ) +
        DPlus ^ (1 - α) * (constTempTimeScale DMinus DStarTauStar t) ^ (3 / 2 : ℝ)) /
      (DPlus ^ (1 - α) * Real.sqrt (constTempTimeScale DMinus DStarTauStar t) +
        DMinus ^ (1 - α) * Real.sqrt (constTempTimeScale DPlus DStarTauStar t)))

lemma constTempMsdFormula_def (DMinus DPlus DStarTauStar α : ℝ) :
    constTempMsdFormula DMinus DPlus DStarTauStar α = fun t ↦
      DStarTauStar *
        ((DMinus ^ (1 - α) * (constTempTimeScale DPlus DStarTauStar t) ^ (3 / 2 : ℝ) +
            DPlus ^ (1 - α) * (constTempTimeScale DMinus DStarTauStar t) ^ (3 / 2 : ℝ)) /
          (DPlus ^ (1 - α) * Real.sqrt (constTempTimeScale DMinus DStarTauStar t) +
            DMinus ^ (1 - α) * Real.sqrt (constTempTimeScale DPlus DStarTauStar t))) := rfl

lemma constTempMsdFormula_apply (DMinus DPlus DStarTauStar α t : ℝ) :
    constTempMsdFormula DMinus DPlus DStarTauStar α t =
      DStarTauStar *
        ((DMinus ^ (1 - α) * (constTempTimeScale DPlus DStarTauStar t) ^ (3 / 2 : ℝ) +
            DPlus ^ (1 - α) * (constTempTimeScale DMinus DStarTauStar t) ^ (3 / 2 : ℝ)) /
          (DPlus ^ (1 - α) * Real.sqrt (constTempTimeScale DMinus DStarTauStar t) +
            DMinus ^ (1 - α) * Real.sqrt (constTempTimeScale DPlus DStarTauStar t))) := rfl

private lemma constTempTimeWeight_ratio {DMinus DPlus DStarTauStar t : ℝ} (hDm : 0 < DMinus)
    (hDp : 0 < DPlus) (hDT : 0 < DStarTauStar) (ht : 0 < t) (α : ℝ) :
    constTempTimeWeight DMinus DPlus DStarTauStar α t =
      DPlus ^ (1 - α) * Real.sqrt (constTempTimeScale DMinus DStarTauStar t) /
        (DPlus ^ (1 - α) * Real.sqrt (constTempTimeScale DMinus DStarTauStar t) +
          DMinus ^ (1 - α) * Real.sqrt (constTempTimeScale DPlus DStarTauStar t)) := by
  have hSm := constTempTimeScale_pos hDm hDT ht
  have hSp := constTempTimeScale_pos hDp hDT ht
  rw [constTempTimeWeight_apply, Real.div_rpow hDm.le hDp.le,
    Real.rpow_neg (div_nonneg hSm.le hSp.le), ← Real.sqrt_eq_rpow,
    Real.sqrt_div hSm.le, inv_div]
  have hDp_ne : DPlus ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos hDp _).ne'
  have hDm_ne : DMinus ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos hDm _).ne'
  have hSm_ne : Real.sqrt (constTempTimeScale DMinus DStarTauStar t) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr hSm
  have hSp_ne : Real.sqrt (constTempTimeScale DPlus DStarTauStar t) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr hSp
  have hden_ne : DPlus ^ (1 - α) * Real.sqrt (constTempTimeScale DMinus DStarTauStar t) +
      DMinus ^ (1 - α) * Real.sqrt (constTempTimeScale DPlus DStarTauStar t) ≠ 0 := by positivity
  field_simp [hDp_ne, hDm_ne, hSm_ne, hSp_ne, hden_ne]

/-- Exact mean identity $\int_{-\infty}^\infty x\,p^{\mathrm{T}}_{x_0=0}(x,t)\,dx =
\text{constTempMeanFormula}$ (Appendix D, Eq. (D.1)). -/
theorem integral_mul_constTempTimePdf {DMinus DPlus DStarTauStar t : ℝ} (hDm : 0 < DMinus)
    (hDp : 0 < DPlus) (hDT : 0 < DStarTauStar) (ht : 0 < t) (α : ℝ) :
    ∫ x, x * constTempTimePdf DMinus DPlus DStarTauStar α t x =
      constTempMeanFormula DMinus DPlus DStarTauStar α t := by
  have hSm := constTempTimeScale_pos hDm hDT ht
  have hSp := constTempTimeScale_pos hDp hDT ht
  let vm := constTempVar DMinus DStarTauStar t
  let vp := constTempVar DPlus DStarTauStar t
  let η := constTempTimeWeight DMinus DPlus DStarTauStar α t
  have heq_m : EqOn (fun x ↦ x * constTempTimePdf DMinus DPlus DStarTauStar α t x)
      (fun x ↦ (2 * η) * (x * gaussianPDFReal 0 vm x)) (Iio 0) := by
    intro x hx
    dsimp only
    rw [constTempTimePdf_of_neg hx, ← constTempBranch_eq_gaussian hDm hDT ht x]
    ring
  have heq_p : EqOn (fun x ↦ x * constTempTimePdf DMinus DPlus DStarTauStar α t x)
      (fun x ↦ (2 * (1 - η)) * (x * gaussianPDFReal 0 vp x)) (Ioi 0) := by
    intro x hx
    dsimp only
    rw [constTempTimePdf_of_nonneg hx.le, ← constTempBranch_eq_gaussian hDp hDT ht x]
    ring
  have hint_m_io : IntegrableOn (fun x ↦ x * constTempTimePdf DMinus DPlus DStarTauStar α t x)
      (Iio 0) :=
    ((integrable_mul_gaussianPDFReal_zero (constTempVar_pos hDm hDT ht)).const_mul
      _).integrableOn.congr_fun heq_m.symm measurableSet_Iio
  have hint_m : IntegrableOn (fun x ↦ x * constTempTimePdf DMinus DPlus DStarTauStar α t x)
      (Iic 0) := by
    have hunion : Iic (0 : ℝ) = Iio 0 ∪ {0} := Iio_union_right.symm
    rw [hunion]
    exact hint_m_io.union (integrableOn_singleton (hfx := eNorm_ne_top)
      (hx := by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top))
  have hint_p : IntegrableOn (fun x ↦ x * constTempTimePdf DMinus DPlus DStarTauStar α t x)
      (Ioi 0) :=
    ((integrable_mul_gaussianPDFReal_zero (constTempVar_pos hDp hDT ht)).const_mul
      _).integrableOn.congr_fun heq_p.symm measurableSet_Ioi
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi,
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_m hint_p,
    MeasureTheory.integral_Iic_eq_integral_Iio,
    setIntegral_congr_fun measurableSet_Iio heq_m,
    setIntegral_congr_fun measurableSet_Ioi heq_p,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_Iic_eq_integral_Iio,
    integral_Iic_mul_gaussianPDFReal_zero (constTempVar_pos hDm hDT ht),
    integral_Ioi_mul_gaussianPDFReal_zero (constTempVar_pos hDp hDT ht),
    constTempVar_coe hDm hDT ht, constTempVar_coe hDp hDT ht, constTempMeanFormula_apply]
  have hsm : Real.sqrt (DStarTauStar * constTempTimeScale DMinus DStarTauStar t / (2 * Real.pi)) =
      Real.sqrt (2 * DStarTauStar / Real.pi) *
        Real.sqrt (constTempTimeScale DMinus DStarTauStar t) / 2 := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    calc
      Real.sqrt DStarTauStar * Real.sqrt (constTempTimeScale DMinus DStarTauStar t) /
          (Real.sqrt 2 * Real.sqrt Real.pi)
        = Real.sqrt 2 * Real.sqrt DStarTauStar / Real.sqrt Real.pi *
            Real.sqrt (constTempTimeScale DMinus DStarTauStar t) / (Real.sqrt 2 ^ 2) := by
          field_simp [h2ne]
      _ = Real.sqrt 2 * Real.sqrt DStarTauStar / Real.sqrt Real.pi *
            Real.sqrt (constTempTimeScale DMinus DStarTauStar t) / 2 := by rw [h2]
  have hsp : Real.sqrt (DStarTauStar * constTempTimeScale DPlus DStarTauStar t / (2 * Real.pi)) =
      Real.sqrt (2 * DStarTauStar / Real.pi) *
        Real.sqrt (constTempTimeScale DPlus DStarTauStar t) / 2 := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    calc
      Real.sqrt DStarTauStar * Real.sqrt (constTempTimeScale DPlus DStarTauStar t) /
          (Real.sqrt 2 * Real.sqrt Real.pi)
        = Real.sqrt 2 * Real.sqrt DStarTauStar / Real.sqrt Real.pi *
            Real.sqrt (constTempTimeScale DPlus DStarTauStar t) / (Real.sqrt 2 ^ 2) := by
          field_simp [h2ne]
      _ = Real.sqrt 2 * Real.sqrt DStarTauStar / Real.sqrt Real.pi *
            Real.sqrt (constTempTimeScale DPlus DStarTauStar t) / 2 := by rw [h2]
  rw [hsm, hsp]
  dsimp [η]
  rw [constTempTimeWeight_ratio hDm hDp hDT ht α]
  have hden_ne : DPlus ^ (1 - α) * Real.sqrt (constTempTimeScale DMinus DStarTauStar t) +
      DMinus ^ (1 - α) * Real.sqrt (constTempTimeScale DPlus DStarTauStar t) ≠ 0 := by positivity
  have hsq_m : Real.sqrt (constTempTimeScale DMinus DStarTauStar t) ^ 2 =
      constTempTimeScale DMinus DStarTauStar t := Real.sq_sqrt hSm.le
  have hsq_p : Real.sqrt (constTempTimeScale DPlus DStarTauStar t) ^ 2 =
      constTempTimeScale DPlus DStarTauStar t := Real.sq_sqrt hSp.le
  field_simp [hden_ne]
  ring_nf
  rw [hsq_m, hsq_p]
  ring

/-- Exact MSD identity $\int_{-\infty}^\infty x^2\,p^{\mathrm{T}}_{x_0=0}(x,t)\,dx =
\text{constTempMsdFormula}$ (Appendix D, Eq. (D.2)). -/
theorem integral_sq_mul_constTempTimePdf {DMinus DPlus DStarTauStar t : ℝ} (hDm : 0 < DMinus)
    (hDp : 0 < DPlus) (hDT : 0 < DStarTauStar) (ht : 0 < t) (α : ℝ) :
    ∫ x, x ^ 2 * constTempTimePdf DMinus DPlus DStarTauStar α t x =
      constTempMsdFormula DMinus DPlus DStarTauStar α t := by
  have hSm := constTempTimeScale_pos hDm hDT ht
  have hSp := constTempTimeScale_pos hDp hDT ht
  let vm := constTempVar DMinus DStarTauStar t
  let vp := constTempVar DPlus DStarTauStar t
  let η := constTempTimeWeight DMinus DPlus DStarTauStar α t
  have heq_m : EqOn (fun x ↦ x ^ 2 * constTempTimePdf DMinus DPlus DStarTauStar α t x)
      (fun x ↦ (2 * η) * (x ^ 2 * gaussianPDFReal 0 vm x)) (Iio 0) := by
    intro x hx
    dsimp only
    rw [constTempTimePdf_of_neg hx, ← constTempBranch_eq_gaussian hDm hDT ht x]
    ring
  have heq_p : EqOn (fun x ↦ x ^ 2 * constTempTimePdf DMinus DPlus DStarTauStar α t x)
      (fun x ↦ (2 * (1 - η)) * (x ^ 2 * gaussianPDFReal 0 vp x)) (Ioi 0) := by
    intro x hx
    dsimp only
    rw [constTempTimePdf_of_nonneg hx.le, ← constTempBranch_eq_gaussian hDp hDT ht x]
    ring
  have hint_m_io : IntegrableOn (fun x ↦ x ^ 2 * constTempTimePdf DMinus DPlus DStarTauStar α t x)
      (Iio 0) :=
    ((integrable_sq_mul_gaussianPDFReal_zero (constTempVar_pos hDm hDT ht)).const_mul
      _).integrableOn.congr_fun heq_m.symm measurableSet_Iio
  have hint_m : IntegrableOn (fun x ↦ x ^ 2 * constTempTimePdf DMinus DPlus DStarTauStar α t x)
      (Iic 0) := by
    have hunion : Iic (0 : ℝ) = Iio 0 ∪ {0} := Iio_union_right.symm
    rw [hunion]
    exact hint_m_io.union (integrableOn_singleton (hfx := eNorm_ne_top)
      (hx := by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top))
  have hint_p : IntegrableOn (fun x ↦ x ^ 2 * constTempTimePdf DMinus DPlus DStarTauStar α t x)
      (Ioi 0) :=
    ((integrable_sq_mul_gaussianPDFReal_zero (constTempVar_pos hDp hDT ht)).const_mul
      _).integrableOn.congr_fun heq_p.symm measurableSet_Ioi
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi,
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_m hint_p,
    MeasureTheory.integral_Iic_eq_integral_Iio,
    setIntegral_congr_fun measurableSet_Iio heq_m,
    setIntegral_congr_fun measurableSet_Ioi heq_p,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_Iic_eq_integral_Iio,
    integral_Iic_sq_mul_gaussianPDFReal_zero (constTempVar_pos hDm hDT ht),
    integral_Ioi_sq_mul_gaussianPDFReal_zero (constTempVar_pos hDp hDT ht),
    constTempVar_coe hDm hDT ht, constTempVar_coe hDp hDT ht, constTempMsdFormula_apply]
  dsimp [η]
  rw [constTempTimeWeight_ratio hDm hDp hDT ht α]
  have hden_ne : DPlus ^ (1 - α) * Real.sqrt (constTempTimeScale DMinus DStarTauStar t) +
      DMinus ^ (1 - α) * Real.sqrt (constTempTimeScale DPlus DStarTauStar t) ≠ 0 := by positivity
  have hrpow32 : ∀ {s : ℝ}, 0 ≤ s → s ^ (3 / 2 : ℝ) = Real.sqrt s * s := by
    intro s hs
    have hsplit : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
    rw [hsplit, Real.rpow_add_of_nonneg hs (by norm_num) (by norm_num),
      ← Real.sqrt_eq_rpow, Real.rpow_one]
  rw [hrpow32 hSm.le, hrpow32 hSp.le]
  field_simp [hden_ne]
  ring

/-- Long-time convergence of the mean $\lim_{t \to \infty} \langle x(t) \rangle =
\sqrt{2 D^* \tau^* / \pi}\,[(D_-^{1-\alpha} - D_+^{1-\alpha})/(D_+^{1-\alpha} + D_-^{1-\alpha})]$
(Section 5 and Appendix D). -/
theorem tendsto_constTempMeanFormula_atTop {DMinus DPlus DStarTauStar : ℝ} (hDm : 0 < DMinus)
    (hDp : 0 < DPlus) (hDT : 0 < DStarTauStar) (α : ℝ) :
    Tendsto (constTempMeanFormula DMinus DPlus DStarTauStar α) atTop
      (𝓝 (Real.sqrt (2 * DStarTauStar / Real.pi) *
        ((DMinus ^ (1 - α) - DPlus ^ (1 - α)) /
          (DPlus ^ (1 - α) + DMinus ^ (1 - α))))) := by
  have hSm := tendsto_constTempTimeScale_atTop hDm hDT
  have hSp := tendsto_constTempTimeScale_atTop hDp hDT
  have hnum : Tendsto (fun t ↦ DMinus ^ (1 - α) * constTempTimeScale DPlus DStarTauStar t -
      DPlus ^ (1 - α) * constTempTimeScale DMinus DStarTauStar t) atTop
      (𝓝 (DMinus ^ (1 - α) * 1 - DPlus ^ (1 - α) * 1)) :=
    (hSp.const_mul _).sub (hSm.const_mul _)
  have hden : Tendsto (fun t ↦
      DPlus ^ (1 - α) * Real.sqrt (constTempTimeScale DMinus DStarTauStar t) +
        DMinus ^ (1 - α) * Real.sqrt (constTempTimeScale DPlus DStarTauStar t)) atTop
      (𝓝 (DPlus ^ (1 - α) * Real.sqrt 1 + DMinus ^ (1 - α) * Real.sqrt 1)) :=
    (hSm.sqrt.const_mul _).add (hSp.sqrt.const_mul _)
  simp only [mul_one, Real.sqrt_one] at hnum hden
  have hden_pos : 0 < DPlus ^ (1 - α) + DMinus ^ (1 - α) := by
    have h1 : 0 < DPlus ^ (1 - α) := Real.rpow_pos_of_pos hDp _
    have h2 : 0 < DMinus ^ (1 - α) := Real.rpow_pos_of_pos hDm _
    positivity
  rw [constTempMeanFormula_def]
  exact (hnum.div hden hden_pos.ne').const_mul _

/-- Long-time convergence of the MSD $\lim_{t \to \infty} \langle x^2(t) \rangle = D^* \tau^*$
for every interpretation $\alpha \in \mathbb{R}$ (Section 5 and Appendix D). -/
theorem tendsto_constTempMsdFormula_atTop {DMinus DPlus DStarTauStar : ℝ} (hDm : 0 < DMinus)
    (hDp : 0 < DPlus) (hDT : 0 < DStarTauStar) (α : ℝ) :
    Tendsto (constTempMsdFormula DMinus DPlus DStarTauStar α) atTop (𝓝 DStarTauStar) := by
  have hSm := tendsto_constTempTimeScale_atTop hDm hDT
  have hSp := tendsto_constTempTimeScale_atTop hDp hDT
  have hnum : Tendsto (fun t ↦
      DMinus ^ (1 - α) * (constTempTimeScale DPlus DStarTauStar t) ^ (3 / 2 : ℝ) +
        DPlus ^ (1 - α) * (constTempTimeScale DMinus DStarTauStar t) ^ (3 / 2 : ℝ)) atTop
      (𝓝 (DMinus ^ (1 - α) * (1 : ℝ) ^ (3 / 2 : ℝ) +
        DPlus ^ (1 - α) * (1 : ℝ) ^ (3 / 2 : ℝ))) :=
    ((hSp.rpow_const (Or.inl one_ne_zero)).const_mul _).add
      ((hSm.rpow_const (Or.inl one_ne_zero)).const_mul _)
  have hden : Tendsto (fun t ↦
      DPlus ^ (1 - α) * Real.sqrt (constTempTimeScale DMinus DStarTauStar t) +
        DMinus ^ (1 - α) * Real.sqrt (constTempTimeScale DPlus DStarTauStar t)) atTop
      (𝓝 (DPlus ^ (1 - α) * Real.sqrt 1 + DMinus ^ (1 - α) * Real.sqrt 1)) :=
    (hSm.sqrt.const_mul _).add (hSp.sqrt.const_mul _)
  simp only [Real.one_rpow, Real.sqrt_one, mul_one] at hnum hden
  have hden_pos : 0 < DPlus ^ (1 - α) + DMinus ^ (1 - α) := by
    have h1 : 0 < DPlus ^ (1 - α) := Real.rpow_pos_of_pos hDp _
    have h2 : 0 < DMinus ^ (1 - α) := Real.rpow_pos_of_pos hDm _
    positivity
  have hdiv : Tendsto (fun t ↦
      (DMinus ^ (1 - α) * (constTempTimeScale DPlus DStarTauStar t) ^ (3 / 2 : ℝ) +
        DPlus ^ (1 - α) * (constTempTimeScale DMinus DStarTauStar t) ^ (3 / 2 : ℝ)) /
      (DPlus ^ (1 - α) * Real.sqrt (constTempTimeScale DMinus DStarTauStar t) +
        DMinus ^ (1 - α) * Real.sqrt (constTempTimeScale DPlus DStarTauStar t))) atTop
      (𝓝 1) := by
    have h := hnum.div hden hden_pos.ne'
    have h1 : (DMinus ^ (1 - α) + DPlus ^ (1 - α)) /
        (DPlus ^ (1 - α) + DMinus ^ (1 - α)) = 1 := by
      field_simp [hden_pos.ne']
      ring
    rwa [h1] at h
  rw [constTempMsdFormula_def]
  simpa using hdiv.const_mul DStarTauStar

end Papers.arxiv_2505_13363
