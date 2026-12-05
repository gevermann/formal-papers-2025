module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhrajyoty Roy, Abhik Ghosh, Ayanendranath
   Basu, "Robust Rank Estimation for Noisy Matrices", arXiv:2510.19583 (v1),
   https://arxiv.org/abs/2510.19583. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2510_19583.ScaleMoments

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Order.Compact

/-!
# Population Objective, Parametric Derivatives, and Uniform Convergence for Pure-Noise DICMR

Formalizes the population Gaussian rank-zero DPD objective, strict uniqueness at the true noise
scale $r = \sigma_0 / \sigma = 1$ via Basu–Harris–Hjort–Jones convexity, parametric derivatives
$D_1, D_2, D_3$ of $r^\alpha \phi(r z)^\alpha$ with uniform bounds on $[1/2, 2]$, the rescaled
empirical rank-zero objective $\Psi_0(r)$, and uniform empirical convergence on $[1/2, 2]$ under
pure i.i.d. standard Gaussian noise.

## Main declarations

* `integrable_gaussianPDFReal_zero_one`, `continuous_gaussianPDFReal_zero_one`: integrability
  and continuity of `gaussianPDFReal 0 1`.
* `gaussRankZeroPopObj`, `gaussRankZeroPopObj_one_lt`, `exists_gap_gaussRankZeroPopObj`:
  population Gaussian scale objective $\Psi_0^{\mathrm{pop}}(\alpha, r)$, strict global minimum at
  $r = 1$, and compactness gap outside $(1 - \eta, 1 + \eta)$.
* `gaussTerm`, `gaussTermD1`, `gaussTermD2`, `gaussTermD3`: exact parametric $r$-derivatives of
  $r^\alpha \phi(r z)^\alpha$ and uniform bounds on $[1/2, 2]$.
* `gaussEmpObj`, `rescaled_dpdObjective_zero_eq_gaussEmpObj`, `exists_lipschitz_gaussEmpObj`,
  `tendsto_unif_gaussEmpObj`: rescaled empirical rank-zero objective, shared Lipschitz bound, and
  uniform convergence on $[1/2, 2]$.
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2510_19583

/-! ## Population Objective and Strict Uniqueness at $r = 1$ -/

/-- Population Gaussian rank-zero DPD objective as a function of the scale ratio
$r = \sigma_0 / \sigma > 0$. -/
noncomputable def gaussRankZeroPopObj (α r : ℝ) : ℝ :=
  r ^ α * densityPowerIntegral (gaussianPDFReal 0 1) α -
    (1 + 1 / α) * (r ^ α *
      ∫ z : ℝ, (gaussianPDFReal 0 1 (r * z)) ^ α * gaussianPDFReal 0 1 z)

/-- Definitional unfolding of `gaussRankZeroPopObj`. -/
theorem gaussRankZeroPopObj_def (α r : ℝ) :
    gaussRankZeroPopObj α r =
      r ^ α * densityPowerIntegral (gaussianPDFReal 0 1) α -
        (1 + 1 / α) * (r ^ α *
          ∫ z : ℝ, (gaussianPDFReal 0 1 (r * z)) ^ α * gaussianPDFReal 0 1 z) := by
  rfl

/-- Evaluation of `gaussRankZeroPopObj` at the true scale ratio $r = 1$. -/
theorem gaussRankZeroPopObj_one {α : ℝ} (hα : -1 < α) :
    gaussRankZeroPopObj α 1 = -densityPowerIntegral (gaussianPDFReal 0 1) α / α := by
  rw [gaussRankZeroPopObj_def, Real.one_rpow, one_mul, one_mul]
  have heq :
      (∫ z : ℝ, (gaussianPDFReal 0 1 (1 * z)) ^ α * gaussianPDFReal 0 1 z) =
        densityPowerIntegral (gaussianPDFReal 0 1) α := by
    rw [densityPowerIntegral_gaussianPDFReal hα, ← integral_gaussianPDFReal_rpow hα]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [one_mul, mul_comm, ← Real.rpow_one_add' (gaussianPDFReal_zero_one_pos z).le
      (by linarith)]
  rw [heq]; ring

/-- Integrability of the standard normal density `gaussianPDFReal 0 1` over $\mathbb{R}$. -/
theorem integrable_gaussianPDFReal_zero_one :
    Integrable (gaussianPDFReal 0 1) := by
  simpa using integrable_even_pow_mul_gaussianPDFReal_rpow 0 (by norm_num : (-1 : ℝ) < 0)

/-- Continuity of the standard normal density `gaussianPDFReal 0 1`. -/
theorem continuous_gaussianPDFReal_zero_one :
    Continuous (gaussianPDFReal 0 1) := by
  rw [funext gaussianPDFReal_zero_one_eq]; fun_prop

private lemma integrable_bhhj_scaled {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    Integrable (fun z : ℝ ↦ (r * gaussianPDFReal 0 1 (r * z)) ^ (1 + α)) ∧
    Integrable (fun z : ℝ ↦
      (1 + 1 / α) * gaussianPDFReal 0 1 z * (r * gaussianPDFReal 0 1 (r * z)) ^ α) ∧
    Integrable (fun z : ℝ ↦ (1 / α) * (gaussianPDFReal 0 1 z) ^ (1 + α)) := by
  have hc := continuous_gaussianPDFReal_zero_one
  have hphi_int := integrable_even_pow_mul_gaussianPDFReal_rpow 0 (by linarith : -1 < α)
  simp only [Nat.mul_zero, pow_zero, one_mul] at hphi_int
  have h1 : Integrable (fun z : ℝ ↦ (r * gaussianPDFReal 0 1 (r * z)) ^ (1 + α)) := by
    have hcomp := (hphi_int.comp_mul_left' hr.ne').const_mul (r ^ (1 + α))
    refine hcomp.congr (Eventually.of_forall fun z ↦ ?_)
    exact (Real.mul_rpow hr.le (gaussianPDFReal_zero_one_pos _).le).symm
  have h2 : Integrable (fun z : ℝ ↦
      (1 + 1 / α) * gaussianPDFReal 0 1 z * (r * gaussianPDFReal 0 1 (r * z)) ^ α) := by
    have hmeas : Measurable (fun z : ℝ ↦
        (1 + 1 / α) * gaussianPDFReal 0 1 z * (r * gaussianPDFReal 0 1 (r * z)) ^ α) :=
      (measurable_const.mul hc.measurable).mul
        ((measurable_const.mul (hc.comp (continuous_const.mul continuous_id)).measurable
          ).pow_const α)
    refine (integrable_gaussianPDFReal_zero_one.const_mul
      ((1 + 1 / α) * (r * gaussianPDFReal 0 1 0) ^ α)).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    have hphi_nn (y : ℝ) : 0 ≤ gaussianPDFReal 0 1 y := (gaussianPDFReal_zero_one_pos y).le
    have h1a_nn : 0 ≤ 1 + 1 / α := by positivity
    have hnn : 0 ≤ (1 + 1 / α) * gaussianPDFReal 0 1 z *
        (r * gaussianPDFReal 0 1 (r * z)) ^ α :=
      mul_nonneg (mul_nonneg h1a_nn (hphi_nn z))
        (Real.rpow_nonneg (mul_nonneg hr.le (hphi_nn _)) _)
    rw [Real.norm_of_nonneg hnn]
    have hbd := Real.rpow_le_rpow (mul_nonneg hr.le (hphi_nn _))
      (mul_le_mul_of_nonneg_left (gaussianPDFReal_zero_one_le_zero (r * z)) hr.le) hα.le
    calc (1 + 1 / α) * gaussianPDFReal 0 1 z * (r * gaussianPDFReal 0 1 (r * z)) ^ α
        ≤ (1 + 1 / α) * gaussianPDFReal 0 1 z * (r * gaussianPDFReal 0 1 0) ^ α :=
          mul_le_mul_of_nonneg_left hbd (mul_nonneg h1a_nn (hphi_nn z))
      _ = (1 + 1 / α) * (r * gaussianPDFReal 0 1 0) ^ α * gaussianPDFReal 0 1 z := by ring
  exact ⟨h1, h2, hphi_int.const_mul (1 / α)⟩

/-- Exact BHHJ divergence representation of `gaussRankZeroPopObj α r - gaussRankZeroPopObj α 1`
for $\alpha > 0$ and $r > 0$. -/
theorem gaussRankZeroPopObj_sub_one_eq {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    gaussRankZeroPopObj α r - gaussRankZeroPopObj α 1 =
      ∫ z : ℝ, ((r * gaussianPDFReal 0 1 (r * z)) ^ (1 + α) -
        (1 + 1 / α) * gaussianPDFReal 0 1 z * (r * gaussianPDFReal 0 1 (r * z)) ^ α +
        (1 / α) * (gaussianPDFReal 0 1 z) ^ (1 + α)) := by
  obtain ⟨h1, h2, h3⟩ := integrable_bhhj_scaled hα hr
  have hsplit : (∫ z : ℝ, ((r * gaussianPDFReal 0 1 (r * z)) ^ (1 + α) -
        (1 + 1 / α) * gaussianPDFReal 0 1 z * (r * gaussianPDFReal 0 1 (r * z)) ^ α +
        (1 / α) * (gaussianPDFReal 0 1 z) ^ (1 + α))) =
      (∫ z : ℝ, (r * gaussianPDFReal 0 1 (r * z)) ^ (1 + α)) -
        (∫ z : ℝ, (1 + 1 / α) * gaussianPDFReal 0 1 z *
          (r * gaussianPDFReal 0 1 (r * z)) ^ α) +
        (∫ z : ℝ, (1 / α) * (gaussianPDFReal 0 1 z) ^ (1 + α)) :=
    (integral_add (h1.sub h2) h3).trans (congrArg (· + _) (integral_sub h1 h2))
  rw [hsplit]
  have hi1 : (∫ z : ℝ, (r * gaussianPDFReal 0 1 (r * z)) ^ (1 + α)) =
      r ^ α * densityPowerIntegral (gaussianPDFReal 0 1) α := by
    have hcongr : (fun z : ℝ ↦ (r * gaussianPDFReal 0 1 (r * z)) ^ (1 + α)) =
        fun z : ℝ ↦ r ^ (1 + α) * (gaussianPDFReal 0 1 (r * z)) ^ (1 + α) := funext fun z ↦
      Real.mul_rpow hr.le (gaussianPDFReal_zero_one_pos _).le
    rw [hcongr, integral_const_mul,
      Measure.integral_comp_mul_left (fun y : ℝ ↦ (gaussianPDFReal 0 1 y) ^ (1 + α)) r,
      smul_eq_mul, abs_of_pos (inv_pos.mpr hr),
      integral_gaussianPDFReal_rpow (by linarith),
      densityPowerIntegral_gaussianPDFReal (by linarith)]
    have hr1 : r ^ (1 + α) * r⁻¹ = r ^ α := by
      rw [add_comm, Real.rpow_add_one hr.ne', mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
    rw [← mul_assoc, hr1]
  have hi2 : (∫ z : ℝ, (1 + 1 / α) * gaussianPDFReal 0 1 z *
        (r * gaussianPDFReal 0 1 (r * z)) ^ α) =
      (1 + 1 / α) * (r ^ α *
        ∫ z : ℝ, (gaussianPDFReal 0 1 (r * z)) ^ α * gaussianPDFReal 0 1 z) := by
    have hcongr : (fun z : ℝ ↦ (1 + 1 / α) * gaussianPDFReal 0 1 z *
          (r * gaussianPDFReal 0 1 (r * z)) ^ α) =
        fun z : ℝ ↦ ((1 + 1 / α) * r ^ α) *
          ((gaussianPDFReal 0 1 (r * z)) ^ α * gaussianPDFReal 0 1 z) := funext fun z ↦ by
      rw [Real.mul_rpow hr.le (gaussianPDFReal_zero_one_pos _).le]; ring
    rw [hcongr, integral_const_mul]; ring
  have hi3 : (∫ z : ℝ, (1 / α) * (gaussianPDFReal 0 1 z) ^ (1 + α)) =
      -gaussRankZeroPopObj α 1 := by
    rw [integral_const_mul, integral_gaussianPDFReal_rpow (by linarith),
      ← densityPowerIntegral_gaussianPDFReal (by linarith),
      gaussRankZeroPopObj_one (by linarith)]; ring
  rw [hi1, hi2, hi3, gaussRankZeroPopObj_def]; ring

/-- Strict uniqueness of the population minimum at $r = 1$ for every $\alpha > 0$. -/
theorem gaussRankZeroPopObj_one_lt {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (hr1 : r ≠ 1) :
    gaussRankZeroPopObj α 1 < gaussRankZeroPopObj α r := by
  rw [← sub_pos, gaussRankZeroPopObj_sub_one_eq hα hr]
  obtain ⟨h1, h2, h3⟩ := integrable_bhhj_scaled hα hr
  let g : ℝ → ℝ := fun z ↦ (r * gaussianPDFReal 0 1 (r * z)) ^ (1 + α) -
    (1 + 1 / α) * gaussianPDFReal 0 1 z * (r * gaussianPDFReal 0 1 (r * z)) ^ α +
    (1 / α) * (gaussianPDFReal 0 1 z) ^ (1 + α)
  have hg_int : Integrable g := (h1.sub h2).add h3
  have hg_nn : ∀ z : ℝ, 0 ≤ g z := fun z ↦ bhhj_integrand_nonneg hα
    (mul_nonneg hr.le (gaussianPDFReal_zero_one_pos _).le) (gaussianPDFReal_zero_one_pos _).le
  have hg_pos0 : 0 < g 0 := by
    have h1a : 0 < 1 + α := by linarith
    have hw1 : 0 < α / (1 + α) := div_pos hα h1a
    have hw2 : 0 < 1 / (1 + α) := div_pos zero_lt_one h1a
    have hw : α / (1 + α) + 1 / (1 + α) = 1 := by field_simp; ring
    have hu : 0 < r * gaussianPDFReal 0 1 0 := mul_pos hr (gaussianPDFReal_zero_one_pos 0)
    have hv : 0 < gaussianPDFReal 0 1 0 := gaussianPDFReal_zero_one_pos 0
    have hne_base : r * gaussianPDFReal 0 1 0 ≠ gaussianPDFReal 0 1 0 := fun h ↦
      hr1 (mul_right_cancel₀ hv.ne' (by linarith))
    have hne : (r * gaussianPDFReal 0 1 0) ^ (1 + α) ≠ (gaussianPDFReal 0 1 0) ^ (1 + α) := by
      intro h
      have heq := congrArg (fun x : ℝ ↦ x ^ (1 + α)⁻¹) h
      rw [← Real.rpow_mul hu.le, ← Real.rpow_mul hv.le, mul_inv_cancel₀ h1a.ne',
        Real.rpow_one, Real.rpow_one] at heq
      exact hne_base heq
    have hgm := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos hw1 hw2
      (Real.rpow_nonneg hu.le _) (Real.rpow_nonneg hv.le _) hw).mpr hne
    rw [← Real.rpow_mul hu.le, ← Real.rpow_mul hv.le] at hgm
    have hexp1 : (1 + α) * (α / (1 + α)) = α := by field_simp
    have hexp2 : (1 + α) * (1 / (1 + α)) = 1 := by field_simp
    rw [hexp1, hexp2, Real.rpow_one] at hgm
    have hmul := mul_lt_mul_of_pos_left hgm (div_pos h1a hα)
    have hc1 : (1 + α) / α * ((r * gaussianPDFReal 0 1 0) ^ α * gaussianPDFReal 0 1 0) =
        (1 + 1 / α) * gaussianPDFReal 0 1 0 * (r * gaussianPDFReal 0 1 0) ^ α := by
      field_simp; ring
    have hc2 : (1 + α) / α * (α / (1 + α) * (r * gaussianPDFReal 0 1 0) ^ (1 + α) +
          1 / (1 + α) * (gaussianPDFReal 0 1 0) ^ (1 + α)) =
        (r * gaussianPDFReal 0 1 0) ^ (1 + α) +
          (1 / α) * (gaussianPDFReal 0 1 0) ^ (1 + α) := by
      have h1a0 : 1 + α ≠ 0 := h1a.ne'; have hα0 : α ≠ 0 := hα.ne'; field_simp
    rw [hc1, hc2] at hmul
    change 0 < g 0; dsimp [g]; rw [mul_zero]; linarith
  have hg_cont : Continuous g := by
    have hc := continuous_gaussianPDFReal_zero_one
    have hcz : Continuous (fun z : ℝ ↦ r * gaussianPDFReal 0 1 (r * z)) :=
      continuous_const.mul (hc.comp (continuous_const.mul continuous_id))
    exact ((hcz.rpow_const fun _ ↦ Or.inl (mul_pos hr (gaussianPDFReal_zero_one_pos _)).ne').sub
      ((continuous_const.mul hc).mul
        (hcz.rpow_const fun _ ↦ Or.inl (mul_pos hr (gaussianPDFReal_zero_one_pos _)).ne'))).add
      (continuous_const.mul (hc.rpow_const fun _ ↦ Or.inl (gaussianPDFReal_zero_one_pos _).ne'))
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := 0)) (g 0 / 2)
    (half_pos hg_pos0)
  let δ₂ := δ / 2
  have hδ₂ : 0 < δ₂ := half_pos hδ
  let lb : ℝ → ℝ := (Icc (-δ₂) δ₂).indicator (fun _ ↦ g 0 / 2)
  have hlb_int : Integrable lb :=
    (integrableOn_const (C := g 0 / 2) (hs := by simp)).integrable_indicator measurableSet_Icc
  have hlb_le : ∀ z : ℝ, lb z ≤ g z := fun z ↦ by
    dsimp only [lb]
    by_cases hz : z ∈ Icc (-δ₂) δ₂
    · rw [Set.indicator_of_mem hz]
      have hdist : dist z 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_lt]
        have hz' : -(δ / 2) ≤ z ∧ z ≤ δ / 2 := hz
        exact ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
      have hd := hball hdist
      rw [Real.dist_eq] at hd
      linarith [neg_lt_of_abs_lt hd]
    · rw [Set.indicator_of_notMem hz]; exact hg_nn z
  have hlb_val : ∫ z : ℝ, lb z = (2 * δ₂) * (g 0 / 2) := by
    rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, Real.volume_real_Icc_of_le
      (by linarith : -δ₂ ≤ δ₂)]
    ring
  have hpos_lb : 0 < (2 * δ₂) * (g 0 / 2) := by positivity
  exact hpos_lb.trans_le (hlb_val ▸ integral_mono hlb_int hg_int hlb_le)

/-- Continuity of `gaussRankZeroPopObj α` on $(0, \infty)$. -/
theorem continuousOn_gaussRankZeroPopObj {α : ℝ} (hα : 0 < α) :
    ContinuousOn (gaussRankZeroPopObj α) (Ioi 0) := by
  have h1 : ContinuousOn (fun r : ℝ ↦ r ^ α * densityPowerIntegral (gaussianPDFReal 0 1) α)
      (Ioi 0) :=
    fun r hr ↦ ((Real.continuousAt_rpow_const r α (Or.inl (Set.mem_Ioi.mp hr).ne')).mul
      continuousAt_const).continuousWithinAt
  have h2 : ContinuousOn (fun r : ℝ ↦ r ^ α) (Ioi 0) :=
    fun r hr ↦ (Real.continuousAt_rpow_const r α (Or.inl (Set.mem_Ioi.mp hr).ne')
      ).continuousWithinAt
  have h3 : ContinuousOn (fun r : ℝ ↦
      ∫ z : ℝ, (gaussianPDFReal 0 1 (r * z)) ^ α * gaussianPDFReal 0 1 z) (Ioi 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_of_dominated
      (bound := fun z ↦ (gaussianPDFReal 0 1 0) ^ α * gaussianPDFReal 0 1 z)
      (fun r ↦ ?_) (fun r ↦ Eventually.of_forall fun z ↦ ?_)
      (integrable_gaussianPDFReal_zero_one.const_mul _)
      (Eventually.of_forall fun z ↦ ?_)
    · have hc := continuous_gaussianPDFReal_zero_one
      exact (((hc.comp (continuous_const.mul continuous_id)).rpow_const
        fun _ ↦ Or.inl (gaussianPDFReal_zero_one_pos _).ne').mul hc).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (gaussianPDFReal_zero_one_pos _).le _)
        (gaussianPDFReal_zero_one_pos _).le)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (gaussianPDFReal_zero_one_pos _).le
        (gaussianPDFReal_zero_one_le_zero _) hα.le) (gaussianPDFReal_zero_one_pos _).le
    · have hc := continuous_gaussianPDFReal_zero_one
      exact ((hc.comp ((continuous_subtype_val).mul continuous_const)).rpow_const
        (fun _ ↦ Or.inl (gaussianPDFReal_zero_one_pos _).ne')).mul continuous_const
  exact (h1.sub (continuousOn_const.mul (h2.mul h3))).congr fun r _ ↦ by
    dsimp only [Pi.sub_apply, Pi.mul_apply]
    exact (gaussRankZeroPopObj_def α r).symm

/-- Compactness gap: outside $(1 - \eta, 1 + \eta)$ inside $[1/2, 2]$, `gaussRankZeroPopObj α`
exceeds its minimum at $r = 1$ by a uniform constant $\Delta > 0$. -/
theorem exists_gap_gaussRankZeroPopObj {α η : ℝ} (hα : 0 < α) (hη₀ : 0 < η) (hη₁ : η < 1 / 2) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ r ∈ Icc (1 / 2 : ℝ) 2, η ≤ |r - 1| →
      gaussRankZeroPopObj α 1 + Δ ≤ gaussRankZeroPopObj α r := by
  let K : Set ℝ := Icc (1 / 2 : ℝ) (1 - η) ∪ Icc (1 + η) 2
  have hK_comp : IsCompact K := isCompact_Icc.union isCompact_Icc
  have hK_sub : K ⊆ Ioi 0 := fun r hr ↦ by
    rcases hr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Set.mem_Ioi] <;> linarith
  have hK_ne : K.Nonempty := ⟨1 / 2, Or.inl ⟨le_rfl, by linarith⟩⟩
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := hK_comp.exists_isMinOn hK_ne
    ((continuousOn_gaussRankZeroPopObj hα).mono hK_sub)
  have hr₀_pos : 0 < r₀ := hK_sub hr₀_mem
  have hr₀_ne1 : r₀ ≠ 1 := by
    rintro rfl
    rcases hr₀_mem with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
  refine ⟨gaussRankZeroPopObj α r₀ - gaussRankZeroPopObj α 1,
    sub_pos.mpr (gaussRankZeroPopObj_one_lt hα hr₀_pos hr₀_ne1), fun r hr hη ↦ ?_⟩
  have hr_K : r ∈ K := by
    rcases le_abs'.mp hη with h | h
    · exact Or.inl ⟨hr.1, by linarith⟩
    · exact Or.inr ⟨by linarith, hr.2⟩
  have hmin : gaussRankZeroPopObj α r₀ ≤ gaussRankZeroPopObj α r := hr₀_min hr_K
  linarith

/-! ## Parametric Derivatives and Uniform Bounds on $[1/2, 2]$ -/

/-- Scaled Gaussian kernel $r^\alpha \phi(r z)^\alpha$. -/
noncomputable def gaussTerm (α r z : ℝ) : ℝ := r ^ α * (gaussianPDFReal 0 1 (r * z)) ^ α

/-- Definitional unfolding of `gaussTerm`. -/
theorem gaussTerm_def (α r z : ℝ) :
    gaussTerm α r z = r ^ α * (gaussianPDFReal 0 1 (r * z)) ^ α := by rfl

/-- First $r$-derivative of `gaussTerm`. -/
noncomputable def gaussTermD1 (α r z : ℝ) : ℝ :=
  r ^ (α - 1) * (α * (1 - (r * z) ^ 2)) * (gaussianPDFReal 0 1 (r * z)) ^ α

/-- Definitional unfolding of `gaussTermD1`. -/
theorem gaussTermD1_def (α r z : ℝ) :
    gaussTermD1 α r z =
      r ^ (α - 1) * (α * (1 - (r * z) ^ 2)) * (gaussianPDFReal 0 1 (r * z)) ^ α := by rfl

/-- Second $r$-derivative of `gaussTerm`. -/
noncomputable def gaussTermD2 (α r z : ℝ) : ℝ :=
  r ^ (α - 2) * (α * (α - 1) - α * (2 * α + 1) * (r * z) ^ 2 + α ^ 2 * (r * z) ^ 4) *
    (gaussianPDFReal 0 1 (r * z)) ^ α

/-- Definitional unfolding of `gaussTermD2`. -/
theorem gaussTermD2_def (α r z : ℝ) :
    gaussTermD2 α r z =
      r ^ (α - 2) * (α * (α - 1) - α * (2 * α + 1) * (r * z) ^ 2 + α ^ 2 * (r * z) ^ 4) *
        (gaussianPDFReal 0 1 (r * z)) ^ α := by rfl

/-- Third $r$-derivative of `gaussTerm`. -/
noncomputable def gaussTermD3 (α r z : ℝ) : ℝ :=
  r ^ (α - 3) * (α * (α - 1) * (α - 2) - 3 * α ^ 3 * (r * z) ^ 2 +
    3 * α ^ 2 * (α + 1) * (r * z) ^ 4 - α ^ 3 * (r * z) ^ 6) *
    (gaussianPDFReal 0 1 (r * z)) ^ α

/-- Definitional unfolding of `gaussTermD3`. -/
theorem gaussTermD3_def (α r z : ℝ) :
    gaussTermD3 α r z =
      r ^ (α - 3) * (α * (α - 1) * (α - 2) - 3 * α ^ 3 * (r * z) ^ 2 +
        3 * α ^ 2 * (α + 1) * (r * z) ^ 4 - α ^ 3 * (r * z) ^ 6) *
        (gaussianPDFReal 0 1 (r * z)) ^ α := by rfl

private lemma hasDerivAt_rpow_mul_poly_gaussianPDFReal
    {α k c0 c2 c4 r z : ℝ} (hr : 0 < r) :
    HasDerivAt
      (fun u : ℝ ↦ u ^ (α - k) * (c0 + c2 * (u * z) ^ 2 + c4 * (u * z) ^ 4) *
        (gaussianPDFReal 0 1 (u * z)) ^ α)
      (r ^ (α - (k + 1)) *
        ((α - k) * c0 + ((α - k + 2) * c2 - α * c0) * (r * z) ^ 2 +
          ((α - k + 4) * c4 - α * c2) * (r * z) ^ 4 - α * c4 * (r * z) ^ 6) *
        (gaussianPDFReal 0 1 (r * z)) ^ α) r := by
  have hz : HasDerivAt (fun u : ℝ ↦ u * z) z r := by
    simpa using (hasDerivAt_id r).mul_const z
  have h1 : HasDerivAt (fun u : ℝ ↦ u ^ (α - k)) ((α - k) * r ^ (α - k - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have h2 : HasDerivAt (fun u : ℝ ↦ c0 + c2 * (u * z) ^ 2 + c4 * (u * z) ^ 4)
      (2 * c2 * z ^ 2 * r + 4 * c4 * z ^ 4 * r ^ 3) r := by
    have hp2 := ((hz.pow 2).const_mul c2).const_add c0
    have hp4 := (hz.pow 4).const_mul c4
    refine (hp2.add hp4).congr_deriv ?_
    push_cast; ring
  have hphi_pos : 0 < gaussianPDFReal 0 1 (r * z) := gaussianPDFReal_zero_one_pos _
  have h3 : HasDerivAt (fun u : ℝ ↦ (gaussianPDFReal 0 1 (u * z)) ^ α)
      (-α * r * z ^ 2 * (gaussianPDFReal 0 1 (r * z)) ^ α) r := by
    have hcomp : HasDerivAt (gaussianPDFReal 0 1 ∘ fun u : ℝ ↦ u * z)
        (-(r * z) * gaussianPDFReal 0 1 (r * z) * z) r :=
      (hasDerivAt_gaussianPDFReal_zero_one (r * z)).comp r hz
    have hrp := (Real.hasDerivAt_rpow_const (Or.inl hphi_pos.ne') (p := α)).comp r hcomp
    refine hrp.congr_deriv ?_
    have hrp_eq : (gaussianPDFReal 0 1 (r * z)) ^ (α - 1) * gaussianPDFReal 0 1 (r * z) =
        (gaussianPDFReal 0 1 (r * z)) ^ α := by
      conv_rhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add_one hphi_pos.ne']
    rw [show α * (gaussianPDFReal 0 1 (r * z)) ^ (α - 1) *
        (-(r * z) * gaussianPDFReal 0 1 (r * z) * z) =
        -α * r * z ^ 2 * ((gaussianPDFReal 0 1 (r * z)) ^ (α - 1) *
          gaussianPDFReal 0 1 (r * z)) by ring, hrp_eq]
  refine ((h1.mul h2).mul h3).congr_deriv ?_
  dsimp only [Pi.mul_apply]
  have hrk : r ^ (α - k) = r ^ (α - (k + 1)) * r := by
    conv_lhs => rw [show α - k = (α - (k + 1)) + 1 by ring, Real.rpow_add_one hr.ne']
  have hrk1 : r ^ (α - k - 1) = r ^ (α - (k + 1)) := by congr 1; ring
  rw [hrk, hrk1]
  ring

/-- `HasDerivAt` of `gaussTerm` is `gaussTermD1` for $r > 0$. -/
theorem hasDerivAt_gaussTerm {α r z : ℝ} (hr : 0 < r) :
    HasDerivAt (fun u : ℝ ↦ gaussTerm α u z) (gaussTermD1 α r z) r := by
  have h := hasDerivAt_rpow_mul_poly_gaussianPDFReal
    (α := α) (k := 0) (c0 := 1) (c2 := 0) (c4 := 0) (z := z) hr
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
  · simp [gaussTerm]
  · dsimp only [gaussTermD1]; ring_nf

/-- `HasDerivAt` of `gaussTermD1` is `gaussTermD2` for $r > 0$. -/
theorem hasDerivAt_gaussTermD1 {α r z : ℝ} (hr : 0 < r) :
    HasDerivAt (fun u : ℝ ↦ gaussTermD1 α u z) (gaussTermD2 α r z) r := by
  have h := hasDerivAt_rpow_mul_poly_gaussianPDFReal
    (α := α) (k := 1) (c0 := α) (c2 := -α) (c4 := 0) (z := z) hr
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
  · dsimp only [gaussTermD1]; ring
  · dsimp only [gaussTermD2]; ring_nf

/-- `HasDerivAt` of `gaussTermD2` is `gaussTermD3` for $r > 0$. -/
theorem hasDerivAt_gaussTermD2 {α r z : ℝ} (hr : 0 < r) :
    HasDerivAt (fun u : ℝ ↦ gaussTermD2 α u z) (gaussTermD3 α r z) r := by
  have h := hasDerivAt_rpow_mul_poly_gaussianPDFReal
    (α := α) (k := 2) (c0 := α * (α - 1)) (c2 := -α * (2 * α + 1)) (c4 := α ^ 2) (z := z) hr
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
  · dsimp only [gaussTermD2]; ring
  · dsimp only [gaussTermD3]; ring_nf

/-- Monotonicity bound $r^\beta \le \max((1/2)^\beta, 2^\beta)$ for $r \in [1/2, 2]$. -/
theorem rpow_le_on_half_two {r β : ℝ} (hr₁ : 1 / 2 ≤ r) (hr₂ : r ≤ 2) :
    r ^ β ≤ max ((1 / 2 : ℝ) ^ β) ((2 : ℝ) ^ β) := by
  rcases le_total 0 β with hβ | hβ
  · exact (Real.rpow_le_rpow (by linarith) hr₂ hβ).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hr₁ hβ).trans (le_max_left _ _)

/-- Uniform bound on $|D_1(\alpha, r, z)|$ over $r \in [1/2, 2]$ and $z \in \mathbb{R}$. -/
theorem exists_bound_gaussTermD1 {α : ℝ} (hα : 0 < α) :
    ∃ M₁ : ℝ, 0 < M₁ ∧ ∀ r ∈ Icc (1 / 2 : ℝ) 2, ∀ z : ℝ, |gaussTermD1 α r z| ≤ M₁ := by
  let R := max ((1 / 2 : ℝ) ^ (α - 1)) ((2 : ℝ) ^ (α - 1))
  let P := (2 * Real.pi) ^ (-α / 2)
  let M₁ := R * α * (1 + 2 / α) * P
  refine ⟨M₁, by positivity, fun r hr z ↦ ?_⟩
  have hr_pos : 0 < r := by linarith [hr.1]
  have hy := abs_pow_mul_gaussianPDFReal_rpow_le hα (r * z)
  have hphi_le : (gaussianPDFReal 0 1 (r * z)) ^ α ≤ P :=
    (Real.rpow_le_rpow (gaussianPDFReal_zero_one_pos _).le (gaussianPDFReal_zero_one_le_zero _)
      hα.le).trans_eq (by
        rw [gaussianPDFReal_zero_one_zero, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        congr 1; ring)
  rw [gaussTermD1, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos _),
    abs_of_pos (Real.rpow_pos_of_pos (gaussianPDFReal_zero_one_pos _) _)]
  have hpoly : |α * (1 - (r * z) ^ 2)| * (gaussianPDFReal 0 1 (r * z)) ^ α ≤
      α * (1 + 2 / α) * P := by
    rw [abs_mul, abs_of_pos hα, mul_assoc, mul_assoc α (1 + 2 / α) P]
    refine mul_le_mul_of_nonneg_left ?_ hα.le
    have hab : |1 - (r * z) ^ 2| ≤ 1 + (r * z) ^ 2 := by
      rw [abs_sub_le_iff]; constructor <;> linarith [sq_nonneg (r * z)]
    calc |1 - (r * z) ^ 2| * (gaussianPDFReal 0 1 (r * z)) ^ α
        ≤ (1 + (r * z) ^ 2) * (gaussianPDFReal 0 1 (r * z)) ^ α :=
          mul_le_mul_of_nonneg_right hab (Real.rpow_nonneg (gaussianPDFReal_zero_one_pos _).le _)
      _ = (gaussianPDFReal 0 1 (r * z)) ^ α +
            (r * z) ^ 2 * (gaussianPDFReal 0 1 (r * z)) ^ α := by ring
      _ ≤ P + (2 / α) * P := add_le_add hphi_le hy.1
      _ = (1 + 2 / α) * P := by ring
  calc r ^ (α - 1) * |α * (1 - (r * z) ^ 2)| * (gaussianPDFReal 0 1 (r * z)) ^ α
      = r ^ (α - 1) * (|α * (1 - (r * z) ^ 2)| * (gaussianPDFReal 0 1 (r * z)) ^ α) := by ring
    _ ≤ R * (α * (1 + 2 / α) * P) :=
        mul_le_mul (rpow_le_on_half_two hr.1 hr.2) hpoly
          (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (gaussianPDFReal_zero_one_pos _).le _))
          (le_max_of_le_right (Real.rpow_nonneg zero_le_two _))
    _ = M₁ := by ring

/-- Uniform bound on $|D_3(\alpha, r, z)|$ over $r \in [1/2, 2]$ and $z \in \mathbb{R}$. -/
theorem exists_bound_gaussTermD3 {α : ℝ} (hα : 0 < α) :
    ∃ M₃ : ℝ, 0 < M₃ ∧ ∀ r ∈ Icc (1 / 2 : ℝ) 2, ∀ z : ℝ, |gaussTermD3 α r z| ≤ M₃ := by
  let R := max ((1 / 2 : ℝ) ^ (α - 3)) ((2 : ℝ) ^ (α - 3))
  let P := (2 * Real.pi) ^ (-α / 2)
  let A₀ := |α * (α - 1) * (α - 2)|
  let A₂ := 3 * α ^ 3
  let A₄ := 3 * α ^ 2 * (α + 1)
  let A₆ := α ^ 3
  let Cpoly := (A₀ + A₂ * (2 / α) + A₄ * (4 / α) ^ 2 + A₆ * (6 / α) ^ 3 + 1) * P
  refine ⟨R * Cpoly, by positivity, fun r hr z ↦ ?_⟩
  have hr_pos : 0 < r := by linarith [hr.1]
  have hy := abs_pow_mul_gaussianPDFReal_rpow_le hα (r * z)
  have hy6 := pow_six_mul_gaussianPDFReal_rpow_le hα (r * z)
  have hphi_le : (gaussianPDFReal 0 1 (r * z)) ^ α ≤ P :=
    (Real.rpow_le_rpow (gaussianPDFReal_zero_one_pos _).le (gaussianPDFReal_zero_one_le_zero _)
      hα.le).trans_eq (by
        rw [gaussianPDFReal_zero_one_zero, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        congr 1; ring)
  have hphi_nn : 0 ≤ (gaussianPDFReal 0 1 (r * z)) ^ α :=
    Real.rpow_nonneg (gaussianPDFReal_zero_one_pos _).le _
  have habs_p : |α * (α - 1) * (α - 2) - 3 * α ^ 3 * (r * z) ^ 2 +
      3 * α ^ 2 * (α + 1) * (r * z) ^ 4 - α ^ 3 * (r * z) ^ 6| ≤
      A₀ + A₂ * (r * z) ^ 2 + A₄ * (r * z) ^ 4 + A₆ * (r * z) ^ 6 := by
    have hs1 : |α * (α - 1) * (α - 2) - 3 * α ^ 3 * (r * z) ^ 2| ≤
        A₀ + A₂ * (r * z) ^ 2 := by
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _)]
    have hs2 := (abs_add_le _ _).trans (add_le_add hs1
      (le_of_eq (abs_of_nonneg (by positivity : 0 ≤ 3 * α ^ 2 * (α + 1) * (r * z) ^ 4))))
    have hs3 := (abs_sub _ _).trans (add_le_add hs2
      (le_of_eq (abs_of_nonneg (by positivity : 0 ≤ α ^ 3 * (r * z) ^ 6))))
    exact hs3.trans_eq (by ring)
  have hmul_p : |α * (α - 1) * (α - 2) - 3 * α ^ 3 * (r * z) ^ 2 +
      3 * α ^ 2 * (α + 1) * (r * z) ^ 4 - α ^ 3 * (r * z) ^ 6| *
      (gaussianPDFReal 0 1 (r * z)) ^ α ≤ Cpoly := by
    calc _ ≤ (A₀ + A₂ * (r * z) ^ 2 + A₄ * (r * z) ^ 4 + A₆ * (r * z) ^ 6) *
          (gaussianPDFReal 0 1 (r * z)) ^ α := mul_le_mul_of_nonneg_right habs_p hphi_nn
      _ = A₀ * (gaussianPDFReal 0 1 (r * z)) ^ α +
          A₂ * ((r * z) ^ 2 * (gaussianPDFReal 0 1 (r * z)) ^ α) +
          A₄ * ((r * z) ^ 4 * (gaussianPDFReal 0 1 (r * z)) ^ α) +
          A₆ * ((r * z) ^ 6 * (gaussianPDFReal 0 1 (r * z)) ^ α) := by ring
      _ ≤ A₀ * P + A₂ * ((2 / α) * P) + A₄ * ((4 / α) ^ 2 * P) +
          A₆ * ((6 / α) ^ 3 * P) := by
        have hA₀ : 0 ≤ A₀ := abs_nonneg _
        have hA₂ : 0 ≤ A₂ := by positivity
        have hA₄ : 0 ≤ A₄ := by positivity
        have hA₆ : 0 ≤ A₆ := by positivity
        exact add_le_add
          (add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left hphi_le hA₀)
              (mul_le_mul_of_nonneg_left hy.1 hA₂))
            (mul_le_mul_of_nonneg_left hy.2.2.1 hA₄))
          (mul_le_mul_of_nonneg_left hy6 hA₆)
      _ ≤ Cpoly := by dsimp [Cpoly]; nlinarith [show 0 ≤ P by positivity]
  rw [gaussTermD3, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos _),
    abs_of_pos (Real.rpow_pos_of_pos (gaussianPDFReal_zero_one_pos _) _)]
  calc r ^ (α - 3) * |α * (α - 1) * (α - 2) - 3 * α ^ 3 * (r * z) ^ 2 +
        3 * α ^ 2 * (α + 1) * (r * z) ^ 4 - α ^ 3 * (r * z) ^ 6| *
        (gaussianPDFReal 0 1 (r * z)) ^ α
      = r ^ (α - 3) * (|α * (α - 1) * (α - 2) - 3 * α ^ 3 * (r * z) ^ 2 +
          3 * α ^ 2 * (α + 1) * (r * z) ^ 4 - α ^ 3 * (r * z) ^ 6| *
          (gaussianPDFReal 0 1 (r * z)) ^ α) := by ring
    _ ≤ R * Cpoly :=
        mul_le_mul (rpow_le_on_half_two hr.1 hr.2) hmul_p
          (mul_nonneg (abs_nonneg _) hphi_nn)
          (le_max_of_le_right (Real.rpow_nonneg zero_le_two _))

/-! ## Empirical Rank-Zero Objective and Uniform Convergence -/

/-- Rescaled empirical rank-zero Gaussian DPD objective
$\Psi_0(r) = \sigma_0^\alpha H_\alpha^{(0)}(\sigma_0 / r; \mathbf{X})$. -/
noncomputable def gaussEmpObj {n p : ℕ} (α : ℝ) (E : Fin n → Fin p → ℝ) (r : ℝ) : ℝ :=
  r ^ α * densityPowerIntegral (gaussianPDFReal 0 1) α -
    (1 + 1 / α) * ((1 / ((n : ℝ) * (p : ℝ))) *
      ∑ i : Fin n, ∑ j : Fin p, gaussTerm α r (E i j))

/-- Definitional unfolding of `gaussEmpObj`. -/
theorem gaussEmpObj_def {n p : ℕ} (α : ℝ) (E : Fin n → Fin p → ℝ) (r : ℝ) :
    gaussEmpObj α E r = r ^ α * densityPowerIntegral (gaussianPDFReal 0 1) α -
      (1 + 1 / α) * ((1 / ((n : ℝ) * (p : ℝ))) *
        ∑ i : Fin n, ∑ j : Fin p, gaussTerm α r (E i j)) := by
  rfl

/-- Exact identity $\sigma_0^\alpha H_\alpha^{(0)}(\boldsymbol{\theta}_0; \sigma_0 \mathbf{E})
= \Psi_0(\sigma_0 / \theta_0.\sigma)$. -/
theorem rescaled_dpdObjective_zero_eq_gaussEmpObj {n p : ℕ} (hn : n ≠ 0) (hp : p ≠ 0)
    (α : ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (θ₀ : NoisyCompactSVD n p 0) (hθ₀ : 0 < θ₀.sigma)
    (E : Fin n → Fin p → ℝ) :
    σ₀ ^ α * dpdObjective (gaussianPDFReal 0 1) α θ₀ (Matrix.of fun i j ↦ σ₀ * E i j) =
      gaussEmpObj α E (σ₀ / θ₀.sigma) := by
  rw [dpdObjective_eq_sub_avg hn hp, gaussEmpObj_def, mul_sub]
  have hpow : σ₀ ^ α * θ₀.sigma ^ (-α) = (σ₀ / θ₀.sigma) ^ α := by
    rw [Real.rpow_neg hθ₀.le, ← div_eq_mul_inv, Real.div_rpow hσ₀.le hθ₀.le]
  congr 1
  · rw [← mul_assoc, hpow]
  · have hrhs : σ₀ ^ α * ((1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ))) *
          ∑ i : Fin n, ∑ j : Fin p, θ₀.sigma ^ (-α) *
            (gaussianPDFReal 0 1 (|(Matrix.of (fun i j ↦ σ₀ * E i j) i j -
              θ₀.eval i j) / θ₀.sigma|)) ^ α) =
        (1 + 1 / α) * ((1 / ((n : ℝ) * (p : ℝ))) *
          ∑ i : Fin n, ∑ j : Fin p, (σ₀ ^ α * θ₀.sigma ^ (-α)) *
            (gaussianPDFReal 0 1 ((σ₀ / θ₀.sigma) * E i j)) ^ α) := by
      have hterm (i : Fin n) (j : Fin p) :
          σ₀ ^ α * (θ₀.sigma ^ (-α) *
            (gaussianPDFReal 0 1 (|(Matrix.of (fun i j ↦ σ₀ * E i j) i j -
              θ₀.eval i j) / θ₀.sigma|)) ^ α) =
          (σ₀ ^ α * θ₀.sigma ^ (-α)) *
            (gaussianPDFReal 0 1 ((σ₀ / θ₀.sigma) * E i j)) ^ α := by
        simp only [NoisyCompactSVD.eval_zero, Matrix.zero_apply, sub_zero, Matrix.of_apply,
          gaussianPDFReal_zero_one_abs]
        rw [show σ₀ * E i j / θ₀.sigma = (σ₀ / θ₀.sigma) * E i j by ring, mul_assoc]
      calc σ₀ ^ α * ((1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ))) *
              ∑ i : Fin n, ∑ j : Fin p, θ₀.sigma ^ (-α) *
                (gaussianPDFReal 0 1 (|(Matrix.of (fun i j ↦ σ₀ * E i j) i j -
                  θ₀.eval i j) / θ₀.sigma|)) ^ α)
          = (1 + 1 / α) * ((1 / ((n : ℝ) * (p : ℝ))) *
              (σ₀ ^ α * ∑ i : Fin n, ∑ j : Fin p, θ₀.sigma ^ (-α) *
                (gaussianPDFReal 0 1 (|(Matrix.of (fun i j ↦ σ₀ * E i j) i j -
                  θ₀.eval i j) / θ₀.sigma|)) ^ α)) := by ring
        _ = (1 + 1 / α) * ((1 / ((n : ℝ) * (p : ℝ))) *
              ∑ i : Fin n, ∑ j : Fin p, σ₀ ^ α * (θ₀.sigma ^ (-α) *
                (gaussianPDFReal 0 1 (|(Matrix.of (fun i j ↦ σ₀ * E i j) i j -
                  θ₀.eval i j) / θ₀.sigma|)) ^ α)) := by
            congr 2; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
        _ = _ := by simp_rw [hterm]
    rw [hrhs]; simp_rw [hpow, gaussTerm]

/-- Mean-value Lipschitz bound from `HasDerivAt` and derivative bound on $[1/2, 2]$. -/
theorem abs_sub_le_of_hasDerivAt_Icc {f f' : ℝ → ℝ} {C r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Icc (1 / 2 : ℝ) 2) (hr₂ : r₂ ∈ Icc (1 / 2 : ℝ) 2)
    (hd : ∀ r ∈ Icc (1 / 2 : ℝ) 2, HasDerivAt f (f' r) r)
    (hbd : ∀ r ∈ Icc (1 / 2 : ℝ) 2, |f' r| ≤ C) :
    |f r₁ - f r₂| ≤ C * |r₁ - r₂| := by
  have hseg : ∀ a b : ℝ, a ∈ Icc (1 / 2 : ℝ) 2 → b ∈ Icc (1 / 2 : ℝ) 2 → a ≤ b →
      |f b - f a| ≤ C * (b - a) := fun a b ha hb hab ↦ by
    have hw : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x := fun x hx ↦
      (hd x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩).hasDerivWithinAt
    have hwb : ∀ x ∈ Ico a b, ‖f' x‖ ≤ C := fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact hbd x ⟨ha.1.trans hx.1, hx.2.le.trans hb.2⟩
    simpa only [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment' hw hwb b
      ⟨hab, le_rfl⟩
  rcases le_total r₁ r₂ with h | h
  · rw [abs_sub_comm (f r₁), abs_sub_comm r₁, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hseg r₁ r₂ hr₁ hr₂ h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hseg r₂ r₁ hr₂ hr₁ h

/-- Uniform Lipschitz bound on $[1/2, 2]$ shared by `gaussEmpObj` and `gaussRankZeroPopObj`. -/
theorem exists_lipschitz_gaussEmpObj {α : ℝ} (hα : 0 < α) :
    ∃ M_lip : ℝ, 0 < M_lip ∧
      (∀ (n p : ℕ), n ≠ 0 → p ≠ 0 → ∀ (E : Fin n → Fin p → ℝ) (r₁ r₂ : ℝ),
        r₁ ∈ Icc (1 / 2 : ℝ) 2 → r₂ ∈ Icc (1 / 2 : ℝ) 2 →
          |gaussEmpObj α E r₁ - gaussEmpObj α E r₂| ≤ M_lip * |r₁ - r₂|) ∧
      (∀ r₁ ∈ Icc (1 / 2 : ℝ) 2, ∀ r₂ ∈ Icc (1 / 2 : ℝ) 2,
        |gaussRankZeroPopObj α r₁ - gaussRankZeroPopObj α r₂| ≤ M_lip * |r₁ - r₂|) := by
  obtain ⟨M₁, hM₁, hD1⟩ := exists_bound_gaussTermD1 hα
  let d := densityPowerIntegral (gaussianPDFReal 0 1) α
  have hd_pos : 0 < d := by
    dsimp [d]; rw [densityPowerIntegral_gaussianPDFReal (by linarith)]; positivity
  let Lα := α * max ((1 / 2 : ℝ) ^ (α - 1)) ((2 : ℝ) ^ (α - 1))
  let L₁ := Lα * d + (1 + 1 / α) * M₁
  have hL₁_pos : 0 < L₁ := by positivity
  have hr_lip : ∀ r₁ ∈ Icc (1 / 2 : ℝ) 2, ∀ r₂ ∈ Icc (1 / 2 : ℝ) 2, |r₁ ^ α - r₂ ^ α| ≤
      Lα * |r₁ - r₂| := fun r₁ hr₁ r₂ hr₂ ↦
    abs_sub_le_of_hasDerivAt_Icc hr₁ hr₂
      (fun r hr ↦ Real.hasDerivAt_rpow_const (Or.inl (by linarith [hr.1] : r ≠ 0)))
      fun r hr ↦ by
        rw [abs_mul, abs_of_pos hα, abs_of_pos (Real.rpow_pos_of_pos (by linarith [hr.1]) _)]
        exact mul_le_mul_of_nonneg_left (rpow_le_on_half_two hr.1 hr.2) hα.le
  have hterm_lip : ∀ z r₁ r₂ : ℝ, r₁ ∈ Icc (1 / 2 : ℝ) 2 → r₂ ∈ Icc (1 / 2 : ℝ) 2 →
      |gaussTerm α r₁ z - gaussTerm α r₂ z| ≤ M₁ * |r₁ - r₂| := fun z r₁ r₂ hr₁ hr₂ ↦
    abs_sub_le_of_hasDerivAt_Icc hr₁ hr₂
      (fun r hr ↦ hasDerivAt_gaussTerm (by linarith [hr.1])) (fun r hr ↦ hD1 r hr z)
  refine ⟨L₁, hL₁_pos, fun n p hn hp E r₁ r₂ hr₁ hr₂ ↦ ?_, fun r₁ hr₁ r₂ hr₂ ↦ ?_⟩
  · have hnp : (0 : ℝ) < (n : ℝ) * (p : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp))
    have havg : |(1 / ((n : ℝ) * (p : ℝ))) * ∑ i : Fin n, ∑ j : Fin p, gaussTerm α r₁ (E i j) -
        (1 / ((n : ℝ) * (p : ℝ))) * ∑ i : Fin n, ∑ j : Fin p, gaussTerm α r₂ (E i j)| ≤
        M₁ * |r₁ - r₂| := by
      rw [← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hnp)]
      simp_rw [← Finset.sum_sub_distrib]
      refine (mul_le_mul_of_nonneg_left (((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans
        (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          hterm_lip (E i j) r₁ r₂ hr₁ hr₂)) (by positivity)).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hnp.ne']
    have heq : gaussEmpObj α E r₁ - gaussEmpObj α E r₂ =
        (r₁ ^ α - r₂ ^ α) * d - (1 + 1 / α) * ((1 / ((n : ℝ) * (p : ℝ))) *
          ∑ i, ∑ j, gaussTerm α r₁ (E i j) - (1 / ((n : ℝ) * (p : ℝ))) *
          ∑ i, ∑ j, gaussTerm α r₂ (E i j)) := by
      dsimp only [gaussEmpObj, d]; ring
    rw [heq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hd_pos, abs_of_pos (by positivity : 0 < 1 + 1 / α)]
    have h1 := mul_le_mul_of_nonneg_right (hr_lip r₁ hr₁ r₂ hr₂) hd_pos.le
    have h2 := mul_le_mul_of_nonneg_left havg (by positivity : 0 ≤ 1 + 1 / α)
    linarith [show L₁ * |r₁ - r₂| = Lα * |r₁ - r₂| * d + (1 + 1 / α) * (M₁ * |r₁ - r₂|) by
      dsimp [L₁]; ring]
  · have hint_p {r : ℝ} (hr : 0 < r) :
        Integrable (fun z : ℝ ↦ gaussTerm α r z * gaussianPDFReal 0 1 z) :=
      (integrable_gaussianPDFReal_zero_one.const_mul
        (r ^ α * (gaussianPDFReal 0 1 0) ^ α)).mono'
        ((((continuous_const : Continuous fun _ : ℝ ↦ r ^ α).mul
          ((continuous_gaussianPDFReal_zero_one.comp
            (continuous_const.mul continuous_id)).rpow_const fun _ ↦
              Or.inl (gaussianPDFReal_zero_one_pos _).ne')).mul
          continuous_gaussianPDFReal_zero_one).aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ by
          have hphi_nn := (gaussianPDFReal_zero_one_pos z).le
          have hr_nn : 0 ≤ (gaussianPDFReal 0 1 (r * z)) ^ α :=
            Real.rpow_nonneg (gaussianPDFReal_zero_one_pos _).le _
          rw [gaussTerm, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_pos (Real.rpow_pos_of_pos hr _), abs_of_nonneg hr_nn,
            abs_of_nonneg hphi_nn]
          have hle_phi : (gaussianPDFReal 0 1 (r * z)) ^ α ≤ (gaussianPDFReal 0 1 0) ^ α :=
            Real.rpow_le_rpow (gaussianPDFReal_zero_one_pos _).le
              (gaussianPDFReal_zero_one_le_zero _) hα.le
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hle_phi (Real.rpow_nonneg hr.le _)) hphi_nn)
    have hpop_eq (r : ℝ) : gaussRankZeroPopObj α r =
        r ^ α * d - (1 + 1 / α) * ∫ z : ℝ, gaussTerm α r z * gaussianPDFReal 0 1 z := by
      rw [gaussRankZeroPopObj_def]
      congr 2; rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only [gaussTerm]; ring
    have hint_diff :
        |(∫ z : ℝ, gaussTerm α r₁ z * gaussianPDFReal 0 1 z) -
          (∫ z : ℝ, gaussTerm α r₂ z * gaussianPDFReal 0 1 z)| ≤ M₁ * |r₁ - r₂| := by
      have hr₁_pos : 0 < r₁ := by linarith [hr₁.1]
      have hr₂_pos : 0 < r₂ := by linarith [hr₂.1]
      have hsub_int :
          (∫ z : ℝ, gaussTerm α r₁ z * gaussianPDFReal 0 1 z) -
            (∫ z : ℝ, gaussTerm α r₂ z * gaussianPDFReal 0 1 z) =
            ∫ z : ℝ, (gaussTerm α r₁ z * gaussianPDFReal 0 1 z -
              gaussTerm α r₂ z * gaussianPDFReal 0 1 z) :=
        (integral_sub (hint_p hr₁_pos) (hint_p hr₂_pos)).symm
      rw [hsub_int, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hmono := integral_mono ((hint_p hr₁_pos).sub (hint_p hr₂_pos)).norm
        (integrable_gaussianPDFReal_zero_one.const_mul (M₁ * |r₁ - r₂|)) fun z ↦ by
          dsimp only [Pi.sub_apply]
          rw [Real.norm_eq_abs, ← sub_mul, abs_mul,
            abs_of_pos (gaussianPDFReal_zero_one_pos z)]
          exact mul_le_mul_of_nonneg_right (hterm_lip z r₁ r₂ hr₁ hr₂)
            (gaussianPDFReal_zero_one_pos z).le
      rwa [integral_const_mul, integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one] at hmono
    rw [hpop_eq r₁, hpop_eq r₂, show r₁ ^ α * d - (1 + 1 / α) *
          (∫ z, gaussTerm α r₁ z * gaussianPDFReal 0 1 z) -
        (r₂ ^ α * d - (1 + 1 / α) * (∫ z, gaussTerm α r₂ z * gaussianPDFReal 0 1 z)) =
        (r₁ ^ α - r₂ ^ α) * d - (1 + 1 / α) *
          ((∫ z, gaussTerm α r₁ z * gaussianPDFReal 0 1 z) -
           (∫ z, gaussTerm α r₂ z * gaussianPDFReal 0 1 z)) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hd_pos, abs_of_pos (by positivity : 0 < 1 + 1 / α)]
    have h1 := mul_le_mul_of_nonneg_right (hr_lip r₁ hr₁ r₂ hr₂) hd_pos.le
    have h2 := mul_le_mul_of_nonneg_left hint_diff (by positivity : 0 ≤ 1 + 1 / α)
    linarith [show L₁ * |r₁ - r₂| = Lα * |r₁ - r₂| * d + (1 + 1 / α) * (M₁ * |r₁ - r₂|) by
      dsimp [L₁]; ring]

private lemma integrable_finsetSum_scale {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {P : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun ω ↦ ∑ i ∈ (∅ : Finset ι), f i ω) = (0 : Ω → ℝ) from
      funext fun _ ↦ Finset.sum_empty]
    exact integrable_zero Ω ℝ P
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finsetSum_scale {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {P : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finsetSum_scale s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Chebyshev concentration bound for sample averages of bounded measurable functions of i.i.d.
standard Gaussian entries. -/
theorem avg_iid_chebyshev_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (n p : ℕ) (hn : n ≠ 0) (hp : p ≠ 0)
    {E : Fin n × Fin p → Ω → ℝ} (hindep : iIndepFun E P)
    (hlaw : ∀ idx, HasLaw (E idx) (gaussianReal 0 1) P)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) {M : ℝ} (hφ_bd : ∀ z : ℝ, |φ z| ≤ M)
    {μ ε : ℝ} (hmean : (∫ z : ℝ, φ z * gaussianPDFReal 0 1 z) = μ) (hε : 0 < ε) :
    P.real {ω | ε ≤ |(1 / ((n : ℝ) * (p : ℝ))) *
      (∑ i : Fin n, ∑ j : Fin p, φ (E (i, j) ω)) - μ|} ≤
      M ^ 2 / (((n : ℝ) * (p : ℝ)) * ε ^ 2) := by
  have hμ : gaussianReal 0 1 =
      volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
  have hM : 0 ≤ M := (abs_nonneg _).trans (hφ_bd 0)
  have hnp_pos : 0 < (n : ℝ) * (p : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp))
  let Y : Fin n × Fin p → Ω → ℝ := fun idx ω ↦ φ (E idx ω)
  have hY_mem (idx : Fin n × Fin p) : MemLp (Y idx) 2 P :=
    memLp_of_bounded (a := -M) (b := M) (Eventually.of_forall fun _ ↦ abs_le.mp (hφ_bd _))
      ((hφ_meas.comp_aemeasurable (hlaw idx).aemeasurable).aestronglyMeasurable) 2
  have hY_mean (idx : Fin n × Fin p) : P[Y idx] = μ := by
    change ∫ ω, (φ ∘ E idx) ω ∂P = μ
    rw [(hlaw idx).integral_comp hφ_meas.aestronglyMeasurable, hμ,
      integral_withDensity_eq_integral_toReal_smul
        (measurable_gaussianPDFReal 0 1).ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← hmean]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (gaussianPDFReal_zero_one_pos z).le, smul_eq_mul, mul_comm]
  let S : Ω → ℝ := ∑ idx : Fin n × Fin p, Y idx
  have hS_mem : MemLp S 2 P := memLp_finsetSum' _ fun idx _ ↦ hY_mem idx
  have hS_mean : P[S] = ((n : ℝ) * (p : ℝ)) * μ := by
    rw [show S = fun ω ↦ ∑ idx, Y idx ω from funext fun ω ↦ Finset.sum_apply ω _ _,
      integral_finsetSum_scale _ fun idx _ ↦ (hY_mem idx).integrable one_le_two]
    simp [hY_mean, Finset.sum_const, mul_assoc]
  have hS_var : Var[S; P] ≤ ((n : ℝ) * (p : ℝ)) * M ^ 2 := by
    rw [IndepFun.variance_sum (fun idx _ ↦ hY_mem idx)
      (fun i _ j _ h ↦ (hindep.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)).indepFun h)]
    have hterm : ∀ idx : Fin n × Fin p, Var[Y idx; P] ≤ M ^ 2 := fun idx ↦
      (variance_le_expectation_sq (hY_mem idx).aestronglyMeasurable).trans
        ((integral_mono (hY_mem idx).integrable_sq (integrable_const (M ^ 2)) fun _ ↦ by
          rw [← sq_abs (Y idx _)]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bd _) 2).trans_eq
          ((integral_const (M ^ 2)).trans (by simp [smul_eq_mul])))
    exact (Finset.sum_le_sum fun idx _ ↦ hterm idx).trans_eq (by simp [mul_assoc])
  have hset : {ω | ε ≤ |(1 / ((n : ℝ) * (p : ℝ))) * (∑ i, ∑ j, φ (E (i, j) ω)) - μ|} =
      {ω | ((n : ℝ) * (p : ℝ)) * ε ≤ |S ω - P[S]|} := by
    ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hS_mean]
    simp only [S, Finset.sum_apply, Y]
    rw [← Fintype.sum_prod_type' (fun i j ↦ φ (E (i, j) ω)), show
      1 / ((n : ℝ) * (p : ℝ)) * (∑ x : Fin n × Fin p, φ (E x ω)) - μ =
        ((∑ x, φ (E x ω)) - (n : ℝ) * (p : ℝ) * μ) / ((n : ℝ) * (p : ℝ)) by
      field_simp [hnp_pos.ne'], abs_div, abs_of_pos hnp_pos, le_div_iff₀ hnp_pos, mul_comm ε]
  rw [hset, Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (meas_ge_le_variance_div_sq hS_mem (mul_pos hnp_pos hε))).trans
    ((ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))).trans_le
      ((div_le_div_of_nonneg_right hS_var (sq_nonneg _)).trans_eq
        (by field_simp [hnp_pos.ne', hε.ne'])))

/-- Uniform convergence of `gaussEmpObj` to `gaussRankZeroPopObj` over $[1/2, 2]$. -/
theorem tendsto_unif_gaussEmpObj
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} {n p : ι → ℕ} {α : ℝ} (hα : 0 < α)
    (hn : Tendsto (fun m ↦ (n m : ℝ)) l atTop) (hp : Tendsto (fun m ↦ (p m : ℝ)) l atTop)
    {E : ∀ m, Fin (n m) × Fin (p m) → Ω m → ℝ} (hindep : ∀ m, iIndepFun (E m) (P m))
    (hlaw : ∀ m idx, HasLaw (E m idx) (gaussianReal 0 1) (P m)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (P m).real {ω | ∃ r ∈ Icc (1 / 2 : ℝ) 2,
      ε ≤ |gaussEmpObj α (fun i j ↦ E m (i, j) ω) r - gaussRankZeroPopObj α r|}) l (𝓝 0) := by
  obtain ⟨M_lip, hM_lip, hL_emp, hL_pop⟩ := exists_lipschitz_gaussEmpObj hα
  obtain ⟨N, hN⟩ := exists_nat_gt (6 * M_lip / ε)
  have hN_pos : 0 < (N : ℝ) := lt_trans (by positivity) hN
  let rGrid (k : Fin (N + 1)) : ℝ := (1 / 2 : ℝ) + (3 : ℝ) / 2 * (k : ℝ) / (N : ℝ)
  have hrGrid_mem (k : Fin (N + 1)) : rGrid k ∈ Icc (1 / 2 : ℝ) 2 := by
    have hk_le : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.isLt)
    refine ⟨by dsimp [rGrid]; exact le_add_of_nonneg_right (by positivity), ?_⟩
    dsimp [rGrid]
    have hdiv : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hk_le
    rw [mul_div_assoc]
    linarith
  have hcover (r : ℝ) (hr : r ∈ Icc (1 / 2 : ℝ) 2) :
      ∃ k : Fin (N + 1), |r - rGrid k| ≤ (3 / 2 : ℝ) / (N : ℝ) := by
    let q : ℝ := (r - 1 / 2) * (N : ℝ) / (3 / 2 : ℝ)
    have hq_nn : 0 ≤ q := by have := hr.1; dsimp [q]; positivity
    have hq_le : q ≤ (N : ℝ) := by
      have := hr.2; dsimp [q]; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3 / 2)]; nlinarith
    by_cases htop : N ≤ Nat.floor q
    · refine ⟨⟨N, Nat.lt_succ_self N⟩, ?_⟩
      have hq_eq : q = (N : ℝ) :=
        le_antisymm hq_le ((Nat.cast_le.mpr htop).trans (Nat.floor_le hq_nn))
      have hr2 : r = 2 := by
        dsimp [q] at hq_eq; field_simp [hN_pos.ne'] at hq_eq; linarith
      have hg2 : rGrid ⟨N, Nat.lt_succ_self N⟩ = 2 := by
        dsimp [rGrid]; field_simp [hN_pos.ne']; ring
      rw [hr2, hg2, sub_self, abs_zero]; positivity
    · have hlt : Nat.floor q < N := not_le.mp htop
      let k : Fin (N + 1) := ⟨Nat.floor q, Nat.lt_succ_of_lt hlt⟩
      refine ⟨k, ?_⟩
      have hk1 : (k : ℝ) ≤ q := Nat.floor_le hq_nn
      have hk2 : q < (k : ℝ) + 1 := Nat.lt_floor_add_one q
      have hdiff : r - rGrid k = (3 / 2 : ℝ) / (N : ℝ) * (q - (k : ℝ)) := by
        dsimp [rGrid, q, k]; field_simp [hN_pos.ne']; ring
      rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < (3 / 2 : ℝ) / (N : ℝ)),
        abs_of_nonneg (sub_nonneg.mpr hk1)]
      exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_eq (mul_one _)
  have h1a : 0 < 1 + 1 / α := by positivity
  let M_term : ℝ := (2 : ℝ) ^ α * (gaussianPDFReal 0 1 0) ^ α
  let C_grid : ℝ := ((N : ℝ) + 1) * (M_term ^ 2 / ((ε / (3 * (1 + 1 / α))) ^ 2))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (by
    simpa [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := C_grid)).mul
        (tendsto_inv_atTop_zero.comp (hn.atTop_mul_atTop₀ hp)))
  filter_upwards [hn.eventually (eventually_gt_atTop 0), hp.eventually (eventually_gt_atTop 0)]
    with m hnm hpm
  have hn_ne : n m ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.cast_pos.mp hnm)
  have hp_ne : p m ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.cast_pos.mp hpm)
  have _ := (hlaw m (⟨0, Nat.pos_of_ne_zero hn_ne⟩,
    ⟨0, Nat.pos_of_ne_zero hp_ne⟩)).isProbabilityMeasure
  let B (k : Fin (N + 1)) : Set (Ω m) :=
    {ω | ε / 3 ≤ |gaussEmpObj α (fun i j ↦ E m (i, j) ω) (rGrid k) -
      gaussRankZeroPopObj α (rGrid k)|}
  have hsub : {ω | ∃ r ∈ Icc (1 / 2 : ℝ) 2,
      ε ≤ |gaussEmpObj α (fun i j ↦ E m (i, j) ω) r - gaussRankZeroPopObj α r|} ⊆
      ⋃ k : Fin (N + 1), B k := by
    rintro ω ⟨r, hr, hε_r⟩
    obtain ⟨k, hk⟩ := hcover r hr
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    have hM_step : M_lip * |r - rGrid k| < ε / 3 := by
      have h1 : M_lip * |r - rGrid k| ≤ M_lip * ((3 / 2 : ℝ) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hk hM_lip.le
      have h2 : M_lip * ((3 / 2 : ℝ) / (N : ℝ)) < ε / 4 := by
        rw [show M_lip * ((3 / 2 : ℝ) / (N : ℝ)) = (3 / 2 : ℝ) * M_lip / (N : ℝ) by ring,
          div_lt_iff₀ hN_pos]
        have hmul := mul_lt_mul_of_pos_left hN (by positivity : 0 < ε / 4)
        rw [show ε / 4 * (6 * M_lip / ε) = (3 / 2 : ℝ) * M_lip by
          field_simp [hε.ne']; norm_num] at hmul
        linarith
      linarith
    have h1 := hL_emp (n m) (p m) hn_ne hp_ne (fun i j ↦ E m (i, j) ω) r (rGrid k) hr
      (hrGrid_mem k)
    have h2 := hL_pop r hr (rGrid k) (hrGrid_mem k)
    have htri : |gaussEmpObj α (fun i j ↦ E m (i, j) ω) r - gaussRankZeroPopObj α r| ≤
        |gaussEmpObj α (fun i j ↦ E m (i, j) ω) r -
          gaussEmpObj α (fun i j ↦ E m (i, j) ω) (rGrid k)| +
        |gaussEmpObj α (fun i j ↦ E m (i, j) ω) (rGrid k) - gaussRankZeroPopObj α (rGrid k)| +
        |gaussRankZeroPopObj α (rGrid k) - gaussRankZeroPopObj α r| := by
      calc |gaussEmpObj α (fun i j ↦ E m (i, j) ω) r - gaussRankZeroPopObj α r|
          = |(gaussEmpObj α (fun i j ↦ E m (i, j) ω) r -
                gaussEmpObj α (fun i j ↦ E m (i, j) ω) (rGrid k)) +
              ((gaussEmpObj α (fun i j ↦ E m (i, j) ω) (rGrid k) -
                  gaussRankZeroPopObj α (rGrid k)) +
                (gaussRankZeroPopObj α (rGrid k) - gaussRankZeroPopObj α r))| := by
            congr 1; ring
        _ ≤ |gaussEmpObj α (fun i j ↦ E m (i, j) ω) r -
                gaussEmpObj α (fun i j ↦ E m (i, j) ω) (rGrid k)| +
              (|gaussEmpObj α (fun i j ↦ E m (i, j) ω) (rGrid k) -
                  gaussRankZeroPopObj α (rGrid k)| +
                |gaussRankZeroPopObj α (rGrid k) - gaussRankZeroPopObj α r|) :=
            (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
        _ = _ := by ring
    change ε / 3 ≤ |gaussEmpObj α (fun i j ↦ E m (i, j) ω) (rGrid k) -
      gaussRankZeroPopObj α (rGrid k)|
    rw [abs_sub_comm (gaussRankZeroPopObj α (rGrid k))] at htri
    linarith
  have hB_le (k : Fin (N + 1)) :
      (P m).real (B k) ≤ M_term ^ 2 / (((n m : ℝ) * (p m : ℝ)) *
        (ε / (3 * (1 + 1 / α))) ^ 2) := by
    let r₀ := rGrid k
    have hr₀ : r₀ ∈ Icc (1 / 2 : ℝ) 2 := hrGrid_mem k
    have hr₀_pos : 0 < r₀ := by linarith [hr₀.1]
    have hset_eq : B k = {ω | ε / (3 * (1 + 1 / α)) ≤
        |(1 / ((n m : ℝ) * (p m : ℝ))) *
          (∑ i : Fin (n m), ∑ j : Fin (p m), gaussTerm α r₀ (E m (i, j) ω)) -
          ∫ z : ℝ, gaussTerm α r₀ z * gaussianPDFReal 0 1 z|} := by
      ext ω; simp only [B, Set.mem_ofPred_eq]
      have hdiff : gaussEmpObj α (fun i j ↦ E m (i, j) ω) r₀ - gaussRankZeroPopObj α r₀ =
          -(1 + 1 / α) * ((1 / ((n m : ℝ) * (p m : ℝ))) *
            (∑ i : Fin (n m), ∑ j : Fin (p m), gaussTerm α r₀ (E m (i, j) ω)) -
            ∫ z : ℝ, gaussTerm α r₀ z * gaussianPDFReal 0 1 z) := by
        rw [gaussEmpObj_def, gaussRankZeroPopObj_def]
        have heq_int : r₀ ^ α * ∫ z : ℝ, (gaussianPDFReal 0 1 (r₀ * z)) ^ α *
              gaussianPDFReal 0 1 z =
            ∫ z : ℝ, gaussTerm α r₀ z * gaussianPDFReal 0 1 z := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          dsimp only [gaussTerm]; ring
        rw [heq_int]; ring
      rw [hdiff, abs_mul, abs_neg, abs_of_pos h1a]
      rw [show ε / 3 = (1 + 1 / α) * (ε / (3 * (1 + 1 / α))) by field_simp [h1a.ne']]
      exact mul_le_mul_iff_right₀ h1a
    rw [hset_eq]
    refine avg_iid_chebyshev_bound (n m) (p m) hn_ne hp_ne (hindep m) (hlaw m) ?_ ?_ rfl
      (by positivity)
    · exact measurable_const.mul ((continuous_gaussianPDFReal_zero_one.comp
        (continuous_const.mul continuous_id)).measurable.pow_const α)
    · intro z
      rw [gaussTerm, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr₀_pos _),
        abs_of_pos (Real.rpow_pos_of_pos (gaussianPDFReal_zero_one_pos _) _)]
      exact mul_le_mul (Real.rpow_le_rpow hr₀_pos.le hr₀.2 hα.le)
        (Real.rpow_le_rpow (gaussianPDFReal_zero_one_pos _).le (gaussianPDFReal_zero_one_le_zero _)
          hα.le)
        (Real.rpow_nonneg (gaussianPDFReal_zero_one_pos _).le _)
        (Real.rpow_nonneg zero_le_two _)
  have hunion : (P m).real (⋃ k : Fin (N + 1), B k) ≤ ∑ k : Fin (N + 1), (P m).real (B k) :=
    measureReal_iUnion_fintype_le B
  refine ((measureReal_mono hsub (measure_ne_top (P m) _)).trans hunion).trans ?_
  refine (Finset.sum_le_sum fun k _ ↦ hB_le k).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  dsimp [C_grid]; ring

end Papers.arxiv_2510_19583
