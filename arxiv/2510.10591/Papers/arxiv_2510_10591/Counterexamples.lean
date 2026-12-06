module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Selk, "Reweighting metric measure
   spaces and Onsager-Machlup", arXiv:2510.10591, https://arxiv.org/abs/2510.10591. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10591.ConformalMetric
public import Papers.arxiv_2510_10591.MeasureReweighting

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Real

/-!
# Stretched-Exponential Model and Sharpness Witnesses

This module constructs an explicit stretched-exponential Borel measure on `ℝ` together with three
sharpness witnesses on `ℝ` and `EuclideanSpace ℝ (Fin 1)` under standard Lean axioms:

1. **Two-well stretched-exponential model (`twoWellMeasure`, `twoWellSet`):** On `(ℝ, |·|)` with
   `dμ₀(t) = e^{-1 / min(|t|, |t - 4|)} dt` and `Z = {0, 4}`, `0` is an Onsager–Machlup functional
   on `Z`, and small balls at `0 ∈ Z` satisfy `lim_{r → 0⁺} r^1 log μ₀(B₀(r, 0)) = -1`.
2. **Nonconstant conformal potential constant near `Z` (`bumpPotential`):** `U(t) = max(0, |t| - 6)`
   is locally uniformly continuous and globally nonconstant yet vanishes on `[-6, 6]`,
   so `e^{-U} d₀` admits `0` as an Onsager–Machlup functional on `Z = {0, 4}`.
3. **Asymmetric conformal potential with `U|_Z = 0` (`asymPotential`, `asymOM`):** When `Z` is not
   dense in `X`, a locally uniformly continuous `U` can vanish on `Z = {0, 4}` while shifting the
   conformal Onsager–Machlup functional on `Z` to `asymOM` (`1 / 4` at `0` and `0` at `4`), which
   does not differ from `OM₀ = 0` by an additive constant on `Z`.
4. **Singular measure-reweighting potential on `ℝ¹` (`singularPotential`):** For `f(x) = -|x₀|⁻¹`
   (`f(0) = 0`) on `EuclideanSpace ℝ (Fin 1)`, every Euclidean open ball around `0` has infinite
   `e^{-f} λ`-measure, precluding any Onsager–Machlup functional on `Set.univ`.

## Main declarations

* `Papers.arxiv_2510_10591.twoWellDensity`, `Papers.arxiv_2510_10591.twoWellMeasure`,
  `Papers.arxiv_2510_10591.twoWellSet`,
  `Papers.arxiv_2510_10591.isOnsagerMachlupOn_twoWellMeasure`,
  `Papers.arxiv_2510_10591.tendsto_twoWellMeasure_smallBall`: two-well stretched-exponential
  measure on `ℝ`, baseline Onsager–Machlup property, and `α = 1`, `C = 1` small-ball asymptotic.
* `Papers.arxiv_2510_10591.bumpPotential`,
  `Papers.arxiv_2510_10591.isOnsagerMachlupWith_twoWell_bumpPotential`: globally nonconstant
  potential supported away from `twoWellSet` preserving `OM = 0` on `twoWellSet`.
* `Papers.arxiv_2510_10591.asymPotential`, `Papers.arxiv_2510_10591.asymOM`,
  `Papers.arxiv_2510_10591.isOnsagerMachlupWith_twoWell_asymPotential`,
  `Papers.arxiv_2510_10591.not_isOnsagerMachlupWith_twoWell_asymPotential_zero`: conformal
  potential vanishing on `twoWellSet` whose conformal `OM` differs from `0` beyond constants.
* `Papers.arxiv_2510_10591.singularPotential`,
  `Papers.arxiv_2510_10591.reweightMeasure_singularPotential_ball_zero_eq_top`,
  `Papers.arxiv_2510_10591.not_onsagerMachlupWith_singularPotential`: singular potential on
  `EuclideanSpace ℝ (Fin 1)` assigning `⊤` to every neighborhood of `0`.

## Source correspondence

* Stretched-exponential small-ball regime: `main.tex`, lines 55–63.
* Euclidean approximation under metric reweighting: `main.tex`, lines 150–155.
* Conformal metric rigidity under stretched-exponential small balls: `main.tex`, lines 156–158.

## Formalization Notes

In `arXiv:2510.10591v1`, three omitted hypotheses are witnessed on spaces meeting all assumptions:
* `main.tex`, line 59: nonconstancy of `U` on `Z` (not merely on `X`) is needed; see
  `isOnsagerMachlupWith_twoWell_bumpPotential`.
* `main.tex`, lines 156–158: for non-dense `Z`, `U` constant on `Z` need not fix `d = e^{-U} d₀`
  near `Z`; see `isOnsagerMachlupWith_twoWell_asymPotential`.
* `main.tex`, lines 150–155: continuity (or local boundedness) of `f` is needed for finite ball
  measures under `e^{-f} λ`; see `not_onsagerMachlupWith_singularPotential`.
-/

public section

namespace Papers.arxiv_2510_10591

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Elementary calculus and integral bounds for `t ↦ exp(-t⁻¹)` -/

private noncomputable def expNegInv (t : ℝ) : ℝ := if t ≤ 0 then 0 else Real.exp (-t⁻¹)

private lemma expNegInv_of_nonpos {t : ℝ} (ht : t ≤ 0) : expNegInv t = 0 := by
  simp only [expNegInv]; split_ifs; rfl

private lemma expNegInv_of_pos {t : ℝ} (ht : 0 < t) : expNegInv t = Real.exp (-t⁻¹) := by
  simp only [expNegInv]; split_ifs with hle <;> [linarith; rfl]

private lemma expNegInv_nonneg (t : ℝ) : 0 ≤ expNegInv t := by
  simp only [expNegInv]; split_ifs; exacts [le_rfl, (Real.exp_pos _).le]

private lemma expNegInv_le_one (t : ℝ) : expNegInv t ≤ 1 := by
  simp only [expNegInv]; split_ifs with ht
  · exact zero_le_one
  · exact (Real.exp_le_exp.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 ht).le))).trans_eq Real.exp_zero

private lemma expNegInv_le_abs (t : ℝ) : |expNegInv t| ≤ |t| := by
  rw [abs_of_nonneg (expNegInv_nonneg t)]
  rcases le_or_gt t 0 with ht | ht
  · rw [expNegInv_of_nonpos ht]; exact abs_nonneg t
  · rw [expNegInv_of_pos ht, abs_of_pos ht]
    have h1 : 1 ≤ t * Real.exp t⁻¹ :=
      (mul_inv_cancel₀ ht.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp t⁻¹]) ht.le)
    calc Real.exp (-t⁻¹) = Real.exp (-t⁻¹) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-t⁻¹) * (t * Real.exp t⁻¹) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = t * (Real.exp (-t⁻¹) * Real.exp t⁻¹) := by ring
      _ = t := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private lemma continuous_expNegInv : Continuous expNegInv := by
  rw [continuous_iff_continuousAt]; intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) t).congr ?_
    filter_upwards [Iio_mem_nhds ht] with s hs using (expNegInv_of_nonpos (mem_Iio.1 hs).le).symm
  · refine Metric.continuousAt_iff.2 fun ε hε ↦ ⟨ε, hε, fun {s} hs ↦ ?_⟩
    rw [Real.dist_eq, expNegInv_of_nonpos le_rfl, sub_zero]
    rw [Real.dist_eq, sub_zero] at hs
    exact (expNegInv_le_abs s).trans_lt hs
  · refine (Real.continuous_exp.continuousAt.comp ((continuousAt_inv₀ ht.ne').neg)).congr ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs using (expNegInv_of_pos (mem_Ioi.1 hs)).symm

private noncomputable def expNegInvAux (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else t ^ 2 * Real.exp (-t⁻¹)

private lemma hasDerivAt_expNegInvAux (t : ℝ) :
    HasDerivAt expNegInvAux ((1 + 2 * t) * expNegInv t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [expNegInv_of_nonpos ht.le, mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    simp only [expNegInvAux]; split_ifs with hle <;> [rfl; linarith [mem_Iio.1 hs]]
  · rw [expNegInv_of_nonpos le_rfl, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have h0 : expNegInvAux 0 = 0 := by simp [expNegInvAux]
    refine squeeze_zero_norm (a := fun h : ℝ ↦ |h|) (fun h ↦ ?_)
      (by simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    rw [zero_add, h0, sub_zero, smul_eq_mul, Real.norm_eq_abs]
    simp only [expNegInvAux]; split_ifs with hh
    · simp
    · have hh_pos : 0 < h := not_le.1 hh
      have hexp_le : Real.exp (-h⁻¹) ≤ 1 := by
        simpa only [expNegInv_of_pos hh_pos] using expNegInv_le_one h
      rw [show h⁻¹ * (h ^ 2 * Real.exp (-h⁻¹)) = h * Real.exp (-h⁻¹) by field_simp [hh_pos.ne'],
        abs_of_nonneg (mul_nonneg hh_pos.le (Real.exp_pos _).le), abs_of_pos hh_pos]
      exact (mul_le_mul_of_nonneg_left hexp_le hh_pos.le).trans_eq (mul_one h)
  · rw [expNegInv_of_pos ht]
    have hd0 : HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) * s⁻¹) ((-1 : ℝ) * -(t ^ 2)⁻¹) t :=
      (hasDerivAt_inv ht.ne').const_mul (-1)
    have hd1 : HasDerivAt (fun s : ℝ ↦ -s⁻¹) ((-1 : ℝ) * -(t ^ 2)⁻¹) t :=
      hd0.congr_of_eventuallyEq (Eventually.of_forall fun s : ℝ ↦ by ring)
    have hd_inv : HasDerivAt (fun s : ℝ ↦ -s⁻¹) ((t ^ 2)⁻¹) t := by convert hd1 using 1; ring
    have hd_pow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have hd_mul := hd_pow.mul hd_inv.exp
    rw [show 2 * t * Real.exp (-t⁻¹) + t ^ 2 * (Real.exp (-t⁻¹) * (t ^ 2)⁻¹) =
        (1 + 2 * t) * Real.exp (-t⁻¹) by field_simp [pow_ne_zero 2 ht.ne']; ring] at hd_mul
    refine hd_mul.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    simp only [expNegInvAux]; split_ifs with hle <;> [linarith [mem_Ioi.1 hs]; rfl]

private lemma integral_one_add_two_mul_expNegInv {a : ℝ} (ha : 0 < a) :
    ∫ t in (0 : ℝ)..a, (1 + 2 * t) * expNegInv t = a ^ 2 * Real.exp (-a⁻¹) := by
  have hint : IntervalIntegrable (fun t ↦ (1 + 2 * t) * expNegInv t) volume 0 a :=
    ((continuous_const.add (continuous_const.mul continuous_id)).mul
      continuous_expNegInv).intervalIntegrable 0 a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_expNegInvAux t) hint]
  simp only [expNegInvAux]; split_ifs with h1 h2 <;> linarith

private lemma integral_expNegInv_bounds {a : ℝ} (ha : 0 < a) :
    a ^ 2 * Real.exp (-a⁻¹) / (1 + 2 * a) ≤ ∫ t in (0 : ℝ)..a, expNegInv t ∧
      ∫ t in (0 : ℝ)..a, expNegInv t ≤ a ^ 2 * Real.exp (-a⁻¹) := by
  have hf_int : IntervalIntegrable expNegInv volume 0 a :=
    continuous_expNegInv.intervalIntegrable 0 a
  have hg_int : IntervalIntegrable (fun t ↦ (1 + 2 * t) * expNegInv t) volume 0 a :=
    ((continuous_const.add (continuous_const.mul continuous_id)).mul
      continuous_expNegInv).intervalIntegrable 0 a
  have h1 := intervalIntegral.integral_mono_on ha.le hf_int hg_int fun t ht ↦ by
    nlinarith [ht.1, expNegInv_nonneg t]
  have h2 : ∫ t in (0 : ℝ)..a, (1 + 2 * t) * expNegInv t ≤
      (1 + 2 * a) * ∫ t in (0 : ℝ)..a, expNegInv t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ha.le hg_int (hf_int.const_mul _) fun t ht ↦ by
      nlinarith [ht.2, expNegInv_nonneg t]
  rw [integral_one_add_two_mul_expNegInv ha] at h1 h2
  exact ⟨(div_le_iff₀' (by linarith : 0 < 1 + 2 * a)).2 h2, h1⟩

private lemma integral_expNegInv_pos {a : ℝ} (ha : 0 < a) :
    0 < ∫ t in (0 : ℝ)..a, expNegInv t :=
  lt_of_lt_of_le (div_pos (mul_pos (sq_pos_of_pos ha) (Real.exp_pos _)) (by linarith))
    (integral_expNegInv_bounds ha).1

/-! ### Section 1: Two-well stretched-exponential Borel measure on `ℝ` -/

/-- Symmetric two-well stretched-exponential density `t ↦ exp(-1 / min(|t|, |t - 4|))` on `ℝ`
(extended continuously by `0` at `t = 0` and `t = 4`). -/
@[nolint defsWithUnderscore]
noncomputable def twoWellDensity (t : ℝ) : ℝ := expNegInv (min |t| |t - 4|)

/-- Unfolding formula for `twoWellDensity` on `ℝ`. -/
theorem twoWellDensity_def (t : ℝ) :
    twoWellDensity t = if min |t| |t - 4| ≤ 0 then 0 else Real.exp (-(min |t| |t - 4|)⁻¹) := by
  rfl

/-- Borel measure on `ℝ` with Lebesgue density `twoWellDensity`, exhibiting stretched-exponential
small-ball decay of order `exp(-1 / r)` around both `0` and `4`. -/
@[nolint defsWithUnderscore]
noncomputable def twoWellMeasure : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.withDensity (fun t ↦ ENNReal.ofReal (twoWellDensity t))

/-- Unfolding formula for `twoWellMeasure`. -/
theorem twoWellMeasure_def :
    twoWellMeasure =
      MeasureTheory.volume.withDensity (fun t ↦ ENNReal.ofReal (twoWellDensity t)) := by rfl

/-- Evaluation of `twoWellMeasure` on a measurable set as a Lebesgue integral. -/
@[simp, grind =]
theorem twoWellMeasure_apply {s : Set ℝ} (hs : MeasurableSet s) :
    twoWellMeasure s = ∫⁻ t in s, ENNReal.ofReal (twoWellDensity t) :=
  withDensity_apply _ hs

/-- The two-point subset `{0, 4} ⊆ ℝ` of well centers for `twoWellMeasure`. -/
@[nolint defsWithUnderscore]
def twoWellSet : Set ℝ := {0, 4}

/-- Unfolding formula for `twoWellSet`. -/
theorem twoWellSet_def : twoWellSet = ({0, 4} : Set ℝ) := by rfl

/-- Membership characterization for `twoWellSet`. -/
@[simp, grind =]
theorem mem_twoWellSet {x : ℝ} : x ∈ twoWellSet ↔ x = 0 ∨ x = 4 := by simp [twoWellSet]

/-- `twoWellDensity` is continuous on `ℝ`. -/
theorem continuous_twoWellDensity : Continuous twoWellDensity :=
  continuous_expNegInv.comp (continuous_abs.min (continuous_id.sub continuous_const).abs)

/-- `twoWellDensity` is nonnegative everywhere. -/
theorem twoWellDensity_nonneg (t : ℝ) : 0 ≤ twoWellDensity t := expNegInv_nonneg _

/-- `twoWellDensity` is symmetric under reflection `t ↦ 4 - t` exchanging `0` and `4`. -/
theorem twoWellDensity_four_sub (t : ℝ) : twoWellDensity (4 - t) = twoWellDensity t := by
  simp only [twoWellDensity, show 4 - t - 4 = -t by ring, abs_neg, abs_sub_comm 4 t, min_comm]

private lemma twoWellMeasure_real_Ioo {u v : ℝ} (huv : u ≤ v) :
    twoWellMeasure.real (Ioo u v) = ∫ t in u..v, twoWellDensity t := by
  have hint_Ioo : IntegrableOn twoWellDensity (Ioo u v) volume :=
    continuous_twoWellDensity.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hofReal : ENNReal.ofReal (∫ t in Ioo u v, twoWellDensity t) = twoWellMeasure (Ioo u v) := by
    rw [twoWellMeasure_apply measurableSet_Ioo, ofReal_integral_eq_lintegral_ofReal hint_Ioo
      (Eventually.of_forall fun t ↦ twoWellDensity_nonneg t)]
  rw [Measure.real, ← hofReal,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun t _ ↦ twoWellDensity_nonneg t),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le huv]

private lemma twoWellMeasure_real_ball_zero {a : ℝ} (ha0 : 0 < a) (ha2 : a ≤ 2) :
    twoWellMeasure.real (Metric.ball (0 : ℝ) a) = 2 * ∫ t in (0 : ℝ)..a, expNegInv t := by
  rw [Real.ball_eq_Ioo, zero_sub, zero_add, twoWellMeasure_real_Ioo (by linarith)]
  have hint := continuous_twoWellDensity.intervalIntegrable (μ := volume)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-a) 0) (hint 0 a)]
  have hleft : ∫ t in (-a)..0, twoWellDensity t = ∫ t in (-a)..0, expNegInv (-t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by linarith)] at ht
    have hmin : min |t| |t - 4| = -t := by
      rw [abs_of_nonpos ht.2, abs_of_neg (by linarith [ht.1, ht.2]),
        min_eq_left (by linarith [ht.1, ht.2])]
    simp only [twoWellDensity, hmin]
  have hright : ∫ t in (0 : ℝ)..a, twoWellDensity t = ∫ t in (0 : ℝ)..a, expNegInv t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le ha0.le] at ht
    have hmin : min |t| |t - 4| = t := by
      rw [abs_of_nonneg ht.1, abs_of_nonpos (by linarith [ht.1, ht.2]), neg_sub,
        min_eq_left (by linarith [ht.1, ht.2])]
    simp only [twoWellDensity, hmin]
  rw [hleft, hright, intervalIntegral.integral_comp_neg, neg_zero, neg_neg, two_mul]

private lemma twoWellMeasure_real_ball_four {a : ℝ} (ha0 : 0 < a) (ha2 : a ≤ 2) :
    twoWellMeasure.real (Metric.ball (4 : ℝ) a) = 2 * ∫ t in (0 : ℝ)..a, expNegInv t := by
  rw [Real.ball_eq_Ioo, twoWellMeasure_real_Ioo (by linarith)]
  have hsub := intervalIntegral.integral_comp_sub_left twoWellDensity 4 (a := -a) (b := a)
  rw [sub_neg_eq_add] at hsub; rw [← hsub]; simp only [twoWellDensity_four_sub]
  have h0 := twoWellMeasure_real_ball_zero ha0 ha2
  rwa [Real.ball_eq_Ioo, zero_sub, zero_add, twoWellMeasure_real_Ioo (by linarith)] at h0

private lemma twoWellMeasure_real_ball_of_mem {z a : ℝ} (hz : z ∈ twoWellSet) (ha0 : 0 < a)
    (ha2 : a ≤ 2) :
    twoWellMeasure.real (Metric.ball z a) = 2 * ∫ t in (0 : ℝ)..a, expNegInv t := by
  rcases mem_twoWellSet.1 hz with rfl | rfl
  · exact twoWellMeasure_real_ball_zero ha0 ha2
  · exact twoWellMeasure_real_ball_four ha0 ha2

/-- The identically zero function is an Onsager–Machlup functional for `(ℝ, |·|, twoWellMeasure)`
on `twoWellSet = {0, 4}`. -/
theorem isOnsagerMachlupOn_twoWellMeasure :
    IsOnsagerMachlupOn twoWellMeasure twoWellSet 0 := by
  rw [isOnsagerMachlupOn_def]; intro x hx y hy
  simp only [Pi.zero_apply, sub_self, Real.exp_zero]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT two_pos] with r hr
  rw [twoWellMeasure_real_ball_of_mem hx hr.1 hr.2.le,
    twoWellMeasure_real_ball_of_mem hy hr.1 hr.2.le]
  exact (div_self (mul_pos two_pos (integral_expNegInv_pos hr.1)).ne').symm

private lemma tendsto_mul_log_nhdsGT_zero :
    Filter.Tendsto (fun r : ℝ ↦ r * Real.log r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlo : Filter.Tendsto (fun r : ℝ ↦ -2 * Real.sqrt r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.const_mul (-2)).tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 hr.1
    have hlog_inv : Real.log (Real.sqrt r)⁻¹ ≤ (Real.sqrt r)⁻¹ := by
      linarith [Real.log_le_sub_one_of_pos (inv_pos.2 hs)]
    rw [Real.log_inv, Real.log_sqrt hr.1.le] at hlog_inv
    have hmul := mul_le_mul_of_nonneg_left (by linarith : -Real.log r ≤ 2 * (Real.sqrt r)⁻¹) hr.1.le
    have hsq : r * (2 * (Real.sqrt r)⁻¹) = 2 * Real.sqrt r := by
      calc r * (2 * (Real.sqrt r)⁻¹)
          = (Real.sqrt r * Real.sqrt r) * (2 * (Real.sqrt r)⁻¹) := by
            rw [Real.mul_self_sqrt hr.1.le]
        _ = 2 * Real.sqrt r * (Real.sqrt r * (Real.sqrt r)⁻¹) := by ring
        _ = 2 * Real.sqrt r := by rw [mul_inv_cancel₀ hs.ne', mul_one]
    linarith
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    exact mul_nonpos_of_nonneg_of_nonpos hr.1.le (Real.log_neg hr.1 hr.2).le

/-- Stretched-exponential small-ball asymptotic for `twoWellMeasure` at `0 ∈ twoWellSet`:
`lim_{r → 0⁺} r^1 log μ₀(B₀(r, 0)) = -1`. -/
theorem tendsto_twoWellMeasure_smallBall :
    Filter.Tendsto
      (fun r : ℝ ↦ r ^ (1 : ℝ) * Real.log (twoWellMeasure.real (Metric.ball (0 : ℝ) r)))
      (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
  have hid : Filter.Tendsto (fun r : ℝ ↦ r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlog1 : Filter.Tendsto (fun r : ℝ ↦ r * Real.log (1 + 2 * r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ ↦ r * Real.log (1 + 2 * r)) 0 :=
      continuousAt_id.mul ((Real.continuousAt_log (by norm_num)).comp
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id)))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hup_lim : Filter.Tendsto (fun r : ℝ ↦ r * Real.log 2 + 2 * (r * Real.log r) - 1)
      (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
    simpa using ((hid.mul_const (Real.log 2)).add
      (tendsto_mul_log_nhdsGT_zero.const_mul 2)).sub_const 1
  have hlo_lim : Filter.Tendsto
      (fun r : ℝ ↦ r * Real.log 2 + 2 * (r * Real.log r) - 1 - r * Real.log (1 + 2 * r))
      (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by simpa using hup_lim.sub hlog1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hup_lim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    rw [Real.rpow_one, twoWellMeasure_real_ball_zero hr.1 (by linarith [hr.2])]
    have hb := (integral_expNegInv_bounds hr.1).1
    have hden : 0 < 1 + 2 * r := by linarith [hr.1]
    have hnum : 0 < r ^ 2 * Real.exp (-r⁻¹) := mul_pos (sq_pos_of_pos hr.1) (Real.exp_pos _)
    have hlog := Real.log_le_log (mul_pos two_pos (div_pos hnum hden))
      (mul_le_mul_of_nonneg_left hb zero_le_two)
    rw [Real.log_mul two_ne_zero (div_pos hnum hden).ne', Real.log_div hnum.ne' hden.ne',
      Real.log_mul (sq_pos_of_pos hr.1).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp,
      Nat.cast_ofNat] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hr.1.le
    have hinv : r * -r⁻¹ = -1 := by field_simp [hr.1.ne']
    linarith
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    rw [Real.rpow_one, twoWellMeasure_real_ball_zero hr.1 (by linarith [hr.2])]
    have hb := (integral_expNegInv_bounds hr.1).2
    have hlog := Real.log_le_log (mul_pos two_pos (integral_expNegInv_pos hr.1))
      (mul_le_mul_of_nonneg_left hb zero_le_two)
    rw [Real.log_mul two_ne_zero (mul_pos (sq_pos_of_pos hr.1) (Real.exp_pos _)).ne',
      Real.log_mul (sq_pos_of_pos hr.1).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp,
      Nat.cast_ofNat] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hr.1.le
    have hinv : r * -r⁻¹ = -1 := by field_simp [hr.1.ne']
    linarith

/-! ### Helper: conformal balls when `U` vanishes on an ambient closed ball -/

private lemma conformalBall_eq_ball_of_eq_zero_on_closedBall {U : ℝ → ℝ} (hU : Continuous U)
    {c r₀ r : ℝ} (hr₀ : 0 < r₀) (hzero : ∀ z ∈ Metric.closedBall c r₀, U z = 0) (hr : r < r₀) :
    conformalBall U c r = Metric.ball c r := by
  have hUc : U c = 0 := hzero c (Metric.mem_closedBall_self hr₀.le)
  have hbound : ∀ z ∈ Metric.closedBall c r₀, |U z - U c| ≤ 0 := fun z hz ↦ by
    simp [hzero z hz, hUc]
  ext y
  rw [mem_conformalBall, Metric.mem_ball, conformalDist_comm]
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · have hlow := le_conformalDist_min_of_closedBall hU y hr₀ hbound
    simp only [hUc, neg_zero, sub_zero, Real.exp_zero, one_mul] at hlow
    have hmin_lt : min (dist c y) r₀ < r := hlow.trans_lt hy
    have hdist_lt_r₀ : dist c y < r₀ := by
      by_contra hge; linarith [min_eq_right (not_lt.1 hge)]
    rw [min_eq_left hdist_lt_r₀.le] at hmin_lt
    rwa [dist_comm]
  · have hy_cb : y ∈ Metric.closedBall c r₀ := Metric.mem_closedBall.2 (hy.trans hr).le
    have hhi := conformalDist_le_of_closedBall hU hbound hy_cb
    simp only [hUc, neg_zero, add_zero, Real.exp_zero, one_mul, dist_comm c y] at hhi
    exact hhi.trans_lt hy

/-! ### Section 2: Sharpness Witness 1 — Nonconstant `U` on `X` constant near `Z` -/

/-- Locally uniformly continuous potential `t ↦ max 0 (|t| - 6)` on `ℝ`, globally nonconstant yet
identically zero on `[-6, 6]`. -/
@[nolint defsWithUnderscore]
def bumpPotential (t : ℝ) : ℝ :=
  max 0 (|t| - 6)

/-- Unfolding formula for `bumpPotential`. -/
theorem bumpPotential_def (t : ℝ) : bumpPotential t = max 0 (|t| - 6) := by rfl

/-- `bumpPotential` is continuous on `ℝ`. -/
theorem continuous_bumpPotential : Continuous bumpPotential :=
  continuous_const.max (continuous_abs.sub continuous_const)

/-- `bumpPotential` is locally uniformly continuous on `ℝ`. -/
theorem isLocallyUniformContinuous_bumpPotential : IsLocallyUniformContinuous bumpPotential :=
  IsLocallyUniformContinuous.of_continuous continuous_bumpPotential

/-- `bumpPotential` is globally nonconstant on `ℝ`. -/
theorem bumpPotential_nonconst : ∃ x y : ℝ, bumpPotential x ≠ bumpPotential y :=
  ⟨0, 7, by norm_num [bumpPotential]⟩

private lemma conformalBall_bumpPotential_eq_ball {z r : ℝ} (hz : z ∈ twoWellSet) (hr1 : r < 2) :
    conformalBall bumpPotential z r = Metric.ball z r := by
  refine conformalBall_eq_ball_of_eq_zero_on_closedBall continuous_bumpPotential
    (r₀ := 2) two_pos (fun y hy ↦ ?_) hr1
  rw [Metric.mem_closedBall, Real.dist_eq] at hy
  have hz_abs : |z| ≤ 4 := by rcases mem_twoWellSet.1 hz with rfl | rfl <;> norm_num
  have hy_abs : |y| ≤ 6 := by
    calc |y| = |(y - z) + z| := by ring_nf
      _ ≤ |y - z| + |z| := abs_add_le _ _
      _ ≤ 6 := by linarith
  exact max_eq_left (by linarith)

/-- Sharpness witness for the stretched-exponential non-existence regime: although
`twoWellMeasure` satisfies the stretched-exponential small-ball estimate at `0 ∈ twoWellSet` and
`bumpPotential` is locally uniformly continuous and globally nonconstant on `ℝ`, the conformally
reweighted metric `e^{-bumpPotential} d₀` still admits `0` as an Onsager–Machlup functional on
`twoWellSet` because `bumpPotential` is constant in a neighborhood of `twoWellSet`. -/
theorem isOnsagerMachlupWith_twoWell_bumpPotential :
    IsOnsagerMachlupWith
      (conformalMetricSpace isLocallyUniformContinuous_bumpPotential.continuous)
      (reweightMeasure twoWellMeasure 0) twoWellSet 0 := by
  have hU := isLocallyUniformContinuous_bumpPotential.continuous
  rw [isOnsagerMachlupWith_def,
    @isOnsagerMachlupOn_def ℝ (conformalMetricSpace hU).toPseudoMetricSpace]
  intro x hx y hy
  simp only [conformalMetricSpace_ball hU, reweightMeasure_zero]
  refine ((isOnsagerMachlupOn_def _ _ _).1 isOnsagerMachlupOn_twoWellMeasure x hx y hy).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT two_pos] with r hr
  rw [conformalBall_bumpPotential_eq_ball hx hr.2, conformalBall_bumpPotential_eq_ball hy hr.2]

/-! ### Section 3: Sharpness Witness 2 — Non-dense `Z` with shifted conformal `OM` -/

private noncomputable def asymFactor (t : ℝ) : ℝ :=
  1 - (1 / 2 : ℝ) * max 0 (1 - |(|t - 4| - 1)|)

private lemma asymFactor_bounds (t : ℝ) : 1 / 2 ≤ asymFactor t ∧ asymFactor t ≤ 1 := by
  have h0 : 0 ≤ max (0 : ℝ) (1 - |(|t - 4| - 1)|) := le_max_left _ _
  have h1 : max (0 : ℝ) (1 - |(|t - 4| - 1)|) ≤ 1 :=
    max_le zero_le_one (by linarith [abs_nonneg (|t - 4| - 1)])
  simp only [asymFactor]; exact ⟨by linarith, by linarith⟩

private lemma asymFactor_pos (t : ℝ) : 0 < asymFactor t :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (asymFactor_bounds t).1

private lemma continuous_asymFactor : Continuous asymFactor :=
  continuous_const.sub (continuous_const.mul (continuous_const.max
    (continuous_const.sub ((continuous_id.sub continuous_const).abs.sub continuous_const).abs)))

private lemma asymFactor_of_le_two {t : ℝ} (ht : t ≤ 2) : asymFactor t = 1 := by
  have h1 : |t - 4| = 4 - t := by rw [abs_of_nonpos (by linarith), neg_sub]
  have h2 : |(|t - 4| - 1)| = 3 - t := by
    rw [h1, show 4 - t - 1 = 3 - t by ring, abs_of_nonneg (by linarith)]
  simp [asymFactor, max_eq_left (by linarith : 1 - |(|t - 4| - 1)| ≤ 0)]

private lemma asymFactor_of_abs_sub_four_le_one {t : ℝ} (ht : |t - 4| ≤ 1) :
    asymFactor t = 1 - |t - 4| / 2 := by
  have h1 : |(|t - 4| - 1)| = 1 - |t - 4| := by rw [abs_of_nonpos (by linarith), neg_sub]
  have hmax : max (0 : ℝ) (1 - |(|t - 4| - 1)|) = |t - 4| := by
    rw [h1, show 1 - (1 - |t - 4|) = |t - 4| by ring, max_eq_right (abs_nonneg _)]
  simp only [asymFactor, hmax]; ring

/-- Asymmetric conformal potential `-log (1 - (1 / 2) * max 0 (1 - |(|t - 4| - 1)|))` on `ℝ`,
which vanishes identically on `(-∞, 2]` and at `4`, while varying linearly at first order around
`4`. -/
@[nolint defsWithUnderscore]
noncomputable def asymPotential (t : ℝ) : ℝ :=
  -Real.log (1 - (1 / 2 : ℝ) * max 0 (1 - |(|t - 4| - 1)|))

/-- Unfolding formula for `asymPotential`. -/
theorem asymPotential_def (t : ℝ) :
    asymPotential t = -Real.log (1 - (1 / 2 : ℝ) * max 0 (1 - |(|t - 4| - 1)|)) := by rfl

private lemma exp_neg_asymPotential (t : ℝ) : Real.exp (-asymPotential t) = asymFactor t := by
  change Real.exp (- -Real.log (asymFactor t)) = asymFactor t
  rw [neg_neg, Real.exp_log (asymFactor_pos t)]

/-- `asymPotential` is continuous on `ℝ`. -/
theorem continuous_asymPotential : Continuous asymPotential :=
  (continuous_asymFactor.log fun t ↦ (asymFactor_pos t).ne').neg

/-- `asymPotential` is locally uniformly continuous on `ℝ`. -/
theorem isLocallyUniformContinuous_asymPotential : IsLocallyUniformContinuous asymPotential :=
  IsLocallyUniformContinuous.of_continuous continuous_asymPotential

/-- `asymPotential` vanishes identically on `twoWellSet = {0, 4}`. -/
@[simp]
theorem asymPotential_eq_zero_of_mem {z : ℝ} (hz : z ∈ twoWellSet) : asymPotential z = 0 := by
  change -Real.log (asymFactor z) = 0
  rcases mem_twoWellSet.1 hz with rfl | rfl
  · rw [asymFactor_of_le_two (by norm_num), Real.log_one, neg_zero]
  · rw [asymFactor_of_abs_sub_four_le_one (by norm_num), sub_self, abs_zero, zero_div, sub_zero,
      Real.log_one, neg_zero]

private lemma conformalBall_asymPotential_zero {r : ℝ} (hr2 : r < 2) :
    conformalBall asymPotential 0 r = Metric.ball 0 r := by
  refine conformalBall_eq_ball_of_eq_zero_on_closedBall continuous_asymPotential
    (r₀ := 2) two_pos (fun y hy ↦ ?_) hr2
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hy
  change -Real.log (asymFactor y) = 0
  rw [asymFactor_of_le_two ((le_abs_self y).trans hy), Real.log_one, neg_zero]

private noncomputable def asymRadius (r : ℝ) : ℝ := 2 * (1 - Real.sqrt (1 - r))

private lemma asymRadius_bounds {r : ℝ} (hr0 : 0 < r) (hr4 : r < 1 / 4) :
    0 < asymRadius r ∧ asymRadius r < 1 := by
  have hsqrt_lt_one : Real.sqrt (1 - r) < 1 := by
    simpa using Real.sqrt_lt_sqrt (by linarith) (by linarith : 1 - r < 1)
  have hhalf_lt_sqrt : (1 / 2 : ℝ) < Real.sqrt (1 - r) := by
    rw [(Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  simp only [asymRadius]; exact ⟨by linarith, by linarith⟩

private lemma half_abs_sub_four_le_conformalDist_asymPotential (y : ℝ) :
    (1 / 2 : ℝ) * |y - 4| ≤ conformalDist asymPotential y 4 := by
  rw [conformalDist_real_eq_abs_integral continuous_asymPotential y 4]
  simp only [exp_neg_asymPotential]
  have hint := continuous_asymFactor.intervalIntegrable (μ := volume)
  rcases le_total y 4 with hy | hy
  · have hmono := intervalIntegral.integral_mono_on hy intervalIntegrable_const (hint y 4)
      fun t _ ↦ (asymFactor_bounds t).1
    have hconst : ∫ _ in y..4, (1 / 2 : ℝ) = (1 / 2 : ℝ) * |y - 4| := by
      rw [intervalIntegral.integral_const, smul_eq_mul, abs_of_nonpos (by linarith)]; ring
    exact (hconst ▸ hmono).trans (le_abs_self _)
  · rw [intervalIntegral.integral_symm 4 y, abs_neg]
    have hmono := intervalIntegral.integral_mono_on hy intervalIntegrable_const (hint 4 y)
      fun t _ ↦ (asymFactor_bounds t).1
    have hconst : ∫ _ in (4 : ℝ)..y, (1 / 2 : ℝ) = (1 / 2 : ℝ) * |y - 4| := by
      rw [intervalIntegral.integral_const, smul_eq_mul, abs_of_nonneg (by linarith)]; ring
    exact (hconst ▸ hmono).trans (le_abs_self _)

private lemma conformalDist_asymPotential_four_of_le_one {y : ℝ} (hy : |y - 4| ≤ 1) :
    conformalDist asymPotential y 4 = |y - 4| - |y - 4| ^ 2 / 4 := by
  rw [conformalDist_real_eq_abs_integral continuous_asymPotential y 4]
  simp only [exp_neg_asymPotential]
  have hs_nn : 0 ≤ |y - 4| - |y - 4| ^ 2 / 4 := by nlinarith [abs_nonneg (y - 4)]
  rcases le_total y 4 with hle | hle
  · have hcongr : ∫ t in y..4, asymFactor t = ∫ t in y..4, (1 - (4 - t) / 2) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hle] at ht
      have ht_abs : |t - 4| ≤ 1 := by
        rw [abs_of_nonpos (by linarith [ht.2])]
        have hy' := hy; rw [abs_of_nonpos (by linarith)] at hy'; linarith [ht.1]
      rw [asymFactor_of_abs_sub_four_le_one ht_abs, abs_of_nonpos (by linarith [ht.2]), neg_sub]
    have hderiv : ∀ t : ℝ, HasDerivAt
        (fun u : ℝ ↦ (u - 4) + (u - 4) * (u - 4) / 4) (1 - (4 - t) / 2) t := fun t ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ u - 4) 1 t := (hasDerivAt_id t).sub_const 4
      convert h1.add ((h1.mul h1).div_const 4) using 1; ring
    have hint : IntervalIntegrable (fun t : ℝ ↦ 1 - (4 - t) / 2) volume y 4 :=
      (continuous_const.sub ((continuous_const.sub continuous_id).div_const 2)).intervalIntegrable
        y 4
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint,
      show ((4 : ℝ) - 4 + (4 - 4) * (4 - 4) / 4) - (y - 4 + (y - 4) * (y - 4) / 4) =
        |y - 4| - |y - 4| ^ 2 / 4 by rw [abs_of_nonpos (by linarith)]; ring, abs_of_nonneg hs_nn]
  · rw [intervalIntegral.integral_symm 4 y, abs_neg]
    have hcongr : ∫ t in (4 : ℝ)..y, asymFactor t = ∫ t in (4 : ℝ)..y, (1 - (t - 4) / 2) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hle] at ht
      have ht_abs : |t - 4| ≤ 1 := by
        rw [abs_of_nonneg (by linarith [ht.1])]
        have hy' := hy; rw [abs_of_nonneg (by linarith)] at hy'; linarith [ht.2]
      rw [asymFactor_of_abs_sub_four_le_one ht_abs, abs_of_nonneg (by linarith [ht.1])]
    have hderiv : ∀ t : ℝ, HasDerivAt
        (fun u : ℝ ↦ (u - 4) - (u - 4) * (u - 4) / 4) (1 - (t - 4) / 2) t := fun t ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ u - 4) 1 t := (hasDerivAt_id t).sub_const 4
      convert h1.sub ((h1.mul h1).div_const 4) using 1; ring
    have hint : IntervalIntegrable (fun t : ℝ ↦ 1 - (t - 4) / 2) volume 4 y :=
      (continuous_const.sub ((continuous_id.sub continuous_const).div_const 2)).intervalIntegrable
        4 y
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint,
      show (y - 4 - (y - 4) * (y - 4) / 4) - ((4 : ℝ) - 4 - (4 - 4) * (4 - 4) / 4) =
        |y - 4| - |y - 4| ^ 2 / 4 by rw [abs_of_nonneg (by linarith)]; ring, abs_of_nonneg hs_nn]

private lemma conformalBall_asymPotential_four {r : ℝ} (hr0 : 0 < r) (hr4 : r < 1 / 4) :
    conformalBall asymPotential 4 r = Metric.ball 4 (asymRadius r) := by
  have hR := asymRadius_bounds hr0 hr4
  have h1r_nn : 0 ≤ 1 - r := by linarith
  ext y; rw [mem_conformalBall, Metric.mem_ball, Real.dist_eq]
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · have hy_le_one : |y - 4| ≤ 1 := by
      linarith [half_abs_sub_four_le_conformalDist_asymPotential y]
    rw [conformalDist_asymPotential_four_of_le_one hy_le_one] at hy
    have hsq : (Real.sqrt (1 - r)) ^ 2 < (1 - |y - 4| / 2) ^ 2 := by
      rw [Real.sq_sqrt h1r_nn]; linarith
    have hlt := (sq_lt_sq₀ (Real.sqrt_nonneg _) (by linarith)).1 hsq
    simp only [asymRadius]; linarith
  · rw [conformalDist_asymPotential_four_of_le_one (hy.trans hR.2).le]
    have hlt : Real.sqrt (1 - r) < 1 - |y - 4| / 2 := by simp only [asymRadius] at hy; linarith
    have hsq := (sq_lt_sq₀ (Real.sqrt_nonneg _) (by linarith)).2 hlt
    rw [Real.sq_sqrt h1r_nn] at hsq; linarith

private lemma asymRadius_algebra {r : ℝ} (hr0 : 0 < r) (_hr4 : r < 1 / 4) :
    asymRadius r / r = 2 / (1 + Real.sqrt (1 - r)) ∧
      r⁻¹ - (asymRadius r)⁻¹ = 1 / (2 * (1 + Real.sqrt (1 - r))) := by
  set q := Real.sqrt (1 - r) with hq_def
  have hq_nn : 0 ≤ 1 - r := by linarith
  have hq_pos : 0 < 1 + q := by linarith [Real.sqrt_nonneg (1 - r)]
  have hprod : (1 - q) * (1 + q) = r := by
    calc (1 - q) * (1 + q) = 1 - q ^ 2 := by ring
      _ = 1 - (1 - r) := by rw [hq_def, Real.sq_sqrt hq_nn]
      _ = r := by ring
  have h1q_ne : 1 - q ≠ 0 := fun h ↦ hr0.ne (by rw [← hprod, h, zero_mul])
  have hR_eq : asymRadius r = 2 * r / (1 + q) := by
    rw [eq_div_iff hq_pos.ne']
    calc asymRadius r * (1 + q) = 2 * ((1 - q) * (1 + q)) := by
          simp only [asymRadius, ← hq_def]; ring
      _ = 2 * r := by rw [hprod]
  refine ⟨by rw [hR_eq]; field_simp [hr0.ne', hq_pos.ne'], ?_⟩
  have hR_inv : (asymRadius r)⁻¹ = (1 + q) / (2 * r) := by rw [hR_eq, inv_div]
  rw [hR_inv, show r⁻¹ - (1 + q) / (2 * r) = (1 - q) / (2 * r) by field_simp [hr0.ne']; ring,
    ← hprod]
  field_simp [h1q_ne, hq_pos.ne']

private lemma tendsto_twoWell_asymPotential_ball_ratio :
    Filter.Tendsto
      (fun r : ℝ ↦
        twoWellMeasure.real (conformalBall asymPotential 4 r) /
          twoWellMeasure.real (conformalBall asymPotential 0 r))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (1 / 4))) := by
  let g : ℝ → ℝ := fun r ↦
    (2 / (1 + Real.sqrt (1 - r))) ^ 2 * Real.exp (1 / (2 * (1 + Real.sqrt (1 - r))))
  have hq_cont : Continuous (fun r : ℝ ↦ Real.sqrt (1 - r)) :=
    Real.continuous_sqrt.comp (continuous_const.sub continuous_id)
  have hR_cont : Continuous asymRadius := continuous_const.mul (continuous_const.sub hq_cont)
  have hd_cont : Continuous (fun r : ℝ ↦ 1 + Real.sqrt (1 - r)) := continuous_const.add hq_cont
  have hd0 : 1 + Real.sqrt (1 - (0 : ℝ)) = 2 := by norm_num
  have hg_cont : ContinuousAt g 0 :=
    (((continuousAt_const.div hd_cont.continuousAt (by rw [hd0]; norm_num)).pow 2).mul
      (Real.continuous_exp.continuousAt.comp (continuousAt_const.div
        (continuousAt_const.mul hd_cont.continuousAt) (by rw [hd0]; norm_num))))
  have hg0 : g 0 = Real.exp (1 / 4) := by simp only [g]; norm_num
  have hR0 : asymRadius 0 = 0 := by simp [asymRadius]
  have hlo_lim : Filter.Tendsto (fun r : ℝ ↦ g r / (1 + 2 * asymRadius r))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (1 / 4))) := by
    have hc : ContinuousAt (fun r : ℝ ↦ g r / (1 + 2 * asymRadius r)) 0 :=
      hg_cont.div (continuousAt_const.add (continuousAt_const.mul hR_cont.continuousAt))
        (by rw [hR0]; norm_num)
    exact (show g 0 / (1 + 2 * asymRadius 0) = Real.exp (1 / 4) by rw [hg0, hR0]; norm_num) ▸
      hc.tendsto.mono_left nhdsWithin_le_nhds
  have hup_lim : Filter.Tendsto (fun r : ℝ ↦ g r * (1 + 2 * r))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (1 / 4))) := by
    have hc : ContinuousAt (fun r : ℝ ↦ g r * (1 + 2 * r)) 0 :=
      hg_cont.mul (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
    exact (show g 0 * (1 + 2 * (0 : ℝ)) = Real.exp (1 / 4) by rw [hg0]; norm_num) ▸
      hc.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hup_lim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with r hr
    have hR := asymRadius_bounds hr.1 hr.2
    have halg := asymRadius_algebra hr.1 hr.2
    simp only [g]
    rw [conformalBall_asymPotential_four hr.1 hr.2,
      conformalBall_asymPotential_zero (by linarith [hr.2]),
      twoWellMeasure_real_ball_four hR.1 (by linarith [hR.2]),
      twoWellMeasure_real_ball_zero hr.1 (by linarith [hr.2]),
      mul_div_mul_left _ _ two_ne_zero, ← halg.1, ← halg.2]
    have hden_pos : 0 < 1 + 2 * asymRadius r := by linarith [hR.1]
    have hdiv := div_le_div₀ (integral_expNegInv_pos hR.1).le (integral_expNegInv_bounds hR.1).1
      (integral_expNegInv_pos hr.1) (integral_expNegInv_bounds hr.1).2
    refine le_trans (le_of_eq ?_) hdiv
    rw [Real.exp_sub, Real.exp_neg, Real.exp_neg, div_pow]
    field_simp [hr.1.ne', hden_pos.ne', (Real.exp_pos _).ne']
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with r hr
    have hR := asymRadius_bounds hr.1 hr.2
    have halg := asymRadius_algebra hr.1 hr.2
    simp only [g]
    rw [conformalBall_asymPotential_four hr.1 hr.2,
      conformalBall_asymPotential_zero (by linarith [hr.2]),
      twoWellMeasure_real_ball_four hR.1 (by linarith [hR.2]),
      twoWellMeasure_real_ball_zero hr.1 (by linarith [hr.2]),
      mul_div_mul_left _ _ two_ne_zero, ← halg.1, ← halg.2]
    have hden_pos : 0 < 1 + 2 * r := by linarith [hr.1]
    have hlo_pos : 0 < r ^ 2 * Real.exp (-r⁻¹) / (1 + 2 * r) :=
      div_pos (mul_pos (sq_pos_of_pos hr.1) (Real.exp_pos _)) hden_pos
    have hdiv := div_le_div₀ (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (integral_expNegInv_bounds hR.1).2 hlo_pos (integral_expNegInv_bounds hr.1).1
    refine le_trans hdiv (le_of_eq ?_)
    rw [Real.exp_sub, Real.exp_neg, Real.exp_neg, div_pow]
    field_simp [hr.1.ne', hden_pos.ne', (Real.exp_pos _).ne']

/-- Conformal Onsager–Machlup functional for `(ℝ, e^{-asymPotential} d₀, twoWellMeasure)` on
`twoWellSet = {0, 4}`, taking the value `1 / 4` at `0` and `0` at `4`. -/
@[nolint defsWithUnderscore]
noncomputable def asymOM (t : ℝ) : ℝ := if t < 2 then 1 / 4 else 0

/-- Unfolding formula for `asymOM`. -/
theorem asymOM_def (t : ℝ) : asymOM t = if t < 2 then 1 / 4 else 0 := by rfl

@[simp]
theorem asymOM_zero : asymOM 0 = 1 / 4 := by simp [asymOM]

@[simp]
theorem asymOM_four : asymOM 4 = 0 := by norm_num [asymOM]

/-- Sharpness witness for conformal metric rigidity on non-dense `Z`: under the conformally
rescaled metric `e^{-asymPotential} d₀`, the Onsager–Machlup functional of `twoWellMeasure` IS
well-defined on `twoWellSet` and equals `asymOM`. -/
theorem isOnsagerMachlupWith_twoWell_asymPotential :
    IsOnsagerMachlupWith
      (conformalMetricSpace isLocallyUniformContinuous_asymPotential.continuous)
      twoWellMeasure twoWellSet asymOM := by
  have hU := isLocallyUniformContinuous_asymPotential.continuous
  rw [isOnsagerMachlupWith_def,
    @isOnsagerMachlupOn_def ℝ (conformalMetricSpace hU).toPseudoMetricSpace]
  intro x hx y hy
  simp only [conformalMetricSpace_ball hU]
  rcases mem_twoWellSet.1 hx with rfl | rfl <;> rcases mem_twoWellSet.1 hy with rfl | rfl
  · simp only [sub_self, Real.exp_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with r hr
    rw [conformalBall_asymPotential_zero (by linarith [hr.2]),
      twoWellMeasure_real_ball_zero hr.1 (by linarith [hr.2])]
    exact (div_self (mul_pos two_pos (integral_expNegInv_pos hr.1)).ne').symm
  · rw [asymOM_four, asymOM_zero, zero_sub, Real.exp_neg]
    exact (tendsto_twoWell_asymPotential_ball_ratio.inv₀ (Real.exp_pos _).ne').congr
      fun _ ↦ inv_div _ _
  · rw [asymOM_zero, asymOM_four, sub_zero]; exact tendsto_twoWell_asymPotential_ball_ratio
  · simp only [sub_self, Real.exp_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with r hr
    have hR := asymRadius_bounds hr.1 hr.2
    rw [conformalBall_asymPotential_four hr.1 hr.2,
      twoWellMeasure_real_ball_four hR.1 (by linarith [hR.2])]
    exact (div_self (mul_pos two_pos (integral_expNegInv_pos hR.1)).ne').symm

/-- `asymOM` does not differ from the baseline Onsager–Machlup functional `0` by any additive
constant on `twoWellSet`. -/
theorem not_exists_add_const_asymOM_zero :
    ¬ ∃ C : ℝ, ∀ z ∈ twoWellSet, asymOM z = (0 : ℝ → ℝ) z + C := by
  rintro ⟨C, hC⟩
  have h0 := hC 0 (mem_twoWellSet.2 (Or.inl rfl))
  have h4 := hC 4 (mem_twoWellSet.2 (Or.inr rfl))
  simp only [asymOM_zero, asymOM_four, Pi.zero_apply, zero_add] at h0 h4; linarith

/-- Consequently, the baseline Onsager–Machlup functional `0` of `(ℝ, d₀, twoWellMeasure)` is NOT
an Onsager–Machlup functional of `(ℝ, e^{-asymPotential} d₀, twoWellMeasure)` on `twoWellSet`,
even though `twoWellMeasure` satisfies the stretched-exponential small-ball estimate and the
conformal Onsager–Machlup functional `asymOM` exists on `twoWellSet`. -/
theorem not_isOnsagerMachlupWith_twoWell_asymPotential_zero :
    ¬ IsOnsagerMachlupWith
      (conformalMetricSpace isLocallyUniformContinuous_asymPotential.continuous)
      twoWellMeasure twoWellSet 0 := fun h0 ↦
  not_exists_add_const_asymOM_zero
    (h0.exists_eq_add_const isOnsagerMachlupWith_twoWell_asymPotential)

/-! ### Section 4: Sharpness Witness 3 — Discontinuous potential on `EuclideanSpace ℝ (Fin 1)` -/

/-- Discontinuous potential on `EuclideanSpace ℝ (Fin 1)` given by `x ↦ -|x 0|⁻¹` away from the
origin and `0` at the origin. -/
@[nolint defsWithUnderscore]
noncomputable def singularPotential (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if x 0 = 0 then 0 else -|x 0|⁻¹

/-- Unfolding formula for `singularPotential`. -/
theorem singularPotential_def (x : EuclideanSpace ℝ (Fin 1)) :
    singularPotential x = if x 0 = 0 then 0 else -|x 0|⁻¹ := by rfl

/-- Every open Euclidean ball centered at `0` in `EuclideanSpace ℝ (Fin 1)` has infinite measure
under `reweightMeasure MeasureTheory.volume singularPotential`. -/
theorem reweightMeasure_singularPotential_ball_zero_eq_top {δ : ℝ} (hδ : 0 < δ) :
    reweightMeasure MeasureTheory.volume singularPotential
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) δ) = ⊤ := by
  let μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 1)) := MeasureTheory.volume
  by_contra hne
  let K : ℝ := (reweightMeasure μ singularPotential (Metric.ball 0 δ)).toReal
  have hb1_pos : 0 < μ (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.2 zero_lt_one)
  have hb1_fin : μ (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) ≠ ⊤ := measure_ball_lt_top.ne
  let c₀ : ℝ := μ.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
  have hc₀_pos : 0 < c₀ := ENNReal.toReal_pos hb1_pos.ne' hb1_fin
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (8 * (max K 0 + 1) / c₀))
  have hN_pos : (0 : ℝ) < N := zero_lt_one.trans (lt_of_le_of_lt (le_max_left _ _) hN)
  have hNK : 8 * (max K 0 + 1) / c₀ < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  let ε : ℝ := min (δ / 2) (1 / (N : ℝ))
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (one_div_pos.2 hN_pos)
  have hε_half_pos : 0 < ε / 2 := half_pos hε_pos
  have hN_le_inv : (N : ℝ) ≤ ε⁻¹ := by
    have hε_le : ε ≤ (N : ℝ)⁻¹ := by
      change min (δ / 2) (1 / (N : ℝ)) ≤ (N : ℝ)⁻¹; rw [one_div]; exact min_le_right _ _
    exact (inv_inv (N : ℝ)).symm.le.trans (inv_anti₀ hε_pos hε_le)
  let p : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (ε / 2)
  have hp_norm : ‖p‖ = ε / 2 := by
    have hp0 : p 0 = ε / 2 := by simp [p]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, hp0,
      abs_of_pos hε_half_pos, Real.sqrt_sq hε_half_pos.le]
  have hsub : Metric.ball p (ε / 2) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) δ := fun x hx ↦ by
    rw [Metric.mem_ball] at hx ⊢
    calc dist x 0 ≤ dist x p + dist p 0 := dist_triangle x p 0
      _ < ε / 2 + ε / 2 := by rw [dist_zero_right, hp_norm]; linarith
      _ = ε := add_halves ε
      _ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hpt_bound : ∀ x ∈ Metric.ball p (ε / 2),
      ENNReal.ofReal ((ε⁻¹) ^ 2 / 4) ≤ ENNReal.ofReal (Real.exp (-singularPotential x)) := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hcoord : |x 0 - ε / 2| < ε / 2 := by
      have hp0 : p 0 = ε / 2 := by simp [p]
      simpa only [PiLp.sub_apply, hp0, Real.norm_eq_abs] using
        lt_of_le_of_lt (PiLp.norm_apply_le (x - p) 0) hx
    have hx_pos : 0 < x 0 := by linarith [(abs_lt.1 hcoord).1]
    have hx_lt : x 0 < ε := by linarith [(abs_lt.1 hcoord).2]
    have hsing : -singularPotential x = (x 0)⁻¹ := by
      simp only [singularPotential]
      split_ifs with hz <;> [linarith; rw [abs_of_pos hx_pos, neg_neg]]
    have hsq_exp : (ε⁻¹) ^ 2 / 4 ≤ Real.exp (ε⁻¹) := by
      have hlin : 0 ≤ ε⁻¹ / 2 ∧ ε⁻¹ / 2 ≤ Real.exp (ε⁻¹ / 2) :=
        ⟨by positivity, by linarith [Real.add_one_le_exp (ε⁻¹ / 2)]⟩
      calc (ε⁻¹) ^ 2 / 4 = (ε⁻¹ / 2) * (ε⁻¹ / 2) := by ring
        _ ≤ Real.exp (ε⁻¹ / 2) * Real.exp (ε⁻¹ / 2) :=
            mul_le_mul hlin.2 hlin.2 hlin.1 (Real.exp_pos _).le
        _ = Real.exp (ε⁻¹) := by rw [← Real.exp_add, add_halves]
    exact ENNReal.ofReal_le_ofReal
      (hsq_exp.trans (by rw [hsing]; exact Real.exp_le_exp.2 (inv_anti₀ hx_pos hx_lt.le)))
  have hvol : μ (Metric.ball p (ε / 2)) = ENNReal.ofReal (ε / 2 * c₀) := by
    have hmul : μ (Metric.ball p (ε / 2 * 1)) =
        ENNReal.ofReal ((ε / 2) ^ 1) * μ (Metric.ball 0 1) := by
      simpa [finrank_euclideanSpace_fin] using μ.addHaar_ball_mul_of_pos p hε_half_pos 1
    rw [mul_one, pow_one] at hmul
    rw [hmul, ← ofReal_measureReal hb1_fin, ← ENNReal.ofReal_mul hε_half_pos.le]
  have hlow : ENNReal.ofReal (ε⁻¹ * c₀ / 8) ≤
      reweightMeasure μ singularPotential (Metric.ball 0 δ) := by
    refine le_trans ?_ (measure_mono hsub)
    rw [reweightMeasure_apply μ singularPotential Metric.isOpen_ball.measurableSet]
    have h1 := setLIntegral_mono' (μ := μ) Metric.isOpen_ball.measurableSet hpt_bound
    rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul (by positivity),
      show (ε⁻¹) ^ 2 / 4 * (ε / 2 * c₀) = ε⁻¹ * c₀ / 8 by field_simp [hε_pos.ne']; ring] at h1
    exact h1
  have htoReal := ENNReal.toReal_mono hne hlow
  rw [ENNReal.toReal_ofReal (by positivity)] at htoReal
  have h1 : 8 * (max K 0 + 1) < (N : ℝ) * c₀ := (div_lt_iff₀ hc₀_pos).1 hNK
  have h2 : (N : ℝ) * c₀ ≤ ε⁻¹ * c₀ := mul_le_mul_of_nonneg_right hN_le_inv hc₀_pos.le
  linarith [le_max_left K 0]

/-- For every metric `d` on `EuclideanSpace ℝ (Fin 1)` sharing the Euclidean topology and every
subset `Z` containing `0`, the singularly reweighted Lebesgue measure
`reweightMeasure MeasureTheory.volume singularPotential` admits no Onsager–Machlup functional on
`Z`. -/
theorem not_onsagerMachlupWith_singularPotential_of_mem (d : MetricSpace (EuclideanSpace ℝ (Fin 1)))
    (hd : d.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (EuclideanSpace ℝ (Fin 1))))
    {Z : Set (EuclideanSpace ℝ (Fin 1))} (h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Z) :
    ¬ ∃ OM : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsOnsagerMachlupWith d (reweightMeasure MeasureTheory.volume singularPotential) Z OM := by
  rintro ⟨OM, hOM⟩
  rw [isOnsagerMachlupWith_def] at hOM
  have hev := @IsOnsagerMachlupOn.eventually_ball_pos_and_ne_top
    (EuclideanSpace ℝ (Fin 1)) d.toPseudoMetricSpace _ _ _ _ hOM 0 h0
  obtain ⟨r, hr_pos, hr_fin⟩ :
      ∃ r > (0 : ℝ), reweightMeasure MeasureTheory.volume singularPotential
        (@Metric.ball (EuclideanSpace ℝ (Fin 1)) d.toPseudoMetricSpace 0 r) ≠ ⊤ := by
    have _ : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨r, hr1, hr2⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨r, hr2, hr1.2⟩
  have hopen_d : @IsOpen (EuclideanSpace ℝ (Fin 1)) d.toUniformSpace.toTopologicalSpace
      (@Metric.ball (EuclideanSpace ℝ (Fin 1)) d.toPseudoMetricSpace 0 r) :=
    @Metric.isOpen_ball (EuclideanSpace ℝ (Fin 1)) d.toPseudoMetricSpace 0 r
  have hopen_eucl : IsOpen (@Metric.ball (EuclideanSpace ℝ (Fin 1)) d.toPseudoMetricSpace 0 r) := by
    convert hopen_d; exact hd.symm
  have hmem0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈
      @Metric.ball (EuclideanSpace ℝ (Fin 1)) d.toPseudoMetricSpace 0 r :=
    @Metric.mem_ball_self (EuclideanSpace ℝ (Fin 1)) d.toPseudoMetricSpace 0 r hr_pos
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hopen_eucl 0 hmem0
  exact hr_fin (top_unique ((reweightMeasure_singularPotential_ball_zero_eq_top hδ).symm.le.trans
    (measure_mono hsub)))

/-- Sharpness witness for Euclidean metric uniformization / approximation: for the discontinuous
potential `singularPotential` on `EuclideanSpace ℝ (Fin 1)`, no metric `d` whose topology agrees
with the Euclidean topology admits an Onsager–Machlup functional for
`reweightMeasure MeasureTheory.volume singularPotential` on `Set.univ`. -/
theorem not_onsagerMachlupWith_singularPotential (d : MetricSpace (EuclideanSpace ℝ (Fin 1)))
    (hd : d.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (EuclideanSpace ℝ (Fin 1)))) :
    ¬ ∃ OM : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsOnsagerMachlupWith d (reweightMeasure MeasureTheory.volume singularPotential)
        Set.univ OM :=
  not_onsagerMachlupWith_singularPotential_of_mem d hd trivial

/-- In particular, no conformally rescaled metric `conformalMetricSpace hU.continuous` associated
with a locally uniformly continuous potential `U : EuclideanSpace ℝ (Fin 1) → ℝ` admits an
Onsager–Machlup functional for `reweightMeasure MeasureTheory.volume singularPotential` on
`Set.univ`. -/
theorem not_onsagerMachlupWith_conformal_singularPotential
    {U : EuclideanSpace ℝ (Fin 1) → ℝ} (hU : IsLocallyUniformContinuous U) :
    ¬ ∃ OM : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsOnsagerMachlupWith (conformalMetricSpace hU.continuous)
        (reweightMeasure MeasureTheory.volume singularPotential) Set.univ OM :=
  not_onsagerMachlupWith_singularPotential (conformalMetricSpace hU.continuous)
    (conformalMetricSpace_toTopologicalSpace hU.continuous)

end Papers.arxiv_2510_10591
end
