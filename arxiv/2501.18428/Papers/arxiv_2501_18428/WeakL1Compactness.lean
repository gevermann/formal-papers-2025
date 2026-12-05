module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Al Zareef, Ahmad El Hajj, Hassan
   Ibrahim, Antoine Zurek, "Convergence of a semi-explicit scheme for a one dimensional periodic
   nonlocal eikonal equation modeling dislocation dynamics", arXiv:2501.18428,
   https://arxiv.org/abs/2501.18428. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrliczSobolev.Duality
public import Papers.arxiv_2501_18428.ZygmundSpace

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Zygmund $N$-Function and Weak-`L¹` Sequential Compactness

This module formalizes the real Zygmund $N$-function `zygmundNPhi` (`t ↦ |t| * log (1 + |t|)`) and
Appendix A's weak-`L¹` sequential compactness proposition (`\label{weak star convergence}`),
proved under standard Lean axioms via `MeasureTheory.OrliczSpace.exists_subseq_weakStar_tendsto`
and convex subgradient lower semicontinuity of `u ↦ |u| + entropyF |u|`.

## Main declarations

* `zygmundNPhi`, `isNFunction_zygmundNPhi`, `zygmundNPhi_le_abs_add_entropyF`: real Zygmund
  $N$-function (`MeasureTheory.IsNFunction`) and pointwise domination by `|y| + entropyF |y|`.
* `exists_subseq_weak_l1_compactness`: weak-`L¹` sequential compactness on `I × (0, T)` preserving
  the slicewise `L¹ + entropyF` bound with optimal constant `C_T = A_T`
  (`\label{weak star convergence}`).

## Source correspondence

`main.tex` (`arXiv:2501.18428`):
* `\label{weak star convergence}`: `zygmundNPhi`, `isNFunction_zygmundNPhi`,
  `zygmundNPhi_le_abs_add_entropyF`, `exists_subseq_weak_l1_compactness`.

## Formalization notes

* In `\label{weak star convergence}`, the integrand `f(θ^η(x, t))` is applied to potentially
  signed functions (such as `∂_x u` or `∂_t u`), and extraction passes to a subsequence
  `η_k → 0`; `exists_subseq_weak_l1_compactness` states `entropyF |θ n (x, t)|` and extracts a
  strictly increasing subsequence `φ : ℕ → ℕ` achieving the optimal limit constant `C_T = A_T`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2501_18428

/-! ### Zygmund $N$-function and Weak-`L¹` Sequential Compactness -/

/-- Real-valued Zygmund $N$-function `Φ(t) = |t| * log (1 + |t|)`. -/
noncomputable def zygmundNPhi (t : ℝ) : ℝ := |t| * Real.log (1 + |t|)

/-- Definitional unfolding of `zygmundNPhi`. -/
theorem zygmundNPhi_def : zygmundNPhi = fun t : ℝ ↦ |t| * Real.log (1 + |t|) := by rfl

@[simp, grind =]
theorem zygmundNPhi_apply (t : ℝ) : zygmundNPhi t = |t| * Real.log (1 + |t|) := by rfl

private lemma hasDerivAt_zygmundNPhi (x : ℝ) :
    HasDerivAt zygmundNPhi
      ((if 0 ≤ x then 1 else -1) * (Real.log (1 + |x|) + |x| / (1 + |x|))) x := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · simp only [not_le.2 hlt, ↓reduceIte, neg_one_mul]
    have hev : zygmundNPhi =ᶠ[𝓝 x] fun t ↦ (-t) * Real.log (1 - t) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      simp [zygmundNPhi_apply, abs_of_neg ht, sub_eq_add_neg]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hpos : 1 - x ≠ 0 := by linarith
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      have h0 := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
      rw [zero_sub] at h0
      exact h0
    have hm : HasDerivAt (fun t : ℝ ↦ (-t) * Real.log (1 - t))
        ((-1) * Real.log (1 - x) + (-x) * ((-1) / (1 - x))) x :=
      (hasDerivAt_id' x).neg.mul (h1.log hpos)
    rw [abs_of_neg hlt]
    have h_simp : (-1) * Real.log (1 - x) + (-x) * ((-1) / (1 - x)) =
        -(Real.log (1 + -x) + -x / (1 + -x)) := by
      rw [← sub_eq_add_neg]; field_simp [hpos]; ring
    rwa [h_simp] at hm
  · simp only [le_rfl, ↓reduceIte, abs_zero, add_zero, Real.log_one, zero_div, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero, show zygmundNPhi 0 = 0 by simp [zygmundNPhi_apply]]
    simp only [zero_add, sub_zero]
    have htend : Tendsto (fun t : ℝ ↦ (if 0 ≤ t then 1 else -1) * Real.log (1 + |t|))
        (𝓝[≠] 0) (𝓝 0) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hcont_all : Continuous (fun t : ℝ ↦ Real.log (1 + |t|)) :=
        Real.continuousOn_log.comp_continuous (continuous_const.add continuous_abs) fun t ↦
          (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg t)).ne'
      obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhds_nhds.1 hcont_all.continuousAt ε hε
      refine ⟨δ, hδ, fun t _ hdist ↦ ?_⟩
      have hc := hclose hdist
      simp only [abs_zero, add_zero, Real.log_one, Real.dist_eq, sub_zero] at hc ⊢
      rw [abs_mul, show |if (0 : ℝ) ≤ t then (1 : ℝ) else -1| = 1 by split_ifs <;> norm_num,
        one_mul]
      exact hc
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [mem_compl_singleton_iff] at ht
    simp only [smul_eq_mul, zygmundNPhi_apply]
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · simp only [not_le.2 hneg, ↓reduceIte, abs_of_neg hneg]; field_simp [ht]
    · simp only [hpos.le, ↓reduceIte, abs_of_pos hpos]; field_simp [ht]
  · simp only [hgt.le, ↓reduceIte, one_mul]
    have hev : zygmundNPhi =ᶠ[𝓝 x] fun t ↦ t * Real.log (1 + t) := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      simp [zygmundNPhi_apply, abs_of_pos ht]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hpos : 1 + x ≠ 0 := by linarith
    have hm : HasDerivAt (fun t : ℝ ↦ t * Real.log (1 + t))
        (1 * Real.log (1 + x) + x * (1 / (1 + x))) x :=
      (hasDerivAt_id' x).mul (((hasDerivAt_id' x).const_add 1).log hpos)
    rw [abs_of_pos hgt]
    simpa only [one_mul, mul_one_div] using hm

/-- `zygmundNPhi` is a Krasnosel'skii–Rutickii $N$-function (`MeasureTheory.IsNFunction`). -/
theorem isNFunction_zygmundNPhi : IsNFunction zygmundNPhi := by
  rw [isNFunction_iff]
  refine ⟨fun t ↦ by simp [zygmundNPhi_apply], ?_, ?_, ?_, ?_⟩
  · refine Monotone.convexOn_univ_of_deriv
      (fun x ↦ (hasDerivAt_zygmundNPhi x).differentiableAt) fun a b hab ↦ ?_
    rw [(hasDerivAt_zygmundNPhi a).deriv, (hasDerivAt_zygmundNPhi b).deriv]
    have hg_nn : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.log (1 + u) + u / (1 + u) := fun u hu ↦
      add_nonneg (Real.log_nonneg (by linarith)) (div_nonneg hu (by linarith))
    have hg_mono : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
        Real.log (1 + u) + u / (1 + u) ≤ Real.log (1 + v) + v / (1 + v) := fun u v hu huv ↦ by
      have hlog := Real.log_le_log (by linarith) (by linarith : 1 + u ≤ 1 + v)
      have hrat : u / (1 + u) ≤ v / (1 + v) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      linarith
    by_cases ha : 0 ≤ a
    · have hb : 0 ≤ b := ha.trans hab
      simp only [ha, hb, ↓reduceIte, one_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      exact hg_mono a b ha hab
    · simp only [ha, ↓reduceIte, neg_one_mul]
      by_cases hb : 0 ≤ b
      · simp only [hb, ↓reduceIte, one_mul]
        linarith [hg_nn |a| (abs_nonneg a), hg_nn |b| (abs_nonneg b)]
      · simp only [hb, ↓reduceIte, neg_one_mul]
        have habs : |b| ≤ |a| := by
          rw [abs_of_neg (not_le.1 ha), abs_of_neg (not_le.1 hb)]; linarith
        linarith [hg_mono |b| |a| (abs_nonneg b) habs]
  · intro t
    rw [zygmundNPhi_apply]
    refine ⟨fun h0 ↦ ?_, fun h ↦ by simp [h]⟩
    rcases mul_eq_zero.1 h0 with habs | hlog
    · exact abs_eq_zero.1 habs
    · by_contra ht
      linarith [Real.log_pos (lt_add_of_pos_right 1 (abs_pos.2 ht))]
  · have hcont_all : Continuous (fun t : ℝ ↦ Real.log (1 + |t|)) :=
      Real.continuousOn_log.comp_continuous (continuous_const.add continuous_abs) fun t ↦
        (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg t)).ne'
    have htend : Tendsto (fun t : ℝ ↦ Real.log (1 + |t|)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hcont_all.tendsto 0).mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    rw [zygmundNPhi_apply, abs_of_pos ht0, mul_div_cancel_left₀ _ ht0.ne']
  · have h1 := Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    dsimp only [Function.comp_def, id_eq]
    rw [zygmundNPhi_apply, abs_of_pos ht, mul_div_cancel_left₀ _ ht.ne']

/-- Pointwise domination `zygmundNPhi y ≤ |y| + entropyF |y|` for all `y : ℝ`. -/
theorem zygmundNPhi_le_abs_add_entropyF (y : ℝ) :
    zygmundNPhi y ≤ |y| + entropyF |y| := by
  rw [zygmundNPhi_apply]
  set x : ℝ := |y|
  have hx : 0 ≤ x := abs_nonneg y
  by_cases hxe : (Real.exp 1)⁻¹ ≤ x
  · rw [entropyF_of_ge hxe]
    have hxpos : 0 < x := (inv_pos.2 (Real.exp_pos 1)).trans_le hxe
    have hex : 0 < Real.exp 1 * x := mul_pos (Real.exp_pos 1) hxpos
    have hlog_u := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 + x) hex)
    rw [Real.log_div (by linarith) hex.ne', Real.log_mul (Real.exp_ne_zero 1) hxpos.ne',
      Real.log_exp] at hlog_u
    have hmul := mul_le_mul_of_nonneg_left hlog_u hxpos.le
    have hrhs : x * ((1 + x) / (Real.exp 1 * x) - 1) =
        (Real.exp 1)⁻¹ + x * (Real.exp 1)⁻¹ - x := by
      field_simp [Real.exp_ne_zero 1, hxpos.ne']
    have hx_e : x * (Real.exp 1)⁻¹ ≤ x :=
      mul_le_of_le_one_right hxpos.le (inv_le_one_of_one_le₀ (Real.one_le_exp zero_le_one))
    linarith
  · rw [entropyF_of_le (not_le.1 hxe).le, add_zero]
    have h1x : 1 + x ≤ Real.exp 1 := by
      have he2 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      have heinv : (Real.exp 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_exp zero_le_one)
      linarith [not_le.1 hxe]
    have hlog1 : Real.log (1 + x) ≤ 1 := by
      have h := Real.log_le_log (by linarith) h1x; rwa [Real.log_exp] at h
    exact mul_le_of_le_one_right hx hlog1

/-! #### Subgradient slope of `u ↦ |u| + entropyF |u|` and Weak-`L¹` Compactness -/

private lemma neg_one_le_log_of_inv_exp_le {x : ℝ} (hx : (Real.exp 1)⁻¹ ≤ x) :
    -1 ≤ Real.log x := by
  rw [← Real.log_exp (-1), Real.exp_neg]
  exact Real.log_le_log (inv_pos.2 (Real.exp_pos 1)) hx

private noncomputable def absAddEntropyF (u : ℝ) : ℝ := |u| + entropyF |u|

private noncomputable def absAddEntropyFSlope (u : ℝ) : ℝ :=
  if u = 0 then 0
  else (if 0 < u then 1 else -1) *
    (1 + if (Real.exp 1)⁻¹ ≤ |u| then Real.log |u| + 1 else 0)

private lemma absAddEntropyF_subgradient (u v : ℝ) :
    absAddEntropyF u + absAddEntropyFSlope u * (v - u) ≤ absAddEntropyF v := by
  have heven : ∀ t, absAddEntropyF (-t) = absAddEntropyF t := fun t ↦ by simp [absAddEntropyF]
  have hodd : ∀ t, absAddEntropyFSlope (-t) = -absAddEntropyFSlope t := fun t ↦ by
    by_cases ht : t = 0
    · simp [ht, absAddEntropyFSlope]
    · simp only [absAddEntropyFSlope, ht, neg_ne_zero.2 ht, ↓reduceIte, abs_neg]
      rcases lt_or_gt_of_ne ht with hneg | hpos
      · simp [neg_pos.2 hneg, not_lt.2 hneg.le]
      · simp [hpos, not_lt.2 (neg_nonpos.2 hpos.le)]
  by_cases hu0 : u = 0
  · subst hu0
    simp only [absAddEntropyF, absAddEntropyFSlope, ↓reduceIte, sub_zero, zero_mul, add_zero,
      abs_zero, entropyF_zero]
    exact add_nonneg (abs_nonneg v) (entropyF_nonneg |v|)
  suffices hpos_case : ∀ {x y : ℝ}, 0 < x →
      absAddEntropyF x + absAddEntropyFSlope x * (y - x) ≤ absAddEntropyF y by
    rcases lt_or_gt_of_ne hu0 with huneg | hupos
    · have h := hpos_case (x := -u) (y := -v) (neg_pos.2 huneg)
      rw [heven u, heven v, hodd u] at h; linarith
    · exact hpos_case hupos
  intro x y hx
  have hslope_nn : 0 ≤ absAddEntropyFSlope x := by
    simp only [absAddEntropyFSlope, hx.ne', hx, ↓reduceIte, one_mul]
    split_ifs with hxe
    · linarith [neg_one_le_log_of_inv_exp_le hxe]
    · norm_num
  suffices h_nonneg_y : ∀ {z : ℝ}, 0 ≤ z →
      absAddEntropyF x + absAddEntropyFSlope x * (z - x) ≤ absAddEntropyF z by
    have h1 := h_nonneg_y (abs_nonneg y)
    have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right (le_abs_self y) x) hslope_nn
    have h3 : absAddEntropyF |y| = absAddEntropyF y := by simp [absAddEntropyF]
    linarith
  intro z hz
  simp only [absAddEntropyF, absAddEntropyFSlope, hx.ne', hx, ↓reduceIte, one_mul,
    abs_of_pos hx, abs_of_nonneg hz]
  suffices hent : entropyF x + (if (Real.exp 1)⁻¹ ≤ x then Real.log x + 1 else 0) * (z - x) ≤
      entropyF z by linarith
  by_cases hxe : (Real.exp 1)⁻¹ ≤ x
  · simp only [hxe, ↓reduceIte, entropyF_of_ge hxe]
    by_cases hze : (Real.exp 1)⁻¹ ≤ z
    · rw [entropyF_of_ge hze]
      have hzpos : 0 < z := (inv_pos.2 (Real.exp_pos 1)).trans_le hze
      have hlog := Real.log_le_sub_one_of_pos (div_pos hx hzpos)
      rw [Real.log_div hx.ne' hzpos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hzpos.le
      have hrhs : z * (x / z - 1) = x - z := by field_simp [hzpos.ne']
      linarith
    · rw [entropyF_of_le (not_le.1 hze).le]
      have hlogx_nn : 0 ≤ Real.log x + 1 := by linarith [neg_one_le_log_of_inv_exp_le hxe]
      have hz_le := mul_le_mul_of_nonneg_right (not_le.1 hze).le hlogx_nn
      have hu := Real.log_le_sub_one_of_pos (mul_pos (Real.exp_pos 1) hx)
      rw [Real.log_mul (Real.exp_ne_zero 1) hx.ne', Real.log_exp] at hu
      have hmul := mul_le_mul_of_nonneg_left hu (inv_nonneg.2 (Real.exp_pos 1).le)
      have hc1 : (Real.exp 1)⁻¹ * (Real.exp 1 * x - 1) = x - (Real.exp 1)⁻¹ := by
        field_simp [Real.exp_ne_zero 1]
      linarith
  · simp only [hxe, ↓reduceIte, zero_mul, add_zero, entropyF_of_le (not_le.1 hxe).le]
    exact entropyF_nonneg z

private lemma measurable_absAddEntropyFSlope : Measurable absAddEntropyFSlope := by
  unfold absAddEntropyFSlope
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  refine (Measurable.ite measurableSet_Ioi measurable_const measurable_const).mul ?_
  exact measurable_const.add <| Measurable.ite (continuous_abs.measurable measurableSet_Ici)
    ((Real.measurable_log.comp continuous_abs.measurable).add measurable_const) measurable_const

private lemma abs_absAddEntropyFSlope_le {R u : ℝ} (hR : 1 ≤ R) (hu : |u| ≤ R) :
    |absAddEntropyFSlope u| ≤ 2 + Real.log R := by
  have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg hR
  unfold absAddEntropyFSlope
  split_ifs with h0 hpos hxe1 hxe2
  · simp only [abs_zero]; linarith
  · rw [one_mul, abs_of_nonneg (by linarith [neg_one_le_log_of_inv_exp_le hxe1])]
    linarith [Real.log_le_log ((inv_pos.2 (Real.exp_pos 1)).trans_le hxe1) hu]
  · simp only [add_zero, mul_one, abs_one]; linarith
  · rw [abs_mul, abs_neg, abs_one, one_mul,
      abs_of_nonneg (by linarith [neg_one_le_log_of_inv_exp_le hxe2])]
    linarith [Real.log_le_log ((inv_pos.2 (Real.exp_pos 1)).trans_le hxe2) hu]
  · rw [abs_mul, abs_neg, abs_one, one_mul, add_zero, abs_one]; linarith

private lemma truncate_mul_slope_nonneg (R u : ℝ) (hR : 0 ≤ R) :
    0 ≤ absAddEntropyFSlope (max (-R) (min R u)) * (u - max (-R) (min R u)) := by
  rcases lt_trichotomy u (-R) with hlt | rfl | hgt
  · rw [min_eq_right (hlt.le.trans (by linarith)), max_eq_left hlt.le]
    rcases hR.eq_or_lt with rfl | hRpos
    · simp [absAddEntropyFSlope]
    · have hneg : -R < 0 := neg_lt_zero.2 hRpos
      have hslope_nonpos : absAddEntropyFSlope (-R) ≤ 0 := by
        simp only [absAddEntropyFSlope, hneg.ne, not_lt.2 hneg.le, ↓reduceIte, abs_neg,
          abs_of_pos hRpos, neg_one_mul, Left.neg_nonpos_iff]
        split_ifs with hRe
        · linarith [neg_one_le_log_of_inv_exp_le hRe]
        · norm_num
      exact mul_nonneg_of_nonpos_of_nonpos hslope_nonpos (by linarith)
  · simp [min_eq_right (by linarith : -R ≤ R)]
  · by_cases hleR : u ≤ R
    · rw [min_eq_right hleR, max_eq_right hgt.le, sub_self, mul_zero]
    · rw [min_eq_left (not_le.1 hleR).le, max_eq_right (by linarith)]
      rcases hR.eq_or_lt with rfl | hRpos
      · simp [absAddEntropyFSlope]
      · have hslope_nn : 0 ≤ absAddEntropyFSlope R := by
          simp only [absAddEntropyFSlope, hRpos.ne', hRpos, ↓reduceIte, abs_of_pos hRpos, one_mul]
          split_ifs with hRe
          · linarith [neg_one_le_log_of_inv_exp_le hRe]
          · norm_num
        exact mul_nonneg hslope_nn (by linarith)

private def HasWeakBddLim (μ : Measure (ℝ × ℝ)) (θ_sub : ℕ → ℝ × ℝ → ℝ)
    (θ_lim : ℝ × ℝ → ℝ) : Prop :=
  ∀ (v : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)),
    MeasurableSet S → μ S ≠ ∞ → AEStronglyMeasurable v μ →
    (∃ B ≥ 0, ∀ p, ‖v p‖ ≤ B) → (∀ p, p ∉ S → v p = 0) →
    (∀ n, Integrable (fun p ↦ θ_sub n p * v p) μ) ∧
    Integrable (fun p ↦ θ_lim p * v p) μ ∧
    Tendsto (fun k ↦ ∫ p, θ_sub k p * v p ∂μ) atTop (𝓝 (∫ p, θ_lim p * v p ∂μ))

private lemma setLIntegral_trunc_absAddEntropyF_le
    {I E : Set ℝ} (hI : MeasurableSet I) (hE : MeasurableSet E)
    {T A_T : ℝ} (hE_sub : E ⊆ Ioo 0 T)
    {θ : ℕ → ℝ × ℝ → ℝ} {φ : ℕ → ℕ} {θ_lim : ℝ × ℝ → ℝ}
    (hθ_meas : ∀ n, AEStronglyMeasurable (θ n) (volume.restrict (I ×ˢ Ioo 0 T)))
    (hθ_lim_meas : StronglyMeasurable θ_lim)
    (hΨ_lint_set : ∀ n, ∫⁻ p in I ×ˢ E, ENNReal.ofReal (absAddEntropyF (θ n p)) ≤
      volume E * ENNReal.ofReal A_T)
    (hweak_bdd : HasWeakBddLim (volume.restrict (I ×ˢ Ioo 0 T)) (fun k ↦ θ (φ k)) θ_lim)
    (m N : ℕ) :
    ∫⁻ p in (I ∩ Icc (-(m : ℝ)) (m : ℝ)) ×ˢ E,
      ENNReal.ofReal (absAddEntropyF (max (-(N + 1 : ℝ)) (min (N + 1 : ℝ) (θ_lim p)))) ≤
    volume E * ENNReal.ofReal A_T := by
  set μΩ : Measure (ℝ × ℝ) := volume.restrict (I ×ˢ Ioo 0 T)
  have hE_fin : volume E < ∞ :=
    (measure_mono hE_sub).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  set R : ℝ := (N : ℝ) + 1
  have hR1 : 1 ≤ R := by dsimp [R]; linarith
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  set S : Set (ℝ × ℝ) := (I ∩ Icc (-(m : ℝ)) (m : ℝ)) ×ˢ E
  have hS_meas : MeasurableSet S := (hI.inter measurableSet_Icc).prod hE
  have hS_sub : S ⊆ I ×ˢ Ioo 0 T := prod_mono inter_subset_left hE_sub
  have hS_μΩ_fin : μΩ S < ∞ := by
    refine (Measure.restrict_le_self S).trans_lt ?_
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
    exact ENNReal.mul_lt_top
      ((measure_mono inter_subset_right).trans_lt
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)) hE_fin
  let uR : ℝ × ℝ → ℝ := fun p ↦ max (-R) (min R (θ_lim p))
  have huR_meas : Measurable uR :=
    measurable_const.max (measurable_const.min hθ_lim_meas.measurable)
  have huR_abs : ∀ p, |uR p| ≤ R := fun p ↦
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  let v : ℝ × ℝ → ℝ := S.indicator (fun p ↦ absAddEntropyFSlope (uR p))
  have hv_meas : Measurable v := (measurable_absAddEntropyFSlope.comp huR_meas).indicator hS_meas
  have hv_bdd : ∀ p, ‖v p‖ ≤ 2 + Real.log R := fun p ↦ by
    by_cases hp : p ∈ S
    · simp only [v, indicator_of_mem hp, Real.norm_eq_abs]
      exact abs_absAddEntropyFSlope_le hR1 (huR_abs p)
    · simp [v, hp]; linarith [Real.log_nonneg hR1]
  obtain ⟨hint_vk, hint_v0, htend_v⟩ := hweak_bdd v S hS_meas hS_μΩ_fin.ne
    hv_meas.aestronglyMeasurable
    ⟨2 + Real.log R, by linarith [Real.log_nonneg hR1], hv_bdd⟩
    (fun _ hp ↦ indicator_of_notMem hp _)
  have hcont_Ψ : Continuous absAddEntropyF :=
    continuous_abs.add (continuous_entropyF.comp continuous_abs)
  have hΨR_int : Integrable (S.indicator (fun p ↦ absAddEntropyF (uR p))) μΩ := by
    refine (integrableOn_const hS_μΩ_fin.ne (C := R + entropyF R)).integrable_indicator hS_meas
      |>.mono' ((hcont_Ψ.measurable.comp huR_meas).indicator hS_meas).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ S
    · simp only [indicator_of_mem hp, Real.norm_eq_abs, absAddEntropyF]
      rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (entropyF_nonneg _))]
      exact add_le_add (huR_abs p) (monotone_entropyF (huR_abs p))
    · simp [hp]
  have huRv_int : Integrable (fun p ↦ uR p * v p) μΩ := by
    have heq_ind : (fun p ↦ uR p * v p) =
        S.indicator (fun p ↦ uR p * absAddEntropyFSlope (uR p)) := by
      ext p; by_cases hp : p ∈ S <;> simp [v, hp]
    rw [heq_ind]
    refine (integrableOn_const hS_μΩ_fin.ne (C := R * (2 + Real.log R))).integrable_indicator
      hS_meas |>.mono'
      ((huR_meas.mul (measurable_absAddEntropyFSlope.comp huR_meas)).indicator
        hS_meas).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ S
    · simp only [indicator_of_mem hp, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (huR_abs p) (abs_absAddEntropyFSlope_le hR1 (huR_abs p)) (abs_nonneg _) hR0
    · simp [hp]
  have hstep_k : ∀ k, ENNReal.ofReal
      ((∫ p, S.indicator (fun q ↦ absAddEntropyF (uR q)) p ∂μΩ) +
        ((∫ p, θ (φ k) p * v p ∂μΩ) - ∫ p, uR p * v p ∂μΩ)) ≤
      volume E * ENNReal.ofReal A_T := by
    intro k
    have hΨk_lint : ∫⁻ p in S, ENNReal.ofReal (absAddEntropyF (θ (φ k) p)) ∂μΩ ≤
        volume E * ENNReal.ofReal A_T := by
      rw [Measure.restrict_restrict hS_meas, inter_eq_self_of_subset_left hS_sub]
      exact (lintegral_mono_set (prod_mono inter_subset_left Subset.rfl)).trans
        (hΨ_lint_set (φ k))
    have hΨk_int_S : IntegrableOn (fun p ↦ absAddEntropyF (θ (φ k) p)) S μΩ :=
      (lintegral_ofReal_ne_top_iff_integrable
        (hcont_Ψ.comp_aestronglyMeasurable (hθ_meas (φ k))).restrict
        (Eventually.of_forall fun _ ↦ add_nonneg (abs_nonneg _) (entropyF_nonneg _))).1
        (hΨk_lint.trans_lt (ENNReal.mul_lt_top hE_fin ENNReal.ofReal_lt_top)).ne
    have hdiff_k : Integrable (fun p ↦ θ (φ k) p * v p - uR p * v p) μΩ :=
      (hint_vk k).sub huRv_int
    have hlhs_le : (∫ p, S.indicator (fun q ↦ absAddEntropyF (uR q)) p ∂μΩ) +
        ((∫ p, θ (φ k) p * v p ∂μΩ) - ∫ p, uR p * v p ∂μΩ) ≤
        ∫ p, S.indicator (fun q ↦ absAddEntropyF (θ (φ k) q)) p ∂μΩ := by
      rw [← integral_sub (hint_vk k) huRv_int, ← integral_add hΨR_int hdiff_k]
      refine integral_mono (hΨR_int.add hdiff_k)
        ((integrable_indicator_iff hS_meas).2 hΨk_int_S) fun p ↦ ?_
      by_cases hp : p ∈ S
      · simp only [v, indicator_of_mem hp]
        linarith [absAddEntropyF_subgradient (uR p) (θ (φ k) p),
          show absAddEntropyFSlope (uR p) * (θ (φ k) p - uR p) =
            θ (φ k) p * absAddEntropyFSlope (uR p) - uR p * absAddEntropyFSlope (uR p) by ring]
      · simp [v, hp]
    refine (ENNReal.ofReal_le_ofReal hlhs_le).trans ?_
    rw [integral_indicator hS_meas, ofReal_integral_eq_lintegral_ofReal hΨk_int_S
      (Eventually.of_forall fun _ ↦ add_nonneg (abs_nonneg _) (entropyF_nonneg _))]
    exact hΨk_lint
  have htend_lhs : Tendsto (fun k ↦ ENNReal.ofReal
      ((∫ p, S.indicator (fun q ↦ absAddEntropyF (uR q)) p ∂μΩ) +
        ((∫ p, θ (φ k) p * v p ∂μΩ) - ∫ p, uR p * v p ∂μΩ))) atTop
      (𝓝 (ENNReal.ofReal ((∫ p, S.indicator (fun q ↦ absAddEntropyF (uR q)) p ∂μΩ) +
        ((∫ p, θ_lim p * v p ∂μΩ) - ∫ p, uR p * v p ∂μΩ)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_const_nhds.add (htend_v.sub tendsto_const_nhds))
  have hlim_le := le_of_tendsto htend_lhs (Eventually.of_forall hstep_k)
  have hdiff_nn : 0 ≤ (∫ p, θ_lim p * v p ∂μΩ) - ∫ p, uR p * v p ∂μΩ := by
    rw [← integral_sub hint_v0 huRv_int]
    refine integral_nonneg fun p ↦ ?_
    dsimp only [Pi.zero_apply]
    by_cases hp : p ∈ S
    · simp only [v, indicator_of_mem hp]
      have hnn := truncate_mul_slope_nonneg R (θ_lim p) hR0
      dsimp only [uR]
      linarith [show absAddEntropyFSlope (max (-R) (min R (θ_lim p))) *
          (θ_lim p - max (-R) (min R (θ_lim p))) =
        θ_lim p * absAddEntropyFSlope (max (-R) (min R (θ_lim p))) -
          max (-R) (min R (θ_lim p)) * absAddEntropyFSlope (max (-R) (min R (θ_lim p))) by ring]
    · simp [v, hp]
  have hΨR_le := (ENNReal.ofReal_le_ofReal (by linarith)).trans hlim_le
  have hΨR_eq : ∫⁻ p in S, ENNReal.ofReal (absAddEntropyF (uR p)) =
      ENNReal.ofReal (∫ p, S.indicator (fun q ↦ absAddEntropyF (uR q)) p ∂μΩ) := by
    rw [integral_indicator hS_meas,
      ofReal_integral_eq_lintegral_ofReal ((integrable_indicator_iff hS_meas).1 hΨR_int)
        (Eventually.of_forall fun _ ↦ add_nonneg (abs_nonneg _) (entropyF_nonneg _)),
      Measure.restrict_restrict hS_meas, inter_eq_self_of_subset_left hS_sub]
  exact hΨR_eq ▸ hΨR_le

private lemma setLIntegral_slice_absAddEntropyF_le
    {I E : Set ℝ} (hI : MeasurableSet I) (hE : MeasurableSet E)
    {T A_T : ℝ} (hE_sub : E ⊆ Ioo 0 T)
    {θ : ℕ → ℝ × ℝ → ℝ} {φ : ℕ → ℕ} {θ_lim : ℝ × ℝ → ℝ}
    (hθ_meas : ∀ n, AEStronglyMeasurable (θ n) (volume.restrict (I ×ˢ Ioo 0 T)))
    (hθ_lim_meas : StronglyMeasurable θ_lim)
    (hΨ_lint_set : ∀ n, ∫⁻ p in I ×ˢ E, ENNReal.ofReal (absAddEntropyF (θ n p)) ≤
      volume E * ENNReal.ofReal A_T)
    (hweak_bdd : HasWeakBddLim (volume.restrict (I ×ˢ Ioo 0 T)) (fun k ↦ θ (φ k)) θ_lim) :
    ∫⁻ t in E, (∫⁻ x in I, ENNReal.ofReal (absAddEntropyF (θ_lim (x, t)))) ≤
      volume E * ENNReal.ofReal A_T := by
  have hcont_Ψ : Continuous absAddEntropyF :=
    continuous_abs.add (continuous_entropyF.comp continuous_abs)
  have h_m : ∀ m : ℕ,
      ∫⁻ p in (I ∩ Icc (-(m : ℝ)) (m : ℝ)) ×ˢ E,
        ENNReal.ofReal (absAddEntropyF (θ_lim p)) ≤ volume E * ENNReal.ofReal A_T := by
    intro m
    set S : Set (ℝ × ℝ) := (I ∩ Icc (-(m : ℝ)) (m : ℝ)) ×ˢ E
    let fn : ℕ → ℝ × ℝ → ℝ≥0∞ := fun N p ↦
      ENNReal.ofReal (absAddEntropyF (max (-((N : ℝ) + 1)) (min ((N : ℝ) + 1) (θ_lim p))))
    have hfn_meas : ∀ N, Measurable (fn N) := fun N ↦
      ENNReal.measurable_ofReal.comp (hcont_Ψ.measurable.comp
        (measurable_const.max (measurable_const.min hθ_lim_meas.measurable)))
    have hfn_mono : Monotone fn := fun N₁ N₂ hle p ↦ by
      have hR : (N₁ : ℝ) + 1 ≤ (N₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hle 1
      have hR1 : 0 ≤ (N₁ : ℝ) + 1 := by positivity
      have hR2 : 0 ≤ (N₂ : ℝ) + 1 := by positivity
      have habs_le : |max (-((N₁ : ℝ) + 1)) (min ((N₁ : ℝ) + 1) (θ_lim p))| ≤
          |max (-((N₂ : ℝ) + 1)) (min ((N₂ : ℝ) + 1) (θ_lim p))| := by
        rcases lt_trichotomy (θ_lim p) 0 with hneg | h0 | hpos
        · rw [min_eq_right (by linarith), min_eq_right (by linarith),
            abs_of_nonpos (max_le (by linarith) hneg.le),
            abs_of_nonpos (max_le (by linarith) hneg.le)]
          exact neg_le_neg (max_le_max_right _ (by linarith))
        · rw [h0, min_eq_right hR1, min_eq_right hR2,
            max_eq_right (neg_nonpos.2 hR1), max_eq_right (neg_nonpos.2 hR2)]
        · have h1 : 0 ≤ min ((N₁ : ℝ) + 1) (θ_lim p) := le_min hR1 hpos.le
          have h2 : 0 ≤ min ((N₂ : ℝ) + 1) (θ_lim p) := le_min hR2 hpos.le
          rw [max_eq_right (by linarith), max_eq_right (by linarith),
            abs_of_nonneg h1, abs_of_nonneg h2]
          exact min_le_min_right _ hR
      exact ENNReal.ofReal_le_ofReal (add_le_add habs_le (monotone_entropyF habs_le))
    have hsup : ∀ p, (⨆ N, fn N p) = ENNReal.ofReal (absAddEntropyF (θ_lim p)) := fun p ↦ by
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge |θ_lim p|
      refine le_antisymm (iSup_le fun N ↦ ?_) (le_iSup_of_le N₀ ?_)
      · have hRN : 0 ≤ (N : ℝ) + 1 := by positivity
        have hlo : -|θ_lim p| ≤ max (-((N : ℝ) + 1)) (min ((N : ℝ) + 1) (θ_lim p)) :=
          (le_min (by linarith [abs_nonneg (θ_lim p)]) (neg_abs_le _)).trans (le_max_right _ _)
        have hhi : max (-((N : ℝ) + 1)) (min ((N : ℝ) + 1) (θ_lim p)) ≤ |θ_lim p| :=
          max_le (by linarith [abs_nonneg (θ_lim p)])
            ((min_le_right _ _).trans (le_abs_self _))
        have habs_le : |max (-((N : ℝ) + 1)) (min ((N : ℝ) + 1) (θ_lim p))| ≤ |θ_lim p| :=
          abs_le.2 ⟨hlo, hhi⟩
        exact ENNReal.ofReal_le_ofReal (add_le_add habs_le (monotone_entropyF habs_le))
      · have hle := abs_le.1 (hN₀.trans (by linarith : (N₀ : ℝ) ≤ (N₀ : ℝ) + 1))
        have hmin_eq : min ((N₀ : ℝ) + 1) (θ_lim p) = θ_lim p := min_eq_right hle.2
        have hmax_eq : max (-((N₀ : ℝ) + 1)) (θ_lim p) = θ_lim p := max_eq_right hle.1
        simp only [fn, hmin_eq, hmax_eq, le_rfl]
    have hmct := lintegral_iSup hfn_meas hfn_mono (μ := volume.restrict S)
    simp_rw [hsup] at hmct
    rw [hmct]
    exact iSup_le fun N ↦ setLIntegral_trunc_absAddEntropyF_le hI hE hE_sub hθ_meas hθ_lim_meas
      hΨ_lint_set hweak_bdd m N
  have hmeas_Ψlim : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (absAddEntropyF (θ_lim p))) :=
    ENNReal.measurable_ofReal.comp (hcont_Ψ.measurable.comp hθ_lim_meas.measurable)
  let gm : ℕ → ℝ × ℝ → ℝ≥0∞ := fun m ↦
    ((I ∩ Icc (-(m : ℝ)) (m : ℝ)) ×ˢ E).indicator
      (fun p ↦ ENNReal.ofReal (absAddEntropyF (θ_lim p)))
  have hgm_meas : ∀ m, Measurable (gm m) := fun m ↦
    hmeas_Ψlim.indicator ((hI.inter measurableSet_Icc).prod hE)
  have hgm_mono : Monotone gm := fun m₁ m₂ hle p ↦ by
    have hm : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.2 hle
    exact indicator_le_indicator_of_subset
      (prod_mono (inter_subset_inter_right I (Icc_subset_Icc (by linarith) hm)) Subset.rfl)
      (fun _ ↦ zero_le) p
  have hgm_sup : ∀ p, (⨆ m, gm m p) =
      (I ×ˢ E).indicator (fun q ↦ ENNReal.ofReal (absAddEntropyF (θ_lim q))) p := fun p ↦ by
    by_cases hp : p ∈ I ×ˢ E
    · obtain ⟨m₀, hm₀⟩ := exists_nat_ge |p.1|
      have hp_m₀ : p ∈ (I ∩ Icc (-(m₀ : ℝ)) (m₀ : ℝ)) ×ˢ E :=
        ⟨⟨hp.1, (abs_le.1 hm₀).1, (abs_le.1 hm₀).2⟩, hp.2⟩
      refine le_antisymm (iSup_le fun m ↦ ?_) (le_iSup_of_le m₀ ?_)
      · exact indicator_le_indicator_of_subset (prod_mono inter_subset_left Subset.rfl)
          (fun _ ↦ zero_le) p
      · simp only [gm, indicator_of_mem hp_m₀, indicator_of_mem hp, le_rfl]
    · have hnot : ∀ m : ℕ, p ∉ (I ∩ Icc (-(m : ℝ)) (m : ℝ)) ×ˢ E := fun m hpm ↦
        hp ⟨hpm.1.1, hpm.2⟩
      simp [gm, hp, hnot]
  have hmct_m := lintegral_iSup hgm_meas hgm_mono (μ := volume)
  simp_rw [hgm_sup] at hmct_m
  rw [← lintegral_prod_symm' _ hmeas_Ψlim, Measure.prod_restrict,
    ← Measure.volume_eq_prod ℝ ℝ, ← lintegral_indicator (hI.prod hE), hmct_m]
  refine iSup_le fun m ↦ ?_
  rw [lintegral_indicator ((hI.inter measurableSet_Icc).prod hE)]
  exact h_m m

/-- **Weak-`L¹` Sequential Compactness**: let `I ⊆ ℝ` be measurable, `0 < T`, `0 ≤ A_T`, and
`θ : ℕ → ℝ × ℝ → ℝ` a sequence of measurable functions on `Ω = I ×ˢ Ioo 0 T` satisfying for every
`n` and a.e. `t ∈ Ioo 0 T` that `x ↦ θ n (x, t)` and `x ↦ entropyF |θ n (x, t)|` are integrable
on `I` with `(∫ x in I, |θ n (x, t)|) + (∫ x in I, entropyF |θ n (x, t)|) ≤ A_T`.
Then there exist a strictly increasing subsequence `φ : ℕ → ℕ` and a limit function
`θ_lim : ℝ × ℝ → ℝ` such that:
1. For a.e. `t ∈ Ioo 0 T`, `x ↦ θ_lim (x, t)` and `x ↦ entropyF |θ_lim (x, t)|` are integrable
   on `I` and `(∫ x in I, |θ_lim (x, t)|) + (∫ x in I, entropyF |θ_lim (x, t)|) ≤ A_T`
   (achieving the optimal constant `C_T = A_T`), and
2. For every continuous compactly supported test function `ψ : ℝ × ℝ → ℝ`,
   `∫ p in Ω, θ (φ k) p * ψ p → ∫ p in Ω, θ_lim p * ψ p` as `k → ∞`. -/
theorem exists_subseq_weak_l1_compactness
    {I : Set ℝ} (hI : MeasurableSet I) {T A_T : ℝ} (hT : 0 < T) (hAT : 0 ≤ A_T)
    {θ : ℕ → ℝ × ℝ → ℝ}
    (hθ_meas : ∀ n, AEStronglyMeasurable (θ n) (volume.restrict (I ×ˢ Ioo 0 T)))
    (hθ_slice : ∀ n, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      IntegrableOn (fun x ↦ θ n (x, t)) I volume ∧
      IntegrableOn (fun x ↦ entropyF |θ n (x, t)|) I volume ∧
      (∫ x in I, |θ n (x, t)|) + (∫ x in I, entropyF |θ n (x, t)|) ≤ A_T) :
    ∃ (φ : ℕ → ℕ) (θ_lim : ℝ × ℝ → ℝ),
      StrictMono φ ∧
      AEStronglyMeasurable θ_lim (volume.restrict (I ×ˢ Ioo 0 T)) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        IntegrableOn (fun x ↦ θ_lim (x, t)) I volume ∧
        IntegrableOn (fun x ↦ entropyF |θ_lim (x, t)|) I volume ∧
        (∫ x in I, |θ_lim (x, t)|) + (∫ x in I, entropyF |θ_lim (x, t)|) ≤ A_T) ∧
      (∀ ψ : ℝ × ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
        Tendsto (fun k ↦ ∫ p in I ×ˢ Ioo 0 T, θ (φ k) p * ψ p)
          atTop (𝓝 (∫ p in I ×ˢ Ioo 0 T, θ_lim p * ψ p))) := by
  let _ : Fact (IsNFunction zygmundNPhi) := ⟨isNFunction_zygmundNPhi⟩
  set Ω : Set (ℝ × ℝ) := I ×ˢ Ioo 0 T
  set μΩ : Measure (ℝ × ℝ) := volume.restrict Ω
  have hμΩ_eq_prod : μΩ = (volume.restrict I).prod (volume.restrict (Ioo 0 T)) :=
    (Measure.prod_restrict I (Ioo 0 T)).symm
  have hcont_Ψ : Continuous absAddEntropyF :=
    continuous_abs.add (continuous_entropyF.comp continuous_abs)
  have hΨ_lint_set : ∀ n (E : Set ℝ), MeasurableSet E → E ⊆ Ioo 0 T →
      ∫⁻ p in I ×ˢ E, ENNReal.ofReal (absAddEntropyF (θ n p)) ≤
        volume E * ENNReal.ofReal A_T := by
    intro n E _ hE_sub
    have hΨ_slice : ∀ᵐ t ∂(volume.restrict E),
        ∫⁻ x in I, ENNReal.ofReal (absAddEntropyF (θ n (x, t))) ≤ ENNReal.ofReal A_T := by
      filter_upwards [ae_mono (Measure.restrict_mono hE_sub le_rfl) (hθ_slice n)] with
        t ⟨hint_θ, hint_f, hsum_le⟩
      have hint_Ψt : IntegrableOn (fun x ↦ absAddEntropyF (θ n (x, t))) I volume :=
        hint_θ.abs.add hint_f
      rw [← ofReal_integral_eq_lintegral_ofReal hint_Ψt
        (Eventually.of_forall fun _ ↦ add_nonneg (abs_nonneg _) (entropyF_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hadd_int : ∫ x in I, absAddEntropyF (θ n (x, t)) =
          (∫ x in I, |θ n (x, t)|) + ∫ x in I, entropyF |θ n (x, t)| :=
        integral_add hint_θ.abs hint_f
      linarith
    have hsub : (volume.restrict I).prod (volume.restrict E) ≤ μΩ := by
      rw [hμΩ_eq_prod]; exact Measure.prod_mono le_rfl (Measure.restrict_mono hE_sub le_rfl)
    have hmeas_Ψ : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (absAddEntropyF (θ n p)))
        ((volume.restrict I).prod (volume.restrict E)) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((hcont_Ψ.comp_aestronglyMeasurable (hθ_meas n)).mono_measure hsub).aemeasurable
    have hprod_eq : volume.restrict (I ×ˢ E) = (volume.restrict I).prod (volume.restrict E) :=
      (Measure.prod_restrict I E).symm
    rw [hprod_eq, lintegral_prod_symm _ hmeas_Ψ]
    calc ∫⁻ t in E, (∫⁻ x in I, ENNReal.ofReal (absAddEntropyF (θ n (x, t))))
        ≤ ∫⁻ _ in E, ENNReal.ofReal A_T := lintegral_mono_ae hΨ_slice
      _ = volume E * ENNReal.ofReal A_T := by
          rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
  set M_tot : ℝ := max 1 (T * A_T)
  set cNN : ℝ≥0 := ⟨M_tot, (zero_lt_one.trans_le (le_max_left _ _)).le⟩
  have hc1 : (1 : ℝ≥0) ≤ cNN := le_max_left _ _
  have hc0 : (0 : ℝ≥0) < cNN := zero_lt_one.trans_le hc1
  have helux_le : ∀ n, eLuxemburgNorm (toYoungFunction zygmundNPhi) (θ n) μΩ ≤ (cNN : ℝ≥0∞) := by
    intro n
    have hmod : orliczModular (toYoungFunction zygmundNPhi) (θ n) μΩ ≤ (cNN : ℝ≥0∞) := by
      rw [orliczModular_def, show (cNN : ℝ≥0∞) = ENNReal.ofReal M_tot by
        rw [show M_tot = (cNN : ℝ) from rfl, ENNReal.ofReal_coe_nnreal]]
      calc ∫⁻ p, toYoungFunction zygmundNPhi ‖θ n p‖₊ ∂μΩ
          ≤ ∫⁻ p, ENNReal.ofReal (absAddEntropyF (θ n p)) ∂μΩ := lintegral_mono fun p ↦ by
            rw [toYoungFunction_apply, coe_nnNorm, Real.norm_eq_abs, zygmundNPhi_apply, abs_abs]
            exact ENNReal.ofReal_le_ofReal (zygmundNPhi_le_abs_add_entropyF (θ n p))
        _ ≤ volume (Ioo 0 T) * ENNReal.ofReal A_T :=
            hΨ_lint_set n (Ioo 0 T) measurableSet_Ioo Subset.rfl
        _ ≤ ENNReal.ofReal M_tot := by
            rw [Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul hT.le]
            exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    refine (eLuxemburgNorm_le_coe_iff isNFunction_zygmundNPhi.isYoungFunction (hθ_meas n) hc0).2 ?_
    have hpt : ∀ p, toYoungFunction zygmundNPhi (‖θ n p‖₊ / cNN) ≤
        (cNN⁻¹ : ℝ≥0) * toYoungFunction zygmundNPhi ‖θ n p‖₊ := fun p ↦ by
      rw [div_eq_inv_mul]
      exact isNFunction_zygmundNPhi.isYoungFunction.map_mul_le (inv_le_one_of_one_le₀ hc1) _
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← orliczModular_def]
    exact (mul_le_mul_of_nonneg_left hmod zero_le).trans_eq
      (by rw [← ENNReal.coe_mul, inv_mul_cancel₀ hc0.ne', ENNReal.coe_one])
  have hmem_orlicz : ∀ n, MemOrlicz (toYoungFunction zygmundNPhi) (θ n) μΩ := fun n ↦
    memOrlicz_iff.2 ⟨hθ_meas n, (helux_le n).trans_lt ENNReal.coe_lt_top⟩
  let uSeq : ℕ → OrliczSpace ℝ zygmundNPhi μΩ := fun n ↦ (hmem_orlicz n).toOrliczSpace (θ n)
  have huSeq_norm : ∀ n, ‖uSeq n‖ ≤ M_tot := fun n ↦ by
    rw [OrliczSpace.norm_def, luxemburgNorm_def,
      eLuxemburgNorm_congr_ae (OrliczSpace.coeFn_toOrliczSpace (hmem_orlicz n))]
    have htoReal := ENNReal.toReal_mono ENNReal.coe_ne_top (helux_le n)
    rwa [ENNReal.coe_toReal] at htoReal
  obtain ⟨φ, u₀, hφ, hwstar⟩ :=
    OrliczSpace.exists_subseq_weakStar_tendsto (μ := μΩ) (u := uSeq) ⟨M_tot, huSeq_norm⟩
  let θ_lim : ℝ × ℝ → ℝ := fun p ↦ u₀ p
  have hθ_lim_meas : StronglyMeasurable θ_lim := OrliczSpace.stronglyMeasurable u₀
  have hweak_bdd : HasWeakBddLim μΩ (fun k ↦ θ (φ k)) θ_lim := by
    intro v S hS hμS hv_meas ⟨B, hB0, hv_bdd⟩ hv_supp
    have hv_orlicz : MemOrlicz (toYoungFunction (nComplement zygmundNPhi)) v μΩ :=
      memOrlicz_of_bdd_support hv_meas hS hμS hB0 hv_bdd hv_supp
    let vElem : OrliczSpace ℝ (nComplement zygmundNPhi) μΩ := hv_orlicz.toOrliczSpace v
    have hv_ae : (vElem : ℝ × ℝ → ℝ) =ᵐ[μΩ] v := OrliczSpace.coeFn_toOrliczSpace hv_orlicz
    have hv_cl : vElem ∈ orliczClosure ℝ (nComplement zygmundNPhi) μΩ :=
      mem_orliczClosure_of_ae_bound_of_support hS hμS hB0
        (by filter_upwards [hv_ae] with p hp; rw [hp]; exact hv_bdd p)
        (by filter_upwards [hv_ae] with p hp hpS; rw [hp]; exact hv_supp p hpS)
    have htend := hwstar ⟨vElem, hv_cl⟩
    have hinner_eq : ∀ a b : ℝ, (inner ℝ a b : ℝ) = a * b := fun a b ↦ by simp [mul_comm]
    refine ⟨fun k ↦ (OrliczSpace.integrable_inner (uSeq (φ k)) vElem).congr ?_,
      (OrliczSpace.integrable_inner u₀ vElem).congr ?_, ?_⟩
    · filter_upwards [OrliczSpace.coeFn_toOrliczSpace (hmem_orlicz (φ k)), hv_ae] with p hu hv
      rw [hinner_eq, hu, hv]
    · filter_upwards [hv_ae] with p hv; rw [hinner_eq, hv]
    · have hlim0 : ∫ p, (inner ℝ (u₀ p) (vElem p) : ℝ) ∂μΩ = ∫ p, θ_lim p * v p ∂μΩ := by
        refine integral_congr_ae ?_
        filter_upwards [hv_ae] with p hv; rw [hinner_eq, hv]
      rw [hlim0] at htend
      refine htend.congr' (Eventually.of_forall fun k ↦ integral_congr_ae ?_)
      filter_upwards [OrliczSpace.coeFn_toOrliczSpace (hmem_orlicz (φ k)), hv_ae] with p hu hv
      rw [hinner_eq, hu, hv]
  have h_test : ∀ ψ : ℝ × ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun k ↦ ∫ p in Ω, θ (φ k) p * ψ p) atTop (𝓝 (∫ p in Ω, θ_lim p * ψ p)) := by
    intro ψ hψ_cont hψ_supp
    obtain ⟨B, hB⟩ := hψ_supp.exists_bound_of_continuous hψ_cont
    exact (hweak_bdd ψ (tsupport ψ) hψ_supp.isClosed.measurableSet
      ((Measure.restrict_le_self (tsupport ψ)).trans_lt hψ_supp.measure_lt_top).ne
      hψ_cont.aestronglyMeasurable
      ⟨max B 0, le_max_right B 0, fun p ↦ (hB p).trans (le_max_left B 0)⟩
      (fun _ hp ↦ image_eq_zero_of_notMem_tsupport hp)).2.2
  let F_slice : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ x in I, ENNReal.ofReal (absAddEntropyF (θ_lim (x, t)))
  have hF_meas : Measurable F_slice :=
    (ENNReal.measurable_ofReal.comp (hcont_Ψ.measurable.comp
      hθ_lim_meas.measurable)).lintegral_prod_left'
  have hae_le : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), F_slice t ≤ ENNReal.ofReal A_T := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hF_meas fun E hE _ ↦ ?_
    rw [Measure.restrict_restrict hE, lintegral_const, Measure.restrict_apply_univ, mul_comm]
    exact setLIntegral_slice_absAddEntropyF_le hI (hE.inter measurableSet_Ioo) inter_subset_right
      hθ_meas hθ_lim_meas
      (fun n ↦ hΨ_lint_set n (E ∩ Ioo 0 T) (hE.inter measurableSet_Ioo) inter_subset_right)
      hweak_bdd
  have hae_slice : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      IntegrableOn (fun x ↦ θ_lim (x, t)) I volume ∧
      IntegrableOn (fun x ↦ entropyF |θ_lim (x, t)|) I volume ∧
      (∫ x in I, |θ_lim (x, t)|) + (∫ x in I, entropyF |θ_lim (x, t)|) ≤ A_T := by
    filter_upwards [hae_le] with t ht
    have hslice_meas : StronglyMeasurable (fun x : ℝ ↦ θ_lim (x, t)) :=
      hθ_lim_meas.comp_measurable (measurable_id.prodMk measurable_const)
    have hint_Ψ : IntegrableOn (fun x : ℝ ↦ absAddEntropyF (θ_lim (x, t))) I volume :=
      (lintegral_ofReal_ne_top_iff_integrable
        (hcont_Ψ.comp_stronglyMeasurable hslice_meas).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ add_nonneg (abs_nonneg _) (entropyF_nonneg _))).1
        (ht.trans_lt ENNReal.ofReal_lt_top).ne
    have hint_θ : IntegrableOn (fun x ↦ θ_lim (x, t)) I volume :=
      hint_Ψ.mono' hslice_meas.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact le_add_of_nonneg_right (entropyF_nonneg _))
    have hint_f : IntegrableOn (fun x ↦ entropyF |θ_lim (x, t)|) I volume :=
      hint_Ψ.mono' ((continuous_entropyF.comp continuous_abs).comp_stronglyMeasurable
        hslice_meas).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (entropyF_nonneg _)]
          exact le_add_of_nonneg_left (abs_nonneg _))
    refine ⟨hint_θ, hint_f, ?_⟩
    have hadd_eq : (∫ x in I, |θ_lim (x, t)|) + (∫ x in I, entropyF |θ_lim (x, t)|) =
        ∫ x in I, absAddEntropyF (θ_lim (x, t)) :=
      (integral_add hint_θ.abs hint_f).symm
    rw [hadd_eq]
    refine (ENNReal.ofReal_le_ofReal_iff hAT).1 ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint_Ψ
      (Eventually.of_forall fun _ ↦ add_nonneg (abs_nonneg _) (entropyF_nonneg _))]
    exact ht
  exact ⟨φ, θ_lim, hφ, hθ_lim_meas.aestronglyMeasurable, hae_slice, h_test⟩


end Papers.arxiv_2501_18428
