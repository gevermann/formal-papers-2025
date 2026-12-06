module

/- Source paper attribution (adapted work):
   Title: "Functional Laws of Large Numbers for Marked Hawkes Processes and Compound Marked
     Hawkes Processes"
   Authors: Tomasz R. Bielecki, Jacek Jakubowski, Mariusz Niewęgłowski, and Anatoliy Swishchuk
   Source: arXiv:2510.24293 (arXiv:2510.24293v1), https://arxiv.org/abs/2510.24293
   Copyright © 2025 Tomasz R. Bielecki, Jacek Jakubowski, Mariusz Niewęgłowski, and
     Anatoliy Swishchuk.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     Legal code (including Section 5 disclaimer of warranties, provided without warranties):
     https://creativecommons.org/licenses/by/4.0/legalcode
   Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
     from the source preprint above. No endorsement by the original authors is implied. -/

public import Papers.arxiv_2510_24293.VolterraKernel

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Volterra Resolvent Series, Renewal Solution Formulas, and $L^2$ Convolution Bounds

Neumann-series convergence and Gripenberg signed resolvent equations for bounded subcritical
marked Hawkes kernels, causal half-line convolution associativity, unique Volterra renewal solution
formulas for general, constant, and linear forcing, double-integral reflection identities, and
Cauchy–Schwarz convolution $L^2$ bounds (`arXiv:2510.24293v1`).

## Main declarations

- **Subcritical Hawkes resolvent series and Gripenberg equations**:
  `isHalfLineVolterraResolvent_hawkesResolvent`, `hawkesNegResolvent_eq`,
  `hawkesResolvent_le_of_bdd`, `hasSum_hawkesKernelIter`,
  `hawkesResolvent_eq_tsum_hawkesKernelIter`,
  `setIntegral_Ici_abs_hawkesResolvent_sub_sum`,
  `tendsto_setIntegral_Ici_abs_hawkesResolvent_sub_sum`.
- **Causal convolution associativity and Volterra renewal formulas**:
  `integrableOn_halfLineConv_Icc_of_bdd_left`, `halfLineConv_assoc`,
  `halfLineConv_eq_halfLineConv_resolvent_of_volterra`,
  `eq_add_halfLineConv_resolvent_of_volterra`, `eqOn_of_volterra`,
  `eq_mul_one_add_setIntegral_of_const_volterra`,
  `eq_mul_one_add_setIntegral_self_of_const_volterra`,
  `le_mul_one_add_setIntegral_Ici_of_const_volterra`,
  `setIntegral_Icc_setIntegral_Icc_sub_eq`, `eq_mul_add_mul_setIntegral_of_linear_volterra`,
  `abs_add_halfLineConv_le`, `sq_add_halfLineConv_le`.

## Source correspondence

`arXiv:2510.24293v1`, Section 3:
- Gripenberg signed resolvent `(3.4)`, renewal solution `(3.5)`, Neumann series `(3.7)`, uniform
  mean-intensity bound
  `(3.9)`.
- Lemma 3.2 `(3.13)`: linear-forcing renewal formula.
- Lemma 3.6 `(3.25)`–`(3.26)`: renewal representation and
  supremum bound.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_24293

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Neumann-Series Resolvent and Gripenberg Equations -/

section SubcriticalHawkesProb

private lemma setIntegral_Icc_reflect_self {g : ℝ → ℝ} (t : ℝ) :
    ∫ s in Icc 0 t, g (t - s) = ∫ s in Icc 0 t, g s := by
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
    ← integral_sub_left_eq_self _ volume t]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  by_cases hs : s ∈ Icc 0 t
  · have hts : t - s ∈ Icc 0 t := ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩
    simp [indicator_of_mem hs, indicator_of_mem hts]
  · have hts : t - s ∉ Icc 0 t := fun h ↦ hs ⟨by linarith [h.2], by linarith [h.1]⟩
    simp [indicator_of_notMem hs, indicator_of_notMem hts]

private lemma integrableOn_Icc_comp_sub_left {g : ℝ → ℝ} {t : ℝ}
    (hg : IntegrableOn g (Icc 0 t)) :
    IntegrableOn (fun s ↦ g (t - s)) (Icc 0 t) := by
  have hi : Integrable (fun s ↦ (Icc 0 t).indicator g (t - s)) volume :=
    ((integrable_indicator_iff measurableSet_Icc).mpr hg).comp_sub_left t
  refine (integrable_indicator_iff measurableSet_Icc).mp
    (hi.congr (Eventually.of_forall fun s ↦ ?_))
  by_cases hs : s ∈ Icc 0 t
  · have hts : t - s ∈ Icc 0 t := ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩
    simp [indicator_of_mem hs, indicator_of_mem hts]
  · have hts : t - s ∉ Icc 0 t := fun h ↦ hs ⟨by linarith [h.2], by linarith [h.1]⟩
    simp [indicator_of_notMem hs, indicator_of_notMem hts]

private lemma integrableOn_sum_hawkesKernelIter {F : ℝ → ℝ} (hF : Measurable F)
    (hF₀ : ∀ t ≥ 0, 0 ≤ F t) (hFi : IntegrableOn F (Ici 0)) (N : ℕ) :
    IntegrableOn (fun t ↦ ∑ k ∈ Finset.range N, hawkesKernelIter F k t) (Ici 0) ∧
    (∫ t in Ici 0, ∑ k ∈ Finset.range N, hawkesKernelIter F k t) =
      ∑ k ∈ Finset.range N, (∫ t in Ici 0, F t) ^ (k + 1) := by
  induction N with
  | zero => simp
  | succ m ihm =>
      have hm_i : IntegrableOn (hawkesKernelIter F m) (Ici 0) :=
        integrableOn_hawkesKernelIter_Ici hF hF₀ hFi m
      have hfn : (fun t ↦ ∑ k ∈ Finset.range (m + 1), hawkesKernelIter F k t) =
          fun t ↦ (∑ k ∈ Finset.range m, hawkesKernelIter F k t) + hawkesKernelIter F m t :=
        funext fun _ ↦ Finset.sum_range_succ _ m
      refine ⟨hfn ▸ ihm.1.add hm_i, ?_⟩
      rw [hfn, integral_add ihm.1 hm_i, ihm.2, setIntegral_Ici_hawkesKernelIter hF hF₀ hFi m,
        Finset.sum_range_succ]

private lemma ofReal_hawkesKernelIter_eq_halfLineConvPowENN {F : ℝ → ℝ} {B : ℝ}
    (hF : Measurable F) (hF₀ : ∀ t ≥ 0, 0 ≤ F t) (hFi : IntegrableOn F (Ici 0))
    (hFB : ∀ t ≥ 0, F t ≤ B) :
    ∀ (n : ℕ) {t : ℝ}, 0 ≤ t →
      ENNReal.ofReal (hawkesKernelIter F n t) =
        halfLineConvPowENN (fun y ↦ ENNReal.ofReal (F y)) n t
  | 0, t, ht => by
      rw [hawkesKernelIter_zero, halfLineConvPowENN_zero,
        indicator_of_mem (mem_Ici.mpr ht)]
  | n + 1, t, _ => by
      have hFn_i : IntegrableOn (hawkesKernelIter F n) (Ici 0) :=
        integrableOn_hawkesKernelIter_Ici hF hF₀ hFi n
      have hprod_i : IntegrableOn (fun s ↦ hawkesKernelIter F n s * F (t - s)) (Icc 0 t) :=
        (hFn_i.mono_set Icc_subset_Ici_self).mul_bdd
          (hF.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hF₀ (t - s) (sub_nonneg.mpr hs.2))]
            exact hFB (t - s) (sub_nonneg.mpr hs.2))
      rw [hawkesKernelIter_succ, halfLineConv_apply, halfLineConvPowENN_succ, halfLineConvENN_apply,
        ofReal_integral_eq_lintegral_ofReal hprod_i (ae_restrict_of_forall_mem measurableSet_Icc
          fun s hs ↦ mul_nonneg (hawkesKernelIter_nonneg hF₀ n hs.1)
            (hF₀ (t - s) (sub_nonneg.mpr hs.2)))]
      exact setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        rw [ENNReal.ofReal_mul (hawkesKernelIter_nonneg hF₀ n hs.1),
          ofReal_hawkesKernelIter_eq_halfLineConvPowENN hF hF₀ hFi hFB n hs.1]

private lemma hasSum_hawkesKernelIter_of_bdd {F : ℝ → ℝ} {B : ℝ} (hF : Measurable F)
    (hF₀ : ∀ t ≥ 0, 0 ≤ F t) (hFi : IntegrableOn F (Ici 0)) (hFlt : ∫ t in Ici 0, F t < 1)
    (hFB : ∀ t ≥ 0, F t ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n : ℕ ↦ hawkesKernelIter F n t) (halfLineResolvent F t) := by
  set r : ℝ := ∫ s in Ici 0, F s
  have hr₀ : 0 ≤ r := setIntegral_nonneg measurableSet_Ici hF₀
  have hsum : Summable (fun n : ℕ ↦ hawkesKernelIter F n t) :=
    Summable.of_nonneg_of_le (fun n ↦ hawkesKernelIter_nonneg hF₀ n ht)
      (fun n ↦ hawkesKernelIter_le_of_bdd hF hF₀ hFi hFB n ht)
      ((summable_geometric_of_lt_one hr₀ hFlt).mul_left B)
  have htsum_eq : halfLineResolvent F t = ∑' n : ℕ, hawkesKernelIter F n t := by
    rw [halfLineResolvent_apply,
      tsum_congr fun n ↦ (ofReal_hawkesKernelIter_eq_halfLineConvPowENN hF hF₀ hFi hFB n ht).symm,
      ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hawkesKernelIter_nonneg hF₀ n ht) hsum,
      ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ hawkesKernelIter_nonneg hF₀ n ht)]
  rw [htsum_eq]
  exact hsum.hasSum

private lemma halfLineResolvent_le_of_bdd {F : ℝ → ℝ} {B : ℝ} (hF : Measurable F)
    (hF₀ : ∀ t ≥ 0, 0 ≤ F t) (hFi : IntegrableOn F (Ici 0)) (hFlt : ∫ t in Ici 0, F t < 1)
    (hFB : ∀ t ≥ 0, F t ≤ B) (t : ℝ) :
    halfLineResolvent F t ≤ B / (1 - ∫ s in Ici 0, F s) := by
  set r : ℝ := ∫ s in Ici 0, F s
  have hr₀ : 0 ≤ r := setIntegral_nonneg measurableSet_Ici hF₀
  have hB₀ : 0 ≤ B := (hF₀ 0 le_rfl).trans (hFB 0 le_rfl)
  by_cases ht : t < 0
  · rw [halfLineResolvent_eq_zero_of_neg F ht]
    exact div_nonneg hB₀ (sub_nonneg.mpr hFlt.le)
  · have ht₀ : 0 ≤ t := not_lt.mp ht
    have h1 := hasSum_hawkesKernelIter_of_bdd hF hF₀ hFi hFlt hFB ht₀
    have h2 : HasSum (fun n : ℕ ↦ B * r ^ n) (B / (1 - r)) := by
      simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hr₀ hFlt).mul_left B
    exact hasSum_le (fun n ↦ hawkesKernelIter_le_of_bdd hF hF₀ hFi hFB n ht₀) h1 h2

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Q : Measure 𝒳} [IsProbabilityMeasure Q]
  {f : ℝ × 𝒳 → ℝ} (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
  (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
  (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
include hf hf₀ hFi hFlt

/-- For a bounded nonnegative subcritical marked Hawkes kernel, `hawkesResolvent Q f` solves the
Volterra resolvent equation $R(t) = F(t) + (R * F)(t)$ at every $t \ge 0$. -/
theorem isHalfLineVolterraResolvent_hawkesResolvent (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B) :
    IsHalfLineVolterraResolvent (hawkesMeanKernel Q f) (hawkesResolvent Q f) := by
  rcases hbdd with ⟨B, hB⟩
  rw [hawkesResolvent_def]
  exact isHalfLineVolterraResolvent_halfLineResolvent_of_bdd (measurable_hawkesMeanKernel hf)
    (fun t _ ↦ hawkesMeanKernel_nonneg Q hf₀ t) hFi hFlt
    ⟨max B 0, fun t _ ↦ hawkesMeanKernel_le_of_bdd hf hf₀ (le_max_right B 0)
      (fun s x ↦ (hB s x).trans (le_max_left B 0)) t⟩

/-- For a bounded nonnegative subcritical marked Hawkes kernel, `hawkesNegResolvent Q f` satisfies
the signed Volterra resolvent equation $r(t) = (F * r)(t) - F(t)$ for every $t \ge 0$. -/
theorem hawkesNegResolvent_eq (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    hawkesNegResolvent Q f t =
      halfLineConv (hawkesMeanKernel Q f) (hawkesNegResolvent Q f) t - hawkesMeanKernel Q f t := by
  have hres := isHalfLineVolterraResolvent_iff.mp
    (isHalfLineVolterraResolvent_hawkesResolvent hf hf₀ hFi hFlt hbdd) t ht
  have hneg : hawkesNegResolvent Q f = fun s ↦ (-1 : ℝ) * hawkesResolvent Q f s :=
    funext fun s ↦ by simp
  rw [hawkesNegResolvent_apply, hneg, halfLineConv_mul_const,
    halfLineConv_comm (hawkesMeanKernel Q f) (hawkesResolvent Q f), hres]
  ring

/-- Global uniform bound $R(t) \le B / (1 - \|F\|_{L^1})$ for all $t \in \mathbb{R}$ when $f$ is
nonnegative and bounded above by $B$. -/
theorem hawkesResolvent_le_of_bdd {B : ℝ} (hB : ∀ t x, f (t, x) ≤ B) (t : ℝ) :
    hawkesResolvent Q f t ≤ B / (1 - ∫ s in Ici 0, hawkesMeanKernel Q f s) := by
  have hne : (univ : Set 𝒳).Nonempty :=
    nonempty_of_measure_ne_zero (by rw [measure_univ (μ := Q)]; exact one_ne_zero)
  rcases hne with ⟨x₀, -⟩
  have hB₀ : 0 ≤ B := (hf₀ 0 x₀).trans (hB 0 x₀)
  rw [hawkesResolvent_eq_halfLineResolvent]
  exact halfLineResolvent_le_of_bdd (measurable_hawkesMeanKernel hf)
    (fun s _ ↦ hawkesMeanKernel_nonneg Q hf₀ s) hFi hFlt
    (fun s _ ↦ hawkesMeanKernel_le_of_bdd hf hf₀ hB₀ hB s) t

/-- Pointwise summability and Neumann-series evaluation
$\sum_{n = 0}^\infty F_{n + 1}(t) = R(t)$ for all $t \in \mathbb{R}$. -/
theorem hasSum_hawkesKernelIter (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B) (t : ℝ) :
    HasSum (fun n : ℕ ↦ hawkesKernelIter (hawkesMeanKernel Q f) n t) (hawkesResolvent Q f t) := by
  by_cases ht : t < 0
  · simp [ht, hawkesKernelIter_eq_zero_of_neg (fun _ hs ↦ hawkesMeanKernel_of_neg Q f hs) _ ht,
      hasSum_zero]
  · rcases hbdd with ⟨B, hB⟩
    rw [hawkesResolvent_eq_halfLineResolvent]
    exact hasSum_hawkesKernelIter_of_bdd (measurable_hawkesMeanKernel hf)
      (fun s _ ↦ hawkesMeanKernel_nonneg Q hf₀ s) hFi hFlt
      (fun s _ ↦ hawkesMeanKernel_le_of_bdd hf hf₀ (le_max_right B 0)
        (fun u x ↦ (hB u x).trans (le_max_left B 0)) s) (not_lt.mp ht)

/-- Pointwise Neumann-series identity $R(t) = \sum_{n = 0}^\infty F_{n + 1}(t)$. -/
theorem hawkesResolvent_eq_tsum_hawkesKernelIter (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B) (t : ℝ) :
    hawkesResolvent Q f t = ∑' n : ℕ, hawkesKernelIter (hawkesMeanKernel Q f) n t :=
  (hasSum_hawkesKernelIter hf hf₀ hFi hFlt hbdd t).tsum_eq.symm

/-- Exact $L^1([0, \infty))$ tail error between `hawkesResolvent Q f` and the $N$-term partial sum
of `hawkesKernelIter (hawkesMeanKernel Q f)`. -/
theorem setIntegral_Ici_abs_hawkesResolvent_sub_sum (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B) (N : ℕ) :
    ∫ t in Ici 0,
        |hawkesResolvent Q f t -
          ∑ k ∈ Finset.range N, hawkesKernelIter (hawkesMeanKernel Q f) k t| =
      (∫ t in Ici 0, hawkesMeanKernel Q f t) ^ (N + 1) /
        (1 - ∫ t in Ici 0, hawkesMeanKernel Q f t) := by
  let F := hawkesMeanKernel Q f
  set r : ℝ := ∫ t in Ici 0, F t
  have hgeom : ∀ k : ℕ, (1 - r) * ∑ j ∈ Finset.range k, r ^ (j + 1) = r - r ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ m ihm => rw [Finset.sum_range_succ, mul_add, ihm]; ring
  have hF : Measurable F := measurable_hawkesMeanKernel hf
  have hF₀ : ∀ t ≥ 0, 0 ≤ F t := fun t _ ↦ hawkesMeanKernel_nonneg Q hf₀ t
  have hRi : IntegrableOn (hawkesResolvent Q f) (Ici 0) :=
    integrableOn_hawkesResolvent_Ici hf hf₀ hFi hFlt
  obtain ⟨hsum_i, hsum_val⟩ := integrableOn_sum_hawkesKernelIter hF hF₀ hFi N
  have hle : ∀ t ≥ 0, ∑ k ∈ Finset.range N, hawkesKernelIter F k t ≤ hawkesResolvent Q f t :=
    fun t ht ↦ sum_le_hasSum (Finset.range N) (fun k _ ↦ hawkesKernelIter_nonneg hF₀ k ht)
      (hasSum_hawkesKernelIter hf hf₀ hFi hFlt hbdd t)
  rw [setIntegral_congr_fun measurableSet_Ici fun t ht ↦
      abs_of_nonneg (sub_nonneg.mpr (hle t ht)),
    integral_sub hRi hsum_i, hsum_val, setIntegral_Ici_hawkesResolvent hf hf₀ hFi hFlt]
  have hne : 1 - r ≠ 0 := (sub_pos.mpr hFlt).ne'
  have hgeomN := hgeom N
  apply (mul_right_inj' hne).mp
  calc
    (1 - r) * (r / (1 - r) - ∑ k ∈ Finset.range N, r ^ (k + 1))
        = (1 - r) * (r / (1 - r)) - (1 - r) * ∑ k ∈ Finset.range N, r ^ (k + 1) := mul_sub _ _ _
    _ = r - (r - r ^ (N + 1)) := by rw [mul_div_cancel₀ r hne, hgeomN]
    _ = (1 - r) * (r ^ (N + 1) / (1 - r)) := by rw [mul_div_cancel₀ _ hne]; ring

/-- $L^1([0, \infty))$ convergence of the Neumann-series partial sums of `hawkesKernelIter` to
`hawkesResolvent Q f` as $N \to \infty$. -/
theorem tendsto_setIntegral_Ici_abs_hawkesResolvent_sub_sum (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B) :
    Tendsto (fun N : ℕ ↦ ∫ t in Ici 0,
        |hawkesResolvent Q f t -
          ∑ k ∈ Finset.range N, hawkesKernelIter (hawkesMeanKernel Q f) k t|)
      atTop (𝓝 0) := by
  simp_rw [setIntegral_Ici_abs_hawkesResolvent_sub_sum hf hf₀ hFi hFlt hbdd, pow_succ]
  set r : ℝ := ∫ t in Ici 0, hawkesMeanKernel Q f t
  have hr₀ : 0 ≤ r := setIntegral_nonneg measurableSet_Ici
    fun t _ ↦ hawkesMeanKernel_nonneg Q hf₀ t
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hFlt).mul_const r).div_const (1 - r)

end SubcriticalHawkesProb

/-! ### 2. Causal Convolution Associativity, Renewal Solution Formulas, and $L^2$ Bounds -/

section VolterraRenewal

private lemma integrableOn_mul_sub_of_bdd_left {K u : ℝ → ℝ} {T t B : ℝ} (hK : Measurable K)
    (hKB : ∀ s ∈ Icc 0 T, |K s| ≤ B) (hu : IntegrableOn u (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun y ↦ K y * u (t - y)) (Icc 0 t) :=
  (integrableOn_Icc_comp_sub_left (hu.mono_set (Icc_subset_Icc_right ht.2))).bdd_mul
    hK.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ by
      rw [Real.norm_eq_abs]
      exact hKB y ⟨hy.1, hy.2.trans ht.2⟩)

/-- If $K$ is measurable and bounded on $[0, T]$ and $u \in L^1([0, T])$, then `halfLineConv K u`
is integrable on $[0, T]$. -/
theorem integrableOn_halfLineConv_Icc_of_bdd_left {K u : ℝ → ℝ} {T B : ℝ} (hK : Measurable K)
    (hKB : ∀ s ∈ Icc 0 T, |K s| ≤ B) (hu : IntegrableOn u (Icc 0 T)) :
    IntegrableOn (halfLineConv K u) (Icc 0 T) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T}
  have hS : MeasurableSet S := (measurableSet_le measurable_const measurable_snd).inter
    ((measurableSet_le measurable_snd measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const))
  let H : ℝ × ℝ → ℝ := S.indicator fun p ↦ K (p.1 - p.2) * u p.2
  have hdom : Integrable (fun p : ℝ × ℝ ↦ max B 0 * ‖u p.2‖) (μ.prod μ) :=
    (integrable_const (max B 0)).mul_prod hu.norm
  have hH_asm : AEStronglyMeasurable H (μ.prod μ) :=
    ((hK.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
      hu.aestronglyMeasurable.comp_snd).indicator hS
  have hH_int : Integrable H (μ.prod μ) :=
    hdom.mono' hH_asm (Eventually.of_forall fun p ↦ by
      by_cases hp : p ∈ S
      · have hsub : p.1 - p.2 ∈ Icc 0 T :=
          ⟨sub_nonneg.mpr hp.2.1, (sub_le_self p.1 hp.1).trans hp.2.2⟩
        simp only [H, indicator_of_mem hp, norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hKB _ hsub).trans (le_max_left B 0)) (abs_nonneg _)
      · simp only [H, indicator_of_notMem hp, norm_zero]
        exact mul_nonneg (le_max_right B 0) (norm_nonneg _))
  refine IntegrableOn.congr_fun hH_int.integral_prod_left (fun t ht ↦ ?_) measurableSet_Icc
  change ∫ r in Icc 0 T, H (t, r) = halfLineConv K u t
  rw [halfLineConv_comm, halfLineConv_apply, ← integral_indicator measurableSet_Icc,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  by_cases hrt : r ∈ Icc 0 t
  · have hrT : r ∈ Icc 0 T := ⟨hrt.1, hrt.2.trans ht.2⟩
    have hm : (t, r) ∈ S := ⟨hrt.1, hrt.2, ht.2⟩
    simp [H, indicator_of_mem hrt, indicator_of_mem hrT, indicator_of_mem hm, mul_comm]
  · by_cases hrT : r ∈ Icc 0 T
    · have hm : (t, r) ∉ S := fun h ↦ hrt ⟨h.1, h.2.1⟩
      simp [H, indicator_of_notMem hrt, indicator_of_mem hrT, indicator_of_notMem hm]
    · simp [indicator_of_notMem hrt, indicator_of_notMem hrT]

/-- Pointwise associativity of causal half-line convolution on $[0, T]$ when $K_1, K_2$ are
measurable and bounded on $[0, T]$ and $u$ is integrable on $[0, T]$. -/
theorem halfLineConv_assoc {K₁ K₂ u : ℝ → ℝ} {T : ℝ} (hK₁ : Measurable K₁)
    (hK₁B : ∃ B₁, ∀ s ∈ Icc 0 T, |K₁ s| ≤ B₁) (hK₂ : Measurable K₂)
    (hK₂B : ∃ B₂, ∀ s ∈ Icc 0 T, |K₂ s| ≤ B₂) (hu : IntegrableOn u (Icc 0 T))
    {t : ℝ} (ht : t ≤ T) :
    halfLineConv (halfLineConv K₁ K₂) u t = halfLineConv K₁ (halfLineConv K₂ u) t := by
  by_cases ht₀ : t ≤ 0
  · rw [halfLineConv_eq_zero_of_nonpos ht₀, halfLineConv_eq_zero_of_nonpos ht₀]
  rcases hK₁B with ⟨B₁, hB₁⟩
  rcases hK₂B with ⟨B₂, hB₂⟩
  let μ : Measure ℝ := volume.restrict (Icc 0 t)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ t}
  have hS : MeasurableSet S := (measurableSet_le measurable_const measurable_snd).inter
    ((measurableSet_le measurable_snd measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const))
  let H : ℝ × ℝ → ℝ := S.indicator fun p ↦ K₁ (t - p.1) * K₂ (p.1 - p.2) * u p.2
  have hu_t : IntegrableOn u (Icc 0 t) := hu.mono_set (Icc_subset_Icc_right ht)
  have hdom : Integrable (fun p : ℝ × ℝ ↦ (max B₁ 0 * max B₂ 0) * ‖u p.2‖) (μ.prod μ) :=
    (integrable_const (max B₁ 0 * max B₂ 0)).mul_prod hu_t.norm
  have hH_asm : AEStronglyMeasurable H (μ.prod μ) :=
    (((hK₁.comp (measurable_const.sub measurable_fst)).mul
      (hK₂.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable.mul
        hu_t.aestronglyMeasurable.comp_snd).indicator hS
  have hH_int : Integrable H (μ.prod μ) :=
    hdom.mono' hH_asm (Eventually.of_forall fun p ↦ by
      by_cases hp : p ∈ S
      · have hs1 : t - p.1 ∈ Icc 0 T :=
          ⟨sub_nonneg.mpr hp.2.2, (sub_le_self t (hp.1.trans hp.2.1)).trans ht⟩
        have hs2 : p.1 - p.2 ∈ Icc 0 T :=
          ⟨sub_nonneg.mpr hp.2.1, (sub_le_self p.1 hp.1).trans (hp.2.2.trans ht)⟩
        simp only [H, indicator_of_mem hp, norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul ((hB₁ _ hs1).trans (le_max_left B₁ 0))
            ((hB₂ _ hs2).trans (le_max_left B₂ 0)) (abs_nonneg _) (le_max_right B₁ 0))
          (abs_nonneg _)
      · simp only [H, indicator_of_notMem hp, norm_zero]
        exact mul_nonneg (mul_nonneg (le_max_right B₁ 0) (le_max_right B₂ 0)) (norm_nonneg _))
  have hRHS : ∫ s, (∫ r, H (s, r) ∂μ) ∂μ = halfLineConv K₁ (halfLineConv K₂ u) t := by
    rw [halfLineConv_comm K₁ (halfLineConv K₂ u) t, halfLineConv_apply]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    have hinner : ∫ r in Icc 0 t, H (s, r) = K₁ (t - s) * halfLineConv K₂ u s := by
      rw [halfLineConv_comm K₂ u s, halfLineConv_apply, ← integral_const_mul,
        ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
      by_cases hrs : r ∈ Icc 0 s
      · have hrt : r ∈ Icc 0 t := ⟨hrs.1, hrs.2.trans hs.2⟩
        have hm : (s, r) ∈ S := ⟨hrs.1, hrs.2, hs.2⟩
        simp [H, indicator_of_mem hrs, indicator_of_mem hrt, indicator_of_mem hm,
          mul_assoc, mul_comm (u r)]
      · by_cases hrt : r ∈ Icc 0 t
        · have hm : (s, r) ∉ S := fun h ↦ hrs ⟨h.1, h.2.1⟩
          simp [H, indicator_of_notMem hrs, indicator_of_mem hrt, indicator_of_notMem hm]
        · simp [indicator_of_notMem hrs, indicator_of_notMem hrt]
    change ∫ r in Icc 0 t, H (s, r) = _
    rw [hinner, mul_comm]
  have hLHS : ∫ r, (∫ s, H (s, r) ∂μ) ∂μ = halfLineConv (halfLineConv K₁ K₂) u t := by
    rw [halfLineConv_comm (halfLineConv K₁ K₂) u t, halfLineConv_apply]
    refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
    change ∫ s in Icc 0 t, H (s, r) = u r * halfLineConv K₁ K₂ (t - r)
    rw [← integral_indicator measurableSet_Icc,
      ← integral_add_left_eq_self (fun s ↦ (Icc 0 t).indicator (fun s ↦ H (s, r)) s) r,
      halfLineConv_comm K₁ K₂ (t - r), halfLineConv_apply, ← integral_const_mul,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    by_cases hw : w ∈ Icc 0 (t - r)
    · have h1 : r + w ∈ Icc 0 t := ⟨add_nonneg hr.1 hw.1, by linarith [hw.2]⟩
      have hm : (r + w, r) ∈ S := ⟨hr.1, le_add_of_nonneg_right hw.1, h1.2⟩
      simp [H, indicator_of_mem hw, indicator_of_mem h1, indicator_of_mem hm,
        sub_add_eq_sub_sub, mul_left_comm, mul_comm]
    · by_cases h1 : r + w ∈ Icc 0 t
      · have hm : (r + w, r) ∉ S := fun h ↦ hw ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
        simp [H, indicator_of_notMem hw, indicator_of_mem h1, indicator_of_notMem hm]
      · simp [indicator_of_notMem hw, indicator_of_notMem h1]
  rw [← hLHS, ← hRHS]
  exact (integral_integral_swap (f := fun s r ↦ H (s, r)) hH_int).symm

section SubcriticalRenewal

variable {F : ℝ → ℝ} (hF : Measurable F) (hF₀ : ∀ t ≥ 0, 0 ≤ F t)
  (hbdd : ∃ B, ∀ t ≥ 0, F t ≤ B) (hFi : IntegrableOn F (Ici 0))
  (hFlt : ∫ t in Ici 0, F t < 1)
include hF hF₀ hbdd hFi hFlt

/-- Convolution identity $(F * u)(t) = (R * g)(t)$ on $[0, T]$ for any locally integrable solution
$u = g + F * u$ of a subcritical bounded nonnegative Volterra equation. -/
theorem halfLineConv_eq_halfLineConv_resolvent_of_volterra {u g : ℝ → ℝ} {T : ℝ}
    (hu : IntegrableOn u (Icc 0 T)) (hg : IntegrableOn g (Icc 0 T))
    (hvolt : ∀ t ∈ Icc 0 T, u t = g t + halfLineConv F u t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    halfLineConv F u t = halfLineConv (halfLineResolvent F) g t := by
  rcases hbdd with ⟨B, hB⟩
  let R := halfLineResolvent F
  have hR : Measurable R := measurable_halfLineResolvent hF
  set MB : ℝ := max B 0 / (1 - ∫ s in Ici 0, F s)
  have hFB_abs : ∀ s ∈ Icc 0 T, |F s| ≤ max B 0 := fun s hs ↦ by
    rw [abs_of_nonneg (hF₀ s hs.1)]
    exact (hB s hs.1).trans (le_max_left B 0)
  have hRB_abs : ∀ s ∈ Icc 0 T, |R s| ≤ MB := fun s _ ↦ by
    rw [abs_of_nonneg (halfLineResolvent_nonneg F s)]
    exact halfLineResolvent_le_of_bdd hF hF₀ hFi hFlt
      (fun y hy ↦ (hB y hy).trans (le_max_left B 0)) s
  have hFu_i : IntegrableOn (halfLineConv F u) (Icc 0 T) :=
    integrableOn_halfLineConv_Icc_of_bdd_left hF hFB_abs hu
  have hres : IsHalfLineVolterraResolvent F R :=
    isHalfLineVolterraResolvent_halfLineResolvent_of_bdd hF hF₀ hFi hFlt ⟨B, hB⟩
  have h1 : halfLineConv R u t = halfLineConv R g t + halfLineConv R (halfLineConv F u) t := by
    rw [halfLineConv_apply, halfLineConv_apply, halfLineConv_apply,
      setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
        rw [hvolt (t - y) ⟨sub_nonneg.mpr hy.2, (sub_le_self t hy.1).trans ht.2⟩, mul_add]]
    exact integral_add (integrableOn_mul_sub_of_bdd_left hR hRB_abs hg ht)
      (integrableOn_mul_sub_of_bdd_left hR hRB_abs hFu_i ht)
  have h2 : halfLineConv R (halfLineConv F u) t = halfLineConv (halfLineConv R F) u t :=
    (halfLineConv_assoc hR ⟨MB, hRB_abs⟩ hF ⟨max B 0, hFB_abs⟩ hu ht.2).symm
  have h3 : halfLineConv (halfLineConv R F) u t = halfLineConv R u t - halfLineConv F u t := by
    rw [halfLineConv_apply, halfLineConv_apply, halfLineConv_apply,
      setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
        have hy_eq : halfLineConv R F y = R y - F y := by
          linarith [isHalfLineVolterraResolvent_iff.mp hres y hy.1]
        rw [hy_eq, sub_mul]]
    exact integral_sub (integrableOn_mul_sub_of_bdd_left hR hRB_abs hu ht)
      (integrableOn_mul_sub_of_bdd_left hF hFB_abs hu ht)
  linarith [h1, h2, h3]

/-- Unique renewal solution formula on $[0, T]$ for a subcritical bounded nonnegative Volterra
kernel: if $u, g \in L^1([0, T])$ satisfy $u(t) = g(t) + (F * u)(t)$ on $[0, T]$, then
$u(t) = g(t) + (R * g)(t)$ on $[0, T]$, where $R = \mathrm{halfLineResolvent}(F)$. -/
theorem eq_add_halfLineConv_resolvent_of_volterra {u g : ℝ → ℝ} {T : ℝ}
    (hu : IntegrableOn u (Icc 0 T)) (hg : IntegrableOn g (Icc 0 T))
    (hvolt : ∀ t ∈ Icc 0 T, u t = g t + halfLineConv F u t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    u t = g t + halfLineConv (halfLineResolvent F) g t := by
  rw [hvolt t ht,
    halfLineConv_eq_halfLineConv_resolvent_of_volterra hF hF₀ hbdd hFi hFlt hu hg hvolt ht]

/-- Pointwise uniqueness on $[0, T]$ of $L^1([0, T])$ solutions to $u = g + F * u$ for a
subcritical bounded nonnegative Volterra kernel $F$. -/
theorem eqOn_of_volterra {u₁ u₂ g : ℝ → ℝ} {T : ℝ}
    (hu₁ : IntegrableOn u₁ (Icc 0 T)) (hu₂ : IntegrableOn u₂ (Icc 0 T))
    (hg : IntegrableOn g (Icc 0 T))
    (hv₁ : ∀ t ∈ Icc 0 T, u₁ t = g t + halfLineConv F u₁ t)
    (hv₂ : ∀ t ∈ Icc 0 T, u₂ t = g t + halfLineConv F u₂ t) :
    EqOn u₁ u₂ (Icc 0 T) := fun t ht ↦ by
  rw [eq_add_halfLineConv_resolvent_of_volterra hF hF₀ hbdd hFi hFlt hu₁ hg hv₁ ht,
    eq_add_halfLineConv_resolvent_of_volterra hF hF₀ hbdd hFi hFlt hu₂ hg hv₂ ht]

/-- Explicit renewal formula for constant forcing $g(t) = m$: if $u(t) = m + (F * u)(t)$ on
$[0, T]$, then $u(t) = m\,(1 + \int_{[0, t]} R(t - s)\,ds)$ for every $t \in [0, T]$. -/
theorem eq_mul_one_add_setIntegral_of_const_volterra {u : ℝ → ℝ} {m T : ℝ}
    (hu : IntegrableOn u (Icc 0 T))
    (hvolt : ∀ t ∈ Icc 0 T, u t = m + halfLineConv F u t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    u t = m * (1 + ∫ s in Icc 0 t, halfLineResolvent F (t - s)) := by
  have hsol := eq_add_halfLineConv_resolvent_of_volterra hF hF₀ hbdd hFi hFlt hu
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) hvolt ht
  rw [hsol, halfLineConv_comm, halfLineConv_apply, integral_const_mul]
  ring

/-- Unreflected renewal formula for constant forcing $g(t) = m$: if $u(t) = m + (F * u)(t)$ on
$[0, T]$, then $u(t) = m\,(1 + \int_{[0, t]} R(s)\,ds)$ for every $t \in [0, T]$. -/
theorem eq_mul_one_add_setIntegral_self_of_const_volterra {u : ℝ → ℝ} {m T : ℝ}
    (hu : IntegrableOn u (Icc 0 T))
    (hvolt : ∀ t ∈ Icc 0 T, u t = m + halfLineConv F u t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    u t = m * (1 + ∫ s in Icc 0 t, halfLineResolvent F s) := by
  rw [eq_mul_one_add_setIntegral_of_const_volterra hF hF₀ hbdd hFi hFlt hu hvolt ht,
    setIntegral_Icc_reflect_self]

/-- Global uniform upper bound $u(t) \le m\,(1 + \int_{[0, \infty)} R(s)\,ds)$ for constant
nonnegative forcing $m \ge 0$. -/
theorem le_mul_one_add_setIntegral_Ici_of_const_volterra {u : ℝ → ℝ} {m T : ℝ} (hm : 0 ≤ m)
    (hu : IntegrableOn u (Icc 0 T))
    (hvolt : ∀ t ∈ Icc 0 T, u t = m + halfLineConv F u t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    u t ≤ m * (1 + ∫ s in Ici 0, halfLineResolvent F s) := by
  rw [eq_mul_one_add_setIntegral_self_of_const_volterra hF hF₀ hbdd hFi hFlt hu hvolt ht]
  have hmono : ∫ s in Icc 0 t, halfLineResolvent F s ≤ ∫ s in Ici 0, halfLineResolvent F s :=
    setIntegral_mono_set (integrableOn_halfLineResolvent_Ici hF hF₀ hFi hFlt)
      (ae_restrict_of_forall_mem measurableSet_Ici fun s _ ↦ halfLineResolvent_nonneg F s)
      (Eventually.of_forall Icc_subset_Ici_self)
  exact mul_le_mul_of_nonneg_left (by linarith) hm

/-- Explicit renewal formula for linear forcing $g(t) = c\,t$: if $u(t) = c\,t + (F * u)(t)$ on
$[0, T]$, then $u(t) = c\,t + c \int_{[0, t]} s\,R(t - s)\,ds$ for every $t \in [0, T]$. -/
theorem eq_mul_add_mul_setIntegral_of_linear_volterra {u : ℝ → ℝ} {c T : ℝ}
    (hu : IntegrableOn u (Icc 0 T))
    (hvolt : ∀ t ∈ Icc 0 T, u t = c * t + halfLineConv F u t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    u t = c * t + c * ∫ s in Icc 0 t, s * halfLineResolvent F (t - s) := by
  have hg : IntegrableOn (fun s ↦ c * s) (Icc 0 T) :=
    (continuous_const.mul continuous_id).integrableOn_Icc
  rw [eq_add_halfLineConv_resolvent_of_volterra hF hF₀ hbdd hFi hFlt hu hg hvolt ht,
    halfLineConv_comm, halfLineConv_const_mul, halfLineConv_apply]

end SubcriticalRenewal

/-- Double-integral identity $\int_0^t (\int_0^s R(s - r)\,dr)\,ds = \int_0^t s\,R(t - s)\,ds$
for any function $R$ integrable on $[0, t]$. -/
theorem setIntegral_Icc_setIntegral_Icc_sub_eq {R : ℝ → ℝ} {t : ℝ}
    (hRi : IntegrableOn R (Icc 0 t)) :
    ∫ s in Icc 0 t, (∫ r in Icc 0 s, R (s - r)) = ∫ s in Icc 0 t, s * R (t - s) := by
  have h1_bdd : ∃ B : ℝ, ∀ s ∈ Icc 0 t, |(1 : ℝ)| ≤ B := ⟨1, fun _ _ ↦ by norm_num⟩
  have hLHS : ∫ s in Icc 0 t, (∫ r in Icc 0 s, R (s - r)) =
      halfLineConv (fun _ ↦ 1) (halfLineConv (fun _ ↦ 1) R) t := by
    rw [halfLineConv_comm (fun _ ↦ 1) (halfLineConv (fun _ ↦ 1) R) t, halfLineConv_apply]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    rw [mul_one, halfLineConv_apply]
    exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ (one_mul _).symm
  rw [hLHS, ← halfLineConv_assoc measurable_const h1_bdd measurable_const h1_bdd hRi le_rfl,
    halfLineConv_apply]
  refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
  have hconv1 : halfLineConv (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) s = s := by
    rw [halfLineConv_apply, setIntegral_congr_fun measurableSet_Icc (g := fun _ ↦ (1 : ℝ))
      (fun _ _ ↦ mul_one 1), setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hs.1]
  rw [hconv1]

private lemma aestronglyMeasurable_Icc_comp_sub_left {g : ℝ → ℝ} {t : ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Icc 0 t))) :
    AEStronglyMeasurable (fun s ↦ g (t - s)) (volume.restrict (Icc 0 t)) := by
  have hi : AEStronglyMeasurable (fun s ↦ (Icc 0 t).indicator g (t - s)) volume := by
    have hm : AEStronglyMeasurable ((Icc 0 t).indicator g) volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr hg
    exact hm.comp_quasiMeasurePreserving
      ((Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving)
  refine (aestronglyMeasurable_indicator_iff measurableSet_Icc).mp
    (hi.congr (Eventually.of_forall fun s ↦ ?_))
  by_cases hs : s ∈ Icc 0 t
  · have hts : t - s ∈ Icc 0 t := ⟨sub_nonneg.mpr hs.2, sub_le_self t hs.1⟩
    simp [indicator_of_mem hs, indicator_of_mem hts]
  · have hts : t - s ∉ Icc 0 t := fun h ↦ hs ⟨by linarith [h.2], by linarith [h.1]⟩
    simp [indicator_of_notMem hs, indicator_of_notMem hts]

/-- Uniform supremum bound $|u(t)| \le (1 + \int_0^\infty R)\,M$ for $u(t) = J(t) + (R * J)(t)$
when $R \ge 0$ is integrable on $[0, \infty)$, $J$ is strongly measurable on $[0, t]$, and
$|J| \le M$ on $[0, t]$. -/
theorem abs_add_halfLineConv_le {R J : ℝ → ℝ} {t M : ℝ} (ht : 0 ≤ t)
    (hR₀ : ∀ s ≥ 0, 0 ≤ R s) (hRi : IntegrableOn R (Ici 0)) (hM : 0 ≤ M)
    (hJm : AEStronglyMeasurable J (volume.restrict (Icc 0 t)))
    (hJ : ∀ s ∈ Icc 0 t, |J s| ≤ M) :
    |J t + halfLineConv R J t| ≤ (1 + ∫ s in Ici 0, R s) * M := by
  have hJt : |J t| ≤ M := hJ t ⟨ht, le_rfl⟩
  have hconv_le : |halfLineConv R J t| ≤ (∫ s in Ici 0, R s) * M := by
    rw [halfLineConv_apply]
    have hR_t : IntegrableOn R (Icc 0 t) := hRi.mono_set Icc_subset_Ici_self
    have hJ_sub : AEStronglyMeasurable (fun y ↦ J (t - y)) (volume.restrict (Icc 0 t)) :=
      aestronglyMeasurable_Icc_comp_sub_left hJm
    have hi : IntegrableOn (fun y ↦ R y * J (t - y)) (Icc 0 t) :=
      (hR_t.mul_const M).mono' (hR_t.aestronglyMeasurable.mul hJ_sub)
        ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hR₀ y hy.1)]
          exact mul_le_mul_of_nonneg_left
            (hJ (t - y) ⟨sub_nonneg.mpr hy.2, sub_le_self t hy.1⟩) (hR₀ y hy.1))
    calc
      |∫ y in Icc 0 t, R y * J (t - y)|
          ≤ ∫ y in Icc 0 t, |R y * J (t - y)| := abs_integral_le_integral_abs
      _ ≤ ∫ y in Icc 0 t, R y * M :=
            setIntegral_mono_on hi.norm (hR_t.mul_const M) measurableSet_Icc fun y hy ↦ by
              rw [abs_mul, abs_of_nonneg (hR₀ y hy.1)]
              exact mul_le_mul_of_nonneg_left
                (hJ (t - y) ⟨sub_nonneg.mpr hy.2, sub_le_self t hy.1⟩) (hR₀ y hy.1)
      _ = (∫ y in Icc 0 t, R y) * M := integral_mul_const M R
      _ ≤ (∫ s in Ici 0, R s) * M :=
            mul_le_mul_of_nonneg_right
              (setIntegral_mono_set hRi (ae_restrict_of_forall_mem measurableSet_Ici hR₀)
                (Eventually.of_forall Icc_subset_Ici_self)) hM
  calc
    |J t + halfLineConv R J t| ≤ |J t| + |halfLineConv R J t| := abs_add_le _ _
    _ ≤ M + (∫ s in Ici 0, R s) * M := add_le_add hJt hconv_le
    _ = (1 + ∫ s in Ici 0, R s) * M := by ring

/-- Cauchy–Schwarz renewal $L^2$ inequality: if $u(T) = J(T) + (R * J)(T)$ with $R \ge 0$
integrable on $[0, \infty)$, $J$ strongly measurable on $[0, T]$, and
$s \mapsto R(T - s)\,J(s)^2$ integrable on $[0, T]$, then
$u(T)^2 \le 2\,J(T)^2 + 2\,\|R\|_{L^1([0, \infty))} \int_{[0, T]} R(T - s)\,J(s)^2\,ds$. -/
theorem sq_add_halfLineConv_le {R u J : ℝ → ℝ} {T : ℝ}
    (hR₀ : ∀ s ≥ 0, 0 ≤ R s) (hRi : IntegrableOn R (Ici 0))
    (hJm : AEStronglyMeasurable J (volume.restrict (Icc 0 T)))
    (hRJ2 : IntegrableOn (fun s ↦ R (T - s) * (J s) ^ 2) (Icc 0 T))
    (hu : u T = J T + halfLineConv R J T) :
    (u T) ^ 2 ≤
      2 * (J T) ^ 2 + 2 * (∫ s in Ici 0, R s) * ∫ s in Icc 0 T, R (T - s) * (J s) ^ 2 := by
  have hsq2 : (u T) ^ 2 ≤ 2 * (J T) ^ 2 + 2 * (halfLineConv R J T) ^ 2 := by
    rw [hu]; nlinarith [sq_nonneg (J T - halfLineConv R J T)]
  suffices hcs : (halfLineConv R J T) ^ 2 ≤
      (∫ s in Ici 0, R s) * ∫ s in Icc 0 T, R (T - s) * (J s) ^ 2 by
    linarith [hsq2, hcs]
  rw [halfLineConv_comm, halfLineConv_apply]
  set C : ℝ := ∫ s in Icc 0 T, R (T - s) * (J s) ^ 2
  have hC₀ : 0 ≤ C := setIntegral_nonneg measurableSet_Icc fun s hs ↦
    mul_nonneg (hR₀ (T - s) (sub_nonneg.mpr hs.2)) (sq_nonneg (J s))
  have hR_sub : IntegrableOn (fun s ↦ R (T - s)) (Icc 0 T) :=
    integrableOn_Icc_comp_sub_left (hRi.mono_set Icc_subset_Ici_self)
  have hRJ1 : IntegrableOn (fun s ↦ J s * R (T - s)) (Icc 0 T) := by
    refine ((hR_sub.add hRJ2).const_mul (1 / 2 : ℝ)).mono'
      (hJm.mul hR_sub.aestronglyMeasurable) ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
    have hRnn : 0 ≤ R (T - s) := hR₀ (T - s) (sub_nonneg.mpr hs.2)
    have h2 : 2 * |J s| ≤ 1 + (J s) ^ 2 := by nlinarith [sq_nonneg (|J s| - 1), sq_abs (J s)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hRnn]
    dsimp only [Pi.add_apply]
    nlinarith
  set A : ℝ := ∫ s in Icc 0 T, R (T - s)
  set B : ℝ := ∫ s in Icc 0 T, J s * R (T - s)
  have hA₀ : 0 ≤ A := setIntegral_nonneg measurableSet_Icc fun s hs ↦
    hR₀ (T - s) (sub_nonneg.mpr hs.2)
  have hA_le : A ≤ ∫ s in Ici 0, R s := by
    dsimp only [A]
    rw [setIntegral_Icc_reflect_self]
    exact setIntegral_mono_set hRi (ae_restrict_of_forall_mem measurableSet_Ici hR₀)
      (Eventually.of_forall Icc_subset_Ici_self)
  have hB_sq : B ^ 2 ≤ A * C := by
    rcases hA₀.eq_or_lt with hA_eq | hA_pos
    · have hae_zero : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), R (T - s) = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦
            hR₀ (T - s) (sub_nonneg.mpr hs.2)) hR_sub).mp hA_eq.symm
      have hB_zero : B = 0 := by
        dsimp only [B]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae_zero] with s hs
        simp [hs]
      rw [hB_zero, ← hA_eq]
      norm_num
    · let f1 : ℝ → ℝ := fun s ↦ A ^ 2 * (R (T - s) * (J s) ^ 2)
      let f2 : ℝ → ℝ := fun s ↦ (2 * A * B) * (J s * R (T - s))
      let f3 : ℝ → ℝ := fun s ↦ B ^ 2 * R (T - s)
      have hf1 : IntegrableOn f1 (Icc 0 T) := hRJ2.const_mul (A ^ 2)
      have hf2 : IntegrableOn f2 (Icc 0 T) := hRJ1.const_mul (2 * A * B)
      have hf3 : IntegrableOn f3 (Icc 0 T) := hR_sub.const_mul (B ^ 2)
      have hq_nn : 0 ≤ ∫ s in Icc 0 T, ((f1 - f2) s + f3 s) := by
        refine setIntegral_nonneg measurableSet_Icc fun s hs ↦ ?_
        have heq : (f1 - f2) s + f3 s = R (T - s) * (A * J s - B) ^ 2 := by
          dsimp only [f1, f2, f3, Pi.sub_apply]; ring
        rw [heq]
        exact mul_nonneg (hR₀ (T - s) (sub_nonneg.mpr hs.2)) (sq_nonneg _)
      rw [integral_add (hf1.sub hf2) hf3] at hq_nn
      dsimp only [Pi.sub_apply] at hq_nn
      rw [integral_sub hf1 hf2] at hq_nn
      dsimp only [f1, f2, f3] at hq_nn
      rw [integral_const_mul, integral_const_mul, integral_const_mul] at hq_nn
      have hprod : 0 ≤ A * (A * C - B ^ 2) := by linarith
      have hsub_nn : 0 ≤ A * C - B ^ 2 := nonneg_of_mul_nonneg_right hprod hA_pos
      linarith
  exact hB_sq.trans (mul_le_mul_of_nonneg_right hA_le hC₀)

end VolterraRenewal

end Papers.arxiv_2510_24293
