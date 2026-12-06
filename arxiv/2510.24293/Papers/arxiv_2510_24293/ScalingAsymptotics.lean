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

public import Papers.arxiv_2510_24293.VolterraRenewal

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Scaling Asymptotics, Resolvent-Excitation $L^2(Q)$ Identity, and Exponential Divergence Witness

Uniform scaling remainders and $O(T^{-1})$ asymptotics for subcritical Hawkes renewal integrals,
exact evaluation and divergence of the unscaled exponential resolvent integral (documenting the
repair of display `(4.18)`), and the mark-fiber resolvent-excitation $L^1$
identity showing automatic square-integrability in `(4.9)` (`arXiv:2510.24293v1`).

## Main declarations

- **Uniform scaling remainder and asymptotics**:
  `scaling_remainder_eq`, `abs_scaling_remainder_le`, `tendsto_sSup_abs_scaling_remainder`,
  `tendsto_sSup_abs_hawkesScaling_remainder`, `tendsto_inv_mul_setIntegral_Icc_mul_resolvent_sub`.
- **Exponential witness**:
  `setIntegral_Icc_mul_half_exp_resolvent_sub`,
  `tendsto_setIntegral_Icc_mul_half_exp_resolvent_sub_atTop`, `hawkesResolvent_half_exp_eq`,
  `tendsto_setIntegral_Icc_mul_hawkesResolvent_half_exp_sub_atTop`.
- **Resolvent-excitation $L^1$ identity**:
  `integrableOn_add_halfLineConv_hawkesResolvent_Ici`,
  `setIntegral_Ici_add_halfLineConv_hawkesResolvent`,
  `integrable_sq_setIntegral_Ici_add_halfLineConv_hawkesResolvent`.

## Source correspondence

`arXiv:2510.24293v1`:
- Section 3 Lemma 3.3 `(3.14)`–`(3.17)` and Remark 3.4 `(3.18)`.
- Section 4.3 Theorem 4.6: resolvent-excitation condition `(4.9)` and scaled integral
  asymptotics `(4.17)`–`(4.18)`.

## Formalization Notes

In `arXiv:2510.24293v1`, display `(4.18)` (Section 4.3, proof of Theorem 4.6)
writes the unscaled limit $\int_0^{Tv} s R(Tv - s)\,ds \to \psi(v)$ as $T \to \infty$. On the
subcritical exponential kernel $f(t, x) = \frac{1}{2} e^{-t} \mathbf{1}_{[0, \infty)}(t)$ with
resolvent $R(t) = \frac{1}{2} e^{-t/2}$ on $[0, \infty)$,
`setIntegral_Icc_mul_half_exp_resolvent_sub` and
`tendsto_setIntegral_Icc_mul_hawkesResolvent_half_exp_sub_atTop` establish
$\int_0^T s R(T - s)\,ds = T - 2 + 2 e^{-T/2} \to +\infty$ as $T \to \infty$. Dividing by $T$
repairs the step via `tendsto_inv_mul_setIntegral_Icc_mul_resolvent_sub`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_24293

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Uniform Scaling Remainder, Asymptotics, and Exponential Divergence Witness -/

section ScalingAsymptotics

private lemma setIntegral_Icc_mul_sub_eq {R : ℝ → ℝ} {L : ℝ} (hRi : IntegrableOn R (Ici 0)) :
    ∫ s in Icc 0 L, s * R (L - s) = L * (∫ s in Icc 0 L, R s) - ∫ s in Icc 0 L, s * R s := by
  have hRL : IntegrableOn R (Icc 0 L) := hRi.mono_set Icc_subset_Ici_self
  have hsRL : IntegrableOn (fun s ↦ s * R s) (Icc 0 L) :=
    hRL.bdd_mul continuous_id.measurable.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg hs.1]; exact hs.2)
  have hrefl : ∫ s in Icc 0 L, s * R (L - s) = ∫ s in Icc 0 L, (L - s) * R s := by
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
      ← integral_sub_left_eq_self _ volume L]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ Icc 0 L
    · have hLs : L - s ∈ Icc 0 L := ⟨sub_nonneg.mpr hs.2, sub_le_self L hs.1⟩
      simp [indicator_of_mem hs, indicator_of_mem hLs]
    · have hLs : L - s ∉ Icc 0 L := fun h ↦ hs ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [indicator_of_notMem hs, indicator_of_notMem hLs]
  rw [hrefl, show (fun s ↦ (L - s) * R s) = fun s ↦ L * R s - s * R s from
      funext fun _ ↦ by ring,
    integral_sub (hRL.const_mul L) hsRL, integral_const_mul]

/-- Exact scaling-remainder decomposition for $T > 0$ and $v \ge 0$:
$v m c (\|R\|_{L^1} + 1) - T^{-1} c (T v m + m \int_0^{Tv} s R(Tv - s)\,ds) =
v m c \int_{Tv}^\infty R(s)\,ds + m c T^{-1} \int_0^{Tv} s R(s)\,ds$. -/
theorem scaling_remainder_eq {R : ℝ → ℝ} (hRi : IntegrableOn R (Ici 0)) (m c : ℝ)
    {T v : ℝ} (hT : 0 < T) (hv : 0 ≤ v) :
    v * m * c * ((∫ s in Ici 0, R s) + 1) -
        T⁻¹ * (c * (T * v * m + m * ∫ s in Icc 0 (T * v), s * R (T * v - s))) =
      v * m * c * (∫ s in Ioi (T * v), R s) +
        m * c * T⁻¹ * ∫ s in Icc 0 (T * v), s * R s := by
  have hL : 0 ≤ T * v := mul_nonneg hT.le hv
  have hdisj : Disjoint (Icc 0 (T * v)) (Ioi (T * v)) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  have hsplit : ∫ s in Ici 0, R s =
      (∫ s in Icc 0 (T * v), R s) + ∫ s in Ioi (T * v), R s := by
    rw [← Icc_union_Ioi_eq_Ici hL]
    exact setIntegral_union hdisj measurableSet_Ioi
      (hRi.mono_set Icc_subset_Ici_self) (hRi.mono_set (Ioi_subset_Ici hL))
  rw [setIntegral_Icc_mul_sub_eq hRi, hsplit]
  have hTne : T ≠ 0 := hT.ne'
  field_simp [hTne]
  ring

/-- Quantitative uniform $O(T^{-1})$ bound on the scaling remainder for all $T > 0$ and $v \ge 0$
when $R \ge 0$ has finite zeroth and first moments on $[0, \infty)$. -/
theorem abs_scaling_remainder_le {R : ℝ → ℝ} (hRi : IntegrableOn R (Ici 0))
    (hR₀ : ∀ t ≥ 0, 0 ≤ R t) (hRm : IntegrableOn (fun t ↦ t * R t) (Ici 0))
    (m c : ℝ) {T v : ℝ} (hT : 0 < T) (hv : 0 ≤ v) :
    |T⁻¹ * (c * (T * v * m + m * ∫ s in Icc 0 (T * v), s * R (T * v - s))) -
        v * m * c * ((∫ s in Ici 0, R s) + 1)| ≤
      |m * c| * (∫ s in Ici 0, s * R s) * T⁻¹ := by
  have hL : 0 ≤ T * v := mul_nonneg hT.le hv
  rw [abs_sub_comm, scaling_remainder_eq hRi m c hT hv]
  have htail_nn : 0 ≤ ∫ s in Ioi (T * v), R s :=
    setIntegral_nonneg measurableSet_Ioi fun s hs ↦ hR₀ s (hL.trans hs.le)
  have hhead_nn : 0 ≤ ∫ s in Icc 0 (T * v), s * R s :=
    setIntegral_nonneg measurableSet_Icc fun s hs ↦ mul_nonneg hs.1 (hR₀ s hs.1)
  have htail_le : (T * v) * ∫ s in Ioi (T * v), R s ≤ ∫ s in Ioi (T * v), s * R s := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on ((hRi.mono_set (Ioi_subset_Ici hL)).const_mul (T * v))
      (hRm.mono_set (Ioi_subset_Ici hL)) measurableSet_Ioi fun s hs ↦
        mul_le_mul_of_nonneg_right (le_of_lt hs) (hR₀ s (hL.trans hs.le))
  have hdisj : Disjoint (Icc 0 (T * v)) (Ioi (T * v)) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  have hsum_le : (T * v) * (∫ s in Ioi (T * v), R s) + ∫ s in Icc 0 (T * v), s * R s ≤
      ∫ s in Ici 0, s * R s := by
    have hsplit : ∫ s in Ici 0, s * R s =
        (∫ s in Icc 0 (T * v), s * R s) + ∫ s in Ioi (T * v), s * R s := by
      rw [← Icc_union_Ioi_eq_Ici hL]
      exact setIntegral_union hdisj measurableSet_Ioi
        (hRm.mono_set Icc_subset_Ici_self) (hRm.mono_set (Ioi_subset_Ici hL))
    linarith [htail_le, hsplit]
  set E : ℝ := (T * v) * (∫ s in Ioi (T * v), R s) + ∫ s in Icc 0 (T * v), s * R s
  have hfactor : v * m * c * (∫ s in Ioi (T * v), R s) +
      m * c * T⁻¹ * ∫ s in Icc 0 (T * v), s * R s = (m * c) * (E * T⁻¹) := by
    dsimp only [E]
    have hTne : T ≠ 0 := hT.ne'
    field_simp [hTne]
  have hcomb_nn : 0 ≤ E * T⁻¹ :=
    mul_nonneg (add_nonneg (mul_nonneg hL htail_nn) hhead_nn) (inv_nonneg.mpr hT.le)
  rw [hfactor, abs_mul, abs_of_nonneg hcomb_nn, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hsum_le (inv_nonneg.mpr hT.le)) (abs_nonneg (m * c))

/-- Uniform convergence to $0$ on $v \in [0, b]$ ($b \ge 0$) as $T \to \infty$ of the scaled
renewal mean remainder when $R \ge 0$ has finite zeroth and first moments on $[0, \infty)$. -/
theorem tendsto_sSup_abs_scaling_remainder {R : ℝ → ℝ} (hRi : IntegrableOn R (Ici 0))
    (hR₀ : ∀ t ≥ 0, 0 ≤ R t) (hRm : IntegrableOn (fun t ↦ t * R t) (Ici 0))
    (m c : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Tendsto
      (fun T : ℝ ↦ sSup ((fun v ↦
        |T⁻¹ * (c * (T * v * m + m * ∫ s in Icc 0 (T * v), s * R (T * v - s))) -
          v * m * c * ((∫ s in Ici 0, R s) + 1)|) '' Icc 0 b))
      atTop (𝓝 0) := by
  let g : ℝ → ℝ → ℝ := fun T v ↦
    |T⁻¹ * (c * (T * v * m + m * ∫ s in Icc 0 (T * v), s * R (T * v - s))) -
      v * m * c * ((∫ s in Ici 0, R s) + 1)|
  let U : ℝ → ℝ := fun T ↦ |m * c| * (∫ s in Ici 0, s * R s) * T⁻¹
  have hU_lim : Tendsto U atTop (𝓝 0) := by
    simpa [U, mul_zero] using tendsto_inv_atTop_zero.const_mul (|m * c| * ∫ s in Ici 0, s * R s)
  refine squeeze_zero' (eventually_gt_atTop (0 : ℝ) |>.mono fun T hT ↦ ?_)
    (eventually_gt_atTop (0 : ℝ) |>.mono fun T hT ↦ ?_) hU_lim
  · have hbdd : BddAbove (g T '' Icc 0 b) := ⟨U T, by
      rintro _ ⟨v, hv, rfl⟩
      exact abs_scaling_remainder_le hRi hR₀ hRm m c hT hv.1⟩
    exact (abs_nonneg _).trans (le_csSup hbdd (mem_image_of_mem (g T) (left_mem_Icc.mpr hb)))
  · refine csSup_le ((nonempty_Icc.mpr hb).image (g T)) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact abs_scaling_remainder_le hRi hR₀ hRm m c hT hv.1

/-- Uniform convergence to $0$ on $v \in [0, b]$ ($b \ge 0$) as $T \to \infty$ of the scaled
Hawkes renewal mean remainder in the subcritical finite-first-moment regime. -/
theorem tendsto_sSup_abs_hawkesScaling_remainder {𝒳 : Type*} [MeasurableSpace 𝒳]
    {Q : Measure 𝒳} [SFinite Q] {f : ℝ × 𝒳 → ℝ} (hf : Measurable f)
    (hf₀ : ∀ t x, 0 ≤ f (t, x)) (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (hFm : IntegrableOn (fun t ↦ t * hawkesMeanKernel Q f t) (Ici 0))
    (m c : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Tendsto
      (fun T : ℝ ↦ sSup ((fun v ↦
        |T⁻¹ * (c * (T * v * m +
            m * ∫ s in Icc 0 (T * v), s * hawkesResolvent Q f (T * v - s))) -
          v * m * c * ((∫ s in Ici 0, hawkesResolvent Q f s) + 1)|) '' Icc 0 b))
      atTop (𝓝 0) :=
  tendsto_sSup_abs_scaling_remainder (integrableOn_hawkesResolvent_Ici hf hf₀ hFi hFlt)
    (fun t _ ↦ hawkesResolvent_nonneg Q f t)
    (integrableOn_mul_id_hawkesResolvent_Ici hf hf₀ hFi hFlt hFm) m c hb

/-- Scaled asymptotics $T^{-1} \int_{[0, Tv]} s\,R(Tv - s)\,ds \to v \int_{[0, \infty)} R(s)\,ds$
as $T \to \infty$ for $v \ge 0$ when $R \ge 0$ has finite zeroth and first moments on
$[0, \infty)$. -/
theorem tendsto_inv_mul_setIntegral_Icc_mul_resolvent_sub {R : ℝ → ℝ}
    (hRi : IntegrableOn R (Ici 0)) (hR₀ : ∀ t ≥ 0, 0 ≤ R t)
    (hRm : IntegrableOn (fun t ↦ t * R t) (Ici 0)) {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ s in Icc 0 (T * v), s * R (T * v - s))
      atTop (𝓝 (v * ∫ s in Ici 0, R s)) := by
  have hsup := tendsto_sSup_abs_scaling_remainder hRi hR₀ hRm 1 1 hv
  have hnorm : Tendsto (fun T : ℝ ↦
      |(T⁻¹ * ∫ s in Icc 0 (T * v), s * R (T * v - s)) - v * ∫ s in Ici 0, R s|)
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (eventually_gt_atTop (0 : ℝ) |>.mono fun T hT ↦ ?_) hsup
    have heq : |(T⁻¹ * ∫ s in Icc 0 (T * v), s * R (T * v - s)) - v * ∫ s in Ici 0, R s| =
        |T⁻¹ * (1 * (T * v * 1 + 1 * ∫ s in Icc 0 (T * v), s * R (T * v - s))) -
          v * 1 * 1 * ((∫ s in Ici 0, R s) + 1)| := by
      congr 1
      have hTne : T ≠ 0 := hT.ne'
      field_simp [hTne]
      ring
    rw [heq]
    have hbdd : BddAbove ((fun u ↦
        |T⁻¹ * (1 * (T * u * 1 + 1 * ∫ s in Icc 0 (T * u), s * R (T * u - s))) -
          u * 1 * 1 * ((∫ s in Ici 0, R s) + 1)|) '' Icc 0 v) :=
      ⟨|1 * (1 : ℝ)| * (∫ s in Ici 0, s * R s) * T⁻¹, by
        rintro _ ⟨u, hu, rfl⟩
        exact abs_scaling_remainder_le hRi hR₀ hRm 1 1 hT hu.1⟩
    exact le_csSup hbdd (mem_image_of_mem _ ⟨hv, le_rfl⟩)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hnorm)

/-- Exact evaluation on $[0, T]$ ($T \ge 0$) of the unscaled convolution integral for the
exponential resolvent $R(t) = \frac{1}{2} e^{-t/2}$:
$\int_{[0, T]} s \cdot \frac{1}{2} e^{-(T - s)/2}\,ds = T - 2 + 2 e^{-T/2}$. -/
theorem setIntegral_Icc_mul_half_exp_resolvent_sub {T : ℝ} (hT : 0 ≤ T) :
    ∫ s in Icc 0 T, s * ((1 / 2 : ℝ) * Real.exp (-(1 / 2) * (T - s))) =
      T - 2 + 2 * Real.exp (-(1 / 2) * T) := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hT]
  let G : ℝ → ℝ := fun s ↦ (s - 2) * Real.exp (-(1 / 2) * (T - s))
  have hderiv : ∀ s ∈ uIcc 0 T,
      HasDerivAt G (s * ((1 / 2 : ℝ) * Real.exp (-(1 / 2) * (T - s)))) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ -(1 / 2 : ℝ) * (T - u)) (1 / 2 : ℝ) s :=
      (((hasDerivAt_const s T).sub (hasDerivAt_id s)).const_mul (-(1 / 2 : ℝ))).congr_deriv
        (by ring)
    exact (((hasDerivAt_id s).sub_const 2).mul hlin.exp).congr_deriv (by dsimp only [id]; ring)
  have hint : IntervalIntegrable
      (fun s ↦ s * ((1 / 2 : ℝ) * Real.exp (-(1 / 2) * (T - s)))) volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [G, sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
  ring

/-- Divergence to $+\infty$ as $T \to \infty$ of the unscaled integral
$\int_{[0, T]} s \cdot \frac{1}{2} e^{-(T - s)/2}\,ds$. -/
theorem tendsto_setIntegral_Icc_mul_half_exp_resolvent_sub_atTop :
    Tendsto (fun T : ℝ ↦ ∫ s in Icc 0 T, s * ((1 / 2 : ℝ) * Real.exp (-(1 / 2) * (T - s))))
      atTop atTop := by
  refine tendsto_atTop_mono' atTop
    (eventually_ge_atTop (0 : ℝ) |>.mono fun T hT ↦ ?_)
    (tendsto_atTop_add_const_right atTop (-2 : ℝ) tendsto_id)
  dsimp only [id]
  rw [setIntegral_Icc_mul_half_exp_resolvent_sub hT]
  have hexp : 0 ≤ 2 * Real.exp (-(1 / 2) * T) := by positivity
  linarith

/-- For any probability space $(\mathcal{X}, Q)$ and the subcritical exponential Hawkes kernel
$f(t, x) = \frac{1}{2} e^{-t} \mathbf{1}_{[0, \infty)}(t)$, `hawkesResolvent Q f t` equals
$\frac{1}{2} e^{-t/2}$ at every $t \ge 0$. -/
theorem hawkesResolvent_half_exp_eq {𝒳 : Type*} [MeasurableSpace 𝒳] (Q : Measure 𝒳)
    [IsProbabilityMeasure Q] {t : ℝ} (ht : 0 ≤ t) :
    hawkesResolvent Q
        (fun p : ℝ × 𝒳 ↦ if p.1 < 0 then 0 else (1 / 2 : ℝ) * Real.exp (-p.1)) t =
      (1 / 2 : ℝ) * Real.exp (-(1 / 2) * t) := by
  let f : ℝ × 𝒳 → ℝ := fun p ↦ if p.1 < 0 then 0 else (1 / 2 : ℝ) * Real.exp (-p.1)
  have hf : Measurable f :=
    Measurable.ite (measurable_fst measurableSet_Iio) measurable_const (by fun_prop)
  have hf₀ : ∀ s x, 0 ≤ f (s, x) := fun s _ ↦ by dsimp only [f]; split_ifs <;> positivity
  have hbdd : ∃ B : ℝ, ∀ s x, f (s, x) ≤ B := ⟨1 / 2, fun s _ ↦ by
    dsimp only [f]
    split_ifs with hs
    · norm_num
    · linarith [Real.exp_le_one_iff.mpr (by linarith : -s ≤ 0)]⟩
  have hF_eq : EqOn (hawkesMeanKernel Q f) (fun s ↦ (1 / 2 : ℝ) * Real.exp (-s)) (Ici 0) :=
    fun s hs ↦ by rw [hawkesMeanKernel_of_nonneg Q f hs]; simp [f, not_lt.mpr hs]
  have hexp_i : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Ici 0) :=
    (integrableOn_exp_neg_Ioi 0).congr_set_ae Ioi_ae_eq_Ici.symm
  have hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0) :=
    IntegrableOn.congr_fun (hexp_i.const_mul (1 / 2)) (fun s hs ↦ (hF_eq hs).symm) measurableSet_Ici
  have hFlt : ∫ s in Ici 0, hawkesMeanKernel Q f s < 1 := by
    rw [setIntegral_congr_fun measurableSet_Ici hF_eq,
      ← Measure.restrict_congr_set Ioi_ae_eq_Ici, integral_const_mul, integral_exp_neg_Ioi_zero]
    norm_num
  let ψ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * Real.exp (-(1 / 2) * s)
  have hψ_i : IntegrableOn ψ (Ici 0) :=
    ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).congr_set_ae
      Ioi_ae_eq_Ici.symm).const_mul (1 / 2)
  have hψ_res : IsHalfLineVolterraResolvent (hawkesMeanKernel Q f) ψ := by
    rw [isHalfLineVolterraResolvent_iff]
    intro s hs
    have hbase := isHalfLineVolterraResolvent_iff.mp isHalfLineVolterraResolvent_half_exp s hs
    rw [hF_eq hs, halfLineConv_congr (fun _ _ ↦ rfl) (fun y hy ↦ hF_eq hy)]
    exact hbase
  have hR_res : IsHalfLineVolterraResolvent (hawkesMeanKernel Q f) (hawkesResolvent Q f) :=
    isHalfLineVolterraResolvent_hawkesResolvent hf hf₀ hFi hFlt hbdd
  have hae : hawkesResolvent Q f =ᵐ[volume.restrict (Ici 0)] ψ :=
    ae_eq_of_resolvent_ae (measurable_hawkesMeanKernel hf)
      (fun s _ ↦ hawkesMeanKernel_nonneg Q hf₀ s) hFi hFlt
      (measurable_hawkesResolvent hf) (fun s _ ↦ hawkesResolvent_nonneg Q f s)
      (integrableOn_hawkesResolvent_Ici hf hf₀ hFi hFlt)
      (by fun_prop) (fun _ _ ↦ by positivity) hψ_i hR_res.ae_eq hψ_res.ae_eq
  have hψ_eq : ψ t = hawkesMeanKernel Q f t + halfLineConv ψ (hawkesMeanKernel Q f) t :=
    isHalfLineVolterraResolvent_iff.mp hψ_res t ht
  rw [isHalfLineVolterraResolvent_iff.mp hR_res t ht]
  change hawkesMeanKernel Q f t + halfLineConv (hawkesResolvent Q f) (hawkesMeanKernel Q f) t = ψ t
  rw [hψ_eq]
  congr 1
  rw [halfLineConv_apply, halfLineConv_apply]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0) hae] with s hs
  rw [hs]

/-- On any probability space $(\mathcal{X}, Q)$ equipped with the genuine subcritical exponential
Hawkes kernel $f(t, x) = \frac{1}{2} e^{-t} \mathbf{1}_{[0, \infty)}(t)$, the unscaled integral
$\int_{[0, T]} s\,R(T - s)\,ds$ diverges to $+\infty$ as $T \to \infty$. -/
theorem tendsto_setIntegral_Icc_mul_hawkesResolvent_half_exp_sub_atTop {𝒳 : Type*}
    [MeasurableSpace 𝒳] (Q : Measure 𝒳) [IsProbabilityMeasure Q] :
    Tendsto
      (fun T : ℝ ↦ ∫ s in Icc 0 T,
        s * hawkesResolvent Q
          (fun p : ℝ × 𝒳 ↦ if p.1 < 0 then 0 else (1 / 2 : ℝ) * Real.exp (-p.1)) (T - s))
      atTop atTop := by
  refine tendsto_setIntegral_Icc_mul_half_exp_resolvent_sub_atTop.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T _
  exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
    rw [hawkesResolvent_half_exp_eq Q (sub_nonneg.mpr hs.2)]

end ScalingAsymptotics

/-! ### 2. Resolvent-Excitation $L^1$ Identity and Automatic $L^2(Q)$ Integrability -/

section ResolventExcitation

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Q : Measure 𝒳} [SFinite Q] {f : ℝ × 𝒳 → ℝ}
  (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
  (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
  (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
include hf hf₀ hFi hFlt

/-- Fiber $L^1([0, \infty))$ integrability of $u \mapsto f(u, x) + (R * f(\cdot, x))(u)$ whenever
$u \mapsto f(u, x)$ is integrable on $[0, \infty)$ and $F$ is subcritical. -/
theorem integrableOn_add_halfLineConv_hawkesResolvent_Ici {x : 𝒳}
    (hfx : IntegrableOn (fun t ↦ f (t, x)) (Ici 0)) :
    IntegrableOn (fun u ↦ f (u, x) + halfLineConv (hawkesResolvent Q f) (fun r ↦ f (r, x)) u)
      (Ici 0) :=
  hfx.add (integrableOn_halfLineConv_Ici (measurable_hawkesResolvent hf)
    (by fun_prop : Measurable fun r ↦ f (r, x))
    (fun u _ ↦ hawkesResolvent_nonneg Q f u) (fun r _ ↦ hf₀ r x)
    (integrableOn_hawkesResolvent_Ici hf hf₀ hFi hFlt) hfx)

/-- Pointwise mark-fiber $L^1([0, \infty))$ identity
$\int_0^\infty (f(u, x) + (R * f(\cdot, x))(u))\,du = (1 + \|R\|_{L^1})\,H(x)$ for every
$x \in \mathcal{X}$ with $f(\cdot, x) \in L^1([0, \infty))$. -/
theorem setIntegral_Ici_add_halfLineConv_hawkesResolvent {x : 𝒳}
    (hfx : IntegrableOn (fun t ↦ f (t, x)) (Ici 0)) :
    ∫ u in Ici 0, (f (u, x) + halfLineConv (hawkesResolvent Q f) (fun r ↦ f (r, x)) u) =
      (1 + ∫ u in Ici 0, hawkesResolvent Q f u) * hawkesMarkL1Norm f x := by
  have hfx_m : Measurable fun r ↦ f (r, x) := by fun_prop
  have hconv_i : IntegrableOn
      (halfLineConv (hawkesResolvent Q f) (fun r ↦ f (r, x))) (Ici 0) :=
    integrableOn_halfLineConv_Ici (measurable_hawkesResolvent hf) hfx_m
      (fun u _ ↦ hawkesResolvent_nonneg Q f u) (fun r _ ↦ hf₀ r x)
      (integrableOn_hawkesResolvent_Ici hf hf₀ hFi hFlt) hfx
  rw [integral_add hfx hconv_i,
    setIntegral_Ici_halfLineConv (measurable_hawkesResolvent hf) hfx_m
      (fun u _ ↦ hawkesResolvent_nonneg Q f u) (fun r _ ↦ hf₀ r x)
      (integrableOn_hawkesResolvent_Ici hf hf₀ hFi hFlt) hfx,
    hawkesMarkL1Norm_apply]
  ring

/-- Square-integrability of $x \mapsto \int_0^\infty (f(u, x) + (R * f(\cdot, x))(u))\,du$ under
$Q$ holds automatically from square-integrability of `hawkesMarkL1Norm f`, boundedness of $f$,
and subcriticality of `hawkesMeanKernel Q f`. -/
theorem integrable_sq_setIntegral_Ici_add_halfLineConv_hawkesResolvent
    [IsProbabilityMeasure Q] (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hL2 : Integrable (fun x ↦ (hawkesMarkL1Norm f x) ^ 2) Q) :
    Integrable (fun x ↦
      (∫ u in Ici 0,
        (f (u, x) + halfLineConv (hawkesResolvent Q f) (fun r ↦ f (r, x)) u)) ^ 2) Q := by
  rcases hbdd with ⟨B, hB⟩
  have hae_int : ∀ᵐ x ∂Q, IntegrableOn (fun t ↦ f (t, x)) (Ici 0) := by
    let G_en : 𝒳 → ℝ → ℝ≥0∞ := fun x t ↦ ENNReal.ofReal (f (t, x))
    have hG_en_m : Measurable (Function.uncurry G_en) :=
      ENNReal.measurable_ofReal.comp (hf.comp measurable_swap)
    have hton : (∫⁻ x, (∫⁻ t in Ici 0, G_en x t) ∂Q) =
        ∫⁻ t in Ici 0, ∫⁻ x, G_en x t ∂Q :=
      MeasureTheory.lintegral_lintegral_swap (μ := Q) (ν := volume.restrict (Ici 0))
        hG_en_m.aemeasurable
    have hinner (t : ℝ) (ht : t ∈ Ici 0) :
        (∫⁻ x, G_en x t ∂Q) = ENNReal.ofReal (hawkesMeanKernel Q f t) := by
      rw [hawkesMeanKernel_of_nonneg Q f ht]
      exact (ofReal_integral_eq_lintegral_ofReal
        (integrable_hawkesSlice_of_bdd hf hf₀ hB t)
        (Eventually.of_forall (hf₀ t))).symm
    have htot_lt : (∫⁻ x, (∫⁻ t in Ici 0, G_en x t) ∂Q) < ⊤ := by
      rw [hton, setLIntegral_congr_fun measurableSet_Ici hinner]
      have hFi_lt : (∫⁻ t in Ici 0, ‖hawkesMeanKernel Q f t‖ₑ) < ⊤ := hFi.2
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ici fun t ht ↦ ?_) hFi_lt
      rw [Real.eNorm_eq_ofReal (hawkesMeanKernel_nonneg Q hf₀ t)]
    have hae_lt : ∀ᵐ x ∂Q, (∫⁻ t in Ici 0, G_en x t) < ⊤ :=
      ae_lt_top (hG_en_m.lintegral_prod_right') htot_lt.ne
    filter_upwards [hae_lt] with x hx
    refine ⟨(hf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable.restrict, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ t in Ici 0, ‖f (t, x)‖ₑ) = ∫⁻ t in Ici 0, G_en x t :=
      setLIntegral_congr_fun measurableSet_Ici fun t _ ↦ Real.eNorm_eq_ofReal (hf₀ t x)
    rw [heq]
    exact hx
  have heq_ae : (fun x ↦ (1 + ∫ u in Ici 0, hawkesResolvent Q f u) ^ 2 *
        (hawkesMarkL1Norm f x) ^ 2) =ᵐ[Q]
      fun x ↦ (∫ u in Ici 0,
        (f (u, x) + halfLineConv (hawkesResolvent Q f) (fun r ↦ f (r, x)) u)) ^ 2 := by
    filter_upwards [hae_int] with x hfx
    rw [setIntegral_Ici_add_halfLineConv_hawkesResolvent hf hf₀ hFi hFlt hfx, mul_pow]
  exact (hL2.const_mul _).congr heq_ae

end ResolventExcitation

end Papers.arxiv_2510_24293
