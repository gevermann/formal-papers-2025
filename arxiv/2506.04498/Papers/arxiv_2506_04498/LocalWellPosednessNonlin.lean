/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thanh Tung, Le Xuan Truong, Tan Duc
   Do, Nguyen Ngoc Trong, "Blow-up and blow-up-time estimates for a singular pseudo-parabolic
   equation with a space-time variable exponent", arXiv:2506.04498 (v3),
   https://arxiv.org/abs/2506.04498. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04498.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Nonlinearity Measure-Theoretic Estimates for Local Well-Posedness

Pure scalar and `L^p`-space estimates for the variable-exponent nonlinearity
`x ↦ |u(x)|^(p(x, t) - 2) u(x)` and coefficient `k(t)` used in Proposition 2.3 of
`arXiv:2506.04498v3`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_04498

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-- Elementary convexity/power inequality `(a + b)^r ≤ 2^r (a^r + b^r)` for `a, b, r ≥ 0`. -/
theorem add_rpow_le_two_rpow_mul_add {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (a + b) ^ r ≤ 2 ^ r * (a ^ r + b ^ r) := by
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  calc (a + b) ^ r
      ≤ (2 * max a b) ^ r := Real.rpow_le_rpow (by linarith) hmax hr
    _ = 2 ^ r * (max a b) ^ r := Real.mul_rpow (by norm_num) (le_max_of_le_left ha)
    _ ≤ 2 ^ r * (a ^ r + b ^ r) := by
        gcongr
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha r]
        · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb r]

private lemma add3_rpow_le {a b c r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    (a + b + c) ^ r ≤ 3 ^ r * (a ^ r + b ^ r + c ^ r) := by
  set m : ℝ := max (max a b) c
  have hm : 0 ≤ m := le_trans ha (le_trans (le_max_left a b) (le_max_left _ c))
  have hsum : a + b + c ≤ 3 * m := by
    have h1 : a ≤ m := le_trans (le_max_left a b) (le_max_left _ c)
    have h2 : b ≤ m := le_trans (le_max_right a b) (le_max_left _ c)
    have h3 : c ≤ m := le_max_right _ c
    linarith
  calc (a + b + c) ^ r
      ≤ (3 * m) ^ r := Real.rpow_le_rpow (by linarith) hsum hr
    _ = 3 ^ r * m ^ r := Real.mul_rpow (by norm_num) hm
    _ ≤ 3 ^ r * (a ^ r + b ^ r + c ^ r) := by
        gcongr
        rcases le_total (max a b) c with h1 | h1
        · rw [show m = c from max_eq_right h1]
          linarith [Real.rpow_nonneg ha r, Real.rpow_nonneg hb r]
        · rw [show m = max a b from max_eq_left h1]
          rcases le_total a b with h2 | h2
          · rw [max_eq_right h2]; linarith [Real.rpow_nonneg ha r, Real.rpow_nonneg hc r]
          · rw [max_eq_left h2]; linarith [Real.rpow_nonneg hb r, Real.rpow_nonneg hc r]

private lemma rpow_le_one_add_rpow {a r q : ℝ} (ha : 0 ≤ a) (hr0 : 0 ≤ r) (hrq : r ≤ q) :
    a ^ r ≤ 1 + a ^ q := by
  rcases le_or_gt a 1 with ha1 | ha1
  · exact (Real.rpow_le_one ha ha1 hr0).trans (le_add_of_nonneg_right (Real.rpow_nonneg ha q))
  · exact (Real.rpow_le_rpow_of_exponent_le ha1.le hrq).trans (le_add_of_nonneg_left zero_le_one)

private lemma hasDerivAt_signed_rpow {r : ℝ} (hr : 2 < r) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ (r - 2) * x) ((r - 1) * |s| ^ (r - 2)) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hpos : 0 < -s := neg_pos.mpr hs
    have h1 := (((hasDerivAt_id s).neg).rpow_const (p := r - 1) (Or.inl hpos.ne')).neg
    simp only [Pi.neg_apply, id_eq] at h1
    have hval : -(-1 * (r - 1) * (-s) ^ (r - 1 - 1)) = (r - 1) * |s| ^ (r - 2) := by
      rw [abs_of_neg hs]; ring_nf
    rw [hval] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs] with x hx
    have hxn : 0 < -x := neg_pos.mpr hx
    simp only [Pi.neg_apply]
    rw [abs_of_neg hx, show r - 1 = (r - 2) + 1 by ring, Real.rpow_add hxn, Real.rpow_one]
    ring
  · rw [abs_zero, Real.zero_rpow (by linarith : r - 2 ≠ 0), mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hsimp : (fun t : ℝ ↦ t⁻¹ • (|0 + t| ^ (r - 2) * (0 + t) - |0| ^ (r - 2) * 0)) =ᶠ[𝓝[≠] 0]
        fun t : ℝ ↦ |t| ^ (r - 2) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ht
      simp only [zero_add, abs_zero, mul_zero, sub_zero, smul_eq_mul,
        Real.zero_rpow (by linarith : r - 2 ≠ 0)]
      field_simp [ht0]
    refine Tendsto.congr' hsimp.symm ?_
    have hcont : Continuous (fun t : ℝ ↦ |t| ^ (r - 2)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
    have ht0 : Tendsto (fun t : ℝ ↦ |t| ^ (r - 2)) (𝓝[≠] 0) (𝓝 (|(0 : ℝ)| ^ (r - 2))) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [Real.zero_rpow (by linarith : r - 2 ≠ 0)] using ht0
  · have h1 := (hasDerivAt_id s).rpow_const (p := r - 1) (Or.inl hs.ne')
    simp only [id_eq] at h1
    have hval : 1 * (r - 1) * s ^ (r - 1 - 1) = (r - 1) * |s| ^ (r - 2) := by
      rw [abs_of_pos hs]; ring_nf
    rw [hval] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with x hx
    rw [abs_of_pos hx, show r - 1 = (r - 2) + 1 by ring, Real.rpow_add hx, Real.rpow_one]

private lemma abs_signed_rpow_sub_le {r q a b : ℝ} (hr : 2 < r) (hrq : r ≤ q) :
    |(|a| ^ (r - 2) * a) - |b| ^ (r - 2) * b| ≤
      (q - 1) * (1 + |a| + |b|) ^ (q - 2) * |a - b| := by
  let f : ℝ → ℝ := fun s ↦ |s| ^ (r - 2) * s
  let s₀ : Set ℝ := Icc (min a b) (max a b)
  have hderiv : ∀ s ∈ s₀, HasDerivWithinAt f ((r - 1) * |s| ^ (r - 2)) s₀ s := fun s _ ↦
    (hasDerivAt_signed_rpow hr s).hasDerivWithinAt
  have hbound : ∀ s ∈ s₀, ‖(r - 1) * |s| ^ (r - 2)‖ ≤ (q - 1) * (1 + |a| + |b|) ^ (q - 2) := by
    intro s hs
    have hs_abs : |s| ≤ 1 + |a| + |b| := by
      rw [abs_le]
      have hmin : -(|a| + |b|) ≤ min a b :=
        le_min (by linarith [neg_abs_le a, abs_nonneg b])
          (by linarith [neg_abs_le b, abs_nonneg a])
      have hmax : max a b ≤ |a| + |b| :=
        max_le (by linarith [le_abs_self a, abs_nonneg b])
          (by linarith [le_abs_self b, abs_nonneg a])
      constructor <;> linarith [hs.1, hs.2]
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg _) _))]
    have h1 : |s| ^ (r - 2) ≤ (1 + |a| + |b|) ^ (r - 2) :=
      Real.rpow_le_rpow (abs_nonneg s) hs_abs (by linarith)
    have h2 : (1 + |a| + |b|) ^ (r - 2) ≤ (1 + |a| + |b|) ^ (q - 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg a, abs_nonneg b]) (by linarith)
    calc (r - 1) * |s| ^ (r - 2)
        ≤ (q - 1) * (1 + |a| + |b|) ^ (r - 2) := by gcongr; linarith
      _ ≤ (q - 1) * (1 + |a| + |b|) ^ (q - 2) := by gcongr; linarith
  have hmv := (convex_Icc (min a b) (max a b)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound ⟨min_le_right a b, le_max_right a b⟩ ⟨min_le_left a b, le_max_left a b⟩
  simpa only [f, Real.norm_eq_abs] using hmv

/-- Basic continuity, monotonicity, and global bounds for an admissible coefficient `k`. -/
theorem admissibleCoeff_bounds {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf) :
    ContinuousOn k (Ici 0) ∧ MonotoneOn k (Ici 0) ∧
      (∀ t ≥ 0, 0 ≤ k t ∧ k t ≤ kInf) ∧ 0 < kInf := by
  rcases hk with ⟨hdiff, _, hk0, hderiv_nn, htend⟩
  have hcont : ContinuousOn k (Ici 0) := fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt
  have hmono : MonotoneOn k (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun t ht ↦ (hdiff t (interior_subset ht)).differentiableWithinAt)
      (fun t ht ↦ hderiv_nn t (interior_subset ht))
  have hle : ∀ t ≥ 0, 0 ≤ k t ∧ k t ≤ kInf := by
    intro t ht
    refine ⟨hk0.le.trans (hmono le_rfl ht ht), ?_⟩
    exact ge_of_tendsto htend (eventually_ge_atTop t |>.mono fun s hs ↦ hmono ht (ht.trans hs) hs)
  exact ⟨hcont, hmono, hle, hk0.trans_le (hle 0 le_rfl).2⟩

private lemma memLp_of_integrable_abs_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} {r : ℝ} (hr : 0 < r)
    (hmeas : AEStronglyMeasurable g μ) (hint : Integrable (fun x ↦ |g x| ^ r) μ) :
    MemLp g (ENNReal.ofReal r) μ := by
  change eLpNorm g (ENNReal.ofReal r) μ < ⊤
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top hmeas]
  simp only [ENNReal.toReal_ofReal hr.le]
  have hcongr : (fun x ↦ ‖g x‖ₑ ^ r) = fun x ↦ ENNReal.ofReal (|g x| ^ r) := by
    ext x
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]
  have hlt : ∫⁻ x, ‖g x‖ₑ ^ r ∂μ < ⊤ := by
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    exact ENNReal.ofReal_lt_top
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne

private lemma holderConjugate_q_q' {q : ℝ} (hq : 2 < q) :
    Real.HolderConjugate q (q / (q - 1)) := by
  rw [Real.holderConjugate_iff]
  refine ⟨by linarith, ?_⟩
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  field_simp; ring

private lemma abs_signed_rpow_le_one_add {a r q : ℝ} (hr : 2 < r) (hrq : r ≤ q) :
    |(|a| ^ (r - 2) * a)| ≤ 1 + |a| ^ (q - 1) := by
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hpow : |a| ^ (r - 2) * |a| = |a| ^ (r - 1) := by
    rcases (abs_nonneg a).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero, Real.zero_rpow (by linarith)]
    · rw [show r - 1 = (r - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
  rw [hpow]
  exact rpow_le_one_add_rpow (abs_nonneg a) (by linarith) (by linarith)

/-- Pointwise variable-exponent power nonlinearity `x ↦ |fv x|^(p x t - 2) * fv x`. -/
def nonlinFn {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ)
    (fv : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x ↦ |fv x| ^ (p x t - 2) * fv x

/-- Evaluation formula for `nonlinFn`. -/
@[simp] theorem nonlinFn_apply {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ)
    (fv : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    nonlinFn p t fv x = |fv x| ^ (p x t - 2) * fv x := by
  rfl

/-- Almost everywhere strong measurability of `nonlinFn p t fv` on `Ω`. -/
theorem nonlinFn_meas {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax) {t : ℝ} (ht : 0 ≤ t)
    {fv : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfv : AEStronglyMeasurable fv (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    AEStronglyMeasurable (nonlinFn p t fv)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hp_m : Measurable (fun x ↦ p x t - 2) :=
    (hp.2.2.2.2.1 t ht).sub (measurable_const (a := (2 : ℝ)))
  exact ((hfv.norm.aemeasurable.pow hp_m.aemeasurable).aestronglyMeasurable).mul hfv

/-- `L^{pMax'}(Ω)` integrability and uniform integral bound for `nonlinFn p t fv`. -/
theorem nonlinFn_rpow_integrableOn {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax) {t : ℝ} (ht : 0 ≤ t)
    {fv : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfv_meas : AEStronglyMeasurable fv (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hfv_int : IntegrableOn (fun x ↦ |fv x| ^ pMax) (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IntegrableOn (fun x ↦ |nonlinFn p t fv x| ^ (pMax / (pMax - 1)))
      (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |nonlinFn p t fv x| ^ (pMax / (pMax - 1)) ≤
      2 ^ (pMax / (pMax - 1)) * (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |fv x| ^ pMax) := by
  have hpMax2 : 2 < pMax := hp.1.trans_le hp.2.1
  set q' : ℝ := pMax / (pMax - 1)
  have hq'_pos : 0 < q' := div_pos (by linarith) (by linarith)
  have h1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ))
      (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    integrableOn_const (hs := hΩ.measure_lt_top.ne)
  have hdom : IntegrableOn (fun x ↦ 2 ^ q' * (1 + |fv x| ^ pMax))
      (Ω : Set (EuclideanSpace ℝ (Fin n))) := (h1.add hfv_int).const_mul (2 ^ q')
  have hptw : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |nonlinFn p t fv x| ^ q' ≤ 2 ^ q' * (1 + |fv x| ^ pMax) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hb := hp.2.2.2.1 x (subset_closure hx) t ht
    have hmul : (pMax - 1) * q' = pMax := by
      dsimp only [q']; field_simp [show pMax - 1 ≠ 0 by linarith]
    calc |nonlinFn p t fv x| ^ q'
        ≤ (1 + |fv x| ^ (pMax - 1)) ^ q' :=
          Real.rpow_le_rpow (abs_nonneg _)
            (abs_signed_rpow_le_one_add (hp.1.trans_le hb.1) hb.2) hq'_pos.le
      _ ≤ 2 ^ q' * (1 ^ q' + (|fv x| ^ (pMax - 1)) ^ q') :=
          add_rpow_le_two_rpow_mul_add zero_le_one (Real.rpow_nonneg (abs_nonneg _) _) hq'_pos.le
      _ = 2 ^ q' * (1 + |fv x| ^ pMax) := by
          rw [Real.one_rpow, ← Real.rpow_mul (abs_nonneg _), hmul]
  have hint : IntegrableOn (fun x ↦ |nonlinFn p t fv x| ^ q')
      (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    refine hdom.mono'
      (((nonlinFn_meas hp ht hfv_meas).norm.aemeasurable.pow_const q').aestronglyMeasurable) ?_
    filter_upwards [hptw] with x hx
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  refine ⟨hint, ?_⟩
  have hmono := integral_mono_ae hint hdom hptw
  rwa [integral_const_mul, integral_add h1 hfv_int, setIntegral_const, smul_eq_mul,
    mul_one] at hmono

/-- Local Lipschitz `L^{pMax'}(Ω)` estimate for `nonlinFn p t fv - nonlinFn p t fw`. -/
theorem nonlinFn_sub_rpow_integral_le {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax) {t : ℝ} (ht : 0 ≤ t)
    {fv fw : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfv_m : AEStronglyMeasurable fv (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hfw_m : AEStronglyMeasurable fw (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hfv_i : IntegrableOn (fun x ↦ |fv x| ^ pMax) (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hfw_i : IntegrableOn (fun x ↦ |fw x| ^ pMax) (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hdiff_i : IntegrableOn (fun x ↦ |fv x - fw x| ^ pMax)
      (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |nonlinFn p t fv x - nonlinFn p t fw x| ^ (pMax / (pMax - 1))) ^
        (1 / (pMax / (pMax - 1))) ≤
      (pMax - 1) *
        (3 ^ pMax * (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |fv x| ^ pMax) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |fw x| ^ pMax))) ^
          ((pMax - 2) / pMax) *
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |fv x - fw x| ^ pMax) ^ (1 / pMax) := by
  have hpMax2 : 2 < pMax := hp.1.trans_le hp.2.1
  set q' : ℝ := pMax / (pMax - 1)
  have hq'_pos : 0 < q' := div_pos (by linarith) (by linarith)
  set α : ℝ := pMax - 1
  set β : ℝ := (pMax - 1) / (pMax - 2)
  have hconj : Real.HolderConjugate β α := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [one_lt_div (by linarith)]; linarith, ?_⟩
    dsimp only [α, β]
    have h1 : pMax - 1 ≠ 0 := by linarith
    have h2 : pMax - 2 ≠ 0 := by linarith
    field_simp; ring
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 + |fv x| + |fw x|) ^ ((pMax - 2) * q')
  let h : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ |fv x - fw x| ^ q'
  have hβ_mul : (pMax - 2) * q' * β = pMax := by
    dsimp only [q', β]
    have h1 : pMax - 1 ≠ 0 := by linarith
    have h2 : pMax - 2 ≠ 0 := by linarith
    field_simp
  have hα_mul : q' * α = pMax := by
    dsimp only [q', α]; field_simp [show pMax - 1 ≠ 0 by linarith]
  have h1_i : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ))
      (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    integrableOn_const (hs := hΩ.measure_lt_top.ne)
  have hf_m : AEStronglyMeasurable f (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (((aestronglyMeasurable_const.add hfv_m.norm).add hfw_m.norm).aemeasurable.pow_const
      _).aestronglyMeasurable
  have hf_pow_i : IntegrableOn (fun x ↦ |f x| ^ β) (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    refine (((h1_i.add hfv_i).add hfw_i).const_mul (3 ^ pMax)).mono'
      ((hf_m.norm.aemeasurable.pow_const β).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    have hnn : 0 ≤ 1 + |fv x| + |fw x| := by positivity
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_nonneg (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn, hβ_mul]
    simpa only [Real.one_rpow, Pi.add_apply] using
      add3_rpow_le zero_le_one (abs_nonneg _) (abs_nonneg _) (by linarith : 0 ≤ pMax)
  have hh_m : AEStronglyMeasurable h (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (((hfv_m.sub hfw_m).norm).aemeasurable.pow_const q').aestronglyMeasurable
  have hh_pow_i : IntegrableOn (fun x ↦ |h x| ^ α) (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    refine hdiff_i.congr (.of_forall fun x ↦ ?_)
    simp only [h, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), hα_mul]
  have hf_mem : MemLp f (ENNReal.ofReal β)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    memLp_of_integrable_abs_rpow (div_pos (by linarith) (by linarith)) hf_m hf_pow_i
  have hh_mem : MemLp h (ENNReal.ofReal α)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    memLp_of_integrable_abs_rpow (by linarith) hh_m hh_pow_i
  have hfh_i : IntegrableOn (fun x ↦ f x * h x) (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    refine ((hf_pow_i.div_const β).add (hh_pow_i.div_const α)).mono' (hf_m.mul hh_m)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact Real.young_inequality_of_nonneg (abs_nonneg _) (abs_nonneg _) hconj
  have hp1_nn : 0 ≤ pMax - 1 := by linarith
  have hptw : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |nonlinFn p t fv x - nonlinFn p t fw x| ^ q' ≤ (pMax - 1) ^ q' * (f x * h x) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hb := hp.2.2.2.1 x (subset_closure hx) t ht
    have hnn1 : 0 ≤ 1 + |fv x| + |fw x| := by positivity
    calc |nonlinFn p t fv x - nonlinFn p t fw x| ^ q'
        ≤ ((pMax - 1) * (1 + |fv x| + |fw x|) ^ (pMax - 2) * |fv x - fw x|) ^ q' :=
          Real.rpow_le_rpow (abs_nonneg _)
            (abs_signed_rpow_sub_le (hp.1.trans_le hb.1) hb.2) hq'_pos.le
      _ = (pMax - 1) ^ q' * (f x * h x) := by
          dsimp only [f, h]
          rw [Real.mul_rpow (mul_nonneg hp1_nn (Real.rpow_nonneg hnn1 _)) (abs_nonneg _),
            Real.mul_rpow hp1_nn (Real.rpow_nonneg hnn1 _), ← Real.rpow_mul hnn1, mul_assoc]
  have hsub_i : IntegrableOn (fun x ↦ |nonlinFn p t fv x - nonlinFn p t fw x| ^ q')
      (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    refine (hfh_i.const_mul ((pMax - 1) ^ q')).mono'
      ((((nonlinFn_meas hp ht hfv_m).sub (nonlinFn_meas hp ht hfw_m)).norm.aemeasurable.pow_const
        q').aestronglyMeasurable) ?_
    filter_upwards [hptw] with x hx
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hI_le : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |nonlinFn p t fv x - nonlinFn p t fw x| ^ q' ≤
      (pMax - 1) ^ q' *
        ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f x ^ β) ^ (1 / β) *
         (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), h x ^ α) ^ (1 / α)) := by
    have hmono := integral_mono_ae hsub_i (hfh_i.const_mul _) hptw
    rw [integral_const_mul] at hmono
    have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (.of_forall fun _ ↦ Real.rpow_nonneg (by positivity) _)
      (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hf_mem hh_mem
    exact hmono.trans (mul_le_mul_of_nonneg_left hhold (Real.rpow_nonneg hp1_nn _))
  have hf_int_le : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f x ^ β ≤
      3 ^ pMax * (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |fv x| ^ pMax) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |fw x| ^ pMax)) := by
    have hf_i' : IntegrableOn (fun x ↦ f x ^ β) (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      hf_pow_i.congr (.of_forall fun _ ↦ by
        dsimp only [f]; rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _)])
    have hsum_i : IntegrableOn (fun x ↦ 3 ^ pMax * (1 + |fv x| ^ pMax + |fw x| ^ pMax))
        (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      ((h1_i.add hfv_i).add hfw_i).const_mul (3 ^ pMax)
    have hmono := integral_mono hf_i' hsum_i fun x ↦ by
      have hnn : 0 ≤ 1 + |fv x| + |fw x| := by positivity
      dsimp only [f]; rw [← Real.rpow_mul hnn, hβ_mul]
      simpa only [Real.one_rpow] using
        add3_rpow_le zero_le_one (abs_nonneg _) (abs_nonneg _) (by linarith : 0 ≤ pMax)
    rw [integral_const_mul] at hmono
    have hadd1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (1 + |fv x| ^ pMax + |fw x| ^ pMax) =
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (1 + |fv x| ^ pMax)) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |fw x| ^ pMax) :=
      integral_add (h1_i.add hfv_i) hfw_i
    have hadd2 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (1 + |fv x| ^ pMax) =
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |fv x| ^ pMax := by
      rw [integral_add h1_i hfv_i, setIntegral_const, smul_eq_mul, mul_one]
    rwa [hadd1, hadd2] at hmono
  have hh_int_eq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), h x ^ α =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |fv x - fw x| ^ pMax :=
    integral_congr_ae (.of_forall fun _ ↦ by
      dsimp only [h]; rw [← Real.rpow_mul (abs_nonneg _), hα_mul])
  have h1 := Real.rpow_le_rpow
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hI_le
    (by positivity : 0 ≤ 1 / q')
  have hIf_nn : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f x ^ β :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (Real.rpow_nonneg (by positivity) _) _
  have hIh_nn : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), h x ^ α :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (Real.rpow_nonneg (abs_nonneg _) _) _
  rw [Real.mul_rpow (Real.rpow_nonneg hp1_nn _) (by positivity),
    Real.mul_rpow (Real.rpow_nonneg hIf_nn _) (Real.rpow_nonneg hIh_nn _),
    ← Real.rpow_mul hp1_nn, mul_one_div_cancel hq'_pos.ne', Real.rpow_one,
    ← Real.rpow_mul hIf_nn, ← Real.rpow_mul hIh_nn] at h1
  have he1 : 1 / β * (1 / q') = (pMax - 2) / pMax := by
    dsimp only [q', β]
    have h1' : pMax - 1 ≠ 0 := by linarith
    have h2' : pMax - 2 ≠ 0 := by linarith
    have h3' : pMax ≠ 0 := by linarith
    field_simp
  have he2 : 1 / α * (1 / q') = 1 / pMax := by
    dsimp only [q', α]
    have h1' : pMax - 1 ≠ 0 := by linarith
    have h3' : pMax ≠ 0 := by linarith
    field_simp
  rw [he1, he2, hh_int_eq] at h1
  have hfb := Real.rpow_le_rpow hIf_nn hf_int_le (by positivity : 0 ≤ (pMax - 2) / pMax)
  have hdiff_nn : 0 ≤ (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |fv x - fw x| ^ pMax) ^ (1 / pMax) :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  have hprod := mul_le_mul_of_nonneg_right hfb hdiff_nn
  calc (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          |nonlinFn p t fv x - nonlinFn p t fw x| ^ q') ^ (1 / q')
      ≤ (pMax - 1) * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f x ^ β) ^
            ((pMax - 2) / pMax) *
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |fv x - fw x| ^ pMax) ^ (1 / pMax)) := h1
    _ ≤ (pMax - 1) * ((3 ^ pMax * (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |fv x| ^ pMax) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |fw x| ^ pMax))) ^
            ((pMax - 2) / pMax) *
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |fv x - fw x| ^ pMax) ^ (1 / pMax)) :=
        mul_le_mul_of_nonneg_left hprod hp1_nn
    _ = _ := by dsimp only [α]; ring

/-- Time continuity of `s ↦ nonlinFn p s fv` in `L^{pMax'}(Ω)` by dominated convergence. -/
theorem tendsto_integral_nonlinFn_sub_rpow {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {fv : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfv_m : AEStronglyMeasurable fv (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hfv_i : IntegrableOn (fun x ↦ |fv x| ^ pMax) (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun s ↦ (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |nonlinFn p s fv x - nonlinFn p t fv x| ^ (pMax / (pMax - 1))) ^
        (1 / (pMax / (pMax - 1)))) (𝓝[Ici 0] t) (𝓝 0) := by
  have hpMax2 : 2 < pMax := hp.1.trans_le hp.2.1
  set q' : ℝ := pMax / (pMax - 1)
  have hq'_pos : 0 < q' := div_pos (by linarith) (by linarith)
  set μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦
    |nonlinFn p s fv x - nonlinFn p t fv x| ^ q'
  let bound : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ 4 ^ q' * (1 + |fv x| ^ pMax)
  have h1_i : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ))
      (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    integrableOn_const (hs := hΩ.measure_lt_top.ne)
  have hbound_i : Integrable bound μ := (h1_i.add hfv_i).const_mul (4 ^ q')
  have hF_m : ∀ᶠ s in 𝓝[Ici 0] t, AEStronglyMeasurable (F s) μ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (((nonlinFn_meas hp hs hfv_m).sub (nonlinFn_meas hp ht hfv_m)).norm.aemeasurable.pow_const
      q').aestronglyMeasurable
  have hF_b : ∀ᶠ s in 𝓝[Ici 0] t, ∀ᵐ x ∂μ, ‖F s x‖ ≤ bound x := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hmul : (pMax - 1) * q' = pMax := by
      dsimp only [q']; field_simp [show pMax - 1 ≠ 0 by linarith]
    have hbs := hp.2.2.2.1 x (subset_closure hx) s hs
    have hbt := hp.2.2.2.1 x (subset_closure hx) t ht
    have h1 : |nonlinFn p s fv x| ≤ 1 + |fv x| ^ (pMax - 1) :=
      abs_signed_rpow_le_one_add (a := fv x) (hp.1.trans_le hbs.1) hbs.2
    have h2 : |nonlinFn p t fv x| ≤ 1 + |fv x| ^ (pMax - 1) :=
      abs_signed_rpow_le_one_add (a := fv x) (hp.1.trans_le hbt.1) hbt.2
    have hsub : |nonlinFn p s fv x - nonlinFn p t fv x| ≤ 2 * (1 + |fv x| ^ (pMax - 1)) := by
      linarith [abs_sub (nonlinFn p s fv x) (nonlinFn p t fv x)]
    calc |nonlinFn p s fv x - nonlinFn p t fv x| ^ q'
        ≤ (2 * (1 + |fv x| ^ (pMax - 1))) ^ q' :=
          Real.rpow_le_rpow (abs_nonneg _) hsub hq'_pos.le
      _ = 2 ^ q' * (1 + |fv x| ^ (pMax - 1)) ^ q' := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 ^ q' * (2 ^ q' * (1 ^ q' + (|fv x| ^ (pMax - 1)) ^ q')) := by
          gcongr
          exact add_rpow_le_two_rpow_mul_add zero_le_one (Real.rpow_nonneg (abs_nonneg _) _)
            hq'_pos.le
      _ = 4 ^ q' * (1 + |fv x| ^ pMax) := by
          rw [Real.one_rpow, ← Real.rpow_mul (abs_nonneg _), hmul, ← mul_assoc,
            ← Real.mul_rpow (by norm_num) (by norm_num)]
          norm_num
  have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun s ↦ F s x) (𝓝[Ici 0] t) (𝓝 0) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hp_cont_s : ContinuousWithinAt (fun s ↦ p x s) (Ici 0) t :=
      (hp.2.2.2.2.2.1 (x, t) ⟨subset_closure hx, ht⟩).comp
        (continuousWithinAt_const.prodMk continuousWithinAt_id)
        fun s hs ↦ ⟨subset_closure hx, hs⟩
    have hN_lim : Tendsto (fun s ↦ nonlinFn p s fv x) (𝓝[Ici 0] t) (𝓝 (nonlinFn p t fv x)) := by
      by_cases ha : fv x = 0
      · have heq : ∀ᶠ s in 𝓝[Ici 0] t, nonlinFn p s fv x = 0 :=
          Filter.Eventually.of_forall fun _ ↦ by simp only [nonlinFn_apply, ha, mul_zero]
        rw [show nonlinFn p t fv x = 0 by simp only [nonlinFn_apply, ha, mul_zero]]
        exact tendsto_const_nhds.congr' (heq.mono fun _ h ↦ h.symm)
      · have hpos : 0 < |fv x| := abs_pos.mpr ha
        have hpow : Tendsto (fun s ↦ |fv x| ^ (p x s - 2)) (𝓝[Ici 0] t)
            (𝓝 (|fv x| ^ (p x t - 2))) :=
          tendsto_const_nhds.rpow (hp_cont_s.sub (tendsto_const_nhds (x := (2 : ℝ))))
            (Or.inl hpos.ne')
        simpa only [nonlinFn_apply] using hpow.mul (tendsto_const_nhds (x := fv x))
    have hsub_lim : Tendsto (fun s ↦ |nonlinFn p s fv x - nonlinFn p t fv x| ^ q')
        (𝓝[Ici 0] t) (𝓝 (|nonlinFn p t fv x - nonlinFn p t fv x| ^ q')) :=
      ((hN_lim.sub (tendsto_const_nhds (x := nonlinFn p t fv x))).abs).rpow_const
        (Or.inr hq'_pos.le)
    simpa only [F, sub_self, abs_zero, Real.zero_rpow hq'_pos.ne'] using hsub_lim
  have hint_lim : Tendsto (fun s ↦ ∫ x, F s x ∂μ) (𝓝[Ici 0] t) (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence bound hF_m hF_b hbound_i hF_lim
  simpa only [Real.zero_rpow (by positivity : (1 / q' : ℝ) ≠ 0)] using
    hint_lim.rpow_const (p := 1 / q') (Or.inr (by positivity))

/-- Product integrability on `Ω` from `L^{q'}(Ω)` and `L^q(Ω)` membership. -/
theorem integrableOn_mul_of_rpow {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {q : ℝ} (hq2 : 2 < q)
    {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_m : AEStronglyMeasurable g (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hh_m : AEStronglyMeasurable h (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hg_i : IntegrableOn (fun x ↦ |g x| ^ (q / (q - 1))) (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hh_i : IntegrableOn (fun x ↦ |h x| ^ q) (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IntegrableOn (fun x ↦ g x * h x) (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  set q' : ℝ := q / (q - 1)
  have hconj : Real.HolderConjugate q' q := (holderConjugate_q_q' hq2).symm
  refine ((hg_i.div_const q').add (hh_i.div_const q)).mono' (hg_m.mul hh_m) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact Real.young_inequality_of_nonneg (abs_nonneg _) (abs_nonneg _) hconj

/-- Hölder inequality on `Ω` between `L^{q'}(Ω)` and `L^q(Ω)`. -/
theorem abs_integral_mul_le_rpow {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {q : ℝ} (hq2 : 2 < q)
    {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_m : AEStronglyMeasurable g (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hh_m : AEStronglyMeasurable h (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hg_i : IntegrableOn (fun x ↦ |g x| ^ (q / (q - 1))) (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hh_i : IntegrableOn (fun x ↦ |h x| ^ q) (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), g x * h x| ≤
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |g x| ^ (q / (q - 1))) ^ (1 / (q / (q - 1))) *
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |h x| ^ q) ^ (1 / q) := by
  set q' : ℝ := q / (q - 1)
  have hq'_pos : 0 < q' := div_pos (by linarith) (by linarith)
  have hconj : Real.HolderConjugate q' q := (holderConjugate_q_q' hq2).symm
  have hg_mem : MemLp (fun x ↦ |g x|) (ENNReal.ofReal q')
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    memLp_of_integrable_abs_rpow hq'_pos hg_m.norm
      (hg_i.congr (.of_forall fun _ ↦ by simp only [abs_abs]))
  have hh_mem : MemLp (fun x ↦ |h x|) (ENNReal.ofReal q)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    memLp_of_integrable_abs_rpow (by linarith) hh_m.norm
      (hh_i.congr (.of_forall fun _ ↦ by simp only [abs_abs]))
  have hnorm_le : |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), g x * h x| ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |g x| * |h x| := by
    simpa only [Real.norm_eq_abs, abs_mul] using
      norm_integral_le_integral_norm (f := fun x ↦ g x * h x)
        (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
  exact hnorm_le.trans (integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (.of_forall fun _ ↦ abs_nonneg _) (.of_forall fun _ ↦ abs_nonneg _) hg_mem hh_mem)

end Papers.arxiv_2506_04498
