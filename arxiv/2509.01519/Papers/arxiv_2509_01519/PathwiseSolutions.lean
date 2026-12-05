module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yang, Jian Wang, "Weak irreducibility
   of stochastic delay differential equation driven by pure jump noise", arXiv:2509.01519,
   https://arxiv.org/abs/2509.01519. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01519.WellPosedness

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pathwise Integral Solutions, Uniqueness, Exponential Chain Rule, and Lipschitz Existence

This module formalizes pathwise càdlàg integral solutions `IsForcedDelaySol` to delay differential
equations with additive càdlàg forcing $y(t) = \xi(0) + \int_0^t f(y_s)\,ds + w(t)$, proves
interval integrability of the drift along càdlàg trajectories, pathwise uniqueness on compact
intervals $[0, T]$ (and globally) under `(H1)`, the Fubini–Tonelli exponential chain rule for
$e^{2rt}\|u(t)\|^2$, and global existence/uniqueness for globally Lipschitz drifts via the
exponentially weighted Banach contraction principle (`arXiv:2509.01519`, Section 3).
-/

@[expose] public section

namespace Papers.arxiv_2509_01519

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction NNReal Topology

section ForcedDelaySol

variable {n : ℕ} {r : ℝ}

/-- Pathwise càdlàg integral solution $y : [0, \infty) \to \mathbb{R}^n$ to the functional
differential equation with initial history $\xi \in D_r$ and additive càdlàg forcing
$w : [0, \infty) \to \mathbb{R}^n$:
$y(t) = \xi(0) + \int_0^t f(y_s)\,ds + w(t)$ for all $t \ge 0$. -/
def IsForcedDelaySol (f : ExpCadlagPath n r → Euc n) (ξ : ExpCadlagPath n r)
    (w : ℝ≥0 → Euc n) (y : ℝ≥0 → Euc n) : Prop :=
  IsCadlag y ∧ ∀ t : ℝ≥0,
    y t = ξ ⟨0, le_rfl⟩ + (∫ s in (0 : ℝ)..(t : ℝ), f (segment ξ y s.toNNReal)) + w t

theorem IsForcedDelaySol.at_zero {f : ExpCadlagPath n r → Euc n} {ξ : ExpCadlagPath n r}
    {w y : ℝ≥0 → Euc n} (hw0 : w 0 = 0) (hy : IsForcedDelaySol f ξ w y) :
    y 0 = ξ ⟨0, le_rfl⟩ := by
  have h0 := hy.2 0
  simp only [hw0, NNReal.coe_zero, intervalIntegral.integral_same, add_zero] at h0
  exact h0

private lemma stronglyMeasurable_of_rightContinuous_real {g : ℝ → Euc n}
    (hg : IsRightContinuous g) : StronglyMeasurable g := by
  let approx : ℕ → ℝ → ℝ := fun m u ↦ ((⌊u * (2 : ℝ) ^ m⌋ : ℤ) + 1 : ℝ) / (2 : ℝ) ^ m
  refine stronglyMeasurable_of_tendsto atTop (f := fun m u ↦ g (approx m u)) (fun m ↦ ?_)
    (tendsto_pi_nhds.mpr fun u ↦ (hg u).tendsto.comp ?_)
  · have hd : Measurable fun k : ℤ ↦ g (((k : ℝ) + 1) / (2 : ℝ) ^ m) := Measurable.of_discrete
    exact hd.stronglyMeasurable.comp_measurable
      (Int.measurable_floor.comp (measurable_id.mul_const _))
  · have hgt : ∀ m, u < approx m u := fun m ↦ by
      dsimp only [approx]; rw [lt_div_iff₀ (by positivity)]; exact Int.lt_floor_add_one _
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_) (Eventually.of_forall hgt)
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩
    have hdiv : (⌊u * (2 : ℝ) ^ m⌋ : ℝ) / (2 : ℝ) ^ m ≤ u :=
      (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)
    have hpow := pow_le_pow_of_le_one (by positivity) (by norm_num : (1 / 2 : ℝ) ≤ 1) hm
    have h2 : approx m u = (⌊u * (2 : ℝ) ^ m⌋ : ℝ) / (2 : ℝ) ^ m + (1 / 2 : ℝ) ^ m := by
      dsimp only [approx]; rw [add_div, one_div_pow]
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hgt m).le)]; linarith

/-- For any càdlàg path $y : [0, \infty) \to \mathbb{R}^n$ with $y(0) = \xi(0)$, the history map
$s \mapsto \text{segment}\,\xi\,y\,s$ is measurable into the cylindrical $\sigma$-algebra on
$D_r$. -/
theorem measurable_segment_nnreal (ξ : ExpCadlagPath n r) {y : ℝ≥0 → Euc n}
    (hy : IsCadlag y) (hy0 : y 0 = ξ ⟨0, le_rfl⟩) :
    Measurable[inferInstance, cylindricalMeasurableSpace n r] (fun s : ℝ≥0 ↦ segment ξ y s) := by
  have hsm : StronglyMeasurable (splicePath ξ y) :=
    stronglyMeasurable_of_rightContinuous_real (isCadlag_splicePath ξ hy hy0).isRightContinuous
  rw [measurable_iff_comap_le]
  refine (MeasurableSpace.comap_iSup (g := fun s : ℝ≥0 ↦ segment ξ y s)
    (m := fun θ : NonposReal ↦
      MeasurableSpace.comap (fun φ : ExpCadlagPath n r ↦ φ θ) inferInstance)).trans_le
    (iSup_le fun θ ↦ ?_)
  rw [MeasurableSpace.comap_comp]; refine Measurable.comap_le ?_
  have heq : ((fun φ : ExpCadlagPath n r ↦ φ θ) ∘ fun s : ℝ≥0 ↦ segment ξ y s) =
      fun s : ℝ≥0 ↦ splicePath ξ y ((s : ℝ) + (θ : ℝ)) :=
    funext fun s ↦ segment_apply hy hy0 s θ
  rw [heq]
  exact hsm.measurable.comp (NNReal.continuous_coe.measurable.add measurable_const)

/-- Under `(H1)`, $s \mapsto f(\text{segment}\,\xi\,y\,s)$ is bounded on every compact interval
$[0, T]$. -/
theorem bddAbove_norm_drift_segment (hr : 0 < r) {f : ExpCadlagPath n r → Euc n}
    (hf : IsLocalLipschitzDrift r f) (ξ : ExpCadlagPath n r) {y : ℝ≥0 → Euc n}
    (hy : IsCadlag y) (hy0 : y 0 = ξ ⟨0, le_rfl⟩) (T : ℝ≥0) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧
      (∀ s ≤ T, ‖segment ξ y s‖ ≤ R) ∧
      (∀ s ≤ T, ‖f (segment ξ y s)‖ ≤ C) := by
  have hcad : IsCadlag fun u : ℝ≥0 ↦ Real.exp (r * (u : ℝ)) * ‖y u‖ :=
    ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).isCadlag).mul
      (hy.continuous_comp continuous_norm)
  obtain ⟨M, hM⟩ := (isBounded_image_of_isCadlag_of_isCompact hcad isCompact_Icc).bddAbove
  let R : ℝ := ‖ξ‖ + max M 0 + 1
  have hR : 0 < R := by linarith [norm_nonneg ξ, le_max_right M 0]
  have hseg_le : ∀ s ≤ T, ‖segment ξ y s‖ ≤ R := fun s hs ↦ by
    have hns := norm_segment_le hr hy hy0 s
    have hexp_le : Real.exp (-r * (s : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) s.2)
    have hsup_le : sSup ((fun u : ℝ≥0 ↦ Real.exp (r * (u : ℝ)) * ‖y u‖) '' Set.Icc 0 s) ≤
        max M 0 := by
      refine csSup_le ⟨_, ⟨0, ⟨le_rfl, s.2⟩, rfl⟩⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      exact (hM ⟨u, ⟨hu.1, hu.2.trans hs⟩, rfl⟩).trans (le_max_left M 0)
    have h1 : Real.exp (-r * (s : ℝ)) * ‖ξ‖ ≤ ‖ξ‖ :=
      mul_le_of_le_one_left (norm_nonneg ξ) hexp_le
    have h2 : Real.exp (-r * (s : ℝ)) *
        sSup ((fun u : ℝ≥0 ↦ Real.exp (r * (u : ℝ)) * ‖y u‖) '' Set.Icc 0 s) ≤ max M 0 :=
      (mul_le_mul_of_nonneg_left hsup_le (Real.exp_pos _).le).trans
        (mul_le_of_le_one_left (le_max_right M 0) hexp_le)
    dsimp only [R]; linarith
  obtain ⟨L, hL_nn, hL⟩ := hf.norm_sub_le hR
  refine ⟨R, ‖f 0‖ + L * R, hR, by positivity, hseg_le, fun s hs ↦ ?_⟩
  have h0_le : ‖(0 : ExpCadlagPath n r)‖ ≤ R := by simpa using hR.le
  calc ‖f (segment ξ y s)‖ ≤ ‖f (segment ξ y s) - f 0‖ + ‖f 0‖ := by
        simpa using norm_add_le (f (segment ξ y s) - f 0) (f 0)
    _ ≤ L * ‖segment ξ y s - 0‖ + ‖f 0‖ := add_le_add_left (hL _ _ (hseg_le s hs) h0_le) _
    _ ≤ ‖f 0‖ + L * R := by rw [sub_zero]; linarith [mul_le_mul_of_nonneg_left (hseg_le s hs) hL_nn]

/-- Under `(H1)` and cylindrical Borel measurability of `f`,
$s \mapsto f(\text{segment}\,\xi\,y\,s)$ is interval integrable on $[0, t]$ for every $t \ge 0$. -/
theorem intervalIntegrable_drift_segment (hr : 0 < r) {f : ExpCadlagPath n r → Euc n}
    (hf : IsLocalLipschitzDrift r f) (hf_meas : Measurable[cylindricalMeasurableSpace n r] f)
    (ξ : ExpCadlagPath n r) {y : ℝ≥0 → Euc n} (hy : IsCadlag y) (hy0 : y 0 = ξ ⟨0, le_rfl⟩)
    (t : ℝ≥0) :
    IntervalIntegrable (fun s : ℝ ↦ f (segment ξ y s.toNNReal)) volume 0 (t : ℝ) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.2)]
  obtain ⟨_, C, _, hC_nn, _, hC⟩ := bddAbove_norm_drift_segment hr hf ξ hy hy0 t
  have hm : Measurable fun s : ℝ ↦ f (segment ξ y s.toNNReal) :=
    hf_meas.comp ((measurable_segment_nnreal ξ hy hy0).comp continuous_real_toNNReal.measurable)
  refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)
    (hC := ENNReal.coe_ne_top)).mono'
    hm.aestronglyMeasurable (ae_restrict_mem measurableSet_Ioc |>.mono fun s hs ↦ ?_)
  exact hC s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)

/-- **Pathwise uniqueness on compact intervals $[0, T]$**: under `(H1)`, if two càdlàg integral
solutions $y_1, y_2$ with initial history $\xi \in D_r$ are driven by forcing terms $w_1, w_2$
that agree on $[0, T]$ with $w_1(0) = w_2(0) = 0$, then $y_1(t) = y_2(t)$ for all $t \in [0, T]$. -/
theorem IsForcedDelaySol.eq_on_Iic (hr : 0 < r) {f : ExpCadlagPath n r → Euc n}
    (hf : IsLocalLipschitzDrift r f) (hf_meas : Measurable[cylindricalMeasurableSpace n r] f)
    {ξ : ExpCadlagPath n r} {w₁ w₂ y₁ y₂ : ℝ≥0 → Euc n}
    (hw₁0 : w₁ 0 = 0) (hw₂0 : w₂ 0 = 0) {T : ℝ≥0} (hw_eq : ∀ t ≤ T, w₁ t = w₂ t)
    (hy₁ : IsForcedDelaySol f ξ w₁ y₁) (hy₂ : IsForcedDelaySol f ξ w₂ y₂) :
    ∀ t ≤ T, y₁ t = y₂ t := by
  have hy₁0 : y₁ 0 = ξ ⟨0, le_rfl⟩ := hy₁.at_zero hw₁0
  have hy₂0 : y₂ 0 = ξ ⟨0, le_rfl⟩ := hy₂.at_zero hw₂0
  obtain ⟨R₁, _, hR₁, _, hseg₁, _⟩ := bddAbove_norm_drift_segment hr hf ξ hy₁.1 hy₁0 T
  obtain ⟨R₂, _, hR₂, _, hseg₂, _⟩ := bddAbove_norm_drift_segment hr hf ξ hy₂.1 hy₂0 T
  let R : ℝ := max R₁ R₂
  have hR : 0 < R := lt_of_lt_of_le hR₁ (le_max_left _ _)
  obtain ⟨L, hL_nn, hL⟩ := hf.norm_sub_le hR
  let K : ℝ := 2 * (L + 1)
  have hK : 0 < K := by positivity
  let Φ : ℝ → ℝ := fun t ↦ sSup ((fun u : ℝ≥0 ↦ ‖y₁ u - y₂ u‖) '' Set.Icc 0 t.toNNReal)
  have hbdd_Φ : ∀ t : ℝ, BddAbove ((fun u : ℝ≥0 ↦ ‖y₁ u - y₂ u‖) '' Set.Icc 0 t.toNNReal) :=
    fun t ↦ (isBounded_image_of_isCadlag_of_isCompact
      ((hy₁.1.sub hy₂.1).continuous_comp continuous_norm) isCompact_Icc).bddAbove
  have hΦ_nonneg : ∀ t : ℝ, 0 ≤ Φ t := fun t ↦
    le_trans (norm_nonneg _) (le_csSup (hbdd_Φ t) ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  have hΦ_mono : Monotone Φ := fun a b hab ↦
    csSup_le_csSup (hbdd_Φ b) ⟨_, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩⟩
      (Set.image_mono (Set.Icc_subset_Icc_right (Real.toNNReal_le_toNNReal hab)))
  have hΦ0 : Φ 0 = 0 := by
    refine le_antisymm (csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩⟩ ?_) (hΦ_nonneg 0)
    rintro _ ⟨u, hu, rfl⟩
    have hu0 : u = 0 := le_antisymm (by simpa using hu.2) hu.1
    subst hu0; simp [hy₁0, hy₂0]
  have hint_diff : ∀ t ≤ T,
      y₁ t - y₂ t = ∫ s in (0 : ℝ)..(t : ℝ),
        (f (segment ξ y₁ s.toNNReal) - f (segment ξ y₂ s.toNNReal)) := fun t ht ↦ by
    rw [hy₁.2 t, hy₂.2 t, hw_eq t ht,
      intervalIntegral.integral_sub
        (intervalIntegrable_drift_segment hr hf hf_meas ξ hy₁.1 hy₁0 t)
        (intervalIntegrable_drift_segment hr hf hf_meas ξ hy₂.1 hy₂0 t)]
    abel
  have hstep : ∀ x z : ℝ, 0 ≤ x → x ≤ z → z ≤ (T : ℝ) → z - x ≤ 1 / K →
      Φ z - Φ x ≤ K * (z - x) * Φ x := by
    intro x z hx hxz hzT hzx
    have hΦz_le : Φ z ≤ Φ x + (L + 1) * (z - x) * Φ z := by
      refine csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      dsimp only
      rcases le_or_gt (u : ℝ) x with hux | hxu
      · have hux' : u ≤ x.toNNReal := (Real.le_toNNReal_iff_coe_le hx).mpr hux
        exact (le_csSup (hbdd_Φ x) ⟨u, ⟨hu.1, hux'⟩, rfl⟩).trans
          (le_add_of_nonneg_right
            (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hxz)) (hΦ_nonneg z)))
      · have huT : u ≤ T := by
          rw [← NNReal.coe_le_coe]
          exact ((Real.le_toNNReal_iff_coe_le (hx.trans hxz)).mp hu.2).trans hzT
        have hxT : x.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hxz.trans hzT)
        have h1 := intervalIntegrable_drift_segment hr hf hf_meas ξ hy₁.1 hy₁0 T
        have h2 := intervalIntegrable_drift_segment hr hf hf_meas ξ hy₂.1 hy₂0 T
        have hsub_int : (y₁ u - y₂ u) - (y₁ x.toNNReal - y₂ x.toNNReal) =
            ∫ s in x..(u : ℝ), (f (segment ξ y₁ s.toNNReal) - f (segment ξ y₂ s.toNNReal)) := by
          rw [hint_diff u huT, hint_diff x.toNNReal hxT, Real.coe_toNNReal x hx,
            ← intervalIntegral.integral_add_adjacent_intervals
              ((h1.sub h2).mono_set (by
                rw [Set.uIcc_of_le hx, Set.uIcc_of_le (show (0 : ℝ) ≤ (T : ℝ) from T.2)]
                exact Set.Icc_subset_Icc le_rfl (hxz.trans hzT)))
              ((h1.sub h2).mono_set (by
                rw [Set.uIcc_of_le hxu.le, Set.uIcc_of_le (show (0 : ℝ) ≤ (T : ℝ) from T.2)]
                exact Set.Icc_subset_Icc hx (NNReal.coe_le_coe.mpr huT)))]
          abel
        have hnorm_u : ‖y₁ u - y₂ u‖ ≤ ‖y₁ x.toNNReal - y₂ x.toNNReal‖ +
            ‖∫ s in x..(u : ℝ), (f (segment ξ y₁ s.toNNReal) - f (segment ξ y₂ s.toNNReal))‖ := by
          rw [← hsub_int]
          simpa using norm_add_le (y₁ x.toNNReal - y₂ x.toNNReal)
            ((y₁ u - y₂ u) - (y₁ x.toNNReal - y₂ x.toNNReal))
        have hint_norm :
            ‖∫ s in x..(u : ℝ), (f (segment ξ y₁ s.toNNReal) - f (segment ξ y₂ s.toNNReal))‖ ≤
              (L + 1) * Φ z * ((u : ℝ) - x) := by
          refine (intervalIntegral.norm_integral_le_of_norm_le_const
            (C := (L + 1) * Φ z) (fun s hs ↦ ?_)).trans_eq ?_
          · rw [Set.uIoc_of_le hxu.le] at hs
            have hsT : s.toNNReal ≤ T :=
              Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans (NNReal.coe_le_coe.mpr huT))
            have hseg_d : ‖segment ξ y₁ s.toNNReal - segment ξ y₂ s.toNNReal‖ ≤ Φ z := by
              have hsq := norm_segment_sub_sq_le hy₁.1 hy₂.1 hy₁0 hy₂0 s.toNNReal
              have hexp_le : Real.exp (-2 * r * (s.toNNReal : ℝ)) ≤ 1 := by
                have hnonneg : 0 ≤ r * (s.toNNReal : ℝ) := mul_nonneg hr.le s.toNNReal.2
                exact Real.exp_le_one_iff.mpr (by linarith)
              have hs_sup : sSup ((fun v : ℝ≥0 ↦ Real.exp (2 * r * (v : ℝ)) * ‖y₁ v - y₂ v‖ ^ 2) ''
                  Set.Icc 0 s.toNNReal) ≤ Real.exp (2 * r * (s.toNNReal : ℝ)) * Φ z ^ 2 := by
                refine csSup_le ⟨_, ⟨0, ⟨le_rfl, s.toNNReal.2⟩, rfl⟩⟩ ?_
                rintro _ ⟨v, hv, rfl⟩
                have hvz : v ≤ z.toNNReal := hv.2.trans (Real.toNNReal_le_toNNReal (hs.2.trans
                  ((Real.le_toNNReal_iff_coe_le (hx.trans hxz)).mp hu.2)))
                have hv_le : ‖y₁ v - y₂ v‖ ≤ Φ z :=
                  le_csSup (hbdd_Φ z) ⟨v, ⟨hv.1, hvz⟩, rfl⟩
                exact mul_le_mul
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hv.2)
                    (by positivity)))
                  (pow_le_pow_left₀ (norm_nonneg _) hv_le 2) (sq_nonneg _) (Real.exp_pos _).le
              have hprod : ‖segment ξ y₁ s.toNNReal - segment ξ y₂ s.toNNReal‖ ^ 2 ≤ Φ z ^ 2 := by
                calc ‖segment ξ y₁ s.toNNReal - segment ξ y₂ s.toNNReal‖ ^ 2
                    ≤ Real.exp (-2 * r * (s.toNNReal : ℝ)) *
                        (Real.exp (2 * r * (s.toNNReal : ℝ)) * Φ z ^ 2) :=
                      hsq.trans (mul_le_mul_of_nonneg_left hs_sup (Real.exp_pos _).le)
                  _ = Φ z ^ 2 := by rw [← mul_assoc, ← Real.exp_add]; simp
              exact (sq_le_sq₀ (norm_nonneg _) (hΦ_nonneg z)).mp hprod
            calc ‖f (segment ξ y₁ s.toNNReal) - f (segment ξ y₂ s.toNNReal)‖
                ≤ L * ‖segment ξ y₁ s.toNNReal - segment ξ y₂ s.toNNReal‖ :=
                  hL _ _ ((hseg₁ _ hsT).trans (le_max_left _ _))
                    ((hseg₂ _ hsT).trans (le_max_right _ _))
              _ ≤ (L + 1) * Φ z :=
                  mul_le_mul (by linarith) hseg_d (norm_nonneg _) (by positivity)
          · rw [abs_of_nonneg (sub_nonneg.mpr hxu.le)]
        have hΦx : ‖y₁ x.toNNReal - y₂ x.toNNReal‖ ≤ Φ x :=
          le_csSup (hbdd_Φ x) ⟨x.toNNReal, ⟨zero_le, le_rfl⟩, rfl⟩
        have huz : (u : ℝ) - x ≤ z - x := by
          linarith [(Real.le_toNNReal_iff_coe_le (hx.trans hxz)).mp hu.2]
        have hmul_le : (L + 1) * Φ z * ((u : ℝ) - x) ≤ (L + 1) * (z - x) * Φ z := by
          have : (L + 1) * Φ z * ((u : ℝ) - x) ≤ (L + 1) * Φ z * (z - x) :=
            mul_le_mul_of_nonneg_left huz (mul_nonneg (by positivity) (hΦ_nonneg z))
          linarith [show (L + 1) * Φ z * (z - x) = (L + 1) * (z - x) * Φ z by ring]
        linarith
    have hhalf : (L + 1) * (z - x) ≤ 1 / 2 := by
      calc (L + 1) * (z - x) ≤ (L + 1) * (1 / (2 * (L + 1))) :=
            mul_le_mul_of_nonneg_left hzx (by positivity)
        _ = 1 / 2 := by field_simp [show L + 1 ≠ 0 by positivity]
    have hΦz_le2 : Φ z ≤ 2 * Φ x := by nlinarith [hΦ_nonneg z]
    have : Φ z - Φ x ≤ (L + 1) * (z - x) * (2 * Φ x) := by
      nlinarith [show 0 ≤ (L + 1) * (z - x) by positivity]
    dsimp only [K]; linarith
  have hcont : ContinuousOn Φ (Set.Icc 0 (T : ℝ)) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    let M₀ : ℝ := Φ (T : ℝ) + 1
    have hM₀ : 0 < M₀ := by linarith [hΦ_nonneg (T : ℝ)]
    refine ⟨min (1 / K) (ε / (K * M₀)), lt_min (one_div_pos.mpr hK) (div_pos hε (by positivity)),
      fun z hz hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rcases le_total x z with hxz | hzx
    · have h1 := hstep x z hx.1 hxz hz.2 ((abs_lt.mp hdist).2.le.trans (min_le_left _ _))
      have h2 := hΦ_mono hxz
      rw [abs_of_nonneg (sub_nonneg.mpr h2)]
      have h3 : Φ x < M₀ := lt_of_le_of_lt (hΦ_mono hx.2) (lt_add_one _)
      have h4 : z - x < ε / (K * M₀) := lt_of_lt_of_le (abs_lt.mp hdist).2 (min_le_right _ _)
      have h5 : K * (z - x) * M₀ < ε := by
        have := (lt_div_iff₀ (by positivity : 0 < K * M₀)).mp h4; linarith
      nlinarith [hΦ_nonneg x]
    · have h1 := hstep z x hz.1 hzx hx.2 (by
        have := (abs_lt.mp hdist).1; linarith [min_le_left (1 / K) (ε / (K * M₀))])
      have h2 := hΦ_mono hzx
      rw [abs_of_nonpos (sub_nonpos.mpr h2), neg_sub]
      have h3 : Φ z < M₀ := lt_of_le_of_lt (hΦ_mono hz.2) (lt_add_one _)
      have h4 : x - z < ε / (K * M₀) := by
        have := (abs_lt.mp hdist).1; linarith [min_le_right (1 / K) (ε / (K * M₀))]
      have h5 : K * (x - z) * M₀ < ε := by
        have := (lt_div_iff₀ (by positivity : 0 < K * M₀)).mp h4; linarith
      nlinarith [hΦ_nonneg z]
  have hgron := le_gronwallBound_of_liminf_deriv_right_le (f' := fun x ↦ K * Φ x)
    (δ := 0) (K := K) (ε := 0) (a := 0) (b := (T : ℝ)) hcont
    (fun x hx r₀ hr₀ ↦ by
      rw [Filter.frequently_iff]
      intro U hU
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hU
      let z := x + min (δ / 2) (min (1 / K) ((T : ℝ) - x))
      have hz_gt : x < z := by
        have : 0 < (T : ℝ) - x := sub_pos.mpr hx.2
        dsimp only [z]; linarith [lt_min (half_pos hδ) (lt_min (one_div_pos.mpr hK) this)]
      have hz_mem : z ∈ U := hδ_sub ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz_gt)]
        dsimp only [z]; linarith [min_le_left (δ / 2) (min (1 / K) ((T : ℝ) - x))], hz_gt⟩
      refine ⟨z, hz_mem, ?_⟩
      have h1 := hstep x z hx.1 hz_gt.le
        (by dsimp only [z]; linarith [min_le_right (1 / K) ((T : ℝ) - x),
          min_le_right (δ / 2) (min (1 / K) ((T : ℝ) - x))])
        (by dsimp only [z]; linarith [min_le_left (1 / K) ((T : ℝ) - x),
          min_le_right (δ / 2) (min (1 / K) ((T : ℝ) - x))])
      have hpos : 0 < z - x := sub_pos.mpr hz_gt
      have hdiv : (z - x)⁻¹ * (Φ z - Φ x) ≤ K * Φ x := by
        rw [inv_mul_le_iff₀ hpos]; linarith
      exact lt_of_le_of_lt hdiv hr₀)
    (by simp [hΦ0])
    (fun _ _ ↦ by ring_nf; exact le_rfl)
  intro t ht
  have hΦt : Φ (t : ℝ) ≤ 0 := by
    simpa [gronwallBound_ε0_δ0] using hgron (t : ℝ) ⟨t.2, NNReal.coe_le_coe.mpr ht⟩
  have hnorm_t : ‖y₁ t - y₂ t‖ ≤ 0 :=
    (le_csSup (hbdd_Φ (t : ℝ)) ⟨t, ⟨zero_le, Real.toNNReal_coe.ge⟩, rfl⟩).trans hΦt
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm_t)

/-- **Global pathwise uniqueness**: under `(H1)`, any two càdlàg integral solutions with the same
initial history $\xi \in D_r$ and additive càdlàg forcing $w$ ($w(0) = 0$) are identical. -/
theorem IsForcedDelaySol.unique (hr : 0 < r) {f : ExpCadlagPath n r → Euc n}
    (hf : IsLocalLipschitzDrift r f) (hf_meas : Measurable[cylindricalMeasurableSpace n r] f)
    {ξ : ExpCadlagPath n r} {w y₁ y₂ : ℝ≥0 → Euc n}
    (hw0 : w 0 = 0) (hy₁ : IsForcedDelaySol f ξ w y₁) (hy₂ : IsForcedDelaySol f ξ w y₂) :
    y₁ = y₂ :=
  funext fun t ↦ hy₁.eq_on_Iic hr hf hf_meas hw0 hw0 (fun _ _ ↦ rfl) hy₂ t le_rfl

end ForcedDelaySol

end Papers.arxiv_2509_01519
