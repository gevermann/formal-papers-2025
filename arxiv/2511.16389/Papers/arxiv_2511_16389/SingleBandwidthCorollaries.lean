module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Birke, Tim Greger, "Bias Reduction
   for nonparametric Estimators applied to functional Data Analysis", arXiv:2511.16389 (v1),
   https://arxiv.org/abs/2511.16389. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16389.GeneralBiasReduction
public import Papers.arxiv_2511_16389.SingleBandwidthSpecializations

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Fourth-Order Density Expansion & Single-Bandwidth Corollaries

Formalizes the fourth-order Parzen--Rosenblatt conditional density Taylor expansion, shared
oracle and conditional density expansion helpers, and the single-bandwidth bias expansions for
functional regression, conditional CDF, and conditional density estimation (Corollary 3.2) of
Birke and Greger (`arXiv:2511.16389v1`) in Lean with standard axioms.

## Source correspondence

From `biasreduct_check.2_eingereicht.tex` (`arXiv:2511.16389v1`):
- Corollary 3.2 (lines 348--364): `bias_regKernelEst`, `bias_cdfKernelEst`, `bias_densKernelEst`.
- Fourth-order Parzen--Rosenblatt Taylor expansion (lines 768--776):
  `condDensityRemainder_fourthOrder`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Asymptotics ENNReal NNReal

namespace Papers.arxiv_2511_16389

/-! ### 1. Fourth-Order Parzen--Rosenblatt Conditional Density Taylor Expansion -/

section FourthOrderDensityTaylor

/-- Fourth-order Parzen--Rosenblatt conditional density Taylor expansion:
$$\int_{\mathbb{R}} b^{-1} K_0\!\left(\frac{y - u}{b}\right) f(x, u)\,\mathrm{d}u - f(x, y) =
\frac{1}{2} \partial_y^2 f(x, y) \left(\int v^2 K_0(v)\,\mathrm{d}v\right) b^2 +
\frac{1}{24} \partial_y^4 f(x, y) \left(\int v^4 K_0(v)\,\mathrm{d}v\right) b^4 +
\mathrm{rem}_4(x, b),$$
with uniform bound $|\mathrm{rem}_4(x, b)| \le \frac{1}{12} M (\int v^4 K_0(v)\,\mathrm{d}v) b^4$
on $U \times (0, \delta]$ and locally uniform $o(b^4)$ decay near $(\chi, y)$. -/
theorem condDensityRemainder_fourthOrder {E : Type*} [NormedAddCommGroup E]
    {K₀ : ℝ → ℝ} (hK₀ : IsSecondOrderSymmKernel K₀)
    {f : E → ℝ → ℝ} {U : Set E} {χ : E} {y δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hf_smooth : ∀ x ∈ U, ContDiffOn ℝ 4 (f x) (Metric.ball y (2 * δ)))
    (hf_d4_bdd : ∀ x ∈ U, ∀ u ∈ Metric.closedBall y δ, |iteratedDeriv 4 (f x) u| ≤ M)
    (hf_d4_cont : ContinuousAt (fun p : E × ℝ ↦ iteratedDeriv 4 (f p.1) p.2) (χ, y)) :
    ∃ rem₄ : E → ℝ → ℝ,
      (∀ x ∈ U, ∀ b, 0 < b → b ≤ δ →
        (∫ u, b⁻¹ * K₀ ((y - u) / b) * f x u) - f x y =
          (1 / 2) * iteratedDeriv 2 (f x) y * (∫ v, v ^ 2 * K₀ v) * b ^ 2 +
            (1 / 24) * iteratedDeriv 4 (f x) y * (∫ v, v ^ 4 * K₀ v) * b ^ 4 + rem₄ x b) ∧
      (∀ x ∈ U, ∀ b, 0 < b → b ≤ δ →
        |rem₄ x b| ≤ (1 / 12) * M * (∫ v, v ^ 4 * K₀ v) * b ^ 4) ∧
      (∀ ε > 0, ∃ δ₀ > 0, δ₀ ≤ δ ∧
        ∀ x ∈ U, ‖x - χ‖ ≤ δ₀ → ∀ b, 0 < b → b ≤ δ₀ →
          |rem₄ x b| ≤ ε * (∫ v, v ^ 4 * K₀ v) * b ^ 4) := by
  let poly₄ : E → ℝ → ℝ → ℝ := fun x b v ↦
    -deriv (f x) y * v * b + (1 / 2) * iteratedDeriv 2 (f x) y * v ^ 2 * b ^ 2 -
      (1 / 6) * iteratedDeriv 3 (f x) y * v ^ 3 * b ^ 3 +
      (1 / 24) * iteratedDeriv 4 (f x) y * v ^ 4 * b ^ 4
  let rem₄ : E → ℝ → ℝ := fun x b ↦ ∫ v, K₀ v * ((f x (y - v * b) - f x y) - poly₄ x b v)
  have hsub_open : Metric.closedBall y δ ⊆ Metric.ball y (2 * δ) :=
    Metric.closedBall_subset_ball (by linarith)
  have hK₀_bdd : ∃ M₀, ∀ t, |K₀ t| ≤ M₀ :=
    ⟨hK₀.exists_le.choose, fun t ↦ by
      rw [abs_of_nonneg (hK₀.2.1 t)]; exact hK₀.exists_le.choose_spec.2 t⟩
  have hbound_eta : ∀ x ∈ U, ∀ b, 0 < b → b ≤ δ → ∀ η ≥ 0,
      (∀ u ∈ Metric.closedBall y b, |iteratedDeriv 4 (f x) u - iteratedDeriv 4 (f x) y| ≤ η) →
      (∫ u, b⁻¹ * K₀ ((y - u) / b) * f x u) - f x y =
        (1 / 2) * iteratedDeriv 2 (f x) y * (∫ v, v ^ 2 * K₀ v) * b ^ 2 +
          (1 / 24) * iteratedDeriv 4 (f x) y * (∫ v, v ^ 4 * K₀ v) * b ^ 4 + rem₄ x b ∧
      |rem₄ x b| ≤ (1 / 24) * η * (∫ v, v ^ 4 * K₀ v) * b ^ 4 := by
    intro x hxU b hb hbδ η hη hη_bdd
    have hf_cont : ContinuousOn (f x) (Metric.closedBall y δ) :=
      (hf_smooth x hxU).continuousOn.mono hsub_open
    have hcov := integral_kernel_mul_density_eq K₀ (f x) (y := y) hb
    have hi_shift := integrable_kernel_mul_density_shift hK₀.1 hK₀.measurable hK₀_bdd hb hbδ hf_cont
    have hi_const : Integrable (fun v ↦ K₀ v * f x y) volume := hK₀.integrable.mul_const (f x y)
    let g₁ : ℝ → ℝ := fun v ↦ (-deriv (f x) y * b) * (v * K₀ v)
    let g₂ : ℝ → ℝ := fun v ↦ ((1 / 2) * iteratedDeriv 2 (f x) y * b ^ 2) * (v ^ 2 * K₀ v)
    let g₃ : ℝ → ℝ := fun v ↦ (-(1 / 6) * iteratedDeriv 3 (f x) y * b ^ 3) * (v ^ 3 * K₀ v)
    let g₄ : ℝ → ℝ := fun v ↦ ((1 / 24) * iteratedDeriv 4 (f x) y * b ^ 4) * (v ^ 4 * K₀ v)
    have hi1 : Integrable g₁ volume :=
      (hK₀.integrable_pow_mul 1 |>.congr (.of_forall fun v ↦ by simp)).const_mul _
    have hi2 : Integrable g₂ volume := (hK₀.integrable_pow_mul 2).const_mul _
    have hi3 : Integrable g₃ volume := (hK₀.integrable_pow_mul 3).const_mul _
    have hi4 : Integrable g₄ volume := (hK₀.integrable_pow_mul 4).const_mul _
    have heq : (fun v ↦ K₀ v * poly₄ x b v) = (g₁ + g₂) + (g₃ + g₄) := by
      ext v; simp only [Pi.add_apply, g₁, g₂, g₃, g₄, poly₄]; ring
    have hi_poly : Integrable (fun v ↦ K₀ v * poly₄ x b v) volume :=
      heq ▸ (hi1.add hi2).add (hi3.add hi4)
    have hpoly_int : ∫ v, K₀ v * poly₄ x b v =
        (1 / 2) * iteratedDeriv 2 (f x) y * (∫ v, v ^ 2 * K₀ v) * b ^ 2 +
          (1 / 24) * iteratedDeriv 4 (f x) y * (∫ v, v ^ 4 * K₀ v) * b ^ 4 := by
      rw [heq]
      change (∫ v, (g₁ + g₂) v + (g₃ + g₄) v) = _
      rw [integral_add (hi1.add hi2) (hi3.add hi4)]
      change (∫ v, g₁ v + g₂ v) + (∫ v, g₃ v + g₄ v) = _
      rw [integral_add hi1 hi2, integral_add hi3 hi4]
      dsimp [g₁, g₂, g₃, g₄]
      rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        hK₀.integral_mul_eq_zero, hK₀.integral_cube_mul_eq_zero]
      ring
    refine ⟨?_, ?_⟩
    · let f_sh : ℝ → ℝ := fun w ↦ K₀ w * f x (y - w * b)
      let f_ct : ℝ → ℝ := fun w ↦ K₀ w * f x y
      let f_pl : ℝ → ℝ := fun w ↦ K₀ w * poly₄ x b w
      have hcongr : (fun v ↦ K₀ v * ((f x (y - v * b) - f x y) - poly₄ x b v)) =
          (f_sh - f_ct) - f_pl := by
        ext v; simp only [Pi.sub_apply, f_sh, f_ct, f_pl]; ring
      dsimp [rem₄]
      rw [hcov, hcongr]
      change _ = _ + ∫ v, (f_sh - f_ct) v - f_pl v
      rw [integral_sub (hi_shift.sub hi_const) hi_poly]
      change _ = _ + ((∫ v, f_sh v - f_ct v) - ∫ v, f_pl v)
      rw [integral_sub hi_shift hi_const]
      dsimp [f_ct, f_pl]
      rw [integral_mul_const, hK₀.integral_eq_one, one_mul, hpoly_int]
      ring
    · have hdom : Integrable (fun v ↦ ((1 / 24) * η * b ^ 4) * (v ^ 4 * K₀ v)) volume :=
        (hK₀.integrable_pow_mul 4).const_mul _
      have hf_smooth_b : ContDiffOn ℝ 4 (f x) (Metric.ball y (2 * b)) :=
        (hf_smooth x hxU).mono (Metric.ball_subset_ball (by linarith))
      calc |rem₄ x b|
          ≤ ∫ v, |K₀ v * ((f x (y - v * b) - f x y) - poly₄ x b v)| := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun v ↦ K₀ v * ((f x (y - v * b) - f x y) - poly₄ x b v))
        _ ≤ ∫ v, ((1 / 24) * η * b ^ 4) * (v ^ 4 * K₀ v) := by
            refine integral_mono ((hi_shift.sub hi_const).sub hi_poly |>.congr
              (.of_forall fun v ↦ by simp only [Pi.sub_apply]; ring)).norm hdom fun v ↦ ?_
            rw [abs_mul, abs_of_nonneg (hK₀.2.1 v)]
            by_cases hv : v ∈ Set.Icc (-1 : ℝ) 1
            · calc K₀ v * |(f x (y - v * b) - f x y) - poly₄ x b v|
                  ≤ K₀ v * ((1 / 24) * η * v ^ 4 * b ^ 4) :=
                    mul_le_mul_of_nonneg_left
                      (taylor_fourthOrder_lagrange_bound hb le_rfl hv hf_smooth_b hη_bdd)
                      (hK₀.2.1 v)
                _ = ((1 / 24) * η * b ^ 4) * (v ^ 4 * K₀ v) := by ring
            · rw [hK₀.1 v hv, zero_mul, mul_zero]; positivity
        _ = (1 / 24) * η * (∫ v, v ^ 4 * K₀ v) * b ^ 4 := by rw [integral_const_mul]; ring
  have h2M : ∀ x ∈ U, ∀ b, 0 < b → b ≤ δ →
      ∀ u ∈ Metric.closedBall y b, |iteratedDeriv 4 (f x) u - iteratedDeriv 4 (f x) y| ≤ 2 * M :=
    fun x hxU b _ hbδ u hu ↦ by
      calc |iteratedDeriv 4 (f x) u - iteratedDeriv 4 (f x) y|
          ≤ |iteratedDeriv 4 (f x) u| + |iteratedDeriv 4 (f x) y| := abs_sub _ _
        _ ≤ M + M := add_le_add (hf_d4_bdd x hxU u (Metric.closedBall_subset_closedBall hbδ hu))
            (hf_d4_bdd x hxU y (Metric.mem_closedBall_self hδ.le))
        _ = 2 * M := by ring
  refine ⟨rem₄,
    fun x hxU b hb hbδ ↦ (hbound_eta x hxU b hb hbδ (2 * M) (by positivity) (h2M x hxU b hb hbδ)).1,
    fun x hxU b hb hbδ ↦
      ((hbound_eta x hxU b hb hbδ (2 * M) (by positivity) (h2M x hxU b hb hbδ)).2).trans_eq
        (by ring),
    fun ε hε ↦ ?_⟩
  obtain ⟨r, hr_pos, hr_bound⟩ := Metric.continuousAt_iff.mp hf_d4_cont (12 * ε) (by positivity)
  let δ₀ : ℝ := min δ (r / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ (half_pos hr_pos)
  refine ⟨δ₀, hδ₀_pos, min_le_left _ _, fun x hxU hxχ b hb hbδ₀ ↦ ?_⟩
  have hbδ : b ≤ δ := hbδ₀.trans (min_le_left _ _)
  have hη_bdd : ∀ u ∈ Metric.closedBall y b,
      |iteratedDeriv 4 (f x) u - iteratedDeriv 4 (f x) y| ≤ 24 * ε := by
    intro u hu
    have hu0 : dist u y ≤ δ₀ := (Metric.mem_closedBall.mp hu).trans hbδ₀
    have hxu : dist (x, u) (χ, y) < r := by
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm]
      exact ⟨hxχ.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_pos)),
        hu0.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_pos))⟩
    have hxy : dist (x, y) (χ, y) < r := by
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_self]
      exact ⟨hxχ.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_pos)), hr_pos⟩
    have h1 := hr_bound hxu
    have h2 := hr_bound hxy
    rw [Real.dist_eq] at h1 h2
    linarith [abs_sub_le (iteratedDeriv 4 (f x) u) (iteratedDeriv 4 (f χ) y)
      (iteratedDeriv 4 (f x) y), abs_sub_comm (iteratedDeriv 4 (f χ) y) (iteratedDeriv 4 (f x) y)]
  exact ((hbound_eta x hxU b hb hbδ (24 * ε) (by positivity) hη_bdd).2).trans_eq (by ring)

end FourthOrderDensityTaylor

/-! ### 2. Shared Helpers & Single-Bandwidth Specializations (Corollary 3.2) -/

section SingleBandwidthCorollaries

/-- Convert a positive sequence $b_n \to 0$ into eventual upper bounds
$\forall^f n,\, b_n \le \delta_0$. -/
theorem tendsto_zero_eventually_le {b : ℕ → ℝ} (hb₀ : ∀ n, 0 < b n)
    (hb_lim : Tendsto b atTop (𝓝 0)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∀ᶠ n in atTop, b n ≤ δ₀ := by
  filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hb_lim δ₀ hδ₀)] with n hbn
  have hd : dist (b n) 0 < δ₀ := hbn
  rw [Real.dist_eq, sub_zero, abs_of_pos (hb₀ n)] at hd
  exact hd.le

/-- Asymptotic $O((n L_\chi(h_n))^{-1})$ bound between the expectation of the functional kernel
estimator and the oracle conditional kernel ratio. -/
theorem bias_sub_oracle_isBigO {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {Φ : ℕ → ℝ → ℝ}
    (hΦ_meas : ∀ n, Measurable (Φ n)) (hΦ_L2 : ∀ n, MemLp (fun ω ↦ Φ n (Y₀ ω)) 2 P)
    {mχ : ℝ} {χ : E} {h : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h)
    (hloc_L2 : ∃ M₂ ≥ 0, ∀ᶠ n in atTop,
      ∫ ω in {ω | ‖X₀ ω - χ‖ ≤ h n}, (Φ n (Y₀ ω) - mχ) ^ 2 ∂P ≤
        M₂ * smallBallProb P X₀ χ (h n)) :
    (fun n ↦
      (∫ ω, (functionalKernelEst K (h n) (Φ n) n X Y χ ω - mχ) ∂P) -
        (∫ ω, (Φ n (Y₀ ω) - mχ) * K (‖X₀ ω - χ‖ / h n) ∂P) /
          (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P))
      =O[atTop] (fun n ↦ ((n : ℝ) * smallBallProb P X₀ χ (h n))⁻¹) := by
  obtain ⟨M₂, hM₂_nn, hloc_ev⟩ := hloc_L2
  let C : ℝ := |mχ| * (8 * (K 0 ^ 2 + K 0 * K 1 / 6) / K 1 ^ 2) +
    ((2 * K 0 ^ 2 / K 1 ^ 2 + 2 * K 0 ^ 3 / K 1 ^ 3 +
        3 * (K 0 / K 1) * (8 * (K 0 ^ 2 + K 0 * K 1 / 6) / K 1 ^ 2) +
        6 * (8 * (K 0 ^ 2 + K 0 * K 1 / 6) / K 1 ^ 2) ^ (3 : ℕ)) *
      Real.sqrt M₂)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [hb.eventually_smallBallProb_pos, hloc_ev] with n ⟨hn1, hL⟩ hloc_n
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv,
    abs_of_pos (mul_pos (Nat.cast_pos.mpr (by omega)) hL), ← div_eq_mul_inv]
  exact abs_bias_sub_oracle_le (mΦ := fun _ ↦ mχ) hn1 hX_meas hY_meas hindep hX₀ hY₀ hid hK
    (hΦ_meas n) (hΦ_L2 n) (hb.1 n) hL hM₂_nn hloc_n

/-- Integrability of $K(\|X_0 - \chi\| / r)$, $\|X_0 - \chi\| K(\|X_0 - \chi\| / r)$, and
$\|X_0 - \chi\|^2 K(\|X_0 - \chi\| / r)$ under $P$ for $r > 0$. -/
theorem integrable_kernel_moments_omega {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → E} (hX₀ : Measurable X₀) {K : ℝ → ℝ}
    (hK : IsOneSidedKernel K) (χ : E) {r : ℝ} (hr : 0 < r) :
    Integrable (fun ω ↦ K (‖X₀ ω - χ‖ / r)) P ∧
    Integrable (fun ω ↦ ‖X₀ ω - χ‖ * K (‖X₀ ω - χ‖ / r)) P ∧
    Integrable (fun ω ↦ ‖X₀ ω - χ‖ ^ 2 * K (‖X₀ ω - χ‖ / r)) P := by
  have hK0 := hK.pos_zero
  have hN : Measurable (fun ω ↦ ‖X₀ ω - χ‖) :=
    (continuous_sub_right χ).norm.measurable.comp hX₀
  have hKω : Measurable (fun ω ↦ K (‖X₀ ω - χ‖ / r)) := hK.measurable.comp (hN.div_const r)
  have h0 : Integrable (fun ω ↦ K (‖X₀ ω - χ‖ / r)) P :=
    Integrable.of_bound hKω.aestronglyMeasurable (K 0) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hK.nonneg _)]; exact hK.le_zero _)
  have h1 : Integrable (fun ω ↦ ‖X₀ ω - χ‖ * K (‖X₀ ω - χ‖ / r)) P := by
    refine Integrable.of_bound (hN.mul hKω).aestronglyMeasurable (r * K 0) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (hK.nonneg _)]
    by_cases hω : ‖X₀ ω - χ‖ ≤ r
    · exact mul_le_mul hω (hK.le_zero _) (hK.nonneg _) hr.le
    · rw [hK.1 _ (fun hm ↦ hω ((div_le_one hr).mp hm.2)), mul_zero]; positivity
  have h2 : Integrable (fun ω ↦ ‖X₀ ω - χ‖ ^ 2 * K (‖X₀ ω - χ‖ / r)) P := by
    refine Integrable.of_bound ((hN.pow_const 2).mul hKω).aestronglyMeasurable (r ^ 2 * K 0)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hK.nonneg _)]
    by_cases hω : ‖X₀ ω - χ‖ ≤ r
    · have hsq : ‖X₀ ω - χ‖ ^ 2 ≤ r ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hr]; exact hω)
      exact mul_le_mul hsq (hK.le_zero _) (hK.nonneg _) (sq_nonneg _)
    · rw [hK.1 _ (fun hm ↦ hω ((div_le_one hr).mp hm.2)), mul_zero]; positivity
  exact ⟨h0, h1, h2⟩

/-- Decompose the oracle conditional kernel expectation along the conditional mean decomposition
$\mathbb{E}[\Phi_n(Y_0) \mid X_0] = m_\Phi(X_0) + R_n(X_0)$. -/
theorem oracle_kernel_decomp {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) {K : ℝ → ℝ} (hK : IsOneSidedKernel K)
    {Φ : ℕ → ℝ → ℝ} {mΦ : E → ℝ} {R : ℕ → E → ℝ} {χ : E} {φ : ℝ → ℝ}
    (hcm : ∀ n, IsCondMeanVersion P X₀ (fun ω ↦ Φ n (Y₀ ω)) (fun x ↦ mΦ x + R n x))
    (hrad : IsCondRadialDiff P X₀ mΦ χ φ) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) :
    (∀ n, Integrable (fun ω ↦ R n (X₀ ω) * K (‖X₀ ω - χ‖ / h n)) P) ∧
    (∀ n,
      (∫ ω, (Φ n (Y₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h n) ∂P) /
        (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) =
      (∫ ω, (mΦ (X₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h n) ∂P) /
        (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) +
      (∫ ω, R n (X₀ ω) * K (‖X₀ ω - χ‖ / h n) ∂P) /
        (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P)) := by
  let gX : ℕ → E → ℝ := fun n x ↦ K (‖x - χ‖ / h n)
  have hgX_meas : ∀ n, Measurable (gX n) := fun n ↦
    hK.measurable.comp (((continuous_sub_right χ).norm.measurable).div_const (h n))
  have hgX_bdd : ∀ n, ∃ M, ∀ x, |gX n x| ≤ M := fun n ↦
    ⟨K 0, fun x ↦ by rw [abs_of_nonneg (hK.nonneg _)]; exact hK.le_zero _⟩
  have hK_ω_int : ∀ n, Integrable (fun ω ↦ K (‖X₀ ω - χ‖ / h n)) P := fun n ↦
    (integrable_kernel_moments_omega hX₀ hK χ (hh n)).1
  have hmΦ_int : ∀ n, Integrable (fun ω ↦ mΦ (X₀ ω) * K (‖X₀ ω - χ‖ / h n)) P := by
    intro n
    have h1 := (hrad.2.2 K hK.measurable ⟨K 0, fun t ↦ by
      rw [abs_of_nonneg (hK.nonneg t)]; exact hK.le_zero t⟩
      (fun t ht ↦ hK.1 t fun hm ↦ ht.not_ge hm.2) (h n) (hh n)).1
    have hcongr : (fun ω ↦ mΦ (X₀ ω) * K (‖X₀ ω - χ‖ / h n)) =
        (fun ω ↦ (mΦ (X₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h n)) +
          (fun ω ↦ mΦ χ * K (‖X₀ ω - χ‖ / h n)) := by
      ext ω; simp only [Pi.add_apply]; ring
    rw [hcongr]; exact h1.add ((hK_ω_int n).const_mul (mΦ χ))
  have hR_int : ∀ n, Integrable (fun ω ↦ R n (X₀ ω) * K (‖X₀ ω - χ‖ / h n)) P := by
    intro n
    have htot := ((hcm n).integrable_mul_comp hX₀ (hgX_meas n) (hgX_bdd n)).2
    have hcongr : (fun ω ↦ R n (X₀ ω) * K (‖X₀ ω - χ‖ / h n)) =
        (fun ω ↦ (mΦ (X₀ ω) + R n (X₀ ω)) * gX n (X₀ ω)) -
          (fun ω ↦ mΦ (X₀ ω) * K (‖X₀ ω - χ‖ / h n)) := by
      ext ω; simp only [Pi.sub_apply, gX]; ring
    rw [hcongr]; exact htot.sub (hmΦ_int n)
  refine ⟨hR_int, fun n ↦ ?_⟩
  have hpull := (hcm n).integral_mul_comp hX₀ (hgX_meas n) (hgX_bdd n)
  have hΦ_int : Integrable (fun ω ↦ Φ n (Y₀ ω) * gX n (X₀ ω)) P :=
    ((hcm n).integrable_mul_comp hX₀ (hgX_meas n) (hgX_bdd n)).1
  let f₁ : Ω → ℝ := fun ω ↦ Φ n (Y₀ ω) * gX n (X₀ ω)
  let f₂ : Ω → ℝ := fun ω ↦ mΦ χ * K (‖X₀ ω - χ‖ / h n)
  let f₃ : Ω → ℝ := fun ω ↦ mΦ (X₀ ω) * K (‖X₀ ω - χ‖ / h n)
  let f₄ : Ω → ℝ := fun ω ↦ R n (X₀ ω) * K (‖X₀ ω - χ‖ / h n)
  have h1 : (fun ω ↦ (Φ n (Y₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h n)) = f₁ - f₂ := by
    ext ω; simp only [Pi.sub_apply, f₁, f₂, gX]; ring
  have h2 : (fun ω ↦ (mΦ (X₀ ω) + R n (X₀ ω)) * gX n (X₀ ω)) = f₃ + f₄ := by
    ext ω; simp only [Pi.add_apply, f₃, f₄, gX]; ring
  have h3 : (fun ω ↦ (mΦ (X₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h n)) = f₃ - f₂ := by
    ext ω; simp only [Pi.sub_apply, f₃, f₂]; ring
  have hnum_eq :
      ∫ ω, (Φ n (Y₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h n) ∂P =
        (∫ ω, (mΦ (X₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h n) ∂P) +
          ∫ ω, R n (X₀ ω) * K (‖X₀ ω - χ‖ / h n) ∂P := by
    rw [h1]
    change ∫ ω, f₁ ω - f₂ ω ∂P = _
    rw [integral_sub hΦ_int ((hK_ω_int n).const_mul (mΦ χ))]
    change (∫ ω, f₁ ω ∂P) - _ = _
    rw [hpull, h2]
    change (∫ ω, f₃ ω + f₄ ω ∂P) - _ = _
    rw [integral_add (hmΦ_int n) (hR_int n), h3]
    change _ = (∫ ω, f₃ ω - f₂ ω ∂P) + _
    rw [integral_sub (hmΦ_int n) ((hK_ω_int n).const_mul (mΦ χ))]
    ring
  rw [hnum_eq, add_div]

/-- Bound the oracle conditional remainder deviation when
$|R_n(x) - R_n(\chi)| \le \varepsilon \rho_n$ holds on
$\{x \mid \|x - \chi\| \le \min(\delta, h_n)\}$. -/
theorem oracle_rem_div_ball_isLittleO {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₀ : Ω → E} (hX₀ : Measurable X₀) {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {χ : E}
    {h ρ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h) (hρ : ∀ n, 0 ≤ ρ n)
    {R : ℕ → E → ℝ}
    (hR_int : ∀ n, Integrable (fun ω ↦ R n (X₀ ω) * K (‖X₀ ω - χ‖ / h n)) P)
    (hR_local : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      ∀ x, ‖x - χ‖ ≤ min δ (h n) → |R n x - R n χ| ≤ ε * ρ n) :
    (fun n ↦
      (∫ ω, R n (X₀ ω) * K (‖X₀ ω - χ‖ / h n) ∂P) / (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) - R n χ)
      =o[atTop] ρ := by
  have hK0_pos : 0 < K 0 := hK.pos_zero
  have hK1_pos : 0 < K 1 := hK.2.2.1
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ_pos, hR_ev⟩ := hR_local (c * K 1 / K 0) (by positivity)
  filter_upwards [hb.eventually_smallBallProb_pos,
    tendsto_zero_eventually_le hb.1 hb.2.1 hδ_pos, hR_ev] with n ⟨_, hL⟩ hh_le_δ hR_n
  have hh : 0 < h n := hb.1 n
  have hK_bds := integral_kernel_bounds_smallBallProb (P := P) (χ := χ) hX₀ hK hh
  have hμK_pos : 0 < ∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P := (mul_pos hK1_pos hL).trans_le hK_bds.1
  obtain ⟨hK_int, _, _⟩ := integrable_kernel_moments_omega (P := P) hX₀ hK χ hh
  let fR : Ω → ℝ := fun ω ↦ R n (X₀ ω) * K (‖X₀ ω - χ‖ / h n)
  let fRc : Ω → ℝ := fun ω ↦ R n χ * K (‖X₀ ω - χ‖ / h n)
  have hcongr : (fun ω ↦ (R n (X₀ ω) - R n χ) * K (‖X₀ ω - χ‖ / h n)) = fR - fRc := by
    ext ω; simp only [Pi.sub_apply, fR, fRc]; ring
  have hsub_int : Integrable (fun ω ↦ (R n (X₀ ω) - R n χ) * K (‖X₀ ω - χ‖ / h n)) P :=
    hcongr ▸ (hR_int n).sub (hK_int.const_mul (R n χ))
  have heq :
      (∫ ω, R n (X₀ ω) * K (‖X₀ ω - χ‖ / h n) ∂P) / (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) - R n χ =
        (∫ ω, (R n (X₀ ω) - R n χ) * K (‖X₀ ω - χ‖ / h n) ∂P) /
          (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) := by
    rw [hcongr]
    change _ = (∫ ω, fR ω - fRc ω ∂P) / _
    rw [integral_sub (hR_int n) (hK_int.const_mul (R n χ))]
    rw [integral_const_mul, sub_div, mul_div_cancel_right₀ _ hμK_pos.ne']
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hρ n), heq, abs_div, abs_of_pos hμK_pos]
  have hnum_le : |∫ ω, (R n (X₀ ω) - R n χ) * K (‖X₀ ω - χ‖ / h n) ∂P| ≤
      (c * K 1 / K 0) * ρ n * ∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P := by
    calc |∫ ω, (R n (X₀ ω) - R n χ) * K (‖X₀ ω - χ‖ / h n) ∂P|
        ≤ ∫ ω, |(R n (X₀ ω) - R n χ) * K (‖X₀ ω - χ‖ / h n)| ∂P := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm fun ω ↦ (R n (X₀ ω) - R n χ) * K (‖X₀ ω - χ‖ / h n)
      _ ≤ ∫ ω, ((c * K 1 / K 0) * ρ n) * K (‖X₀ ω - χ‖ / h n) ∂P := by
          refine integral_mono hsub_int.norm (hK_int.const_mul _) fun ω ↦ ?_
          rw [abs_mul, abs_of_nonneg (hK.nonneg _)]
          by_cases hω : ‖X₀ ω - χ‖ ≤ h n
          · exact mul_le_mul_of_nonneg_right
              (hR_n (X₀ ω) (le_min (hω.trans hh_le_δ) hω)) (hK.nonneg _)
          · rw [hK.1 _ (fun hm ↦ hω ((div_le_one hh).mp hm.2)), mul_zero, mul_zero]
      _ = (c * K 1 / K 0) * ρ n * ∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P := integral_const_mul _ _
  have hρn : 0 ≤ ρ n := hρ n
  calc |∫ ω, (R n (X₀ ω) - R n χ) * K (‖X₀ ω - χ‖ / h n) ∂P| / (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P)
      ≤ ((c * K 1 / K 0) * ρ n * (K 0 * smallBallProb P X₀ χ (h n))) /
          (K 1 * smallBallProb P X₀ χ (h n)) := by
        refine div_le_div₀ (by positivity)
          (hnum_le.trans (mul_le_mul_of_nonneg_left hK_bds.2.1 (by positivity)))
          (mul_pos hK1_pos hL) hK_bds.1
    _ = c * ρ n := by
        have hL_ne : smallBallProb P X₀ χ (h n) ≠ 0 := hL.ne'
        have hK0_ne : K 0 ≠ 0 := hK0_pos.ne'
        have hK1_ne : K 1 ≠ 0 := hK1_pos.ne'
        field_simp

/-- Private first-order radial oracle bias expansion helper. -/
private lemma oracle_radial_bias_firstOrder_isLittleO {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → E} (hX₀ : Measurable X₀) {K : ℝ → ℝ}
    (hK : IsOneSidedKernel K) {mΦ : E → ℝ} {χ : E} {h : ℕ → ℝ}
    (hb : BandwidthSmallBallCond P X₀ χ h) {τ₀ : ℝ → ℝ}
    (hτ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (h n) s) atTop (𝓝 (τ₀ s)))
    {φ : ℝ → ℝ} (hrad : IsCondRadialDiff P X₀ mΦ χ φ) {φ'₀ : ℝ}
    (hφ_deriv : HasDerivWithinAt φ φ'₀ (Set.Ici 0) 0) :
    (fun n ↦
      (∫ ω, (mΦ (X₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h n) ∂P) /
        (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) -
      φ'₀ * (kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * h n) =o[atTop] h := by
  have hτ_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ τ₀ s := fun s hs ↦
    ge_of_tendsto' (hτ s hs) fun n ↦ smallBallRatio_nonneg P X₀ χ (h n) s
  have hM1_pos : 0 < kernelMomentOne K τ₀ := kernelMomentOne_pos hK hτ_nn
  have hK0_pos : 0 < K 0 := hK.pos_zero
  have hK1_pos : 0 < K 1 := hK.2.2.1
  let num : ℕ → ℝ := fun n ↦
    (∫ ω, (‖X₀ ω - χ‖ / h n) * K (‖X₀ ω - χ‖ / h n) ∂P) / smallBallProb P X₀ χ (h n)
  let den : ℕ → ℝ := fun n ↦
    (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) / smallBallProb P X₀ χ (h n)
  have hquot_lim : Tendsto (fun n ↦ num n / den n) atTop
      (𝓝 (kernelMomentZero K τ₀ / kernelMomentOne K τ₀)) :=
    (tendsto_integral_norm_mul_kernel_div_smallBallProb (P := P) (χ := χ) hX₀ hK hb hτ).div
      (tendsto_integral_kernel_div_smallBallProb (P := P) (χ := χ) hX₀ hK hb hτ) hM1_pos.ne'
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hderiv_lim : Tendsto (fun s ↦ φ s / s) (𝓝[Set.Ioi 0] 0) (𝓝 φ'₀) := by
    have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hφ_deriv
    have h_eq : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := Set.ext fun x ↦
      ⟨fun hx ↦ lt_of_le_of_ne hx.1 (Ne.symm hx.2), fun hx ↦ ⟨hx.le, hx.ne'⟩⟩
    rw [h_eq] at h1
    exact h1.congr fun s ↦ by rw [slope_def_field, hrad.1, sub_zero, sub_zero]
  have hε_pos : 0 < c * K 1 / (2 * K 0) := by positivity
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := Metric.tendsto_nhdsWithin_nhds.mp hderiv_lim _ hε_pos
  have hquot_ev : ∀ᶠ n in atTop,
      |φ'₀| * |num n / den n - kernelMomentZero K τ₀ / kernelMomentOne K τ₀| ≤ c / 2 := by
    by_cases hφ0 : φ'₀ = 0
    · exact .of_forall fun n ↦ by simp [hφ0]; linarith
    · have hφ_abs : 0 < |φ'₀| := abs_pos.mpr hφ0
      filter_upwards [eventually_atTop.mpr
        (Metric.tendsto_atTop.mp hquot_lim (c / (2 * |φ'₀|)) (by positivity))] with n hn
      rw [Real.dist_eq] at hn
      calc |φ'₀| * |num n / den n - kernelMomentZero K τ₀ / kernelMomentOne K τ₀|
          ≤ |φ'₀| * (c / (2 * |φ'₀|)) := mul_le_mul_of_nonneg_left hn.le hφ_abs.le
        _ = c / 2 := by field_simp
  filter_upwards [hb.eventually_smallBallProb_pos,
    eventually_atTop.mpr (Metric.tendsto_atTop.mp hb.2.1 δ hδ_pos), hquot_ev]
    with n ⟨_, hL⟩ hh_lt hq_ev
  have hh : 0 < h n := hb.1 n
  have hh_lt_δ : h n < δ := by
    have hdist : dist (h n) 0 < δ := hh_lt
    rwa [Real.dist_eq, sub_zero, abs_of_pos hh] at hdist
  have hK_bds := integral_kernel_bounds_smallBallProb (P := P) (χ := χ) hX₀ hK hh
  have hμK_pos : 0 < ∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P := (mul_pos hK1_pos hL).trans_le hK_bds.1
  have hrad_eq : ∫ ω, (mΦ (X₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h n) ∂P =
      ∫ ω, φ (‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n) ∂P :=
    (hrad.2.2 K hK.measurable ⟨K 0, fun t ↦ by
      rw [abs_of_nonneg (hK.nonneg t)]; exact hK.le_zero t⟩
      (fun t ht ↦ hK.1 t fun hm ↦ ht.not_ge hm.2) (h n) hh).2
  obtain ⟨hK_int, hNK_int, _⟩ := integrable_kernel_moments_omega (P := P) hX₀ hK χ hh
  have hN_meas : Measurable (fun ω ↦ ‖X₀ ω - χ‖) :=
    (continuous_sub_right χ).norm.measurable.comp hX₀
  have hK_meas_ω : Measurable (fun ω ↦ K (‖X₀ ω - χ‖ / h n)) :=
    hK.measurable.comp (hN_meas.div_const (h n))
  have hφK_int : Integrable (fun ω ↦ φ (‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n)) P := by
    refine Integrable.of_bound ((hrad.2.1.comp hN_meas).mul hK_meas_ω).aestronglyMeasurable
      ((|φ'₀| + c * K 1 / (2 * K 0)) * h n * K 0) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _)]
    by_cases hω : ‖X₀ ω - χ‖ ≤ h n
    · have hφ_le : |φ (‖X₀ ω - χ‖)| ≤ (|φ'₀| + c * K 1 / (2 * K 0)) * h n := by
        rcases (norm_nonneg (X₀ ω - χ)).eq_or_lt with hs0 | hs_pos
        · rw [← hs0, hrad.1, abs_zero]; positivity
        · have hd : dist (‖X₀ ω - χ‖) 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; exact hω.trans_lt hh_lt_δ
          have hsub := hδ_bound hs_pos hd
          rw [Real.dist_eq] at hsub
          have h1 : |φ (‖X₀ ω - χ‖) / ‖X₀ ω - χ‖| ≤ |φ'₀| + c * K 1 / (2 * K 0) := by
            linarith [abs_sub_abs_le_abs_sub (φ (‖X₀ ω - χ‖) / ‖X₀ ω - χ‖) φ'₀]
          rw [abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left hω (by positivity))
      exact mul_le_mul hφ_le (hK.le_zero _) (hK.nonneg _) (by positivity)
    · rw [hK.1 _ (fun hm ↦ hω ((div_le_one hh).mp hm.2)), mul_zero]; positivity
  have hrem_int : |∫ ω, (φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n) ∂P| ≤
      (c * K 1 / (2 * K 0)) * ∫ ω, ‖X₀ ω - χ‖ * K (‖X₀ ω - χ‖ / h n) ∂P := by
    calc |∫ ω, (φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n) ∂P|
        ≤ ∫ ω, |(φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n)| ∂P := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            fun ω ↦ (φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n)
      _ ≤ ∫ ω, (c * K 1 / (2 * K 0)) * (‖X₀ ω - χ‖ * K (‖X₀ ω - χ‖ / h n)) ∂P := by
          refine integral_mono ((hφK_int.sub (hNK_int.const_mul φ'₀)).congr
            (.of_forall fun ω ↦ by simp only [Pi.sub_apply]; ring)).norm (hNK_int.const_mul _)
            fun ω ↦ ?_
          rw [abs_mul, abs_of_nonneg (hK.nonneg _)]
          by_cases hω : ‖X₀ ω - χ‖ ≤ h n
          · rcases (norm_nonneg (X₀ ω - χ)).eq_or_lt with hs0 | hs_pos
            · rw [← hs0, hrad.1]; simp
            · have hd : dist (‖X₀ ω - χ‖) 0 < δ := by
                rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; exact hω.trans_lt hh_lt_δ
              have hsub := hδ_bound hs_pos hd
              rw [Real.dist_eq, div_sub' hs_pos.ne', abs_div, abs_of_pos hs_pos,
                div_lt_iff₀ hs_pos, mul_comm ‖X₀ ω - χ‖ φ'₀] at hsub
              calc |φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖| * K (‖X₀ ω - χ‖ / h n)
                  ≤ ((c * K 1 / (2 * K 0)) * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n) :=
                    mul_le_mul_of_nonneg_right hsub.le (hK.nonneg _)
                _ = (c * K 1 / (2 * K 0)) * (‖X₀ ω - χ‖ * K (‖X₀ ω - χ‖ / h n)) := by ring
          · rw [hK.1 _ (fun hm ↦ hω ((div_le_one hh).mp hm.2)), mul_zero, mul_zero]; positivity
      _ = (c * K 1 / (2 * K 0)) * ∫ ω, ‖X₀ ω - χ‖ * K (‖X₀ ω - χ‖ / h n) ∂P :=
          integral_const_mul _ _
  have hNK_le : ∫ ω, ‖X₀ ω - χ‖ * K (‖X₀ ω - χ‖ / h n) ∂P ≤
      h n * (K 0 * smallBallProb P X₀ χ (h n)) := by
    calc ∫ ω, ‖X₀ ω - χ‖ * K (‖X₀ ω - χ‖ / h n) ∂P
        ≤ ∫ ω, h n * K (‖X₀ ω - χ‖ / h n) ∂P := by
          refine integral_mono hNK_int (hK_int.const_mul (h n)) fun ω ↦ ?_
          by_cases hω : ‖X₀ ω - χ‖ ≤ h n
          · exact mul_le_mul_of_nonneg_right hω (hK.nonneg _)
          · rw [hK.1 _ (fun hm ↦ hω ((div_le_one hh).mp hm.2)), mul_zero, mul_zero]
      _ = h n * ∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P := integral_const_mul _ _
      _ ≤ h n * (K 0 * smallBallProb P X₀ χ (h n)) :=
          mul_le_mul_of_nonneg_left hK_bds.2.1 hh.le
  have hterm1 :
      |(∫ ω, (φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n) ∂P) /
        (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P)| ≤ (c / 2) * h n := by
    rw [abs_div, abs_of_pos hμK_pos]
    calc |∫ ω, (φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n) ∂P| /
          (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P)
        ≤ ((c * K 1 / (2 * K 0)) * (h n * (K 0 * smallBallProb P X₀ χ (h n)))) /
            (K 1 * smallBallProb P X₀ χ (h n)) := by
          refine div_le_div₀ (by positivity)
            (hrem_int.trans (mul_le_mul_of_nonneg_left hNK_le hε_pos.le))
            (mul_pos hK1_pos hL) hK_bds.1
      _ = (c / 2) * h n := by
          have hL_ne : smallBallProb P X₀ χ (h n) ≠ 0 := hL.ne'
          have hK0_ne : K 0 ≠ 0 := hK0_pos.ne'
          have hK1_ne : K 1 ≠ 0 := hK1_pos.ne'
          field_simp
  let f₁ : Ω → ℝ := fun ω ↦ φ (‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n)
  let f₂ : Ω → ℝ := fun ω ↦ φ'₀ * (‖X₀ ω - χ‖ * K (‖X₀ ω - χ‖ / h n))
  have hcongr : (fun ω ↦ (φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n)) =
      f₁ - f₂ := by ext ω; simp only [Pi.sub_apply, f₁, f₂]; ring
  have hsub_int : ∫ ω, (φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n) ∂P =
      (∫ ω, φ (‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n) ∂P) -
        φ'₀ * ∫ ω, ‖X₀ ω - χ‖ * K (‖X₀ ω - χ‖ / h n) ∂P := by
    rw [hcongr]
    change ∫ ω, f₁ ω - f₂ ω ∂P = _
    rw [integral_sub hφK_int (hNK_int.const_mul φ'₀)]
    rw [integral_const_mul]
  have hnum_eq : ∫ ω, ‖X₀ ω - χ‖ * K (‖X₀ ω - χ‖ / h n) ∂P =
      h n * (num n * smallBallProb P X₀ χ (h n)) := by
    rw [div_mul_cancel₀ _ hL.ne', ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    have hh_ne : h n ≠ 0 := hh.ne'
    field_simp
  have hden_eq : ∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P = den n * smallBallProb P X₀ χ (h n) :=
    (div_mul_cancel₀ _ hL.ne').symm
  have hsplit :
      (∫ ω, (mΦ (X₀ ω) - mΦ χ) * K (‖X₀ ω - χ‖ / h n) ∂P) / (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) -
        φ'₀ * (kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * h n =
      (∫ ω, (φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n) ∂P) /
          (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) +
        φ'₀ * (num n / den n - kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * h n := by
    rw [hrad_eq, hsub_int, hnum_eq, hden_eq]
    have hL_ne : smallBallProb P X₀ χ (h n) ≠ 0 := hL.ne'
    field_simp; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hh, hsplit]
  calc _ ≤ |(∫ ω, (φ (‖X₀ ω - χ‖) - φ'₀ * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / h n) ∂P) /
          (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P)| +
        |φ'₀ * (num n / den n - kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * h n| :=
        abs_add_le _ _
    _ ≤ (c / 2) * h n + (c / 2) * h n := by
        refine add_le_add hterm1 ?_
        rw [abs_mul, abs_mul, abs_of_pos hh]
        exact mul_le_mul_of_nonneg_right hq_ev hh.le
    _ = c * h n := by ring

/-- Measurability, $L^2$ integrability, and `IsCondMeanVersion` for the Parzen--Rosenblatt
conditional density transform $\Phi_b(u) = b^{-1} K_0((y - u)/b)$. -/
theorem condDensity_isCondMeanVersion {E Ω : Type*}
    [MeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hY₀ : Measurable Y₀)
    {K₀ : ℝ → ℝ} (hK₀ : IsSecondOrderSymmKernel K₀)
    {f : E → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hcd : ProbabilityTheory.IsCondDensity P (MeasurableSpace.comap X₀ inferInstance) Y₀
      (fun ω u ↦ f (X₀ ω) u)) (y : ℝ) :
    (∀ b > 0, Measurable (fun u ↦ b⁻¹ * K₀ ((y - u) / b))) ∧
    (∀ b > 0, MemLp (fun ω ↦ b⁻¹ * K₀ ((y - Y₀ ω) / b)) 2 P) ∧
    (∀ b > 0, IsCondMeanVersion P X₀ (fun ω ↦ b⁻¹ * K₀ ((y - Y₀ ω) / b))
      (fun x ↦ f x y + ((∫ u, b⁻¹ * K₀ ((y - u) / b) * f x u) - f x y))) := by
  have hΦ_meas : ∀ b > 0, Measurable (fun u ↦ b⁻¹ * K₀ ((y - u) / b)) := fun b _ ↦
    measurable_const.mul (hK₀.measurable.comp ((measurable_const.sub measurable_id).div_const b))
  have hΦ_L2 : ∀ b > 0, MemLp (fun ω ↦ b⁻¹ * K₀ ((y - Y₀ ω) / b)) 2 P := by
    intro b hb
    obtain ⟨M₀, _, hM₀⟩ := hK₀.exists_le
    refine MemLp.of_bound ((hΦ_meas b hb).comp hY₀).aestronglyMeasurable (b⁻¹ * M₀)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hb), abs_of_nonneg (hK₀.2.1 _)]
    exact mul_le_mul_of_nonneg_left (hM₀ _) (inv_nonneg.mpr hb.le)
  refine ⟨hΦ_meas, hΦ_L2, fun b hb ↦ ?_⟩
  let Φb : ℝ → ℝ := fun u ↦ b⁻¹ * K₀ ((y - u) / b)
  have hint : Integrable (Φb ∘ Y₀) P := (hΦ_L2 b hb).integrable (by norm_num)
  have hcm0 := isCondMeanVersion_of_isCondDensity (P := P) (X₀ := X₀) (Y₀ := Y₀) (Φ := Φb)
    hf_meas (hΦ_meas b hb) hint hcd
  have heq : (fun x ↦ f x y + ((∫ u, b⁻¹ * K₀ ((y - u) / b) * f x u) - f x y)) =
      fun x ↦ ∫ u, Φb u * f x u := by ext x; dsimp [Φb]; ring
  rwa [heq]

/-- Extract `IsCondMeanVersion` and local $o(b^2)$ bias remainder bounds for the Parzen--Rosenblatt
conditional density transform $\Phi_b(u) = b^{-1} K_0((y - u)/b)$. -/
theorem condDensity_secondOrder_setup {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hY₀ : Measurable Y₀)
    {K₀ : ℝ → ℝ} (hK₀ : IsSecondOrderSymmKernel K₀)
    {f : E → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hcd : ProbabilityTheory.IsCondDensity P (MeasurableSpace.comap X₀ inferInstance) Y₀
      (fun ω u ↦ f (X₀ ω) u))
    {χ : E} {y δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hf_smooth : ∀ x ∈ Metric.closedBall χ δ, ContDiffOn ℝ 2 (f x) (Metric.ball y (2 * δ)))
    (hf_d2_bdd : ∀ x ∈ Metric.closedBall χ δ,
      ∀ u ∈ Metric.closedBall y δ, |iteratedDeriv 2 (f x) u| ≤ M)
    (hf_d2_cont : ContinuousAt (fun p : E × ℝ ↦ iteratedDeriv 2 (f p.1) p.2) (χ, y))
    {b : ℕ → ℝ} (hb₀ : ∀ n, 0 < b n) (hb_lim : Tendsto b atTop (𝓝 0)) :
    ∃ (R : ℝ → E → ℝ) (rem₂ : ℝ → ℝ),
      (∀ b > 0, Measurable (fun u ↦ b⁻¹ * K₀ ((y - u) / b))) ∧
      (∀ b > 0, MemLp (fun ω ↦ b⁻¹ * K₀ ((y - Y₀ ω) / b)) 2 P) ∧
      (∀ b > 0, IsCondMeanVersion P X₀ (fun ω ↦ b⁻¹ * K₀ ((y - Y₀ ω) / b))
        (fun x ↦ f x y + R b x)) ∧
      (∀ b, R b χ = (1 / 2) * iteratedDeriv 2 (f χ) y * (∫ v, v ^ 2 * K₀ v) * b ^ 2 + rem₂ b) ∧
      (fun n ↦ rem₂ (b n)) =o[atTop] (fun n ↦ b n ^ 2) ∧
      (∀ ε > 0, ∃ δ₀ > 0, ∀ᶠ n in atTop,
        ∀ x, ‖x - χ‖ ≤ δ₀ → |R (b n) x - R (b n) χ| ≤ ε * b n ^ 2) ∧
      (∀ b x, R b x = (∫ u, b⁻¹ * K₀ ((y - u) / b) * f x u) - f x y) := by
  obtain ⟨hΦ_meas, hΦ_L2, hcm⟩ := condDensity_isCondMeanVersion hY₀ hK₀ hf_meas hcd y
  obtain ⟨rem, h_exp, _, h_loc⟩ := condDensityRemainder_secondOrder (U := Metric.closedBall χ δ)
    hK₀ hδ hM hf_smooth hf_d2_bdd hf_d2_cont
  let I₂ : ℝ := ∫ v, v ^ 2 * K₀ v
  let R : ℝ → E → ℝ := fun b x ↦ (∫ u, b⁻¹ * K₀ ((y - u) / b) * f x u) - f x y
  let rem₂ : ℝ → ℝ := fun b ↦ R b χ - (1 / 2) * iteratedDeriv 2 (f χ) y * I₂ * b ^ 2
  have hχ_mem : χ ∈ Metric.closedBall χ δ := Metric.mem_closedBall_self hδ.le
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg fun v ↦ mul_nonneg (sq_nonneg v) (hK₀.2.1 v)
  have hloc_ball : ∀ ε > 0, ∃ δ₀ > 0, δ₀ ≤ δ ∧ ∀ b, 0 < b → b ≤ δ₀ →
      |rem₂ b| ≤ ε * b ^ 2 ∧ ∀ x, ‖x - χ‖ ≤ δ₀ → |R b x - R b χ| ≤ ε * b ^ 2 := by
    intro ε hε
    let c : ℝ := ε / ((5 / 2) * I₂ + 1)
    have hc : 0 < c := div_pos hε (by positivity)
    obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hrem_loc⟩ := h_loc c hc
    obtain ⟨r, hr_pos, hr_cont⟩ := Metric.continuousAt_iff.mp hf_d2_cont c hc
    let δ₀ : ℝ := min δ₁ (r / 2)
    have hδ₀_pos : 0 < δ₀ := lt_min hδ₁_pos (half_pos hr_pos)
    refine ⟨δ₀, hδ₀_pos, (min_le_left _ _).trans hδ₁_le, fun b hb hbδ₀ ↦ ?_⟩
    have hbδ₁ : b ≤ δ₁ := hbδ₀.trans (min_le_left _ _)
    have hbδ : b ≤ δ := hbδ₁.trans hδ₁_le
    have hrem₂_eq : rem₂ b = rem χ b := by
      dsimp [rem₂, R, I₂]; rw [h_exp χ hχ_mem b hb hbδ]; ring
    have hremχ := hrem_loc χ hχ_mem (by rw [sub_self, norm_zero]; exact hδ₁_pos.le) b hb hbδ₁
    have hcI : c * I₂ ≤ ε := by
      calc c * I₂ = ε * (I₂ / ((5 / 2) * I₂ + 1)) := by dsimp [c]; ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity)).mpr (by linarith)) hε.le
        _ = ε := mul_one ε
    refine ⟨by rw [hrem₂_eq]; exact hremχ.trans (mul_le_mul_of_nonneg_right hcI (sq_nonneg b)),
      fun x hxχ ↦ ?_⟩
    have hxδ₁ : ‖x - χ‖ ≤ δ₁ := hxχ.trans (min_le_left _ _)
    have hx_mem : x ∈ Metric.closedBall χ δ := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hxδ₁.trans hδ₁_le
    have hremx := hrem_loc x hx_mem hxδ₁ b hb hbδ₁
    have hd2_diff : |iteratedDeriv 2 (f x) y - iteratedDeriv 2 (f χ) y| ≤ c := by
      have hdist : dist (x, y) (χ, y) < r := by
        rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_self]
        exact ⟨hxχ.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_pos)), hr_pos⟩
      have h1 := hr_cont hdist
      rw [Real.dist_eq] at h1
      exact h1.le
    dsimp [R]
    rw [h_exp x hx_mem b hb hbδ, h_exp χ hχ_mem b hb hbδ]
    have hdiff_eq :
        ((1 / 2) * iteratedDeriv 2 (f x) y * I₂ * b ^ 2 + rem x b) -
          ((1 / 2) * iteratedDeriv 2 (f χ) y * I₂ * b ^ 2 + rem χ b) =
        ((1 / 2) * (iteratedDeriv 2 (f x) y - iteratedDeriv 2 (f χ) y) * I₂ * b ^ 2 +
          rem x b) - rem χ b := by ring
    rw [hdiff_eq]
    have h1 : |(1 / 2) * (iteratedDeriv 2 (f x) y - iteratedDeriv 2 (f χ) y) * I₂ * b ^ 2| ≤
        (1 / 2) * c * I₂ * b ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg hI₂_nn, abs_of_nonneg (sq_nonneg b)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hd2_diff (by norm_num)) hI₂_nn) (sq_nonneg b)
    calc |((1 / 2) * (iteratedDeriv 2 (f x) y - iteratedDeriv 2 (f χ) y) * I₂ * b ^ 2 +
            rem x b) - rem χ b|
        ≤ |(1 / 2) * (iteratedDeriv 2 (f x) y - iteratedDeriv 2 (f χ) y) * I₂ * b ^ 2| +
            |rem x b| + |rem χ b| :=
          (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ ((5 / 2) * I₂ + 1) * c * b ^ 2 := by
          linarith [h1, hremx, hremχ, show (5 / 2) * c * I₂ * b ^ 2 ≤ ((5 / 2) * I₂ + 1) * c * b ^ 2
            by nlinarith [hc.le, sq_nonneg b]]
      _ = ε * b ^ 2 := by dsimp [c]; field_simp
  refine ⟨R, rem₂, hΦ_meas, hΦ_L2, hcm, fun b ↦ by dsimp [rem₂, I₂]; ring, ?_, ?_,
    fun _ _ ↦ rfl⟩
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ₀, hδ₀, _, hloc_n⟩ := hloc_ball ε hε
    filter_upwards [tendsto_zero_eventually_le hb₀ hb_lim hδ₀] with n hbn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (b n))]
    exact (hloc_n (b n) (hb₀ n) hbn).1
  · intro ε hε
    obtain ⟨δ₀, hδ₀, _, hloc_n⟩ := hloc_ball ε hε
    refine ⟨δ₀, hδ₀, ?_⟩
    filter_upwards [tendsto_zero_eventually_le hb₀ hb_lim hδ₀] with n hbn
    exact (hloc_n (b n) (hb₀ n) hbn).2

/-- The conditional CDF indicator $u \mapsto \mathbf{1}_{(-\infty, y]}(u)$ composed with $Y_0$
belongs to $L^2(P)$. -/
theorem cdfIndicator_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y₀ : Ω → ℝ} (hY₀ : Measurable Y₀) (y : ℝ) :
    MemLp (fun ω ↦ (Set.Iic y).indicator (1 : ℝ → ℝ) (Y₀ ω)) 2 P :=
  MemLp.of_bound
    ((measurable_const.indicator measurableSet_Iic).comp hY₀).aestronglyMeasurable 1
    (.of_forall fun ω ↦ by by_cases hy : Y₀ ω ∈ Set.Iic y <;> simp [hy])

/-- Uniform local $L^2$ bound for the conditional CDF indicator $\mathbf{1}_{(-\infty, y]}$. -/
theorem cdf_loc_L2_bound {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (y : ℝ) (F : E → ℝ) (χ : E) (r : ℝ) :
    ∫ ω in {ω | ‖X₀ ω - χ‖ ≤ r}, ((Set.Iic y).indicator 1 (Y₀ ω) - F χ) ^ 2 ∂P ≤
      (1 + |F χ|) ^ 2 * smallBallProb P X₀ χ r := by
  have hΦ₀_L2 := cdfIndicator_memLp (P := P) hY₀ y
  have hmeas_set : MeasurableSet {ω | ‖X₀ ω - χ‖ ≤ r} :=
    isClosed_le (continuous_sub_right χ).norm continuous_const |>.measurableSet.preimage hX₀
  have hint : IntegrableOn (fun ω ↦ ((Set.Iic y).indicator (1 : ℝ → ℝ) (Y₀ ω) - F χ) ^ 2)
      {ω | ‖X₀ ω - χ‖ ≤ r} P :=
    (MemLp.integrable_sq (hΦ₀_L2.sub (memLp_const (F χ)))).integrableOn
  calc ∫ ω in {ω | ‖X₀ ω - χ‖ ≤ r}, ((Set.Iic y).indicator 1 (Y₀ ω) - F χ) ^ 2 ∂P
      ≤ ∫ _ in {ω | ‖X₀ ω - χ‖ ≤ r}, (1 + |F χ|) ^ 2 ∂P := by
        refine setIntegral_mono_on hint (integrableOn_const (hs := measure_ne_top P _))
          hmeas_set fun ω _ ↦ ?_
        have h1 : |(Set.Iic y).indicator (1 : ℝ → ℝ) (Y₀ ω)| ≤ 1 := by
          by_cases hy : Y₀ ω ∈ Set.Iic y <;> simp [hy]
        have h2 : |(Set.Iic y).indicator (1 : ℝ → ℝ) (Y₀ ω) - F χ| ≤ 1 + |F χ| := by
          linarith [abs_sub ((Set.Iic y).indicator (1 : ℝ → ℝ) (Y₀ ω)) (F χ), h1]
        nlinarith [abs_nonneg ((Set.Iic y).indicator (1 : ℝ → ℝ) (Y₀ ω) - F χ),
          sq_abs ((Set.Iic y).indicator (1 : ℝ → ℝ) (Y₀ ω) - F χ)]
    _ = (1 + |F χ|) ^ 2 * smallBallProb P X₀ χ r := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, smallBallProb_apply]

/-- Single-bandwidth bias expansion for the functional Nadaraya--Watson regression estimator
$\widehat{r}(\chi)$ (Corollary 3.2(1)):
$$\mathbb{E}[\widehat{r}(\chi) - r(\chi)] =
\varphi'_{\mathrm{reg},\chi}(0) \frac{M_{0,\chi}}{M_{1,\chi}} h_n +
O((n L_\chi(h_n))^{-1}) + o(h_n).$$ -/
theorem bias_regKernelEst {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) (hY₀_L2 : MemLp Y₀ 2 P)
    {r : E → ℝ} (hcm : IsCondMeanVersion P X₀ Y₀ r)
    {χ : E} {h : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h) {τ₀ : ℝ → ℝ}
    (hτ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (h n) s) atTop (𝓝 (τ₀ s)))
    {φ : ℝ → ℝ} (hrad : IsCondRadialDiff P X₀ r χ φ) {φ'₀ : ℝ}
    (hφ_deriv : HasDerivWithinAt φ φ'₀ (Set.Ici 0) 0)
    (hloc_L2 : ∃ M₂ ≥ 0, ∀ᶠ n in atTop,
      ∫ ω in {ω | ‖X₀ ω - χ‖ ≤ h n}, (Y₀ ω - r χ) ^ 2 ∂P ≤ M₂ * smallBallProb P X₀ χ (h n)) :
    ∃ r_ratio r_bias : ℕ → ℝ,
      (∀ n, ∫ ω, (regKernelEst K (h n) n X Y χ ω - r χ) ∂P =
        φ'₀ * (kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * h n +
          r_ratio n + r_bias n) ∧
      r_ratio =O[atTop] (fun n ↦ ((n : ℝ) * smallBallProb P X₀ χ (h n))⁻¹) ∧
      r_bias =o[atTop] h := by
  have hcm' : ∀ n : ℕ, IsCondMeanVersion P X₀ (fun ω ↦ id (Y₀ ω)) (fun x ↦ r x + 0) :=
    fun _ ↦ by simpa using hcm
  obtain ⟨r_ratio, r_bias, hexp, hrat, hbi⟩ := bias_functionalKernelEst (Φ := fun _ ↦ id)
    (R := fun _ _ ↦ 0) hX_meas hY_meas hindep hX₀ hY₀ hid hK (fun _ ↦ measurable_id)
    (fun _ ↦ hY₀_L2) hcm' hb hτ hrad hφ_deriv hloc_L2
    (fun ε hε ↦ ⟨1, zero_lt_one, .of_forall fun n _ _ ↦ by
      simp only [sub_self, abs_zero]; exact mul_nonneg hε.le (hb.1 n).le⟩)
  exact ⟨r_ratio, r_bias, fun n ↦ by simpa [regKernelEst_apply] using hexp n, hrat, hbi⟩

/-- Single-bandwidth bias expansion for the functional conditional CDF estimator
$\widehat{F}_Y^{\mathcal{X}}(\chi, y)$ (Corollary 3.2(2)):
$$\mathbb{E}[\widehat{F}_Y^{\mathcal{X}}(\chi, y) - F_Y^{\mathcal{X}}(\chi, y)] =
\varphi'_{\mathrm{cdf},\chi}(0) \frac{M_{0,\chi}}{M_{1,\chi}} h_n +
O((n L_\chi(h_n))^{-1}) + o(h_n).$$ -/
theorem bias_cdfKernelEst {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {y : ℝ} {F : E → ℝ}
    (hcm : IsCondMeanVersion P X₀ ((Set.Iic y).indicator 1 ∘ Y₀) F)
    {χ : E} {h : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h) {τ₀ : ℝ → ℝ}
    (hτ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (h n) s) atTop (𝓝 (τ₀ s)))
    {φ : ℝ → ℝ} (hrad : IsCondRadialDiff P X₀ F χ φ) {φ'₀ : ℝ}
    (hφ_deriv : HasDerivWithinAt φ φ'₀ (Set.Ici 0) 0) :
    ∃ r_ratio r_bias : ℕ → ℝ,
      (∀ n, ∫ ω, (cdfKernelEst K (h n) n X Y χ y ω - F χ) ∂P =
        φ'₀ * (kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * h n +
          r_ratio n + r_bias n) ∧
      r_ratio =O[atTop] (fun n ↦ ((n : ℝ) * smallBallProb P X₀ χ (h n))⁻¹) ∧
      r_bias =o[atTop] h := by
  let Φ₀ : ℝ → ℝ := (Set.Iic y).indicator 1
  have hΦ₀_meas : Measurable Φ₀ := measurable_const.indicator measurableSet_Iic
  have hcm' : ∀ n : ℕ, IsCondMeanVersion P X₀ (fun ω ↦ Φ₀ (Y₀ ω)) (fun x ↦ F x + 0) :=
    fun _ ↦ by simpa [Φ₀, Function.comp_def] using hcm
  obtain ⟨r_ratio, r_bias, hexp, hrat, hbi⟩ := bias_functionalKernelEst (Φ := fun _ ↦ Φ₀)
    (R := fun _ _ ↦ 0) hX_meas hY_meas hindep hX₀ hY₀ hid hK (fun _ ↦ hΦ₀_meas)
    (fun _ ↦ cdfIndicator_memLp (P := P) hY₀ y) hcm' hb hτ hrad hφ_deriv
    ⟨(1 + |F χ|) ^ 2, sq_nonneg _, .of_forall fun n ↦ cdf_loc_L2_bound hX₀ hY₀ y F χ (h n)⟩
    (fun ε hε ↦ ⟨1, zero_lt_one, .of_forall fun n _ _ ↦ by
      simp only [sub_self, abs_zero]; exact mul_nonneg hε.le (hb.1 n).le⟩)
  exact ⟨r_ratio, r_bias, fun n ↦ by simpa [cdfKernelEst_apply, Φ₀] using hexp n, hrat, hbi⟩

/-- Single-bandwidth bias expansion for the functional double-kernel conditional density
estimator $\widehat{f}_Y^{\mathcal{X}}(\chi, y)$ (Corollary 3.2(3)):
$$\mathbb{E}[\widehat{f}_Y^{\mathcal{X}}(\chi, y) - f_Y^{\mathcal{X}}(\chi, y)] =
\varphi'_{\mathrm{pdf},\chi}(0) \frac{M_{0,\chi}}{M_{1,\chi}} h_n +
\frac{1}{2} \partial_y^2 f_Y^{\mathcal{X}}(\chi, y)
\left(\int v^2 K_0(v)\,\mathrm{d}v\right) b_n^2 +
O((n L_\chi(h_n))^{-1}) + o(h_n) + o(b_n^2).$$ -/
theorem bias_densKernelEst {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K K₀ : ℝ → ℝ} (hK : IsOneSidedKernel K) (hK₀ : IsSecondOrderSymmKernel K₀)
    {f : E → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hcd : ProbabilityTheory.IsCondDensity P (MeasurableSpace.comap X₀ inferInstance) Y₀
      (fun ω u ↦ f (X₀ ω) u))
    {χ : E} {y δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hf_smooth : ∀ x ∈ Metric.closedBall χ δ, ContDiffOn ℝ 2 (f x) (Metric.ball y (2 * δ)))
    (hf_d2_bdd : ∀ x ∈ Metric.closedBall χ δ,
      ∀ u ∈ Metric.closedBall y δ, |iteratedDeriv 2 (f x) u| ≤ M)
    (hf_d2_cont : ContinuousAt (fun p : E × ℝ ↦ iteratedDeriv 2 (f p.1) p.2) (χ, y))
    {h b : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h)
    (hb₀ : ∀ n, 0 < b n) (hb_lim : Tendsto b atTop (𝓝 0))
    {τ₀ : ℝ → ℝ}
    (hτ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (h n) s) atTop (𝓝 (τ₀ s)))
    {φ : ℝ → ℝ} (hrad : IsCondRadialDiff P X₀ (fun x ↦ f x y) χ φ) {φ'₀ : ℝ}
    (hφ_deriv : HasDerivWithinAt φ φ'₀ (Set.Ici 0) 0)
    (hloc_L2 : ∃ M₂ ≥ 0, ∀ᶠ n in atTop,
      ∫ ω in {ω | ‖X₀ ω - χ‖ ≤ h n},
        ((b n)⁻¹ * K₀ ((y - Y₀ ω) / b n) - f χ y) ^ 2 ∂P ≤
        M₂ * smallBallProb P X₀ χ (h n)) :
    ∃ r_ratio r_h r_b2 : ℕ → ℝ,
      (∀ n, ∫ ω, (densKernelEst K K₀ (h n) (b n) n X Y χ y ω - f χ y) ∂P =
        φ'₀ * (kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * h n +
          (1 / 2) * iteratedDeriv 2 (f χ) y * (∫ v, v ^ 2 * K₀ v) * b n ^ 2 +
          r_ratio n + r_h n + r_b2 n) ∧
      r_ratio =O[atTop] (fun n ↦ ((n : ℝ) * smallBallProb P X₀ χ (h n))⁻¹) ∧
      r_h =o[atTop] h ∧
      r_b2 =o[atTop] (fun n ↦ b n ^ 2) := by
  obtain ⟨R, rem₂, hΦ_meas, hΦ_L2, hcm, hRχ, hrem₂_o, hR_loc', _⟩ :=
    condDensity_secondOrder_setup (P := P) (X₀ := X₀) hY₀ hK₀ hf_meas hcd hδ hM
      hf_smooth hf_d2_bdd hf_d2_cont hb₀ hb_lim
  let Φ : ℕ → ℝ → ℝ := fun n u ↦ (b n)⁻¹ * K₀ ((y - u) / b n)
  obtain ⟨hR_int, horacle_dec⟩ := oracle_kernel_decomp (P := P) (X₀ := X₀) (Y₀ := Y₀)
    (Φ := Φ) (R := fun n ↦ R (b n)) hX₀ hK (fun n ↦ hcm (b n) (hb₀ n)) hrad hb.1
  let r_ratio : ℕ → ℝ := fun n ↦
    (∫ ω, (densKernelEst K K₀ (h n) (b n) n X Y χ y ω - f χ y) ∂P) -
      (∫ ω, (Φ n (Y₀ ω) - f χ y) * K (‖X₀ ω - χ‖ / h n) ∂P) /
        (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P)
  let r_h : ℕ → ℝ := fun n ↦
    (∫ ω, (f (X₀ ω) y - f χ y) * K (‖X₀ ω - χ‖ / h n) ∂P) /
      (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) -
    φ'₀ * (kernelMomentZero K τ₀ / kernelMomentOne K τ₀) * h n
  let r_rem : ℕ → ℝ := fun n ↦
    (∫ ω, R (b n) (X₀ ω) * K (‖X₀ ω - χ‖ / h n) ∂P) /
      (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) - R (b n) χ
  refine ⟨r_ratio, r_h, fun n ↦ rem₂ (b n) + r_rem n, fun n ↦ ?_, ?_,
    oracle_radial_bias_firstOrder_isLittleO (P := P) (χ := χ) hX₀ hK hb hτ hrad hφ_deriv,
    hrem₂_o.add (oracle_rem_div_ball_isLittleO (P := P) (χ := χ) hX₀ hK hb
      (fun n ↦ sq_nonneg (b n)) hR_int fun ε hε ↦ let ⟨δ₀, hδ₀, hev⟩ := hR_loc' ε hε
        ⟨δ₀, hδ₀, hev.mono fun _ hn x hx ↦ hn x (hx.trans (min_le_left _ _))⟩)⟩
  · have hr : r_ratio n + (∫ ω, (Φ n (Y₀ ω) - f χ y) * K (‖X₀ ω - χ‖ / h n) ∂P) /
        (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) =
        ∫ ω, (densKernelEst K K₀ (h n) (b n) n X Y χ y ω - f χ y) ∂P := sub_add_cancel _ _
    rw [← hr, horacle_dec n]
    dsimp [r_h, r_rem]
    rw [hRχ (b n)]
    ring
  · dsimp only [r_ratio, densKernelEst_apply, Φ]
    exact bias_sub_oracle_isBigO hX_meas hY_meas hindep hX₀ hY₀ hid hK
      (fun n ↦ hΦ_meas (b n) (hb₀ n)) (fun n ↦ hΦ_L2 (b n) (hb₀ n)) hb hloc_L2

end SingleBandwidthCorollaries

end Papers.arxiv_2511_16389
