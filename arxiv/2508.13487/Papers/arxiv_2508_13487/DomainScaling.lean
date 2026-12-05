module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Giovanni Giacomin, Enrico
   Valdinoci, "The Lévy flight foraging hypothesis: comparison between stationary distributions
   and anomalous diffusion", arXiv:2508.13487, https://arxiv.org/abs/2508.13487. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strict
public import Papers.arxiv_2508_13487.ConvexFourier

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2508_13487.InfiniteTimeLimit

/-!
# Domain Scaling Monotonicity and One-Dimensional Pessimizers

This module formalizes all three parts of the domain-scaling monotonicity theorem for
$\mathcal{J}^{\Omega_r}(s, T)$, the repaired one-dimensional minimizer statement in a neighborhood
of $s = 1/2$, an explicit counterexample refuting the literal fixed-dilation quantifier order in
the one-dimensional minimizer corollary, and a non-vacuity witness.

## Main declarations

* `Papers.arxiv_2508_13487.strictMonoOn_uniformDiffusiveEfficiency_dilate_large`:
  large-dilation, long-time monotonicity on $(0, 1)$ in all dimensions $n \ge 1$.
* `Papers.arxiv_2508_13487.strictAntiOn_uniformDiffusiveEfficiency_dilate_small`:
  small-dilation decrease on $(0, n/2] \cap (0, 1)$ for every fixed time horizon $T > 0$.
* `Papers.arxiv_2508_13487.exists_one_dim_renormSplit_lower_bound`,
  `Papers.arxiv_2508_13487.strictMonoOn_uniformDiffusiveEfficiency_dilate_one_dim`:
  uniform-in-$\sigma$ 1D derivative lower bound and small-dilation monotonicity on $(\sigma, 1)$
  for $\sigma \in (1/2, 1)$ and large $T$.
* `Papers.arxiv_2508_13487.strictConvex_of_convex_fin1`,
  `Papers.arxiv_2508_13487.exists_globalMinOn_uniformDiffusiveEfficiency_dilate`:
  repaired 1D global minimizer existence on $[1/2, \sigma(T)]$ with $\sigma(T) \to 1/2$ and
  $r_{\Omega, T} \in (0, 1)$ chosen after $T$.
* `Papers.arxiv_2508_13487.unitSymmInterval`,
  `Papers.arxiv_2508_13487.not_corollary33_fixed_r`:
  explicit disproof of the literal fixed-$r_\Omega$ quantifier order on $(-1, 1)$.
* `Papers.arxiv_2508_13487.nonvacuity_theorem32`:
  joint satisfiability witness via the open unit ball in $\mathbb{R}^n$.

## Source correspondence

* `STATIONARY_REVISED.tex` (`arXiv:2508.13487`):
  * Theorem `kkjyyeffcdf5128` (`\eqref{hnbg512dscxpae}`, `\eqref{gnapegcnr30d}`,
    `\eqref{fverd..34}`), lines 513–531 and Appendix `APKmddu0oj4g034JLA`, lines 1134–1302.
  * Corollary `kniredl998` (`\eqref{hbre4352618}`, `\eqref{gllpldmtr}`), lines 564–575 and
    lines 857–889 (repaired quantifier order; literal fixed-$r_\Omega$ order refuted).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_13487

open Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform InnerProductSpace NNReal Pointwise Real

section Helpers

variable {n : ℕ}

private lemma measurable_theta : Measurable theta := by
  have heq : theta = fun x : ℝ ↦ if x = 0 then 0 else (1 - Real.exp (-x) * (x + 1)) / x :=
    funext theta_def
  rw [heq]
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact (by fun_prop : Continuous fun x : ℝ ↦ 1 - Real.exp (-x) * (x + 1)).measurable.div
    measurable_id

private lemma measurable_sigma : Measurable sigma := by
  have heq : sigma = fun x : ℝ ↦ if x = 0 then 1 else (1 - Real.exp (-x)) / x :=
    funext sigma_def
  rw [heq]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    ((measurable_const.sub
      (Real.continuous_exp.comp continuous_neg).measurable).div measurable_id)

private lemma integrable_renormSplit_integrand (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩb : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) (hΩc : Convex ℝ Ω) {s r T : ℝ} (hr : 0 < r) (hT : 0 < T) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      theta (T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) *
        Real.log (r / (2 * Real.pi * ‖ξ‖)) *
        ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2) := by
  have hΩtop : volume Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  set χ : EuclideanSpace ℝ (Fin n) → ℂ := Ω.indicator (fun _ ↦ (1 : ℂ))
  have hχ_cont : Continuous (𝓕 χ) := continuous_fourier_indicator hΩm hΩtop
  have hm_θ : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      theta (T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s))) :=
    measurable_theta.comp
      (measurable_const.mul ((measurable_const.mul continuous_norm.measurable).pow_const (2 * s)))
  have hm_log : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Real.log (r / (2 * Real.pi * ‖ξ‖))) :=
    Real.measurable_log.comp
      (measurable_const.div (measurable_const.mul continuous_norm.measurable))
  refine (integrable_abs_log_mul_fourier_indicator hn hΩb hΩm hΩc hr).mono
    ((hm_θ.mul hm_log).mul (hχ_cont.norm.pow 2).measurable).aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ ?_)
  have harg : 0 ≤ T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s) :=
    mul_nonneg (mul_nonneg hT.le (Real.rpow_nonneg hr.le _))
      (Real.rpow_nonneg (by positivity) _)
  have hθ_le : theta (T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) ≤ 1 :=
    theta_le_one harg
  have hlog_abs : |Real.log (r / (2 * Real.pi * ‖ξ‖))| = |Real.log (2 * Real.pi * ‖ξ‖ / r)| := by
    rw [show r / (2 * Real.pi * ‖ξ‖) = (2 * Real.pi * ‖ξ‖ / r)⁻¹ from (inv_div _ _).symm,
      Real.log_inv, abs_neg]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (theta_nonneg harg), hlog_abs,
    abs_of_nonneg (sq_nonneg ‖𝓕 χ ξ‖),
    Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
  calc theta (T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) *
        |Real.log (2 * Real.pi * ‖ξ‖ / r)| * ‖𝓕 χ ξ‖ ^ 2
      ≤ 1 * |Real.log (2 * Real.pi * ‖ξ‖ / r)| * ‖𝓕 χ ξ‖ ^ 2 := by gcongr
    _ = |Real.log (2 * Real.pi * ‖ξ‖ / r)| * ‖𝓕 χ ξ‖ ^ 2 := by rw [one_mul]

private lemma continuousOn_uniformDiffusiveEfficiency_Icc (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩb : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) {r T : ℝ} (hr : 0 < r) (hT : 0 < T) :
    ContinuousOn (fun s ↦ uniformDiffusiveEfficiency n (dilateSet r Ω) s T) (Icc 0 1) := by
  have hΩtop : volume Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  have hcont : ContinuousOn (fun s ↦ (r ^ n)⁻¹ * (volume.real Ω)⁻¹ ^ 2 *
      renormEfficiency n Ω s r T) (Icc 0 1) :=
    continuousOn_const.mul ((continuousOn_renormEfficiency hn hΩb hΩm hr hT.le).mono
      Icc_subset_Ici_self)
  refine hcont.congr fun s hs ↦ ?_
  exact uniformDiffusiveEfficiency_dilate_eq_renormEfficiency hs.1 hs.2 hr hT hΩm hΩtop

private lemma strictMonoOn_uniformDiffusive_of_renormSplit_pos (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩb : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) (hΩc : Convex ℝ Ω) (hΩpos : 0 < volume Ω)
    {D : Set ℝ} (hD_conv : Convex ℝ D) (hD_sub : D ⊆ Icc 0 1) {r T : ℝ}
    (hr : 0 < r) (hT : 0 < T)
    (hpos : ∀ s ∈ interior D, 0 < renormSplitI n Ω s r T + renormSplitII n Ω s r T) :
    StrictMonoOn (fun s ↦ uniformDiffusiveEfficiency n (dilateSet r Ω) s T) D := by
  have hΩtop : volume Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  have hvol_pos : 0 < volume.real Ω := ENNReal.toReal_pos hΩpos.ne' hΩtop
  have hint_sub : interior D ⊆ Ioo 0 1 := (interior_mono hD_sub).trans_eq interior_Icc
  have hmono_g : StrictMonoOn (fun s ↦ renormEfficiency n Ω s r T) D := by
    refine strictMonoOn_of_deriv_pos hD_conv
      ((continuousOn_renormEfficiency hn hΩb hΩm hr hT.le).mono
        (hD_sub.trans Icc_subset_Ici_self)) fun s hs ↦ ?_
    rw [(hasDerivAt_renormEfficiency hn hΩb hΩm hΩc hr hT (hint_sub hs)).deriv]
    exact mul_pos two_pos (hpos s hs)
  intro s₁ hs₁ s₂ hs₂ hlt
  have hs₁' := hD_sub hs₁
  have hs₂' := hD_sub hs₂
  dsimp only
  rw [uniformDiffusiveEfficiency_dilate_eq_renormEfficiency hs₁'.1 hs₁'.2 hr hT hΩm hΩtop,
    uniformDiffusiveEfficiency_dilate_eq_renormEfficiency hs₂'.1 hs₂'.2 hr hT hΩm hΩtop]
  exact mul_lt_mul_of_pos_left (hmono_g hs₁ hs₂ hlt) (by positivity)

private lemma strictAntiOn_uniformDiffusive_of_renormSplit_neg (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩb : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) (hΩc : Convex ℝ Ω) (hΩpos : 0 < volume Ω)
    {D : Set ℝ} (hD_conv : Convex ℝ D) (hD_sub : D ⊆ Icc 0 1) {r T : ℝ}
    (hr : 0 < r) (hT : 0 < T)
    (hneg : ∀ s ∈ interior D, renormSplitI n Ω s r T + renormSplitII n Ω s r T < 0) :
    StrictAntiOn (fun s ↦ uniformDiffusiveEfficiency n (dilateSet r Ω) s T) D := by
  have hΩtop : volume Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  have hvol_pos : 0 < volume.real Ω := ENNReal.toReal_pos hΩpos.ne' hΩtop
  have hint_sub : interior D ⊆ Ioo 0 1 := (interior_mono hD_sub).trans_eq interior_Icc
  have hanti_g : StrictAntiOn (fun s ↦ renormEfficiency n Ω s r T) D := by
    refine strictAntiOn_of_deriv_neg hD_conv
      ((continuousOn_renormEfficiency hn hΩb hΩm hr hT.le).mono
        (hD_sub.trans Icc_subset_Ici_self)) fun s hs ↦ ?_
    rw [(hasDerivAt_renormEfficiency hn hΩb hΩm hΩc hr hT (hint_sub hs)).deriv]
    exact mul_neg_of_pos_of_neg two_pos (hneg s hs)
  intro s₁ hs₁ s₂ hs₂ hlt
  have hs₁' := hD_sub hs₁
  have hs₂' := hD_sub hs₂
  dsimp only
  rw [uniformDiffusiveEfficiency_dilate_eq_renormEfficiency hs₁'.1 hs₁'.2 hr hT hΩm hΩtop,
    uniformDiffusiveEfficiency_dilate_eq_renormEfficiency hs₂'.1 hs₂'.2 hr hT hΩm hΩtop]
  exact mul_lt_mul_of_pos_left (hanti_g hs₁ hs₂ hlt) (by positivity)

private lemma renormSplitI_eq_ball_one (hn : 0 < n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) {s r T : ℝ} (hr : 0 < r) :
    renormSplitI n Ω s r T = (r / (2 * Real.pi)) ^ n *
      ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        theta (T * ‖η‖ ^ (2 * s)) * (-Real.log ‖η‖) *
          ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ((r / (2 * Real.pi)) • η)‖ ^ 2 := by
  set a : ℝ := r / (2 * Real.pi)
  have ha : 0 < a := by positivity
  have hball : a • Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 = Metric.ball 0 a := by
    ext ξ
    rw [mem_smul_set_iff_inv_smul_mem₀ ha.ne', mem_ball_zero_iff, mem_ball_zero_iff, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ha.le), inv_mul_lt_iff₀ ha, mul_one]
  set f : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦
    theta (T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) *
      Real.log (r / (2 * Real.pi * ‖ξ‖)) * ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2
  have hcov := Measure.setIntegral_comp_smul_of_pos (μ := volume) f
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ha
  rw [finrank_euclideanSpace_fin, hball, smul_eq_mul] at hcov
  rw [renormSplitI_def]
  have hmul : ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) a, f ξ =
      a ^ n * ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, f (a • η) := by
    rw [hcov, ← mul_assoc, mul_inv_cancel₀ (pow_pos ha n).ne', one_mul]
  rw [hmul]
  congr 1
  refine setIntegral_congr_ae measurableSet_ball ?_
  have hne : ∀ᵐ η : EuclideanSpace ℝ (Fin n) ∂volume, η ≠ 0 := by
    rw [ae_iff]; simpa [Set.ofPred_eq_eq_singleton] using volume_singleton_eq_zero hn 0
  filter_upwards [hne] with η hη _
  have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη
  have ha_eq : 2 * Real.pi * ‖a • η‖ = r * ‖η‖ := by
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    dsimp only [a]; field_simp [Real.pi_ne_zero]
  have hrpow_eq : T * r ^ (-2 * s) * (r * ‖η‖) ^ (2 * s) = T * ‖η‖ ^ (2 * s) := by
    rw [Real.mul_rpow hr.le hη_pos.le, ← mul_assoc (T * r ^ (-2 * s)),
      mul_assoc T (r ^ (-2 * s)) (r ^ (2 * s)), ← Real.rpow_add hr,
      show -2 * s + 2 * s = 0 by ring, Real.rpow_zero, mul_one]
  have hlog_eq : Real.log (r / (r * ‖η‖)) = -Real.log ‖η‖ := by
    rw [div_mul_cancel_left₀ hr.ne', Real.log_inv]
  dsimp only [f]
  rw [ha_eq, hrpow_eq, hlog_eq]

end Helpers

/-! ### Theorem 3.2: Monotonicity Under Large and Small Dilations -/

section Theorem32

variable {n : ℕ}

/-- **Theorem 3.2 (Part 1, `\eqref{hnbg512dscxpae}`)**: For any $n \ge 1$ and bounded measurable
strictly convex $\Omega \subset \mathbb{R}^n$ of positive volume, there exists $r_\Omega > 1$
such that $s \mapsto \mathcal{J}^{\Omega_r}(s, T)$ is strictly increasing on $(0, 1)$ whenever
$r > r_\Omega$ and $T \ge r^2$. -/
theorem strictMonoOn_uniformDiffusiveEfficiency_dilate_large (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩb : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) (hΩsc : StrictConvex ℝ Ω) (hΩpos : 0 < volume Ω) :
    ∃ rΩ > (1 : ℝ), ∀ r > rΩ, ∀ T ≥ r ^ 2,
      StrictMonoOn (fun s ↦ uniformDiffusiveEfficiency n (dilateSet r Ω) s T) (Ioo 0 1) := by
  have hΩc : Convex ℝ Ω := hΩsc.convex
  obtain ⟨c_ann, hc_ann, hann⟩ := exists_annulus_weighted_pos hn hΩb hΩm hΩpos
  obtain ⟨C_tail, hC_tail, htail⟩ := exists_dyadic_tail_bound hn hΩb hΩm hΩc
  set rΩ : ℝ := max ((2 * Real.pi) ^ 2) (Real.exp (4 * C_tail / c_ann))
  have hrΩ_ge : (2 * Real.pi) ^ 2 ≤ rΩ := le_max_left _ _
  have hrΩ_gt1 : 1 < rΩ := by
    have h2pi : 1 < 2 * Real.pi := by linarith [Real.pi_gt_three]
    exact lt_of_lt_of_le (one_lt_pow₀ h2pi (by norm_num)) hrΩ_ge
  refine ⟨rΩ, hrΩ_gt1, fun r hr T hT ↦ ?_⟩
  have hr1 : 1 < r := hrΩ_gt1.trans hr
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hT_pos : 0 < T := lt_of_lt_of_le (sq_pos_of_pos hr_pos) hT
  refine strictMonoOn_uniformDiffusive_of_renormSplit_pos hn hΩb hΩm hΩc hΩpos
    (convex_Ioo 0 1) Ioo_subset_Icc_self hr_pos hT_pos fun s hs ↦ ?_
  rw [interior_Ioo] at hs
  set χ : EuclideanSpace ℝ (Fin n) → ℂ := Ω.indicator (fun _ ↦ (1 : ℂ))
  set A : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ Metric.ball 0 (1 / 2)
  set F : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦
    theta (T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) *
      Real.log (r / (2 * Real.pi * ‖ξ‖)) * ‖𝓕 χ ξ‖ ^ 2
  have hF_int : Integrable F volume :=
    integrable_renormSplit_integrand hn hΩb hΩm hΩc hr_pos hT_pos
  have h2pi_le : (2 * Real.pi) ^ 2 ≤ r := hrΩ_ge.trans hr.le
  have hA_sub : A ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / (2 * Real.pi)) :=
    fun ξ hξ ↦ by
    rw [mem_ball_zero_iff]
    exact (mem_ball_zero_iff.mp hξ.1).trans_le
      ((one_le_div (by positivity)).mpr (by nlinarith [Real.pi_pos, h2pi_le]))
  have hF_nn : ∀ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / (2 * Real.pi)), 0 ≤ F ξ :=
    fun ξ hξ ↦ by
      have harg : 0 ≤ T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s) :=
        mul_nonneg (mul_nonneg hT_pos.le (Real.rpow_nonneg hr_pos.le _))
          (Real.rpow_nonneg (by positivity) _)
      have hlog : 0 ≤ Real.log (r / (2 * Real.pi * ‖ξ‖)) := by
        by_cases h0 : ξ = 0
        · simp [h0]
        · exact Real.log_nonneg ((one_le_div (by positivity)).mpr
            ((lt_div_iff₀' (by positivity)).mp (mem_ball_zero_iff.mp hξ)).le)
      exact mul_nonneg (mul_nonneg (theta_nonneg harg) hlog) (sq_nonneg _)
  have hlog_lb : (1 / 2 : ℝ) * Real.log r ≤ Real.log (r / (2 * Real.pi)) := by
    have hlog2 : 2 * Real.log (2 * Real.pi) ≤ Real.log r := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) h2pi_le
    rw [Real.log_div hr_pos.ne' (by positivity)]; linarith
  have hI_pt : ∀ ξ ∈ A,
      (Real.log r / (4 * T)) * (‖𝓕 χ ξ‖ ^ 2 / (2 * Real.pi * ‖ξ‖) ^ (2 * s)) ≤ F ξ :=
    fun ξ hξ ↦ by
      have hξ_lo : 1 / 2 ≤ ‖ξ‖ := not_lt.mp (by simpa [A, mem_ball_zero_iff] using hξ.2)
      have hξ_hi : ‖ξ‖ < 1 := mem_ball_zero_iff.mp hξ.1
      have hpi_le : Real.pi ≤ 2 * Real.pi * ‖ξ‖ := by nlinarith [Real.pi_pos]
      have hx_ge3 : 3 ≤ T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s) := by
        have hT' : r ^ 2 * r ^ (-2 * s) * Real.pi ^ (2 * s) ≤
            T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hT (Real.rpow_nonneg hr_pos.le _))
            (Real.rpow_le_rpow Real.pi_pos.le hpi_le (by linarith [hs.1]))
            (Real.rpow_nonneg Real.pi_pos.le _)
            (mul_nonneg hT_pos.le (Real.rpow_nonneg hr_pos.le _))
        rw [← Real.rpow_two r, ← Real.rpow_add hr_pos,
          show (2 : ℝ) + -2 * s = 2 - 2 * s by ring] at hT'
        refine le_trans ?_ hT'
        rcases le_or_gt s (1 / 2) with hs_le | hs_gt
        · have h1 : 3 ≤ r ^ (2 - 2 * s) := by
            calc (3 : ℝ) ≤ r := by nlinarith [Real.pi_gt_three, h2pi_le]
              _ = r ^ (1 : ℝ) := (Real.rpow_one r).symm
              _ ≤ r ^ (2 - 2 * s) :=
                Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith)
          have h2 : 1 ≤ Real.pi ^ (2 * s) :=
            Real.one_le_rpow (by linarith [Real.pi_gt_three]) (by linarith [hs.1])
          nlinarith
        · have h1 : 1 ≤ r ^ (2 - 2 * s) := Real.one_le_rpow hr1.le (by linarith [hs.2])
          have h2 : 3 ≤ Real.pi ^ (2 * s) := by
            calc (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
              _ = Real.pi ^ (1 : ℝ) := (Real.rpow_one Real.pi).symm
              _ ≤ Real.pi ^ (2 * s) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
          nlinarith
      have hθ := half_inv_le_theta hx_ge3
      have hθ_rw : (2 * (T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)))⁻¹ =
          r ^ (2 * s) / (2 * T * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) := by
        rw [inv_eq_one_div, neg_mul, Real.rpow_neg hr_pos.le]
        have h1 : (2 * Real.pi * ‖ξ‖) ^ (2 * s) ≠ 0 :=
          (Real.rpow_pos_of_pos (by positivity) _).ne'
        have h2 : r ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
        field_simp [hT_pos.ne', h1, h2]
      rw [hθ_rw] at hθ
      have hlog_ξ : (1 / 2 : ℝ) * Real.log r ≤ Real.log (r / (2 * Real.pi * ‖ξ‖)) :=
        hlog_lb.trans (Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hr_pos.le
          (by positivity) (by nlinarith [Real.pi_pos])))
      have hlog_nn : 0 ≤ (1 / 2 : ℝ) * Real.log r :=
        mul_nonneg (by norm_num) (Real.log_nonneg hr1.le)
      have hr_ge1 : 1 ≤ r ^ (2 * s) := Real.one_le_rpow hr1.le (by linarith [hs.1])
      have hθ_nn : 0 ≤ theta (T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) :=
        theta_nonneg (mul_nonneg (mul_nonneg hT_pos.le (Real.rpow_nonneg hr_pos.le _))
          (Real.rpow_nonneg (by positivity) _))
      calc (Real.log r / (4 * T)) * (‖𝓕 χ ξ‖ ^ 2 / (2 * Real.pi * ‖ξ‖) ^ (2 * s))
          = (1 / (2 * T * (2 * Real.pi * ‖ξ‖) ^ (2 * s))) *
              ((1 / 2 : ℝ) * Real.log r) * ‖𝓕 χ ξ‖ ^ 2 := by ring
        _ ≤ (r ^ (2 * s) / (2 * T * (2 * Real.pi * ‖ξ‖) ^ (2 * s))) *
              ((1 / 2 : ℝ) * Real.log r) * ‖𝓕 χ ξ‖ ^ 2 := by gcongr
        _ ≤ F ξ := mul_le_mul_of_nonneg_right (mul_le_mul hθ hlog_ξ hlog_nn hθ_nn) (sq_nonneg _)
  have hI_lb : c_ann * Real.log r / (4 * T) ≤ renormSplitI n Ω s r T := by
    have hA_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (Real.log r / (4 * T)) * (‖𝓕 χ ξ‖ ^ 2 / (2 * Real.pi * ‖ξ‖) ^ (2 * s))) A volume := by
      refine (((integrable_norm_sq_fourier_indicator hΩm hΩb.measure_lt_top.ne).const_mul
        (Real.log r / (4 * T))).integrableOn).mono' ?_ ?_
      · have hcont := (continuous_fourier_indicator hΩm hΩb.measure_lt_top.ne).norm.pow 2
        exact (measurable_const.mul (hcont.measurable.div
          ((measurable_const.mul continuous_norm.measurable).pow_const _))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with ξ hξ
        have hξ_lo : 1 / 2 ≤ ‖ξ‖ := not_lt.mp (by simpa [A, mem_ball_zero_iff] using hξ.2)
        have h1 : 1 ≤ (2 * Real.pi * ‖ξ‖) ^ (2 * s) :=
          Real.one_le_rpow (by nlinarith [Real.pi_gt_three]) (by linarith [hs.1])
        dsimp only [χ]
        rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (Real.log_nonneg hr1.le) (by positivity))
          (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _))), mul_div_assoc']
        exact mul_le_of_le_one_right (mul_nonneg (div_nonneg (Real.log_nonneg hr1.le)
          (by positivity)) (sq_nonneg _)) (inv_le_one_of_one_le₀ h1)
    have hmono1 : (Real.log r / (4 * T)) *
          ∫ ξ in A, ‖𝓕 χ ξ‖ ^ 2 / (2 * Real.pi * ‖ξ‖) ^ (2 * s) ≤ ∫ ξ in A, F ξ := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hA_int hF_int.integrableOn
        (measurableSet_ball.diff measurableSet_ball) hI_pt
    have hmono2 : ∫ ξ in A, F ξ ≤ renormSplitI n Ω s r T := by
      rw [renormSplitI_def]
      exact setIntegral_mono_set hF_int.integrableOn
        ((ae_restrict_iff' measurableSet_ball).mpr (ae_of_all _ hF_nn)) hA_sub.eventuallySubset
    have h1 : c_ann * Real.log r / (4 * T) ≤
        (Real.log r / (4 * T)) * ∫ ξ in A, ‖𝓕 χ ξ‖ ^ 2 / (2 * Real.pi * ‖ξ‖) ^ (2 * s) :=
      (by ring : c_ann * Real.log r / (4 * T) = (Real.log r / (4 * T)) * c_ann).le.trans
        (mul_le_mul_of_nonneg_left (hann s ⟨hs.1.le, hs.2.le⟩)
          (div_nonneg (Real.log_nonneg hr1.le) (by positivity)))
    exact h1.trans (hmono1.trans hmono2)
  have hII_ub : -renormSplitII n Ω s r T ≤ C_tail / (r * T) := by
    rw [neg_renormSplitII_eq_integral]
    have hint_tail : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (1 / T) * (Real.log (2 * Real.pi * ‖ξ‖ / r) * ‖𝓕 χ ξ‖ ^ 2))
        (Metric.ball 0 (r / (2 * Real.pi)))ᶜ volume := by
      refine (((integrable_abs_log_mul_fourier_indicator hn hΩb hΩm hΩc hr_pos).const_mul
        (1 / T)).integrableOn).congr_fun (fun ξ hξ ↦ ?_) measurableSet_ball.compl
      have hle : r / (2 * Real.pi) ≤ ‖ξ‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hξ)
      have h1 : 1 ≤ 2 * Real.pi * ‖ξ‖ / r := (one_le_div hr_pos).mpr
        (by calc r = 2 * Real.pi * (r / (2 * Real.pi)) := by field_simp
          _ ≤ 2 * Real.pi * ‖ξ‖ := mul_le_mul_of_nonneg_left hle (by positivity))
      dsimp only [χ]; rw [abs_of_nonneg (Real.log_nonneg h1)]
    have hpt_II : ∀ ξ ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / (2 * Real.pi)))ᶜ,
        theta (T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) *
          Real.log (2 * Real.pi * ‖ξ‖ / r) * ‖𝓕 χ ξ‖ ^ 2 ≤
          (1 / T) * (Real.log (2 * Real.pi * ‖ξ‖ / r) * ‖𝓕 χ ξ‖ ^ 2) := fun ξ hξ ↦ by
      have hle : r / (2 * Real.pi) ≤ ‖ξ‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hξ)
      have hξ_pos : 0 < ‖ξ‖ := lt_of_lt_of_le (by positivity) hle
      have hx_pos : 0 < T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s) :=
        mul_pos (mul_pos hT_pos (Real.rpow_pos_of_pos hr_pos _))
          (Real.rpow_pos_of_pos (by positivity) _)
      have hratio : 1 ≤ 2 * Real.pi * ‖ξ‖ / r := (one_le_div hr_pos).mpr
        (by calc r = 2 * Real.pi * (r / (2 * Real.pi)) := by field_simp
          _ ≤ 2 * Real.pi * ‖ξ‖ := mul_le_mul_of_nonneg_left hle (by positivity))
      have hx_eq : T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s) =
          T * (2 * Real.pi * ‖ξ‖ / r) ^ (2 * s) := by
        rw [div_eq_inv_mul, Real.mul_rpow (inv_nonneg.mpr hr_pos.le) (by positivity),
          Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le, neg_mul, mul_assoc]
      have hθ_le : theta (T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) ≤ 1 / T := by
        refine (theta_le_inv hx_pos).trans ?_
        rw [hx_eq, inv_eq_one_div]
        exact div_le_div_of_nonneg_left zero_le_one hT_pos
          (le_mul_of_one_le_right hT_pos.le (Real.one_le_rpow hratio (by linarith [hs.1])))
      rw [mul_assoc (theta _)]
      exact mul_le_mul_of_nonneg_right hθ_le (mul_nonneg (Real.log_nonneg hratio) (sq_nonneg _))
    have hmono_II := setIntegral_mono_on ?_ hint_tail measurableSet_ball.compl hpt_II
    · rw [integral_const_mul] at hmono_II
      exact hmono_II.trans ((mul_le_mul_of_nonneg_left (htail r hr1.le) (by positivity)).trans_eq
        (by ring))
    · refine hF_int.neg.integrableOn.congr_fun (fun ξ _ ↦ ?_) measurableSet_ball.compl
      have hlog : Real.log (2 * Real.pi * ‖ξ‖ / r) = -Real.log (r / (2 * Real.pi * ‖ξ‖)) := by
        rw [← Real.log_inv, inv_div]
      rw [Pi.neg_apply]; dsimp only [F]; rw [hlog]; ring
  have hlog_gt : 4 * C_tail / c_ann < Real.log r := by
    rw [Real.lt_log_iff_exp_lt hr_pos]
    exact (le_max_right ((2 * Real.pi) ^ 2) (Real.exp (4 * C_tail / c_ann))).trans_lt hr
  have hnum_pos : 0 < c_ann * Real.log r / 4 - C_tail / r := by
    have h1 := mul_lt_mul_of_pos_left hlog_gt hc_ann
    rw [mul_div_cancel₀ _ hc_ann.ne'] at h1
    have h2 : C_tail / r < C_tail := div_lt_self hC_tail hr1
    linarith
  have hcomb : (c_ann * Real.log r / 4 - C_tail / r) / T ≤
      renormSplitI n Ω s r T + renormSplitII n Ω s r T := by
    rw [sub_div]
    have hI' : c_ann * Real.log r / (4 * T) = (c_ann * Real.log r / 4) / T := by ring
    have hII' : C_tail / (r * T) = (C_tail / r) / T := by ring
    linarith
  exact lt_of_lt_of_le (div_pos hnum_pos hT_pos) hcomb

private lemma theta_annulus_lower_bound {T r s a : ℝ} (hT : 0 < T) (hr0 : 0 < r) (hr1 : r < 1)
    (hs0 : 0 < s) (hs1 : s < 1) (ha_lo : Real.pi ≤ a) (ha_hi : a ≤ 2 * Real.pi) :
    min ((8 * Real.pi ^ 2 * T)⁻¹) (T * Real.exp (-3) / 2) * r ^ (2 * s) ≤
      theta (T * r ^ (-2 * s) * a ^ (2 * s)) := by
  have ha0 : 0 < a := Real.pi_pos.trans_le ha_lo
  set x : ℝ := T * r ^ (-2 * s) * a ^ (2 * s)
  have hx0 : 0 ≤ x := mul_nonneg (mul_nonneg hT.le (Real.rpow_nonneg hr0.le _))
    (Real.rpow_nonneg ha0.le _)
  rcases le_or_gt 3 x with hx3 | hx3
  · have h1 := half_inv_le_theta hx3
    have hpow_le : a ^ (2 * s) ≤ (2 * Real.pi) ^ 2 := by
      calc a ^ (2 * s) ≤ (2 * Real.pi) ^ (2 * s) :=
            Real.rpow_le_rpow ha0.le ha_hi (by linarith)
        _ ≤ (2 * Real.pi) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
        _ = (2 * Real.pi) ^ 2 := Real.rpow_two _
    have hinv_x : (2 * x)⁻¹ = r ^ (2 * s) / (2 * T * a ^ (2 * s)) := by
      dsimp only [x]
      rw [inv_eq_one_div, neg_mul, Real.rpow_neg hr0.le]
      have hA1 : a ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos ha0 _).ne'
      have hA2 : r ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos hr0 _).ne'
      field_simp [hT.ne', hA1, hA2]
    have h2 : (8 * Real.pi ^ 2 * T)⁻¹ * r ^ (2 * s) ≤ (2 * x)⁻¹ := by
      rw [hinv_x, inv_mul_eq_div, div_eq_mul_inv, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr0.le _)
      rw [inv_le_inv₀ (by positivity)
        (mul_pos (mul_pos two_pos hT) (Real.rpow_pos_of_pos ha0 _))]
      nlinarith
    exact ((mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.rpow_nonneg hr0.le _)).trans h2).trans h1
  · have h1 := half_mul_exp_neg_le_theta hx0
    have hexp : Real.exp (-3) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (neg_le_neg hx3.le)
    have hr_le : r ^ (2 * s) ≤ r ^ (-2 * s) := by
      rw [neg_mul, Real.rpow_neg hr0.le]
      have hle1 : r ^ (2 * s) ≤ 1 := Real.rpow_le_one hr0.le hr1.le (by linarith)
      exact hle1.trans (one_le_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos hr0 _, hle1⟩)
    have ha_pow : 1 ≤ a ^ (2 * s) :=
      Real.one_le_rpow (by linarith [Real.pi_gt_three]) (by linarith)
    have hx_lb : T * r ^ (2 * s) ≤ x := by
      calc T * r ^ (2 * s) = T * r ^ (2 * s) * 1 := (mul_one _).symm
        _ ≤ T * r ^ (-2 * s) * a ^ (2 * s) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr_le hT.le) ha_pow zero_le_one
            (mul_nonneg hT.le (Real.rpow_nonneg hr0.le _))
    have h2 : (T * Real.exp (-3) / 2) * r ^ (2 * s) ≤ x / 2 * Real.exp (-x) := by
      calc (T * Real.exp (-3) / 2) * r ^ (2 * s)
          = (T * r ^ (2 * s)) / 2 * Real.exp (-3) := by ring
        _ ≤ (x / 2) * Real.exp (-x) :=
          mul_le_mul (div_le_div_of_nonneg_right hx_lb two_pos.le) hexp (Real.exp_pos _).le
            (div_nonneg hx0 two_pos.le)
    exact ((mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Real.rpow_nonneg hr0.le _)).trans h2).trans h1

private lemma renormSplitI_add_II_neg_small (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩb : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) (hΩc : Convex ℝ Ω) (hΩpos : 0 < volume Ω) :
    ∀ T > (0 : ℝ), ∃ rΩT ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo 0 rΩT,
      ∀ s ∈ Ioo (0 : ℝ) 1, 2 * s ≤ n →
        renormSplitI n Ω s r T + renormSplitII n Ω s r T < 0 := by
  intro T hT
  have hΩtop : volume Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  let χ : EuclideanSpace ℝ (Fin n) → ℂ := Ω.indicator (fun _ ↦ (1 : ℂ))
  let A : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ Metric.ball 0 (1 / 2)
  let K_log : ℝ := ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, -Real.log ‖η‖
  have hK_nn : 0 ≤ K_log := setIntegral_nonneg measurableSet_ball fun η hη ↦ by
    by_cases h0 : η = 0
    · simp [h0]
    · exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg η) (mem_ball_zero_iff.mp hη).le)
  let C_I : ℝ := ((2 * Real.pi)⁻¹) ^ n * (1 / 2) * (volume.real Ω) ^ 2 * K_log
  have hC_I_nn : 0 ≤ C_I := mul_nonneg (mul_nonneg (mul_nonneg
    (pow_nonneg (inv_nonneg.mpr (mul_nonneg two_pos.le Real.pi_pos.le)) n) (by norm_num))
    (sq_nonneg _)) hK_nn
  let c_A : ℝ := ∫ ξ in A, ‖𝓕 χ ξ‖ ^ 2
  have hc_A_pos : 0 < c_A := setIntegral_annulus_fourier_indicator_pos hn hΩb hΩm hΩpos
  let c_T : ℝ := min ((8 * Real.pi ^ 2 * T)⁻¹) (T * Real.exp (-3) / 2)
  have hc_T_pos : 0 < c_T := lt_min (by positivity) (by positivity)
  let rΩT : ℝ := min (1 / 2) (Real.pi * Real.exp (-(C_I * T + 1) / (c_T * c_A)))
  have hrΩT_pos : 0 < rΩT := lt_min (by norm_num) (by positivity)
  have hrΩT_lt1 : rΩT < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨rΩT, ⟨hrΩT_pos, hrΩT_lt1⟩, fun r hr s hs h2sn ↦ ?_⟩
  have hr_pos : 0 < r := hr.1
  have hr_lt1 : r < 1 := hr.2.trans hrΩT_lt1
  have hI_ub : renormSplitI n Ω s r T ≤ C_I * T * r ^ n := by
    rw [renormSplitI_eq_ball_one hn Ω hr_pos]
    let M : ℝ := (1 / 2) * T * (volume.real Ω) ^ 2
    have hpt : ∀ η ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        theta (T * ‖η‖ ^ (2 * s)) * (-Real.log ‖η‖) *
          ‖𝓕 χ ((r / (2 * Real.pi)) • η)‖ ^ 2 ≤ M * (-Real.log ‖η‖) := fun η hη ↦ by
      have hη_lt1 : ‖η‖ < 1 := mem_ball_zero_iff.mp hη
      have hpow_le1 : ‖η‖ ^ (2 * s) ≤ 1 :=
        Real.rpow_le_one (norm_nonneg _) hη_lt1.le (by linarith [hs.1])
      have hθ : theta (T * ‖η‖ ^ (2 * s)) ≤ (1 / 2) * T := by
        refine (theta_le_half_mul
          (mul_nonneg hT.le (Real.rpow_nonneg (norm_nonneg _) _))).trans ?_
        calc (T * ‖η‖ ^ (2 * s)) / 2 ≤ (T * 1) / 2 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le1 hT.le) two_pos.le
          _ = (1 / 2) * T := by ring
      have hF_bd : ‖𝓕 χ ((r / (2 * Real.pi)) • η)‖ ^ 2 ≤ (volume.real Ω) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_fourier_indicator_le Ω _) 2
      have hlog_nn : 0 ≤ -Real.log ‖η‖ := by
        by_cases h0 : η = 0
        · simp [h0]
        · exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hη_lt1.le)
      calc theta (T * ‖η‖ ^ (2 * s)) * (-Real.log ‖η‖) *
            ‖𝓕 χ ((r / (2 * Real.pi)) • η)‖ ^ 2
          ≤ ((1 / 2) * T * (-Real.log ‖η‖)) * (volume.real Ω) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hθ hlog_nn) hF_bd (sq_nonneg _)
              (mul_nonneg (mul_nonneg (by norm_num) hT.le) hlog_nn)
        _ = M * (-Real.log ‖η‖) := by dsimp only [M]; ring
    have hint_lhs : IntegrableOn (fun η : EuclideanSpace ℝ (Fin n) ↦
        theta (T * ‖η‖ ^ (2 * s)) * (-Real.log ‖η‖) *
          ‖𝓕 χ ((r / (2 * Real.pi)) • η)‖ ^ 2) (Metric.ball 0 1) volume := by
      refine ((integrableOn_neg_log_norm_ball hn).const_mul M).mono' ?_ ?_
      · have hm_θ : Measurable (fun η : EuclideanSpace ℝ (Fin n) ↦
            theta (T * ‖η‖ ^ (2 * s))) :=
          measurable_theta.comp (measurable_const.mul (continuous_norm.measurable.pow_const _))
        have hcont_F : Continuous (fun η : EuclideanSpace ℝ (Fin n) ↦
            ‖𝓕 χ ((r / (2 * Real.pi)) • η)‖ ^ 2) :=
          ((continuous_fourier_indicator hΩm hΩtop).comp
            (continuous_const_smul (r / (2 * Real.pi)))).norm.pow 2
        exact ((hm_θ.mul (Real.measurable_log.comp continuous_norm.measurable).neg).mul
          hcont_F.measurable).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_ball] with η hη
        have hη_lt1 : ‖η‖ < 1 := mem_ball_zero_iff.mp hη
        have hlog_nn : 0 ≤ -Real.log ‖η‖ := by
          by_cases h0 : η = 0
          · simp [h0]
          · exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hη_lt1.le)
        have hθ_nn : 0 ≤ theta (T * ‖η‖ ^ (2 * s)) :=
          theta_nonneg (mul_nonneg hT.le (Real.rpow_nonneg (norm_nonneg _) _))
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hθ_nn hlog_nn) (sq_nonneg _))]
        exact hpt η hη
    have hmono := setIntegral_mono_on hint_lhs ((integrableOn_neg_log_norm_ball hn).const_mul M)
      measurableSet_ball hpt
    rw [integral_const_mul] at hmono
    calc (r / (2 * Real.pi)) ^ n *
          ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            theta (T * ‖η‖ ^ (2 * s)) * (-Real.log ‖η‖) *
              ‖𝓕 χ ((r / (2 * Real.pi)) • η)‖ ^ 2
        ≤ (r / (2 * Real.pi)) ^ n * (M * K_log) :=
          mul_le_mul_of_nonneg_left hmono (pow_nonneg (div_nonneg hr_pos.le (by positivity)) n)
      _ = C_I * T * r ^ n := by
          rw [div_eq_mul_inv, mul_pow]; dsimp only [C_I, M]; ring
  have hI_ub' : renormSplitI n Ω s r T ≤ C_I * T * r ^ (2 * s) := by
    refine hI_ub.trans ?_
    have hr_pow : r ^ n ≤ r ^ (2 * s) := by
      rw [← Real.rpow_natCast r n]
      exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt1.le h2sn
    exact mul_le_mul_of_nonneg_left hr_pow (mul_nonneg hC_I_nn hT.le)
  have hII_lb : c_T * c_A * r ^ (2 * s) * Real.log (Real.pi / r) ≤ -renormSplitII n Ω s r T := by
    rw [neg_renormSplitII_eq_integral]
    let G : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦
      theta (T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) *
        Real.log (2 * Real.pi * ‖ξ‖ / r) * ‖𝓕 χ ξ‖ ^ 2
    have hG_int : Integrable G volume := by
      have hF_int := integrable_renormSplit_integrand hn hΩb hΩm hΩc (s := s) hr_pos hT
      refine hF_int.neg.congr (ae_of_all _ fun ξ ↦ ?_)
      have hlog : Real.log (2 * Real.pi * ‖ξ‖ / r) = -Real.log (r / (2 * Real.pi * ‖ξ‖)) := by
        rw [← Real.log_inv, inv_div]
      change -(theta (T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) *
          Real.log (r / (2 * Real.pi * ‖ξ‖)) *
          ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2) = G ξ
      dsimp only [G, χ]; rw [hlog]; ring
    have hA_sub : A ⊆ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / (2 * Real.pi)))ᶜ :=
      fun ξ hξ ↦ by
        rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
        have hξ_lo : 1 / 2 ≤ ‖ξ‖ := not_lt.mp (by simpa [A, mem_ball_zero_iff] using hξ.2)
        have hr_le_pi : r / (2 * Real.pi) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) two_pos]
          nlinarith [Real.pi_gt_three]
        exact hr_le_pi.trans hξ_lo
    have hG_nn : ∀ ξ ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / (2 * Real.pi)))ᶜ,
        0 ≤ G ξ := fun ξ hξ ↦ by
      have hle : r / (2 * Real.pi) ≤ ‖ξ‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hξ)
      have h1 : 1 ≤ 2 * Real.pi * ‖ξ‖ / r := (one_le_div hr_pos).mpr
        (by calc r = 2 * Real.pi * (r / (2 * Real.pi)) := by field_simp
          _ ≤ 2 * Real.pi * ‖ξ‖ := mul_le_mul_of_nonneg_left hle (by positivity))
      have harg : 0 ≤ T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s) :=
        mul_nonneg (mul_nonneg hT.le (Real.rpow_nonneg hr_pos.le _))
          (Real.rpow_nonneg (by positivity) _)
      exact mul_nonneg (mul_nonneg (theta_nonneg harg) (Real.log_nonneg h1)) (sq_nonneg _)
    have hA_pt : ∀ ξ ∈ A, c_T * r ^ (2 * s) * Real.log (Real.pi / r) * ‖𝓕 χ ξ‖ ^ 2 ≤ G ξ :=
      fun ξ hξ ↦ by
        have hξ_lo : 1 / 2 ≤ ‖ξ‖ := not_lt.mp (by simpa [A, mem_ball_zero_iff] using hξ.2)
        have hξ_hi : ‖ξ‖ < 1 := mem_ball_zero_iff.mp hξ.1
        have hpi_le : Real.pi ≤ 2 * Real.pi * ‖ξ‖ := by
          calc Real.pi = 2 * Real.pi * (1 / 2) := by ring
            _ ≤ 2 * Real.pi * ‖ξ‖ := mul_le_mul_of_nonneg_left hξ_lo (by positivity)
        have hpi_lt : 2 * Real.pi * ‖ξ‖ ≤ 2 * Real.pi := by nlinarith [Real.pi_pos]
        have hθ_lb : c_T * r ^ (2 * s) ≤
            theta (T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) :=
          theta_annulus_lower_bound hT hr_pos hr_lt1 hs.1 hs.2 hpi_le hpi_lt
        have hlog_lb : Real.log (Real.pi / r) ≤ Real.log (2 * Real.pi * ‖ξ‖ / r) :=
          Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hpi_le hr_pos.le)
        have hlog_nn : 0 ≤ Real.log (Real.pi / r) :=
          Real.log_nonneg ((one_le_div hr_pos).mpr (by linarith [Real.pi_gt_three]))
        have h1 : c_T * r ^ (2 * s) * Real.log (Real.pi / r) ≤
            theta (T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) *
              Real.log (2 * Real.pi * ‖ξ‖ / r) :=
          mul_le_mul hθ_lb hlog_lb hlog_nn
            (theta_nonneg (mul_nonneg (mul_nonneg hT.le (Real.rpow_nonneg hr_pos.le _))
              (Real.rpow_nonneg (by positivity) _)))
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have hA_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        c_T * r ^ (2 * s) * Real.log (Real.pi / r) * ‖𝓕 χ ξ‖ ^ 2) A volume :=
      ((integrable_norm_sq_fourier_indicator hΩm hΩtop).integrableOn).const_mul _
    have hmono1 := setIntegral_mono_on hA_int hG_int.integrableOn
      (measurableSet_ball.diff measurableSet_ball) hA_pt
    rw [integral_const_mul] at hmono1
    have hmono2 : ∫ ξ in A, G ξ ≤
        ∫ ξ in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / (2 * Real.pi)))ᶜ, G ξ :=
      setIntegral_mono_set hG_int.integrableOn
        ((ae_restrict_iff' measurableSet_ball.compl).mpr (ae_of_all _ hG_nn))
        hA_sub.eventuallySubset
    calc c_T * c_A * r ^ (2 * s) * Real.log (Real.pi / r)
        = c_T * r ^ (2 * s) * Real.log (Real.pi / r) * c_A := by ring
      _ ≤ ∫ ξ in A, G ξ := hmono1
      _ ≤ ∫ ξ in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / (2 * Real.pi)))ᶜ, G ξ := hmono2
  have hlog_gt : (C_I * T + 1) / (c_T * c_A) < Real.log (Real.pi / r) := by
    have hr_lt : r < Real.pi * Real.exp (-((C_I * T + 1) / (c_T * c_A))) := by
      rw [← neg_div]; exact hr.2.trans_le (min_le_right _ _)
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _), mul_comm] at hr_lt
    have hdiv : Real.exp ((C_I * T + 1) / (c_T * c_A)) < Real.pi / r :=
      (lt_div_iff₀ hr_pos).mpr hr_lt
    rwa [Real.lt_log_iff_exp_lt (div_pos Real.pi_pos hr_pos)]
  have hdiff_neg : C_I * T - c_T * c_A * Real.log (Real.pi / r) < 0 := by
    have := mul_lt_mul_of_pos_left hlog_gt (mul_pos hc_T_pos hc_A_pos)
    rw [mul_div_cancel₀ _ (mul_pos hc_T_pos hc_A_pos).ne'] at this
    linarith
  have hrpow_pos : 0 < r ^ (2 * s) := Real.rpow_pos_of_pos hr_pos _
  have hcomb : renormSplitI n Ω s r T + renormSplitII n Ω s r T ≤
      r ^ (2 * s) * (C_I * T - c_T * c_A * Real.log (Real.pi / r)) := by
    linarith
  exact hcomb.trans_lt (mul_neg_of_pos_of_neg hrpow_pos hdiff_neg)

/-- **Theorem 3.2 (Part 2, `\eqref{gnapegcnr30d}`)**: For any $n \ge 1$, bounded measurable
strictly convex $\Omega \subset \mathbb{R}^n$ of positive volume, and fixed time horizon $T > 0$,
there exists $r_{\Omega, T} \in (0, 1)$ such that $s \mapsto \mathcal{J}^{\Omega_r}(s, T)$ is
strictly decreasing on $(0, n/2] \cap (0, 1)$ for all $r \in (0, r_{\Omega, T})$. -/
theorem strictAntiOn_uniformDiffusiveEfficiency_dilate_small (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩb : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) (hΩsc : StrictConvex ℝ Ω) (hΩpos : 0 < volume Ω) :
    ∀ T > (0 : ℝ), ∃ rΩT ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo 0 rΩT,
      StrictAntiOn (fun s ↦ uniformDiffusiveEfficiency n (dilateSet r Ω) s T)
        (Ioc 0 ((n : ℝ) / 2) ∩ Ioo 0 1) := by
  intro T hT
  have hΩc : Convex ℝ Ω := hΩsc.convex
  obtain ⟨rΩT, hrΩT, hneg⟩ := renormSplitI_add_II_neg_small hn hΩb hΩm hΩc hΩpos T hT
  refine ⟨rΩT, hrΩT, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := hr.1
  have hD_conv : Convex ℝ (Ioc 0 ((n : ℝ) / 2) ∩ Ioo 0 1) :=
    (convex_Ioc 0 ((n : ℝ) / 2)).inter (convex_Ioo 0 1)
  have hD_sub : Ioc 0 ((n : ℝ) / 2) ∩ Ioo 0 1 ⊆ Icc 0 1 :=
    fun _ hs ↦ ⟨hs.2.1.le, hs.2.2.le⟩
  refine strictAntiOn_uniformDiffusive_of_renormSplit_neg hn hΩb hΩm hΩc hΩpos
    hD_conv hD_sub hr_pos hT fun s hs ↦ ?_
  have hsD := interior_subset hs
  exact hneg r hr s hsD.2 (by linarith [hsD.1.2])

end Theorem32

/-! ### One-Dimensional Uniform Derivative Lower Bound and Theorem 3.2 (Part 3) -/

section OneDimLargeTime

private lemma integral_Ioi_rpow_mul_log {s : ℝ} (hs1 : 1 / 2 < s) :
    IntegrableOn (fun u : ℝ ↦ u ^ (-2 * s) * Real.log u) (Ioi 1) volume ∧
      ∫ u in Ioi (1 : ℝ), u ^ (-2 * s) * Real.log u = 1 / (2 * s - 1) ^ 2 := by
  let α : ℝ := 2 * s - 1
  have hα : 0 < α := by dsimp only [α]; linarith
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ (-2 * s) * Real.log u) (Ioi 1) volume := by
    have hm : Measurable (fun u : ℝ ↦ u ^ (-2 * s) * Real.log u) :=
      (measurable_id.pow_const _).mul Real.measurable_log
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -1 - α / 2 < -1)
      zero_lt_one).const_mul (2 / α)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu1 : 1 < u)
    have hu0 : 0 < u := zero_lt_one.trans hu1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.log_nonneg hu1.le))]
    have hlog : Real.log u ≤ (2 / α) * u ^ (α / 2) := by
      have hpow : Real.log (u ^ (α / 2)) = (α / 2) * Real.log u := Real.log_rpow hu0 _
      have hle := (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 (α / 2))).trans
        (sub_le_self _ zero_le_one)
      calc Real.log u = (2 / α) * ((α / 2) * Real.log u) := by field_simp [hα.ne']
        _ ≤ (2 / α) * u ^ (α / 2) := by
          rw [← hpow]; exact mul_le_mul_of_nonneg_left hle (by positivity)
    calc u ^ (-2 * s) * Real.log u ≤ u ^ (-2 * s) * ((2 / α) * u ^ (α / 2)) :=
          mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hu0.le _)
      _ = (2 / α) * (u ^ (-2 * s) * u ^ (α / 2)) := by ring
      _ = (2 / α) * u ^ (-1 - α / 2) := by
          rw [← Real.rpow_add hu0, show -2 * s + α / 2 = -1 - α / 2 by dsimp only [α]; ring]
  let G : ℝ → ℝ := fun u ↦ -(u ^ (-α) * (α * Real.log u + 1)) / α ^ 2
  have hderiv : ∀ u ∈ Ici (1 : ℝ), HasDerivAt G (u ^ (-2 * s) * Real.log u) u := fun u hu ↦ by
    have hu0 : 0 < u := zero_lt_one.trans_le hu
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (-α)) ((-α) * u ^ (-α - 1)) u :=
      (((hasDerivAt_id u).rpow_const (Or.inl hu0.ne') :
        HasDerivAt (fun t : ℝ ↦ t ^ (-α)) _ u)).congr_deriv (by dsimp only [id]; ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ α * Real.log t + 1) (α * u⁻¹) u := by
      simpa using ((Real.hasDerivAt_log hu0.ne').const_mul α).add_const 1
    refine ((h1.mul h2).neg.div_const (α ^ 2)).congr_deriv ?_
    have hpow : u ^ (-α) * u⁻¹ = u ^ (-2 * s) := by
      rw [← Real.rpow_neg_one u, ← Real.rpow_add hu0]; congr 1; dsimp only [α]; ring
    have hpow2 : u ^ (-α - 1) = u ^ (-2 * s) := by congr 1; dsimp only [α]; ring
    rw [hpow2, show u ^ (-α) * (α * u⁻¹) = α * (u ^ (-α) * u⁻¹) by ring, hpow]
    field_simp [hα.ne']; ring
  have ht : Tendsto G atTop (𝓝 0) := by
    have h1 := (_root_.isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
    have h2 := _root_.tendsto_rpow_neg_atTop hα
    have hlim : Tendsto (fun u : ℝ ↦ -((α * (Real.log u / u ^ α) + u ^ (-α)) / α ^ 2))
        atTop (𝓝 0) := by
      simpa using (((h1.const_mul α).add h2).div_const (α ^ 2)).neg
    refine hlim.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u (hu0 : 0 < u)
    dsimp only [G]
    rw [Real.rpow_neg hu0.le, div_eq_mul_inv]
    ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint ht
  have hG1 : G 1 = -(1 / α ^ 2) := by dsimp only [G]; simp; ring
  rw [hG1, sub_neg_eq_add, zero_add] at hftc
  exact ⟨hint, hftc⟩

private lemma neg_renormSplitII_one_dim_le {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω) (hΩc : Convex ℝ Ω)
    {r T s : ℝ} (hr : 0 < r) (hT : 0 < T) (hs : s ∈ Ioo (1 / 2 : ℝ) 1) :
    -renormSplitII 1 Ω s r T ≤ (r / T) * ((volume.real Ω ^ 2 / Real.pi) / (2 * s - 1) ^ 2) := by
  rw [neg_renormSplitII_eq_integral]
  let a : ℝ := r / (2 * Real.pi)
  have ha : 0 < a := by positivity
  let h : ℝ → ℝ := (Ioi (1 : ℝ)).indicator (fun v ↦ v ^ (-2 * s) * Real.log v)
  have hIoi := integral_Ioi_rpow_mul_log hs.1
  have hh_int : Integrable h volume := (integrable_indicator_iff measurableSet_Ioi).mpr hIoi.1
  let g : ℝ → ℝ := fun u ↦ h u + h (-u)
  have hg_val : ∫ u : ℝ, g u = 2 / (2 * s - 1) ^ 2 := by
    have hneg_val : ∫ u : ℝ, h (-u) = ∫ u : ℝ, h u := by
      simpa using Measure.integral_comp_mul_left h (-1)
    rw [integral_add hh_int hh_int.comp_neg, hneg_val,
      integral_indicator measurableSet_Ioi, hIoi.2]; ring
  let W : EuclideanSpace ℝ (Fin 1) → ℝ := fun ξ ↦ g (a⁻¹ * euclideanFin1Equiv ξ)
  have hW_int : Integrable W volume := (euclideanFin1Equiv_measurePreserving.integrable_comp_emb
    euclideanFin1Equiv.toHomeomorph.measurableEmbedding).mpr
    ((hh_int.add hh_int.comp_neg).comp_mul_left' (inv_ne_zero ha.ne'))
  have hW_val : ∫ ξ : EuclideanSpace ℝ (Fin 1), W ξ = r / (Real.pi * (2 * s - 1) ^ 2) := by
    have h1 := euclideanFin1Equiv_measurePreserving.integral_comp
      euclideanFin1Equiv.toHomeomorph.measurableEmbedding (fun u : ℝ ↦ g (a⁻¹ * u))
    have h2 := Measure.integral_comp_mul_left g a⁻¹
    rw [inv_inv, abs_of_pos ha, smul_eq_mul, hg_val] at h2
    calc ∫ ξ : EuclideanSpace ℝ (Fin 1), W ξ = a * (2 / (2 * s - 1) ^ 2) := h1.trans h2
      _ = r / (Real.pi * (2 * s - 1) ^ 2) := by dsimp only [a]; field_simp [Real.pi_ne_zero]
  have hW_eq : (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) a)ᶜ.indicator
      (fun ξ ↦ (2 * Real.pi * ‖ξ‖ / r) ^ (-2 * s) * Real.log (2 * Real.pi * ‖ξ‖ / r)) = W := by
    ext ξ
    have hnorm : ‖ξ‖ = |euclideanFin1Equiv ξ| := by
      rw [← euclideanFin1Equiv.norm_map ξ, Real.norm_eq_abs]
    have hratio : 2 * Real.pi * ‖ξ‖ / r = |a⁻¹ * euclideanFin1Equiv ξ| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr ha), hnorm]
      dsimp only [a]; field_simp [Real.pi_ne_zero, hr.ne']
    set u : ℝ := a⁻¹ * euclideanFin1Equiv ξ
    by_cases hmem : ξ ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) a)ᶜ
    · rw [indicator_of_mem hmem]
      have h1 : 1 ≤ |u| := by
        have hle : a ≤ ‖ξ‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hmem)
        rw [← hratio, one_le_div hr]
        calc r = 2 * Real.pi * a := by dsimp only [a]; field_simp
          _ ≤ 2 * Real.pi * ‖ξ‖ := mul_le_mul_of_nonneg_left hle (by positivity)
      rcases eq_or_lt_of_le h1 with heq1 | hlt1
      · have hlog0 : Real.log (2 * Real.pi * ‖ξ‖ / r) = 0 := by
          rw [hratio, ← heq1, Real.log_one]
        rw [hlog0, mul_zero]; dsimp only [W, g, h]
        rw [indicator_of_notMem (notMem_Ioi.mpr (by linarith [le_abs_self u])),
          indicator_of_notMem (notMem_Ioi.mpr (by linarith [neg_le_abs u])), add_zero]
      · rw [hratio]; dsimp only [W, g, h]
        rcases le_or_gt 0 u with hnn | hneg
        · rw [abs_of_nonneg hnn,
            indicator_of_mem (mem_Ioi.mpr (by rwa [abs_of_nonneg hnn] at hlt1)),
            indicator_of_notMem (notMem_Ioi.mpr (by linarith)), add_zero]
        · rw [abs_of_neg hneg, indicator_of_notMem (notMem_Ioi.mpr (by linarith)),
            indicator_of_mem (mem_Ioi.mpr (by rwa [abs_of_neg hneg] at hlt1)), zero_add]
    · rw [indicator_of_notMem hmem]
      have hlt1 : |u| < 1 := by
        rw [mem_compl_iff, not_not, mem_ball_zero_iff] at hmem
        rw [abs_mul, abs_of_pos (inv_pos.mpr ha), ← hnorm]; exact (inv_mul_lt_one₀ ha).mpr hmem
      dsimp only [W, g, h]
      rw [indicator_of_notMem (notMem_Ioi.mpr (by linarith [le_abs_self u])),
        indicator_of_notMem (notMem_Ioi.mpr (by linarith [neg_le_abs u])), add_zero]
  have hRHS_eq : ∫ ξ in (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) a)ᶜ,
      (2 * Real.pi * ‖ξ‖ / r) ^ (-2 * s) * Real.log (2 * Real.pi * ‖ξ‖ / r) =
      r / (Real.pi * (2 * s - 1) ^ 2) := by
    rw [← integral_indicator measurableSet_ball.compl, hW_eq, hW_val]
  have hRHS_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
      (volume.real Ω ^ 2 / T) *
        ((2 * Real.pi * ‖ξ‖ / r) ^ (-2 * s) * Real.log (2 * Real.pi * ‖ξ‖ / r)))
      (Metric.ball 0 a)ᶜ volume :=
    ((integrable_indicator_iff measurableSet_ball.compl).mp (hW_eq ▸ hW_int)).const_mul _
  have hLHS_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
      theta (T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) *
        Real.log (2 * Real.pi * ‖ξ‖ / r) *
        ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2) (Metric.ball 0 a)ᶜ volume := by
    refine (integrable_renormSplit_integrand one_pos hΩb hΩm hΩc
      (s := s) hr hT).neg.integrableOn.congr_fun (fun ξ _ ↦ ?_) measurableSet_ball.compl
    have hlog : Real.log (2 * Real.pi * ‖ξ‖ / r) = -Real.log (r / (2 * Real.pi * ‖ξ‖)) := by
      rw [← Real.log_inv, inv_div]
    rw [Pi.neg_apply, hlog]; ring
  have hpt : ∀ ξ ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) a)ᶜ,
      theta (T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) *
        Real.log (2 * Real.pi * ‖ξ‖ / r) *
        ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 ≤
        (volume.real Ω ^ 2 / T) *
          ((2 * Real.pi * ‖ξ‖ / r) ^ (-2 * s) * Real.log (2 * Real.pi * ‖ξ‖ / r)) :=
    fun ξ hξ ↦ by
      have hle : a ≤ ‖ξ‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hξ)
      have hratio : 1 ≤ 2 * Real.pi * ‖ξ‖ / r := (one_le_div hr).mpr
        (by calc r = 2 * Real.pi * a := by dsimp only [a]; field_simp
          _ ≤ 2 * Real.pi * ‖ξ‖ := mul_le_mul_of_nonneg_left hle (by positivity))
      have hx_eq : T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s) =
          T * (2 * Real.pi * ‖ξ‖ / r) ^ (2 * s) := by
        rw [div_eq_inv_mul, Real.mul_rpow (inv_nonneg.mpr hr.le) (by positivity),
          Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, neg_mul, mul_assoc]
      have hx_pos : 0 < T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s) :=
        mul_pos (mul_pos hT (Real.rpow_pos_of_pos hr _))
          (Real.rpow_pos_of_pos (mul_pos (by positivity) (ha.trans_le hle)) _)
      have hθ : theta (T * r ^ (-2 * s) * (2 * Real.pi * ‖ξ‖) ^ (2 * s)) ≤
          T⁻¹ * (2 * Real.pi * ‖ξ‖ / r) ^ (-2 * s) := by
        refine (theta_le_inv hx_pos).trans_eq ?_
        rw [hx_eq, mul_inv, ← Real.rpow_neg (by positivity), neg_mul]
      have hF_bd : ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 ≤ volume.real Ω ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_fourier_indicator_le Ω ξ) 2
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hθ (Real.log_nonneg hratio)) hF_bd
        (sq_nonneg _) (mul_nonneg (by positivity) (Real.log_nonneg hratio))).trans_eq (by ring)
  have hmono := setIntegral_mono_on hLHS_int hRHS_int measurableSet_ball.compl hpt
  rw [integral_const_mul, hRHS_eq] at hmono
  refine hmono.trans_eq ?_
  field_simp [hT.ne', Real.pi_ne_zero, show 2 * s - 1 ≠ 0 by linarith [hs.1]]

/-- Uniform-in-$\sigma$ one-dimensional derivative lower bound for
$2(I + II) = \partial_s g(s, r, T)$: there exist constants $C_1, C_2 > 0$ and
$\tilde{r}_\Omega \in (0, 1)$ depending only on $\Omega$ such that for all $T \ge 16$,
$r \in (0, \tilde{r}_\Omega)$, $\sigma \in (1/2, 1)$, and $s \in (\sigma, 1)$,
$$\frac{r}{T} \left(C_1 \ln\left(\frac{T}{4}\right) - \frac{C_2}{(2\sigma - 1)^2}\right)
  \le 2(I + II).$$ -/
theorem exists_one_dim_renormSplit_lower_bound {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω) (hΩc : Convex ℝ Ω)
    (hΩpos : 0 < volume Ω) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ rtilde ∈ Ioo (0 : ℝ) 1,
      ∀ T ≥ (16 : ℝ), ∀ r ∈ Ioo 0 rtilde, ∀ σ ∈ Ioo (1 / 2 : ℝ) 1, ∀ s ∈ Ioo σ 1,
        (r / T) * (C₁ * Real.log (T / 4) - C₂ / (2 * σ - 1) ^ 2) ≤
          2 * (renormSplitI 1 Ω s r T + renormSplitII 1 Ω s r T) := by
  have hΩtop : volume Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  have hvol_pos : 0 < volume.real Ω := ENNReal.toReal_pos hΩpos.ne' hΩtop
  obtain ⟨rtilde, hrtilde, hfour⟩ := exists_fourier_indicator_ge_half_volume hΩm hΩpos hΩb
  let C₁ : ℝ := Real.exp (-4) * (volume.real Ω / 2) ^ 2 / (4 * Real.pi)
  let C₂ : ℝ := 2 * volume.real Ω ^ 2 / Real.pi
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  refine ⟨C₁, hC₁, C₂, hC₂, rtilde, hrtilde, fun T hT r hr σ hσ s hs ↦ ?_⟩
  have hr_pos : 0 < r := hr.1
  have hT_pos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hs_range : s ∈ Ioo (1 / 2 : ℝ) 1 := ⟨hσ.1.trans hs.1, hs.2⟩
  have hII_ub : -renormSplitII 1 Ω s r T ≤
      (r / T) * ((volume.real Ω ^ 2 / Real.pi) / (2 * σ - 1) ^ 2) := by
    refine (neg_renormSplitII_one_dim_le hΩb hΩm hΩc hr_pos hT_pos hs_range).trans ?_
    have h2σ : 0 < 2 * σ - 1 := by linarith [hσ.1]
    have hsq : (2 * σ - 1) ^ 2 ≤ (2 * s - 1) ^ 2 :=
      pow_le_pow_left₀ h2σ.le (by linarith [hs.1]) 2
    have hdiv : (volume.real Ω ^ 2 / Real.pi) / (2 * s - 1) ^ 2 ≤
        (volume.real Ω ^ 2 / Real.pi) / (2 * σ - 1) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h2σ) hsq
    exact mul_le_mul_of_nonneg_left hdiv (by positivity)
  have hI_lb : (r / T) * ((C₁ / 2) * Real.log (T / 4)) ≤ renormSplitI 1 Ω s r T := by
    rw [renormSplitI_eq_ball_one one_pos Ω hr_pos, pow_one]
    let a : ℝ := T ^ (-(1 / (2 * s)))
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hT_pos _
    have ha_le : 2 * a ≤ 1 / 2 := by
      have h_exp : -(1 / (2 * s)) ≤ -(1 / 2 : ℝ) := by
        rw [neg_le_neg_iff]
        exact one_div_le_one_div_of_le (by linarith [hs_range.1]) (by linarith [hs_range.2])
      have h16 : T ^ (-(1 / 2 : ℝ)) ≤ (16 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hT (by norm_num)
      have h16_val : (16 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 4 := by
        rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      have ha' : a ≤ T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT1 h_exp
      linarith
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {η | euclideanFin1Equiv η ∈ Ioo a (2 * a)}
    have hS_meas : MeasurableSet S :=
      measurableSet_Ioo.preimage euclideanFin1Equiv.continuous.measurable
    have hS_sub : S ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := fun η hη ↦ by
      rw [mem_ball_zero_iff, ← euclideanFin1Equiv.norm_map η, Real.norm_eq_abs,
        abs_of_pos (ha_pos.trans hη.1)]
      exact hη.2.trans_le (ha_le.trans (by norm_num))
    let G : EuclideanSpace ℝ (Fin 1) → ℝ := fun η ↦
      theta (T * ‖η‖ ^ (2 * s)) * (-Real.log ‖η‖) *
        ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ((r / (2 * Real.pi)) • η)‖ ^ 2
    have hG_int : IntegrableOn G (Metric.ball 0 1) volume := by
      let M : ℝ := 1 * (volume.real Ω) ^ 2
      have hcont_F : Continuous (fun η : EuclideanSpace ℝ (Fin 1) ↦
          ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ((r / (2 * Real.pi)) • η)‖ ^ 2) :=
        ((continuous_fourier_indicator hΩm hΩtop).comp
          (continuous_const_smul (r / (2 * Real.pi)))).norm.pow 2
      have hm_θ : Measurable (fun η : EuclideanSpace ℝ (Fin 1) ↦ theta (T * ‖η‖ ^ (2 * s))) :=
        measurable_theta.comp (measurable_const.mul (continuous_norm.measurable.pow_const _))
      refine ((integrableOn_neg_log_norm_ball one_pos).const_mul M).mono'
        ((hm_θ.mul (Real.measurable_log.comp continuous_norm.measurable).neg).mul
          hcont_F.measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with η hη
      have hη_lt1 : ‖η‖ < 1 := mem_ball_zero_iff.mp hη
      have harg : 0 ≤ T * ‖η‖ ^ (2 * s) :=
        mul_nonneg hT_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
      have hlog_nn : 0 ≤ -Real.log ‖η‖ := by
        by_cases h0 : η = 0
        · simp [h0]
        · exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hη_lt1.le)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (theta_nonneg harg) hlog_nn) (sq_nonneg _))]
      have h1 : theta (T * ‖η‖ ^ (2 * s)) ≤ 1 := theta_le_one harg
      have h2 : ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ((r / (2 * Real.pi)) • η)‖ ^ 2 ≤
          volume.real Ω ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fourier_indicator_le Ω _) 2
      calc theta (T * ‖η‖ ^ (2 * s)) * (-Real.log ‖η‖) *
            ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ((r / (2 * Real.pi)) • η)‖ ^ 2
          ≤ (1 * (-Real.log ‖η‖)) * volume.real Ω ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 hlog_nn) h2 (sq_nonneg _)
              (mul_nonneg zero_le_one hlog_nn)
        _ = M * (-Real.log ‖η‖) := by dsimp only [M]; ring
    have hG_nn : ∀ η ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, 0 ≤ G η := fun η hη ↦ by
      have harg : 0 ≤ T * ‖η‖ ^ (2 * s) :=
        mul_nonneg hT_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
      have hlog_nn : 0 ≤ -Real.log ‖η‖ := by
        by_cases h0 : η = 0
        · simp [h0]
        · exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (mem_ball_zero_iff.mp hη).le)
      exact mul_nonneg (mul_nonneg (theta_nonneg harg) hlog_nn) (sq_nonneg _)
    let c₀ : ℝ := (1 / 2 * Real.exp (-4)) * ((1 / 2) * Real.log (T / 4)) * (volume.real Ω / 2) ^ 2
    have hS_pt : ∀ η ∈ S, c₀ ≤ G η := fun η hη ↦ by
      have hnorm_η : ‖η‖ = euclideanFin1Equiv η := by
        rw [← euclideanFin1Equiv.norm_map η, Real.norm_eq_abs, abs_of_pos (ha_pos.trans hη.1)]
      have hη_lo : a < ‖η‖ := by rw [hnorm_η]; exact hη.1
      have hη_hi : ‖η‖ < 2 * a := by rw [hnorm_η]; exact hη.2
      have hpow_a : a ^ (2 * s) = T⁻¹ := by
        dsimp only [a]
        rw [← Real.rpow_mul hT_pos.le, neg_mul, one_div_mul_cancel (by linarith [hs_range.1]),
          Real.rpow_neg_one]
      have hx_lo : 1 ≤ T * ‖η‖ ^ (2 * s) := by
        have h1 : T * a ^ (2 * s) ≤ T * ‖η‖ ^ (2 * s) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow ha_pos.le hη_lo.le (by linarith [hs_range.1])) hT_pos.le
        rwa [hpow_a, mul_inv_cancel₀ hT_pos.ne'] at h1
      have hx_hi : T * ‖η‖ ^ (2 * s) ≤ 4 := by
        have h2p : (2 : ℝ) ^ (2 * s) ≤ 4 := by
          calc (2 : ℝ) ^ (2 * s) ≤ (2 : ℝ) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hs_range.2])
            _ = 4 := by norm_num
        calc T * ‖η‖ ^ (2 * s) ≤ T * (2 * a) ^ (2 * s) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg _) hη_hi.le (by linarith [hs_range.1])) hT_pos.le
          _ = 2 ^ (2 * s) * (T * a ^ (2 * s)) := by
              rw [Real.mul_rpow two_pos.le ha_pos.le]; ring
          _ ≤ 4 := by rwa [hpow_a, mul_inv_cancel₀ hT_pos.ne', mul_one]
      have hθ_lb : 1 / 2 * Real.exp (-4) ≤ theta (T * ‖η‖ ^ (2 * s)) :=
        (mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith))
          (Real.exp_pos _).le (by positivity)).trans (half_mul_exp_neg_le_theta (by linarith))
      have hlog_lb : (1 / 2) * Real.log (T / 4) ≤ -Real.log ‖η‖ := by
        have h1 : Real.log ((2 * a)⁻¹) ≤ -Real.log ‖η‖ := by
          rw [← Real.log_inv]
          exact Real.log_le_log (inv_pos.mpr (by positivity))
            (inv_anti₀ (ha_pos.trans hη_lo) hη_hi.le)
        have h2 : Real.log ((2 * a)⁻¹) = (1 / (2 * s)) * Real.log T - Real.log 2 := by
          have ha_inv : (2 * a)⁻¹ = 2⁻¹ * T ^ (1 / (2 * s)) := by
            dsimp only [a]; rw [mul_inv, Real.rpow_neg hT_pos.le, inv_inv]
          rw [ha_inv, Real.log_mul (by positivity) (Real.rpow_pos_of_pos hT_pos _).ne',
            Real.log_inv, Real.log_rpow hT_pos]; ring
        have h3 : (1 / 2 : ℝ) * Real.log (T / 4) = (1 / 2) * Real.log T - Real.log 2 := by
          rw [Real.log_div hT_pos.ne' (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.log_pow]; ring
        have h4 : (1 / 2 : ℝ) * Real.log T ≤ (1 / (2 * s)) * Real.log T :=
          mul_le_mul_of_nonneg_right
            (one_div_le_one_div_of_le (by linarith [hs_range.1]) (by linarith [hs_range.2]))
            (Real.log_nonneg hT1)
        linarith
      have hF_lb : (volume.real Ω / 2) ^ 2 ≤
          ‖𝓕 (Ω.indicator (fun _ ↦ (1 : ℂ))) ((r / (2 * Real.pi)) • η)‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hfour r hr η (hS_sub hη)) 2
      have hlog_T4 : 0 ≤ (1 / 2) * Real.log (T / 4) :=
        mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
      have hθ_nn : 0 ≤ theta (T * ‖η‖ ^ (2 * s)) :=
        theta_nonneg (mul_nonneg hT_pos.le (Real.rpow_nonneg (norm_nonneg _) _))
      exact mul_le_mul (mul_le_mul hθ_lb hlog_lb hlog_T4 hθ_nn) hF_lb (sq_nonneg _)
        (mul_nonneg hθ_nn (hlog_T4.trans hlog_lb))
    have hS_meas_vol : volume S = ENNReal.ofReal a := by
      rw [show S = euclideanFin1Equiv ⁻¹' Ioo a (2 * a) from rfl,
        euclideanFin1Equiv_measurePreserving.measure_preimage measurableSet_Ioo.nullMeasurableSet,
        Real.volume_Ioo, show 2 * a - a = a by ring]
    have hmono1 : c₀ * a ≤ ∫ η in S, G η := by
      have hconst := setIntegral_const (μ := volume) (s := S) c₀
      rw [smul_eq_mul, Measure.real, hS_meas_vol, ENNReal.toReal_ofReal ha_pos.le,
        mul_comm a c₀] at hconst
      have hint_S := integrableOn_const (C := c₀)
        (by rw [hS_meas_vol]; exact ENNReal.ofReal_ne_top)
      calc c₀ * a = ∫ _ in S, c₀ := hconst.symm
        _ ≤ ∫ η in S, G η := setIntegral_mono_on hint_S (hG_int.mono_set hS_sub) hS_meas hS_pt
    have hmono2 : ∫ η in S, G η ≤ ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, G η :=
      setIntegral_mono_set hG_int ((ae_restrict_iff' measurableSet_ball).mpr (ae_of_all _ hG_nn))
        hS_sub.eventuallySubset
    have hT_pow : T⁻¹ ≤ a := by
      rw [← Real.rpow_neg_one T]
      exact Real.rpow_le_rpow_of_exponent_le hT1
        (by rw [neg_le_neg_iff, div_le_one (by linarith [hs_range.1])]; linarith [hs_range.1])
    have hc₀_nn : 0 ≤ c₀ := mul_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))) (sq_nonneg _)
    calc (r / T) * ((C₁ / 2) * Real.log (T / 4))
        = (r / (2 * Real.pi)) * (c₀ * T⁻¹) := by dsimp only [C₁, c₀]; ring
      _ ≤ (r / (2 * Real.pi)) * (c₀ * a) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT_pow hc₀_nn) (by positivity)
      _ ≤ (r / (2 * Real.pi)) * ∫ η in Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, G η :=
          mul_le_mul_of_nonneg_left (hmono1.trans hmono2) (by positivity)
  have h2 : 2 * (-renormSplitII 1 Ω s r T) ≤ (r / T) * (C₂ / (2 * σ - 1) ^ 2) :=
    (mul_le_mul_of_nonneg_left hII_ub two_pos.le).trans_eq (by dsimp only [C₂]; ring)
  linarith

/-- **Theorem 3.2 (Part 3, `\eqref{fverd..34}`)**: For $n = 1$, bounded measurable strictly convex
$\Omega \subset \mathbb{R}^1$ of positive volume, and any $\sigma \in (1/2, 1)$, there exist
$T_\sigma > 1$ and $\tilde{r}_\Omega \in (0, 1)$ such that
$s \mapsto \mathcal{J}^{\Omega_r}(s, T)$ is strictly increasing on $(\sigma, 1)$ for all
$T > T_\sigma$ and $r \in (0, \tilde{r}_\Omega)$. -/
theorem strictMonoOn_uniformDiffusiveEfficiency_dilate_one_dim
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩb : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) (hΩsc : StrictConvex ℝ Ω) (hΩpos : 0 < volume Ω) :
    ∀ σ ∈ Ioo (1 / 2 : ℝ) 1, ∃ Tσ > (1 : ℝ), ∃ rΩ ∈ Ioo (0 : ℝ) 1,
      ∀ T > Tσ, ∀ r ∈ Ioo 0 rΩ,
        StrictMonoOn (fun s ↦ uniformDiffusiveEfficiency 1 (dilateSet r Ω) s T) (Ioo σ 1) := by
  intro σ hσ
  have hΩc : Convex ℝ Ω := hΩsc.convex
  obtain ⟨C₁, hC₁, C₂, hC₂, rtilde, hrtilde, hlb⟩ :=
    exists_one_dim_renormSplit_lower_bound hΩb hΩm hΩc hΩpos
  let Tσ : ℝ := max 16 (4 * Real.exp (C₂ / (C₁ * (2 * σ - 1) ^ 2)))
  have hTσ1 : 1 < Tσ := by
    linarith [le_max_left (16 : ℝ) (4 * Real.exp (C₂ / (C₁ * (2 * σ - 1) ^ 2)))]
  refine ⟨Tσ, hTσ1, rtilde, hrtilde, fun T hT r hr ↦ ?_⟩
  have hT16 : 16 ≤ T := (le_max_left _ _).trans hT.le
  have hT_pos : 0 < T := by linarith
  have hD_sub : Ioo σ 1 ⊆ Icc 0 1 := fun _ hs ↦ ⟨by linarith [hσ.1, hs.1], hs.2.le⟩
  refine strictMonoOn_uniformDiffusive_of_renormSplit_pos one_pos hΩb hΩm hΩc hΩpos
    (convex_Ioo σ 1) hD_sub hr.1 hT_pos fun s hs ↦ ?_
  rw [interior_Ioo] at hs
  have h2σ : 0 < 2 * σ - 1 := by linarith [hσ.1]
  have hlog_gt : C₂ / (C₁ * (2 * σ - 1) ^ 2) < Real.log (T / 4) := by
    rw [Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm]
    exact (le_max_right (16 : ℝ) _).trans_lt hT
  have hdiff_pos : 0 < C₁ * Real.log (T / 4) - C₂ / (2 * σ - 1) ^ 2 := by
    have := mul_lt_mul_of_pos_left hlog_gt hC₁
    rw [← mul_div_assoc, mul_div_mul_left _ _ hC₁.ne'] at this
    linarith
  have hpos2 : 0 < 2 * (renormSplitI 1 Ω s r T + renormSplitII 1 Ω s r T) :=
    lt_of_lt_of_le (mul_pos (div_pos hr.1 hT_pos) hdiff_pos) (hlb T hT16 r hr σ hσ s hs)
  linarith

end OneDimLargeTime

/-! ### Corollary 3.3: One-Dimensional Minimizers (Repaired Statement) -/

section Corollary33

/-- Every convex subset of $\mathbb{R}^1$ is strictly convex. -/
theorem strictConvex_of_convex_fin1 {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩc : Convex ℝ Ω) : StrictConvex ℝ Ω := by
  have hS : StrictConvex ℝ (euclideanFin1Equiv '' Ω) :=
    (convex_iff_ordConnected.mp (hΩc.linear_image euclideanFin1Equiv.toLinearMap)).strictConvex
  have hpre : Ω = euclideanFin1Equiv ⁻¹' (euclideanFin1Equiv '' Ω) := by
    ext x
    exact ⟨fun hx ↦ mem_image_of_mem _ hx,
      fun ⟨_, hy, hyx⟩ ↦ (euclideanFin1Equiv.injective hyx) ▸ hy⟩
  rw [hpre]
  exact hS.linear_preimage euclideanFin1Equiv.toLinearMap
    euclideanFin1Equiv.continuous euclideanFin1Equiv.injective

/-- **Corollary 3.3 (repaired quantifier order, `\eqref{hbre4352618}`, `\eqref{gllpldmtr}`)**:
For $n = 1$ and any bounded measurable convex set $\Omega \subset \mathbb{R}^1$ with
$|\Omega| > 0$, there exist $T_\Omega > 1$ and a profile $\sigma : \mathbb{R} \to \mathbb{R}$
with $\sigma(T) \in [1/2, 1)$ for $T > T_\Omega$ and $\lim_{T \to \infty} \sigma(T) = 1/2$,
such that for each $T > T_\Omega$ there exists $r_{\Omega, T} \in (0, 1)$ for which
$s \mapsto \mathcal{J}^{\Omega_r}(s, T)$ attains a global minimum on $[0, 1]$ inside
$[1/2, \sigma(T)]$ for all $r \in (0, r_{\Omega, T})$. -/
theorem exists_globalMinOn_uniformDiffusiveEfficiency_dilate
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩb : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) (hΩc : Convex ℝ Ω) (hΩpos : 0 < volume Ω) :
    ∃ TΩ > (1 : ℝ), ∃ σ : ℝ → ℝ, (∀ T > TΩ, σ T ∈ Ico (1 / 2 : ℝ) 1) ∧
      Tendsto σ atTop (𝓝 (1 / 2 : ℝ)) ∧
      ∀ T > TΩ, ∃ rΩT ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo 0 rΩT,
        ∃ smin ∈ Icc (1 / 2 : ℝ) (σ T),
          IsMinOn (fun s ↦ uniformDiffusiveEfficiency 1 (dilateSet r Ω) s T) (Icc 0 1) smin := by
  have hΩtop : volume Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  obtain ⟨C₁, hC₁, C₂, hC₂, rtilde, hrtilde, hlb⟩ :=
    exists_one_dim_renormSplit_lower_bound hΩb hΩm hΩc hΩpos
  let TΩ : ℝ := max 16 (4 * Real.exp (C₂ / C₁))
  let σ : ℝ → ℝ := fun T ↦ 1 / 2 + Real.sqrt (C₂ / (C₁ * Real.log (T / 4))) / 2
  have hTΩ1 : 1 < TΩ := by linarith [le_max_left (16 : ℝ) (4 * Real.exp (C₂ / C₁))]
  have hσ_Ioo : ∀ T > TΩ, σ T ∈ Ioo (1 / 2 : ℝ) 1 := fun T hT ↦ by
    have hT16 : 16 < T := (le_max_left _ _).trans_lt hT
    have hTexp : 4 * Real.exp (C₂ / C₁) < T := (le_max_right _ _).trans_lt hT
    have hlog_pos : 0 < Real.log (T / 4) := Real.log_pos (by linarith)
    have hlog_gt : C₂ / C₁ < Real.log (T / 4) := by
      rw [Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ (by norm_num : (0 : ℝ) < 4),
        mul_comm]
      exact hTexp
    have hq_pos : 0 < C₂ / (C₁ * Real.log (T / 4)) := by positivity
    have hq_lt1 : C₂ / (C₁ * Real.log (T / 4)) < 1 := by
      rw [div_lt_one (mul_pos hC₁ hlog_pos)]
      have h := mul_lt_mul_of_pos_left hlog_gt hC₁
      rwa [mul_div_cancel₀ _ hC₁.ne'] at h
    have hsq_pos : 0 < Real.sqrt (C₂ / (C₁ * Real.log (T / 4))) := Real.sqrt_pos.mpr hq_pos
    have hsq_lt1 : Real.sqrt (C₂ / (C₁ * Real.log (T / 4))) < 1 := by
      rw [Real.sqrt_lt' one_pos]; linarith
    dsimp only [σ]
    exact ⟨by linarith, by linarith⟩
  have hσ_lim : Tendsto σ atTop (𝓝 (1 / 2 : ℝ)) := by
    have hmul_top := Tendsto.const_mul_atTop hC₁
      (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4)))
    have hq_zero : Tendsto (fun T : ℝ ↦ C₂ / (C₁ * Real.log (T / 4))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hmul_top).const_mul C₂
    have hsq_zero : Tendsto (fun T : ℝ ↦ Real.sqrt (C₂ / (C₁ * Real.log (T / 4))) / 2)
        atTop (𝓝 0) := by
      simpa using (((Real.continuous_sqrt.tendsto 0).comp hq_zero).div_const 2)
    simpa [σ] using tendsto_const_nhds.add hsq_zero
  refine ⟨TΩ, hTΩ1, σ, fun T hT ↦ Ioo_subset_Ico_self (hσ_Ioo T hT), hσ_lim, fun T hT ↦ ?_⟩
  have hT16 : 16 ≤ T := (le_max_left _ _).trans hT.le
  have hT_pos : 0 < T := by linarith
  have hσT := hσ_Ioo T hT
  obtain ⟨r₁, hr₁, hneg⟩ := renormSplitI_add_II_neg_small one_pos hΩb hΩm hΩc hΩpos T hT_pos
  let rΩT : ℝ := min r₁ rtilde
  refine ⟨rΩT, ⟨lt_min hr₁.1 hrtilde.1, (min_le_right _ _).trans_lt hrtilde.2⟩, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := hr.1
  have hr_r₁ : r ∈ Ioo 0 r₁ := ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  have hr_rt : r ∈ Ioo 0 rtilde := ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
  let J : ℝ → ℝ := fun s ↦ uniformDiffusiveEfficiency 1 (dilateSet r Ω) s T
  have hJ_cont : ContinuousOn J (Icc 0 1) :=
    continuousOn_uniformDiffusiveEfficiency_Icc one_pos hΩb hΩm hr_pos hT_pos
  obtain ⟨smin, hsmin_mem, hsmin_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨1 / 2, left_mem_Icc.mpr hσT.1.le⟩
    (hJ_cont.mono (fun _ hs ↦ ⟨by linarith [hs.1], hs.2.trans hσT.2.le⟩))
  have hJ_anti : AntitoneOn J (Icc 0 (1 / 2 : ℝ)) := by
    have hanti_g : AntitoneOn (fun s ↦ renormEfficiency 1 Ω s r T) (Icc 0 (1 / 2 : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
        ((continuousOn_renormEfficiency one_pos hΩb hΩm hr_pos hT_pos.le).mono fun _ hs ↦ hs.1)
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Icc] at hs
        exact (hasDerivAt_renormEfficiency one_pos hΩb hΩm hΩc hr_pos hT_pos
          ⟨hs.1, by linarith [hs.2]⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hs
        have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
        rw [(hasDerivAt_renormEfficiency one_pos hΩb hΩm hΩc hr_pos hT_pos hs01).deriv]
        linarith [hneg r hr_r₁ s hs01 (by norm_num; linarith [hs.2])]
    intro s₁ hs₁ s₂ hs₂ hle
    dsimp only [J]
    rw [uniformDiffusiveEfficiency_dilate_eq_renormEfficiency hs₁.1 (by linarith [hs₁.2])
        hr_pos hT_pos hΩm hΩtop,
      uniformDiffusiveEfficiency_dilate_eq_renormEfficiency hs₂.1 (by linarith [hs₂.2])
        hr_pos hT_pos hΩm hΩtop]
    exact mul_le_mul_of_nonneg_left (hanti_g hs₁ hs₂ hle) (by positivity)
  have hJ_mono : MonotoneOn J (Icc (σ T) 1) := by
    have hmono_g : MonotoneOn (fun s ↦ renormEfficiency 1 Ω s r T) (Icc (σ T) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (σ T) 1)
        ((continuousOn_renormEfficiency one_pos hΩb hΩm hr_pos hT_pos.le).mono
          fun _ hs ↦ show (0 : ℝ) ≤ _ by linarith [hσT.1, hs.1])
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Icc] at hs
        exact (hasDerivAt_renormEfficiency one_pos hΩb hΩm hΩc hr_pos hT_pos
          ⟨by linarith [hσT.1, hs.1], hs.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hs
        rw [(hasDerivAt_renormEfficiency one_pos hΩb hΩm hΩc hr_pos hT_pos
          ⟨by linarith [hσT.1, hs.1], hs.2⟩).deriv]
        have hlog_pos : 0 < Real.log (T / 4) := Real.log_pos (by linarith)
        have h2σ_sq : (2 * σ T - 1) ^ 2 = C₂ / (C₁ * Real.log (T / 4)) := by
          rw [show 2 * σ T - 1 = Real.sqrt (C₂ / (C₁ * Real.log (T / 4))) by dsimp only [σ]; ring,
            Real.sq_sqrt (by positivity)]
        have hzero : C₁ * Real.log (T / 4) - C₂ / (2 * σ T - 1) ^ 2 = 0 := by
          rw [h2σ_sq]; field_simp [hC₁.ne', hC₂.ne', hlog_pos.ne']; ring
        have hge := hlb T hT16 r hr_rt (σ T) hσT s hs
        rwa [hzero, mul_zero] at hge
    intro s₁ hs₁ s₂ hs₂ hle
    dsimp only [J]
    rw [uniformDiffusiveEfficiency_dilate_eq_renormEfficiency (by linarith [hσT.1, hs₁.1])
        hs₁.2 hr_pos hT_pos hΩm hΩtop,
      uniformDiffusiveEfficiency_dilate_eq_renormEfficiency (by linarith [hσT.1, hs₂.1])
        hs₂.2 hr_pos hT_pos hΩm hΩtop]
    exact mul_le_mul_of_nonneg_left (hmono_g hs₁ hs₂ hle) (by positivity)
  refine ⟨smin, hsmin_mem, fun s hs ↦ ?_⟩
  rcases le_or_gt s (1 / 2 : ℝ) with hs_lo | hs_mid
  · exact (hsmin_min ⟨le_rfl, hσT.1.le⟩).trans (hJ_anti ⟨hs.1, hs_lo⟩ ⟨by norm_num, le_rfl⟩ hs_lo)
  · rcases le_or_gt s (σ T) with hs_in | hs_hi
    · exact hsmin_min ⟨hs_mid.le, hs_in⟩
    · exact (hsmin_min ⟨hσT.1.le, le_rfl⟩).trans
        (hJ_mono ⟨le_rfl, hσT.2.le⟩ ⟨hs_hi.le, hs.2⟩ hs_hi.le)

end Corollary33

/-! ### Disproof of Fixed-$r_\Omega$ Quantifier Order and Non-Vacuity Witness -/

section LiteralDisproof

/-- Canonical open symmetric unit interval $(-1, 1)$ embedded in $\mathbb{R}^1$. -/
def unitSymmInterval : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Ioo (-1 : ℝ) 1}

/-- Definitional unfolding of `unitSymmInterval`. -/
theorem unitSymmInterval_def :
    unitSymmInterval = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioo (-1 : ℝ) 1} := by
  unfold unitSymmInterval; rfl

@[simp]
theorem mem_unitSymmInterval_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ unitSymmInterval ↔ x 0 ∈ Ioo (-1 : ℝ) 1 := by
  rw [unitSymmInterval_def]; rfl

private lemma unitSymmInterval_eq_preimage :
    unitSymmInterval = euclideanFin1Equiv ⁻¹' Ioo (-1 : ℝ) 1 := by
  ext x; simp

theorem isBounded_unitSymmInterval : Bornology.IsBounded unitSymmInterval := by
  rw [Metric.isBounded_iff_subset_ball (0 : EuclideanSpace ℝ (Fin 1))]
  refine ⟨2, fun x hx ↦ ?_⟩
  rw [mem_unitSymmInterval_iff] at hx
  rw [Metric.mem_ball, dist_zero_right, ← euclideanFin1Equiv.norm_map x, Real.norm_eq_abs,
    euclideanFin1Equiv_apply, abs_lt]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem measurableSet_unitSymmInterval : MeasurableSet unitSymmInterval := by
  rw [unitSymmInterval_eq_preimage]
  exact measurableSet_Ioo.preimage euclideanFin1Equiv.continuous.measurable

theorem convex_unitSymmInterval : Convex ℝ unitSymmInterval := by
  rw [unitSymmInterval_eq_preimage]
  exact (convex_Ioo (-1 : ℝ) 1).linear_preimage euclideanFin1Equiv.toLinearMap

theorem strictConvex_unitSymmInterval : StrictConvex ℝ unitSymmInterval :=
  strictConvex_of_convex_fin1 convex_unitSymmInterval

theorem volume_unitSymmInterval : volume unitSymmInterval = ENNReal.ofReal 2 := by
  rw [unitSymmInterval_eq_preimage, euclideanFin1Equiv_measurePreserving.measure_preimage
    measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo]
  norm_num

theorem volume_unitSymmInterval_pos : 0 < volume unitSymmInterval := by
  rw [volume_unitSymmInterval]; positivity

theorem volume_real_unitSymmInterval : volume.real unitSymmInterval = 2 := by
  rw [Measure.real, volume_unitSymmInterval, ENNReal.toReal_ofReal (by norm_num)]

/-- **Disproof of literal fixed-$r_\Omega$ Corollary 3.3**:
On $\Omega = (-1, 1)$ (`unitSymmInterval`), one cannot fix $r_\Omega \in (0, 1)$
independently of $T$: for every $T_\Omega > 1$ and $r_\Omega \in (0, 1)$, taking
$r = r_\Omega / 2$ yields $T \mathcal{J}^{\Omega_r}(1/4, T) = \mathcal{O}(1)$ while
$\inf_{s \in [1/2, 1]} T \mathcal{J}^{\Omega_r}(s, T) \to +\infty$ as $T \to +\infty$. -/
theorem not_corollary33_fixed_r :
    ¬ (∃ TΩ > (1 : ℝ), ∃ rΩ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo 0 rΩ, ∀ T > TΩ,
        ∃ σT ∈ Ico (1 / 2 : ℝ) 1, ∃ smin ∈ Icc (1 / 2 : ℝ) σT,
          IsMinOn (fun s ↦ uniformDiffusiveEfficiency 1 (dilateSet r unitSymmInterval) s T)
            (Icc 0 1) smin) := by
  rintro ⟨TΩ, _, rΩ, hrΩ, hcorr⟩
  let r : ℝ := rΩ / 2
  have hr_pos : 0 < r := half_pos hrΩ.1
  have hr_lt : r < rΩ := half_lt_self hrΩ.1
  have hr_lt1 : r < 1 := hr_lt.trans hrΩ.2
  have hΩtop : volume unitSymmInterval ≠ ⊤ := isBounded_unitSymmInterval.measure_lt_top.ne
  have hlim := tendsto_mul_uniformDiffusiveEfficiency_dilate measurableSet_unitSymmInterval
    isBounded_unitSymmInterval convex_unitSymmInterval volume_unitSymmInterval_pos hr_pos
    (show (1 / 4 : ℝ) ∈ Ioo 0 (1 / 2) by norm_num)
  let L : ℝ := (volume.real unitSymmInterval)⁻¹ ^ 2 * infTimeEfficiency unitSymmInterval r (1 / 4)
  obtain ⟨T₁, hT₁⟩ :=
    eventually_atTop.mp (hlim.eventually (eventually_le_nhds (by linarith : L < L + 1)))
  let c₀ : ℝ := (1 - Real.exp (-1)) * 2 / Real.pi ^ 3
  have hc₀ : 0 < c₀ := div_pos
    (mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) two_pos)
    (pow_pos Real.pi_pos 3)
  let M : ℝ := max ((L + 2) / c₀) 1
  let T : ℝ := max (max (TΩ + 1) 16) (max T₁ ((2 * Real.exp M) ^ 2))
  have hTΩ_lt : TΩ < T := by
    have : TΩ + 1 ≤ T := (le_max_left _ _).trans (le_max_left _ _)
    linarith
  have hT16 : 16 ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hT_pos : 0 < T := by linarith
  have hTM : (2 * Real.exp M) ^ 2 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hJ_ub : T * uniformDiffusiveEfficiency 1 (dilateSet r unitSymmInterval) (1 / 4) T ≤
      L + 1 := hT₁ T ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨σT, hσT, smin, hsmin, hmin⟩ := hcorr r ⟨hr_pos, hr_lt⟩ T hTΩ_lt
  have hsmin_01 : smin ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hsmin.1], hsmin.2.trans hσT.2.le⟩
  have hmin_le : T * uniformDiffusiveEfficiency 1 (dilateSet r unitSymmInterval) smin T ≤
      L + 1 := (mul_le_mul_of_nonneg_left (hmin (show (1 / 4 : ℝ) ∈ Icc 0 1 by norm_num))
        hT_pos.le).trans hJ_ub
  have hsqrt_ge : 4 ≤ Real.sqrt T := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_pos : 0 < Real.sqrt T := by linarith
  let a : ℝ := r / (2 * Real.pi * Real.sqrt T)
  let b : ℝ := r / (4 * Real.pi)
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hab : a < b := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    exact mul_lt_mul_of_pos_left (by nlinarith [Real.pi_pos, hsqrt_ge]) hr_pos
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {ξ | euclideanFin1Equiv ξ ∈ Ioo a b}
  have hS_meas : MeasurableSet S :=
    measurableSet_Ioo.preimage euclideanFin1Equiv.continuous.measurable
  let G : EuclideanSpace ℝ (Fin 1) → ℝ := fun ξ ↦
    sigma (T * r ^ (-2 * smin) * (2 * Real.pi * ‖ξ‖) ^ (2 * smin)) *
      ‖𝓕 (unitSymmInterval.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2
  have hG_int : Integrable G volume := by
    have hm1 : Measurable (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
        T * r ^ (-2 * smin) * (2 * Real.pi * ‖ξ‖) ^ (2 * smin)) :=
      measurable_const.mul ((measurable_const.mul continuous_norm.measurable).pow_const _)
    have hcont := continuous_fourier_indicator measurableSet_unitSymmInterval hΩtop
    refine (integrable_norm_sq_fourier_indicator measurableSet_unitSymmInterval hΩtop).mono
      ((measurable_sigma.comp hm1).mul (hcont.norm.pow 2).measurable).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ ?_)
    have harg : 0 ≤ T * r ^ (-2 * smin) * (2 * Real.pi * ‖ξ‖) ^ (2 * smin) :=
      mul_nonneg (mul_nonneg hT_pos.le (Real.rpow_nonneg hr_pos.le _))
        (Real.rpow_nonneg (by positivity) _)
    rw [Real.norm_of_nonneg (mul_nonneg (sigma_pos harg).le (sq_nonneg _)),
      Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (sq_nonneg _) (sigma_le_one harg)
  have hS_pt : ∀ ξ ∈ S,
      ((1 - Real.exp (-1)) * r / (2 * Real.pi) * (4 / Real.pi) ^ 2) *
        (euclideanFin1Equiv ξ)⁻¹ ≤ T * G ξ := fun ξ hξ ↦ by
    let t : ℝ := euclideanFin1Equiv ξ
    have ht_pos : 0 < t := ha_pos.trans hξ.1
    have hnorm : ‖ξ‖ = t := by
      rw [← euclideanFin1Equiv.norm_map ξ, Real.norm_eq_abs, abs_of_pos ht_pos]
    let u : ℝ := 2 * Real.pi * t / r
    have hu_pos : 0 < u := by positivity
    have hu_lt1 : u < 1 := by
      have h1 : 2 * Real.pi * t < r / 2 := by
        have := mul_lt_mul_of_pos_left hξ.2 (by positivity : 0 < 2 * Real.pi)
        calc 2 * Real.pi * t < 2 * Real.pi * b := this
          _ = r / 2 := by dsimp only [b]; field_simp [Real.pi_ne_zero]; ring
      rw [div_lt_one hr_pos]; linarith
    have hTu2 : 1 < T * u ^ 2 := by
      have h1 : (Real.sqrt T)⁻¹ < u := by
        have hmul := mul_lt_mul_of_pos_left hξ.1 (by positivity : 0 < 2 * Real.pi)
        have ha_eq : 2 * Real.pi * a = r * (Real.sqrt T)⁻¹ := by
          dsimp only [a]; field_simp [Real.pi_ne_zero, hsqrt_pos.ne']
        rw [ha_eq] at hmul; exact (lt_div_iff₀ hr_pos).mpr (by linarith)
      have hsq : T⁻¹ < u ^ 2 := by
        have := pow_lt_pow_left₀ h1 (inv_nonneg.mpr hsqrt_pos.le) (by norm_num : 2 ≠ 0)
        rwa [inv_pow, Real.sq_sqrt hT_pos.le] at this
      calc (1 : ℝ) = T * T⁻¹ := (mul_inv_cancel₀ hT_pos.ne').symm
        _ < T * u ^ 2 := mul_lt_mul_of_pos_left hsq hT_pos
    have hx_eq : T * r ^ (-2 * smin) * (2 * Real.pi * ‖ξ‖) ^ (2 * smin) = T * u ^ (2 * smin) := by
      rw [hnorm, mul_assoc]; congr 1
      dsimp only [u]
      rw [div_eq_inv_mul, Real.mul_rpow (inv_nonneg.mpr hr_pos.le) (by positivity),
        Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le, neg_mul]
    have hx_lo : 1 < T * u ^ (2 * smin) := hTu2.trans_le (mul_le_mul_of_nonneg_left
      ((Real.rpow_two u).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_ge hu_pos hu_lt1.le (by linarith [hsmin.2, hσT.2])))
      hT_pos.le)
    have hx_hi : T * u ^ (2 * smin) ≤ T * u := mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_ge hu_pos hu_lt1.le (by linarith [hsmin.1])).trans_eq
        (Real.rpow_one u))
      hT_pos.le
    have hσ_lb : (1 - Real.exp (-1)) / (T * u) ≤ sigma (T * u ^ (2 * smin)) := by
      rw [sigma_of_ne_zero (by linarith)]
      exact div_le_div₀ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
        (sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1) (by linarith) hx_hi
    have hF_lb : (4 / Real.pi) ^ 2 ≤
        ‖𝓕 (unitSymmInterval.indicator (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 := by
      have hind : unitSymmInterval.indicator (fun _ ↦ (1 : ℂ)) =
          ((Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ))) ∘ euclideanFin1Equiv := by
        ext x; rw [Function.comp_apply, euclideanFin1Equiv_apply]
        by_cases hx : x 0 ∈ Ioo (-1 : ℝ) 1
        · rw [indicator_of_mem ((mem_unitSymmInterval_iff x).mpr hx), indicator_of_mem hx]
        · rw [indicator_of_notMem (mt (mem_unitSymmInterval_iff x).mp hx), indicator_of_notMem hx]
      rw [hind, Real.fourier_comp_linearIsometry euclideanFin1Equiv
          ((Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ))) ξ,
        fourier_Ioo_symm_interval (R := 1) zero_le_one t,
        mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have ht4 : t ≤ 1 / 4 := (hξ.2.trans (by
        dsimp only [b]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [Real.pi_gt_three])).le
      have h2pi_pos : 0 < 2 * Real.pi * t := by positivity
      have hsinc : 2 / Real.pi ≤ Real.sinc (2 * Real.pi * t) := by
        rw [Real.sinc_of_ne_zero h2pi_pos.ne', le_div_iff₀ h2pi_pos]
        linarith [Real.mul_le_sin h2pi_pos.le (by nlinarith [Real.pi_pos] :
          2 * Real.pi * t ≤ Real.pi / 2)]
      exact pow_le_pow_left₀ (by positivity)
        (by linarith [hsinc, show (4 : ℝ) / Real.pi = 2 * (2 / Real.pi) by ring]) 2
    dsimp only [G]; rw [hx_eq]
    have hTσ : (1 - Real.exp (-1)) * r / (2 * Real.pi) * t⁻¹ ≤
        T * sigma (T * u ^ (2 * smin)) := by
      rw [show (1 - Real.exp (-1)) * r / (2 * Real.pi) * t⁻¹ =
          T * ((1 - Real.exp (-1)) / (T * u)) by
        dsimp only [u]; field_simp [hT_pos.ne', hr_pos.ne', Real.pi_ne_zero, ht_pos.ne']]
      exact mul_le_mul_of_nonneg_left hσ_lb hT_pos.le
    refine le_of_eq_of_le (by ring) ((mul_le_mul hTσ hF_lb (by positivity)
      (mul_nonneg hT_pos.le (sigma_pos (by linarith)).le)).trans_eq (mul_assoc _ _ _))
  have hS_vol : volume S = ENNReal.ofReal (b - a) := by
    rw [show S = euclideanFin1Equiv ⁻¹' Ioo a b from rfl,
      euclideanFin1Equiv_measurePreserving.measure_preimage measurableSet_Ioo.nullMeasurableSet,
      Real.volume_Ioo]
  have hinv_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ (euclideanFin1Equiv ξ)⁻¹)
      S volume := by
    refine (integrableOn_const (C := a⁻¹) (by rw [hS_vol]; exact ENNReal.ofReal_ne_top)).mono'
      (measurable_inv.comp euclideanFin1Equiv.continuous.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hS_meas] with ξ hξ
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (ha_pos.trans hξ.1).le)]
    exact inv_anti₀ ha_pos hξ.1.le
  have hinv_val : ∫ ξ in S, (euclideanFin1Equiv ξ)⁻¹ = Real.log (Real.sqrt T / 2) := by
    have heq : S.indicator (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ (euclideanFin1Equiv ξ)⁻¹) =
        fun ξ ↦ ((Ioo a b).indicator (fun t : ℝ ↦ t⁻¹)) (euclideanFin1Equiv ξ) := by
      ext ξ; by_cases hξ : ξ ∈ S
      · have hξ' : euclideanFin1Equiv ξ ∈ Ioo a b := hξ
        rw [indicator_of_mem hξ, indicator_of_mem hξ']
      · have hξ' : euclideanFin1Equiv ξ ∉ Ioo a b := hξ
        rw [indicator_of_notMem hξ, indicator_of_notMem hξ']
    rw [← integral_indicator hS_meas, heq,
      euclideanFin1Equiv_measurePreserving.integral_comp
        euclideanFin1Equiv.toHomeomorph.measurableEmbedding
        ((Ioo a b).indicator (fun t : ℝ ↦ t⁻¹)),
      integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hab.le, integral_inv_of_pos ha_pos hb_pos]
    congr 1; dsimp only [a, b]; field_simp [Real.pi_ne_zero, hr_pos.ne', hsqrt_pos.ne']; norm_num
  have hmono1 := setIntegral_mono_on (hinv_int.const_mul _) (hG_int.const_mul T).integrableOn
    hS_meas hS_pt
  rw [integral_const_mul, hinv_val] at hmono1
  have hmono2 : ∫ ξ in S, T * G ξ ≤ ∫ ξ : EuclideanSpace ℝ (Fin 1), T * G ξ :=
    setIntegral_le_integral (hG_int.const_mul T) (ae_of_all _ fun ξ ↦ mul_nonneg hT_pos.le
      (mul_nonneg (sigma_pos (mul_nonneg (mul_nonneg hT_pos.le (Real.rpow_nonneg hr_pos.le _))
        (Real.rpow_nonneg (by positivity) _))).le (sq_nonneg _)))
  have hJ_lb : c₀ * Real.log (Real.sqrt T / 2) ≤
      T * uniformDiffusiveEfficiency 1 (dilateSet r unitSymmInterval) smin T := by
    rw [uniformDiffusiveEfficiency_dilate_eq_renormEfficiency hsmin_01.1 hsmin_01.2 hr_pos hT_pos
        measurableSet_unitSymmInterval hΩtop, renormEfficiency_def, pow_one,
      volume_real_unitSymmInterval, show T * (r⁻¹ * (2 : ℝ)⁻¹ ^ 2 * ∫ ξ, G ξ) =
        (r⁻¹ * (2 : ℝ)⁻¹ ^ 2) * ∫ ξ, T * G ξ by rw [integral_const_mul]; ring]
    have hconst_eq : c₀ = (r⁻¹ * (2 : ℝ)⁻¹ ^ 2) *
        ((1 - Real.exp (-1)) * r / (2 * Real.pi) * (4 / Real.pi) ^ 2) := by
      dsimp only [c₀]; field_simp [hr_pos.ne', Real.pi_ne_zero]; ring
    rw [hconst_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hmono1.trans hmono2) (by positivity)
  have hlog_ge : L + 2 ≤ c₀ * Real.log (Real.sqrt T / 2) := by
    have h1 : 2 * Real.exp M ≤ Real.sqrt T := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.exp M)]; exact Real.sqrt_le_sqrt hTM
    have h2 : M ≤ Real.log (Real.sqrt T / 2) :=
      (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith)
    have h3 := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans h2) hc₀.le
    rwa [mul_div_cancel₀ _ hc₀.ne'] at h3
  linarith

/-- Joint satisfiability (non-vacuity) witness for Theorem 3.2: for every $n \ge 1$, the open
unit ball $B_1(0) \subset \mathbb{R}^n$ is bounded, measurable, strictly convex, and of positive
volume. -/
theorem nonvacuity_theorem32 {n : ℕ} (hn : 0 < n) :
    let Ω : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
    0 < n ∧ Bornology.IsBounded Ω ∧ MeasurableSet Ω ∧ StrictConvex ℝ Ω ∧ 0 < volume Ω :=
  ⟨hn, Metric.isBounded_ball, measurableSet_ball,
    (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).strictConvex_of_isOpen Metric.isOpen_ball,
    Metric.measure_ball_pos volume 0 one_pos⟩

end LiteralDisproof

end Papers.arxiv_2508_13487
