module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingfan Xia, Zhenwei Lin, Qi Deng,
   "Revisiting Randomized Smoothing: Nonsmooth Nonconvex Optimization Beyond Global Lipschitz
   Continuity", arXiv:2508.13496, https://arxiv.org/abs/2508.13496. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.VectorBallSmoothing
public import PaperLib.Probability.Martingale.Concentration
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2508_13496.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Martingale.Basic

/-!
# Sublevel Boundedness, Freedman Concentration, and Normalized Inner-Product Bounds

Formalizes Section 4 Assumption 1 (`IsLevelBounded`), Appendix D.1 sufficient
conditions for sublevel boundedness of `ballSmoothedFun` (together with the counterexample showing
the necessity of `+ 1` in Condition 1), Lemma 8 (Freedman's inequality for martingale difference
sequences), Lemma 10 (normalized inner-product lower bound, both for `y ≠ 0` and unconditionally via
`NormedSpace.normalize`), and the canonical spherical stream probability space (`SphereStreamSpace`)
of Xia, Lin, and Deng (`arXiv:2508.13496`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_13496

open Filter Function MeasureTheory Metric Module ProbabilityTheory Set TauCeti TauCeti.Probability
  Topology VariationalAnalysis
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Section 4 Assumption 1 (`assu:level_set`) and Appendix D.1 (`subsec:discuss_assum`) -/

/-- A function `f : E → ℝ` is level-bounded if every sublevel set `{x | f x ≤ ν}` is bounded. -/
def IsLevelBounded {E : Type*} [Bornology E] (f : E → ℝ) : Prop :=
  ∀ ν : ℝ, Bornology.IsBounded {x : E | f x ≤ ν}

/-- Characterization of `IsLevelBounded` in terms of sublevel set boundedness. -/
theorem isLevelBounded_iff {E : Type*} [Bornology E] {f : E → ℝ} :
    IsLevelBounded f ↔ ∀ ν : ℝ, Bornology.IsBounded {x : E | f x ≤ ν} := Iff.rfl

/-- Rational smooth objective `f(x) = 2 - (1 + x ^ 2)⁻¹` on `ℝ` witnessing that Condition 1 in
Appendix D.1 requires an additive `+ 1` floor in the denominator when `α(x) + β(x, δ) → 0`. -/
def appendixD1Fun (x : ℝ) : ℝ := 2 - (1 + x ^ 2)⁻¹

/-- Subgradient growth modulus `α(x) = (1 + x ^ 2)⁻¹` for `appendixD1Fun`. -/
def appendixD1Alpha (x : ℝ) : ℝ := (1 + x ^ 2)⁻¹

/-- Neighborhood variation modulus `β(x, r) = (1 + x ^ 2)⁻¹ + (1 + max (|x| - r) 0 ^ 2)⁻¹` for
`appendixD1Fun`. -/
def appendixD1Beta (x r : ℝ) : ℝ :=
  (1 + x ^ 2)⁻¹ + (1 + max (|x| - r) 0 ^ 2)⁻¹

private lemma hasStrictFDerivAt_appendixD1Fun (x : ℝ) :
    HasStrictFDerivAt appendixD1Fun (innerSL ℝ (2 * x / (1 + x ^ 2) ^ 2)) x := by
  have hd : ∀ z : ℝ, HasDerivAt appendixD1Fun (2 * z / (1 + z ^ 2) ^ 2) z := fun z ↦ by
    have hpoly : HasDerivAt (fun w : ℝ ↦ 1 + w ^ 2) (2 * z) z := by
      simpa using ((hasDerivAt_pow 2 z).const_add 1).congr_deriv (by ring)
    have hinv : HasDerivAt (fun w : ℝ ↦ (1 + w ^ 2)⁻¹) (-(2 * z) / (1 + z ^ 2) ^ 2) z :=
      hpoly.inv (by positivity)
    exact ((hasDerivAt_const z (2 : ℝ)).sub hinv).congr_deriv (by ring)
  have hc : Continuous (fun z : ℝ ↦ 2 * z / (1 + z ^ 2) ^ 2) :=
    (continuous_const.mul continuous_id).div
      ((continuous_const.add (continuous_pow 2)).pow 2) fun z ↦ by positivity
  refine hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (f' := fun z : ℝ ↦ innerSL ℝ (2 * z / (1 + z ^ 2) ^ 2)) (.of_forall fun z ↦ ?_)
    (((innerSL ℝ).continuous.comp hc).continuousAt)
  exact (hd z).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
    simp [innerSL_apply_apply])

/-- **Appendix D.1 Condition 1 Counterexample**: `appendixD1Fun` satisfies `HasSubgradGrowth`, is
bounded below by `1`, and has `f(x) / (α(x) + β(x, δ)) → +∞` as `|x| → ∞` for every `δ > 0`, yet
`ballSmoothedFun δ appendixD1Fun` is bounded above by `2` everywhere and fails `IsLevelBounded`. -/
theorem counterexample_appendix_d1_cond1 :
    HasSubgradGrowth appendixD1Fun appendixD1Alpha appendixD1Beta ∧
      (∀ x : ℝ, 1 ≤ appendixD1Fun x) ∧
      (∀ δ : ℝ, 0 < δ →
        Tendsto (fun x : ℝ ↦ appendixD1Fun x / (appendixD1Alpha x + appendixD1Beta x δ))
          (Bornology.cobounded ℝ) atTop) ∧
      (∀ δ : ℝ, 0 < δ →
        ¬ IsLevelBounded (NonsmoothOptimization.ballSmoothedFun δ appendixD1Fun)) := by
  have hf_ge (x : ℝ) : 1 ≤ appendixD1Fun x := by
    have hle : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
    dsimp [appendixD1Fun]; linarith
  have hf_le (x : ℝ) : appendixD1Fun x ≤ 2 := by
    have hnonneg : 0 ≤ (1 + x ^ 2)⁻¹ := by positivity
    dsimp [appendixD1Fun]; linarith
  have hα_cont : Continuous appendixD1Alpha :=
    (continuous_const.add (continuous_pow 2)).inv₀ fun x ↦ by dsimp; positivity
  have hβ_cont : Continuous (Function.uncurry appendixD1Beta) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ (1 + p.1 ^ 2)⁻¹) :=
      hα_cont.comp continuous_fst
    have h2 : Continuous (fun p : ℝ × ℝ ↦ (1 + max (|p.1| - p.2) 0 ^ 2)⁻¹) :=
      (continuous_const.add
        ((((continuous_abs.comp continuous_fst).sub continuous_snd).max continuous_const).pow
          2)).inv₀ fun p ↦ by dsimp; positivity
    exact h1.add h2
  have hgrowth : HasSubgradGrowth appendixD1Fun appendixD1Alpha appendixD1Beta := by
    rw [hasSubgradGrowth_real_iff]
    refine ⟨VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.2 fun x ↦ ?_,
      hα_cont, fun x ↦ by dsimp [appendixD1Alpha]; positivity,
      hβ_cont.continuousOn,
      fun x r _ ↦ by dsimp [appendixD1Beta]; positivity,
      fun x r₁ _ r₂ _ hr₁₂ ↦ ?_, fun x ζ hζ ↦ ?_, fun x y ↦ ?_⟩
    · obtain ⟨K, U, hU, hlip⟩ := (hasStrictFDerivAt_appendixD1Fun x).exists_lipschitzOnWith
      exact ⟨K, VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
        ⟨U, hU, hlip⟩⟩
    · dsimp only [appendixD1Beta]
      have hinv_le : (1 + max (|x| - r₁) 0 ^ 2)⁻¹ ≤ (1 + max (|x| - r₂) 0 ^ 2)⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        have hm : max (|x| - r₂) 0 ≤ max (|x| - r₁) 0 := max_le_max_right 0 (by linarith)
        nlinarith [le_max_right (|x| - r₂) 0]
      linarith
    · rw [(hasStrictFDerivAt_appendixD1Fun x).clarkeGradSubdiff_eq_singleton,
        mem_singleton_iff] at hζ
      subst hζ
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos two_pos,
        abs_of_pos (by positivity : 0 < (1 + x ^ 2) ^ 2)]
      dsimp only [appendixD1Alpha]
      have h2x : 2 * |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
      calc 2 * |x| / (1 + x ^ 2) ^ 2 ≤ (1 + x ^ 2) / (1 + x ^ 2) ^ 2 := by gcongr
        _ = (1 + x ^ 2)⁻¹ := by field_simp
    · dsimp only [appendixD1Alpha, appendixD1Beta]
      have h0x : 0 ≤ (1 + x ^ 2)⁻¹ := by positivity
      have h0y : 0 ≤ (1 + y ^ 2)⁻¹ := by positivity
      have htri : max (|x| - ‖y - x‖) 0 ≤ |y| := by
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact max_le (by linarith [abs_sub_abs_le_abs_sub x y]) (abs_nonneg y)
      have hy_le : (1 + y ^ 2)⁻¹ ≤ (1 + max (|x| - ‖y - x‖) 0 ^ 2)⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        have hm0 : 0 ≤ max (|x| - ‖y - x‖) 0 := le_max_right _ _
        nlinarith [sq_abs y]
      exact (abs_sub _ _).trans
        (by rw [abs_of_nonneg h0x, abs_of_nonneg h0y]; linarith)
  refine ⟨hgrowth, hf_ge, fun δ hδ ↦ ?_, fun δ hδ hlev ↦ ?_⟩
  · rw [Filter.tendsto_atTop]
    intro B
    set M : ℝ := max 1 (3 * max B 0)
    have hM1 : 1 ≤ M := le_max_left _ _
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (δ + M))]
      with x hx
    rw [Real.norm_eq_abs] at hx
    have hxM : M ≤ |x| := by linarith
    have hxd : M ≤ max (|x| - δ) 0 := le_trans (by linarith) (le_max_left _ _)
    have hα_le : (1 + x ^ 2)⁻¹ ≤ (1 + M ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith [sq_abs x])
    have hβ_le : (1 + max (|x| - δ) 0 ^ 2)⁻¹ ≤ (1 + M ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith)
    have hsum_pos : 0 < appendixD1Alpha x + appendixD1Beta x δ := by
      dsimp [appendixD1Alpha, appendixD1Beta]; positivity
    have hsum_le : appendixD1Alpha x + appendixD1Beta x δ ≤ 3 * (1 + M ^ 2)⁻¹ := by
      dsimp [appendixD1Alpha, appendixD1Beta]; linarith
    have hB_le : B ≤ (1 + M ^ 2) / 3 := by
      have h3B : 3 * B ≤ M := le_trans (by linarith [le_max_left B 0]) (le_max_right 1 _)
      nlinarith
    calc B ≤ (1 + M ^ 2) / 3 := hB_le
      _ = 1 / (3 * (1 + M ^ 2)⁻¹) := by field_simp
      _ ≤ appendixD1Fun x / (appendixD1Alpha x + appendixD1Beta x δ) :=
          div_le_div₀ (zero_le_one.trans (hf_ge x)) (hf_ge x) hsum_pos hsum_le
  · have := isProbabilityMeasure_uniformBallMeasure (c := (0 : ℝ)) zero_le_one
    have hsm_le (x : ℝ) : NonsmoothOptimization.ballSmoothedFun δ appendixD1Fun x ≤ 2 := by
      rw [NonsmoothOptimization.ballSmoothedFun_def]
      have hcont : Continuous (fun u : ℝ ↦ appendixD1Fun (x + δ • u)) :=
        hgrowth.locallyLipschitz.continuous.comp
          (continuous_const.add (continuous_id.const_smul δ))
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ) 1).exists_bound_of_continuousOn
        hcont.continuousOn
      have hint : Integrable (fun u : ℝ ↦ appendixD1Fun (x + δ • u))
          (uniformBallMeasure (0 : ℝ) 1) :=
        Integrable.of_bound hcont.aestronglyMeasurable C <| by
          filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : ℝ) 1] with u hu
          exact hC u hu
      exact (integral_mono hint (integrable_const (2 : ℝ)) fun u ↦ hf_le _).trans_eq (by simp)
    obtain ⟨R, _, hsub⟩ :=
      (isLevelBounded_iff.1 hlev (2 + δ)).subset_closedBall_lt 0 0
    have hmem : R + 1 ∈ Metric.closedBall (0 : ℝ) R :=
      hsub (show NonsmoothOptimization.ballSmoothedFun δ appendixD1Fun (R + 1) ≤ 2 + δ by
        linarith [hsm_le (R + 1)])
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by linarith)] at hmem
    linarith

private lemma integrable_ball_shift_of_continuous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Continuous f) (δ : ℝ) (x : E) :
    Integrable (fun u : E ↦ f (x + δ • u)) (uniformBallMeasure (0 : E) 1) := by
  have hcont : Continuous (fun u : E ↦ f (x + δ • u)) :=
    hf.comp (continuous_const.add (continuous_const.smul continuous_id))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hcont.continuousOn
  exact Integrable.of_bound hcont.aestronglyMeasurable C <| by
    filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with u hu
    exact hC u hu

private lemma abs_ballSmoothedFun_sub_le_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {δ : ℝ} (hδ : 0 ≤ δ) (x : E) :
    |NonsmoothOptimization.ballSmoothedFun δ f x - f x| ≤ δ * (α x + β x δ) := by
  have := isProbabilityMeasure_uniformBallMeasure (c := (0 : E)) zero_le_one
  rw [NonsmoothOptimization.ballSmoothedFun_def, ← Real.norm_eq_abs,
    show f x = ∫ _ : E, f x ∂uniformBallMeasure (0 : E) 1 by simp,
    ← integral_sub (integrable_ball_shift_of_continuous hf.locallyLipschitz.continuous δ x)
      (integrable_const (f x)),
    ← show (∫ _ : E, (δ * (α x + β x δ)) ∂uniformBallMeasure (0 : E) 1) =
      δ * (α x + β x δ) by simp]
  refine norm_integral_le_of_norm_le (integrable_const _) ?_
  filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with u hu
  have hu1 : ‖u‖ ≤ 1 := by simpa using hu
  have hdu : ‖(x + δ • u) - x‖ ≤ δ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ]
    exact (mul_le_mul_of_nonneg_left hu1 hδ).trans_eq (mul_one δ)
  have hsub := norm_sub_le_of_hasSubgradGrowth hf x (x + δ • u)
  rw [norm_sub_rev] at hsub
  have hβ : β x ‖(x + δ • u) - x‖ ≤ β x δ :=
    hf.monotoneOn_beta x (norm_nonneg _) hδ hdu
  have hmod : α x + β x ‖(x + δ • u) - x‖ ≤ α x + β x δ := by linarith
  exact hsub.trans ((mul_le_mul hmod hdu (norm_nonneg _)
    (add_nonneg (hf.alpha_nonneg x) (hf.beta_nonneg x hδ))).trans_eq (mul_comm _ _))

/-- **Appendix D.1 Condition 1 (repaired)**: Under `HasSubgradGrowth f α β` and `0 ≤ δ`, if
`f(x) / (α(x) + β(x, δ) + 1) → +∞` along `Bornology.cobounded E`, then
`ballSmoothedFun δ f` has bounded sublevel sets. -/
theorem isLevelBounded_ballSmoothedFun_of_ratio_tendsto {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hratio : Tendsto (fun x : E ↦ f x / (α x + β x δ + 1)) (Bornology.cobounded E) atTop) :
    IsLevelBounded (NonsmoothOptimization.ballSmoothedFun δ f) := by
  rw [isLevelBounded_iff]
  intro ν
  set M : ℝ := max (δ + 1) (|ν| + 1)
  have hcob : {x : E | M ≤ f x / (α x + β x δ + 1)} ∈ Bornology.cobounded E :=
    hratio.eventually (eventually_ge_atTop M)
  have hbdd : Bornology.IsBounded {x : E | M ≤ f x / (α x + β x δ + 1)}ᶜ :=
    Bornology.isBounded_compl_iff.2 hcob
  refine hbdd.subset fun x hx hMx ↦ ?_
  simp only [mem_ofPred_eq] at hx hMx
  set S : ℝ := α x + β x δ
  have hS0 : 0 ≤ S := add_nonneg (hf.alpha_nonneg x) (hf.beta_nonneg x hδ)
  have hS1 : 0 < S + 1 := by linarith
  have hf_lower : M * (S + 1) ≤ f x := (le_div_iff₀ hS1).1 hMx
  have hf_upper : f x ≤ NonsmoothOptimization.ballSmoothedFun δ f x + δ * S := by
    have habs := abs_ballSmoothedFun_sub_le_aux hf hδ x
    linarith [(abs_le.1 habs).1]
  have hδM : δ * S ≤ M * S :=
    mul_le_mul_of_nonneg_right (by linarith [le_max_left (δ + 1) (|ν| + 1)]) hS0
  have hνM : ν < M := lt_of_le_of_lt (le_abs_self ν)
    (lt_of_lt_of_le (by linarith) (le_max_right (δ + 1) (|ν| + 1)))
  linarith

/-- **Appendix D.1 Condition 2**: If `f : E → ℝ` is continuous and satisfies the polynomial error
bound `f_star + σ * Metric.infDist x S ^ p ≤ f x` (`0 < σ`, `1 ≤ p`) with respect to a nonempty
bounded set `S`, then `ballSmoothedFun δ f` has bounded sublevel sets for every `0 ≤ δ`. -/
theorem isLevelBounded_ballSmoothedFun_of_error_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Continuous f) {δ : ℝ} (hδ : 0 ≤ δ) {S : Set E}
    (hS_ne : S.Nonempty) (hS_bdd : Bornology.IsBounded S) {f_star σ p : ℝ}
    (hσ : 0 < σ) (hp : 1 ≤ p)
    (herr : ∀ x : E, f_star + σ * Metric.infDist x S ^ p ≤ f x) :
    IsLevelBounded (NonsmoothOptimization.ballSmoothedFun δ f) := by
  have := isProbabilityMeasure_uniformBallMeasure (c := (0 : E)) zero_le_one
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨s₀, hs₀⟩ := hS_ne
  obtain ⟨R_S, _, hS_sub⟩ := hS_bdd.subset_closedBall_lt 0 s₀
  rw [isLevelBounded_iff]
  intro ν
  set B : ℝ := (max (ν - f_star) 0 / σ) ^ (1 / p)
  refine (Metric.isBounded_closedBall (x := s₀) (r := δ + B + 1 + R_S)).subset fun x hx ↦ ?_
  simp only [mem_ofPred_eq] at hx
  have hpt_lower : f_star + σ * max (Metric.infDist x S - δ) 0 ^ p ≤
      NonsmoothOptimization.ballSmoothedFun δ f x := by
    rw [NonsmoothOptimization.ballSmoothedFun_def,
      ← show (∫ _ : E, (f_star + σ * max (Metric.infDist x S - δ) 0 ^ p)
          ∂uniformBallMeasure (0 : E) 1) =
        f_star + σ * max (Metric.infDist x S - δ) 0 ^ p by simp]
    refine integral_mono_ae (integrable_const _) (integrable_ball_shift_of_continuous hf δ x) ?_
    filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with u hu
    have hu1 : ‖u‖ ≤ 1 := by simpa using hu
    have hdist : dist x (x + δ • u) ≤ δ := by
      rw [dist_eq_norm, show x - (x + δ • u) = -(δ • u) by abel, norm_neg, norm_smul,
        Real.norm_of_nonneg hδ]
      exact (mul_le_mul_of_nonneg_left hu1 hδ).trans_eq (mul_one δ)
    have hinf : max (Metric.infDist x S - δ) 0 ≤ Metric.infDist (x + δ • u) S :=
      max_le (by linarith [Metric.infDist_le_infDist_add_dist (x := x) (y := x + δ • u) (s := S)])
        Metric.infDist_nonneg
    have hrpow : max (Metric.infDist x S - δ) 0 ^ p ≤ Metric.infDist (x + δ • u) S ^ p :=
      Real.rpow_le_rpow (le_max_right _ _) hinf hp_pos.le
    exact (by linarith [mul_le_mul_of_nonneg_left hrpow hσ.le] :
      f_star + σ * max (Metric.infDist x S - δ) 0 ^ p ≤
        f_star + σ * Metric.infDist (x + δ • u) S ^ p).trans (herr _)
  have hpow_le : max (Metric.infDist x S - δ) 0 ^ p ≤ max (ν - f_star) 0 / σ := by
    rw [le_div_iff₀ hσ]
    linarith [le_max_left (ν - f_star) 0]
  have hmax_le : max (Metric.infDist x S - δ) 0 ≤ B := by
    have hm0 : 0 ≤ max (Metric.infDist x S - δ) 0 := le_max_right _ _
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hm0 p) hpow_le (one_div_nonneg.2 hp_pos.le)
    rwa [← Real.rpow_mul hm0, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hr
  have hinf_lt : Metric.infDist x S < δ + B + 1 := by
    linarith [le_max_left (Metric.infDist x S - δ) 0]
  obtain ⟨y, hyS, hdxy⟩ := (Metric.infDist_lt_iff ⟨s₀, hs₀⟩).1 hinf_lt
  have hys₀ : dist y s₀ ≤ R_S := mem_closedBall.1 (hS_sub hyS)
  rw [mem_closedBall]
  exact (dist_triangle x y s₀).trans (by linarith)

/-! ### Lemma 8 (`lem:bernstein_lemma`): Martingale Difference Freedman Inequality -/

/-- Partial sum process `M n ω = ∑ i ∈ Finset.Icc 1 n, X i ω` of a martingale difference sequence
`X : ℕ → Ω → ℝ` (`M 0 ω = 0`). -/
def martingalePartialSum {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, X i ω

/-- At time `0`, `martingalePartialSum` vanishes identically. -/
@[simp]
theorem martingalePartialSum_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    martingalePartialSum X 0 ω = 0 := by
  simp [martingalePartialSum]

/-- One-step recurrence for `martingalePartialSum`. -/
@[simp]
theorem martingalePartialSum_succ {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    martingalePartialSum X (k + 1) ω = martingalePartialSum X k ω + X (k + 1) ω := by
  simp only [martingalePartialSum]
  exact Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)) (fun i ↦ X i ω)

/-- One-step increment identity for `martingalePartialSum`. -/
theorem martingalePartialSum_sub_prev {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    martingalePartialSum X (k + 1) ω - martingalePartialSum X k ω = X (k + 1) ω := by
  rw [martingalePartialSum_succ, add_sub_cancel_left]

/-- If `X (k + 1)` is `ℱ (k + 1)`-strongly measurable, `μ`-integrable, and satisfies
`μ[X (k + 1) | ℱ k] =ᵐ[μ] 0` for every `k`, then `martingalePartialSum X` is a martingale. -/
theorem martingale_martingalePartialSum {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ m0} [SigmaFiniteFiltration μ ℱ]
    {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X (k + 1)))
    (hX_int : ∀ k, Integrable (X (k + 1)) μ)
    (hX_mds : ∀ k, μ[X (k + 1) | ℱ k] =ᵐ[μ] 0) :
    Martingale (martingalePartialSum X) ℱ μ := by
  have hadp : StronglyAdapted ℱ (martingalePartialSum X) := fun n ↦ by
    have hfn : martingalePartialSum X n = ∑ i ∈ Finset.Icc 1 n, X i := by
      ext ω; simp [martingalePartialSum]
    rw [hfn]
    refine Finset.stronglyMeasurable_sum _ fun i hi ↦ ?_
    obtain ⟨hi1, hin⟩ := Finset.mem_Icc.1 hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi1
    exact (hX_meas k).mono (ℱ.mono hin)
  have hint : ∀ n, Integrable (martingalePartialSum X n) μ := fun n ↦ by
    have hfn : martingalePartialSum X n = ∑ i ∈ Finset.Icc 1 n, X i := by
      ext ω; simp [martingalePartialSum]
    rw [hfn]
    refine integrable_finsetSum' _ fun i hi ↦ ?_
    obtain ⟨hi1, _⟩ := Finset.mem_Icc.1 hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi1
    exact hX_int k
  refine ⟨hadp, fun s t hst ↦ ?_⟩
  induction t, hst using Nat.le_induction with
  | base => exact (condExp_of_stronglyMeasurable (ℱ.le s) (hadp s) (hint s)).eventuallyEq
  | succ k hsk ih =>
    have hfn : martingalePartialSum X (k + 1) = martingalePartialSum X k + X (k + 1) := by
      ext ω; exact martingalePartialSum_succ X k ω
    rw [hfn]
    have htower : μ[X (k + 1) | ℱ s] =ᵐ[μ] 0 :=
      (ℱ.condExp_condExp (X (k + 1)) hsk).symm.trans
        ((condExp_congr_ae (hX_mds k)).trans (by simp only [condExp_zero]; rfl))
    filter_upwards [condExp_add (hint k) (hX_int k) (ℱ s), ih, htower] with ω ha h1 h2
    simp only [Pi.add_apply, Pi.zero_apply] at ha h1 h2 ⊢
    rw [ha, h1, h2, add_zero]

/-- Exact identification of `predictableQuadVariation (martingalePartialSum X) ℱ μ n` with the sum
of conditional second moments `∑ i ∈ Finset.Icc 1 n, μ[fun ω' ↦ (X i ω') ^ 2 | ℱ (i - 1)]`. -/
theorem predictableQuadVariation_martingalePartialSum_eq {Ω : Type*} {m0 : MeasurableSpace Ω}
    (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (n : ℕ) (ω : Ω) :
    MeasureTheory.predictableQuadVariation (martingalePartialSum X) ℱ μ n ω =
      ∑ i ∈ Finset.Icc 1 n, μ[fun ω' ↦ (X i ω') ^ 2 | ℱ (i - 1)] ω := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [MeasureTheory.predictableQuadVariation_succ, ih,
      Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)), Nat.add_sub_cancel]
    have hsq :
        (fun ω' : Ω ↦ ‖martingalePartialSum X (k + 1) ω' - martingalePartialSum X k ω'‖ ^ 2) =
          fun ω' ↦ (X (k + 1) ω') ^ 2 := by
      ext ω'
      rw [martingalePartialSum_sub_prev, Real.norm_eq_abs, sq_abs]
    rw [hsq]

/-- Almost-everywhere version of `predictableQuadVariation_martingalePartialSum_eq`. -/
theorem predictableQuadVariation_martingalePartialSum_ae_eq {Ω : Type*} {m0 : MeasurableSpace Ω}
    (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (n : ℕ) :
    MeasureTheory.predictableQuadVariation (martingalePartialSum X) ℱ μ n =ᵐ[μ]
      fun ω ↦ ∑ i ∈ Finset.Icc 1 n, μ[fun ω' ↦ (X i ω') ^ 2 | ℱ (i - 1)] ω :=
  Eventually.of_forall (predictableQuadVariation_martingalePartialSum_eq X ℱ μ n)

/-- **Lemma 8 (`lem:bernstein_lemma`) — Time-Uniform Martingale Difference Freedman Bound**:
For a finite-horizon martingale difference sequence `X 1, ..., X n` with `|X i| ≤ c` almost surely
(`0 ≤ c`), `0 ≤ b`, and `0 ≤ G`, the crossing probability on `{⟨M⟩_n ≤ G}` satisfies
`μ.real {ω | (∃ m ≤ n, b ≤ |∑_{i=1}^m X_i(ω)|) ∧ ⟨M⟩_n(ω) ≤ G} ≤ 2 exp(-b^2 / (2 G + 2 c b / 3))`.
-/
theorem martingaleDiff_freedman_bound {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} {n : ℕ} {c b G : ℝ}
    (hX_meas : ∀ k < n, StronglyMeasurable[ℱ (k + 1)] (X (k + 1)))
    (hX_mds : ∀ k < n, μ[X (k + 1) | ℱ k] =ᵐ[μ] 0)
    (hc : 0 ≤ c)
    (hX_bdd : ∀ k < n, ∀ᵐ ω ∂μ, |X (k + 1) ω| ≤ c)
    (hb : 0 ≤ b) (hG : 0 ≤ G) :
    μ.real {ω | (∃ m ≤ n, b ≤ |∑ i ∈ Finset.Icc 1 m, X i ω|) ∧
        MeasureTheory.predictableQuadVariation (martingalePartialSum X) ℱ μ n ω ≤ G} ≤
      2 * Real.exp (-b ^ 2 / (2 * G + 2 * c * b / 3)) := by
  let Y : ℕ → Ω → ℝ := fun i ω ↦ if i ≤ n then X i ω else 0
  have hY_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Y (k + 1)) := fun k ↦ by
    by_cases hk : k < n
    · have hle : k + 1 ≤ n := Nat.succ_le_of_lt hk
      simpa [Y, hle] using hX_meas k hk
    · have hnle : ¬ (k + 1 ≤ n) := by omega
      have h0 : Y (k + 1) = fun _ ↦ 0 := by ext ω; simp [Y, hnle]
      rw [h0]
      exact stronglyMeasurable_const
  have hY_bdd : ∀ k, ∀ᵐ ω ∂μ, |Y (k + 1) ω| ≤ c := fun k ↦ by
    by_cases hk : k < n
    · have hle : k + 1 ≤ n := Nat.succ_le_of_lt hk
      simpa [Y, hle] using hX_bdd k hk
    · have hnle : ¬ (k + 1 ≤ n) := by omega
      exact Eventually.of_forall fun ω ↦ by simp [Y, hnle, hc]
  have hY_int : ∀ k, Integrable (Y (k + 1)) μ := fun k ↦
    Integrable.of_bound ((hY_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable c <| by
      filter_upwards [hY_bdd k] with ω hω
      simpa [Real.norm_eq_abs] using hω
  have hY_mds : ∀ k, μ[Y (k + 1) | ℱ k] =ᵐ[μ] 0 := fun k ↦ by
    by_cases hk : k < n
    · have hle : k + 1 ≤ n := Nat.succ_le_of_lt hk
      simpa [Y, hle] using hX_mds k hk
    · have hnle : ¬ (k + 1 ≤ n) := by omega
      have h0 : Y (k + 1) = 0 := by ext ω; simp [Y, hnle]
      rw [h0, condExp_zero]
  let MY := martingalePartialSum Y
  have hMY_mg : Martingale MY ℱ μ := martingale_martingalePartialSum hY_meas hY_int hY_mds
  have hMY_inc : ∀ k, ∀ᵐ ω ∂μ, |MY (k + 1) ω - MY k ω| ≤ c := fun k ↦ by
    simpa [MY, martingalePartialSum_sub_prev] using hY_bdd k
  have hMY_sum_eq {m : ℕ} (hm : m ≤ n) (ω : Ω) :
      MY m ω = ∑ i ∈ Finset.Icc 1 m, X i ω := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := (Finset.mem_Icc.1 hi).2.trans hm
    simp [Y, hin]
  have hMY_pqv_eq (ω : Ω) :
      MeasureTheory.predictableQuadVariation MY ℱ μ n ω =
        MeasureTheory.predictableQuadVariation (martingalePartialSum X) ℱ μ n ω := by
    rw [predictableQuadVariation_martingalePartialSum_eq,
      predictableQuadVariation_martingalePartialSum_eq]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := (Finset.mem_Icc.1 hi).2
    have hfn : (fun ω' : Ω ↦ (Y i ω') ^ 2) = fun ω' ↦ (X i ω') ^ 2 := by
      ext ω'; simp [Y, hin]
    rw [hfn]
  have hpos_v {v : ℝ} (hv : 0 < v) :
      μ.real {ω | (∃ m ≤ n, b ≤ |∑ i ∈ Finset.Icc 1 m, X i ω|) ∧
          MeasureTheory.predictableQuadVariation (martingalePartialSum X) ℱ μ n ω ≤ v} ≤
        2 * Real.exp (-b ^ 2 / (2 * v + 2 * c * b / 3)) := by
    let E_lhs : Set Ω := {ω | (∃ m ≤ n, b ≤ |∑ i ∈ Finset.Icc 1 m, X i ω|) ∧
      MeasureTheory.predictableQuadVariation (martingalePartialSum X) ℱ μ n ω ≤ v}
    let E_rhs : Set Ω := {ω | ∃ m : ℕ, b ≤ |MY m ω| ∧
      MeasureTheory.predictableQuadVariation MY ℱ μ m ω ≤ v}
    let N_bad : Set Ω := {ω | ¬ Monotone (fun m ↦
      MeasureTheory.predictableQuadVariation MY ℱ μ m ω)}
    have hN_null : μ N_bad = 0 := by
      simpa [N_bad, ae_iff] using MeasureTheory.ae_monotone_predictableQuadVariation MY ℱ μ
    have hsub : E_lhs ⊆ E_rhs ∪ N_bad := by
      intro ω ⟨⟨m, hmn, hbm⟩, hvn⟩
      by_cases hmono : Monotone (fun k ↦ MeasureTheory.predictableQuadVariation MY ℱ μ k ω)
      · refine Or.inl ⟨m, ?_, ?_⟩
        · rwa [hMY_sum_eq hmn ω]
        · exact (hmono hmn).trans (by dsimp only; rwa [hMY_pqv_eq ω])
      · exact Or.inr hmono
    have hfreed := hMY_mg.measureReal_exists_abs_ge_and_predictableQuadVariation_le
      (Eventually.of_forall (martingalePartialSum_zero Y)) hc hMY_inc hb hv
    calc μ.real E_lhs ≤ μ.real (E_rhs ∪ N_bad) := measureReal_mono hsub
      _ ≤ μ.real E_rhs + μ.real N_bad := measureReal_union_le _ _
      _ = μ.real E_rhs := by simp [Measure.real, hN_null]
      _ ≤ 2 * Real.exp (-b ^ 2 / (2 * (v + c * b / 3))) := hfreed
      _ = 2 * Real.exp (-b ^ 2 / (2 * v + 2 * c * b / 3)) := by
          congr 2; ring
  rcases eq_or_lt_of_le hG with rfl | hG_pos
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
        Real.exp_zero, mul_one]
      exact (measureReal_mono (subset_univ _)).trans (by rw [probReal_univ]; norm_num)
    · rcases eq_or_lt_of_le hc with rfl | hc_pos
      · have hzero_all : ∀ᵐ ω ∂μ, ∀ m ≤ n, ∑ i ∈ Finset.Icc 1 m, X i ω = 0 := by
          have hall : ∀ᵐ ω ∂μ, ∀ k < n, X (k + 1) ω = 0 := by
            rw [ae_all_iff]
            intro k
            by_cases hk : k < n
            · filter_upwards [hX_bdd k hk] with ω hω _
              exact abs_nonpos_iff.1 hω
            · exact Eventually.of_forall fun _ hk' ↦ absurd hk' hk
          filter_upwards [hall] with ω hω m hm
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          obtain ⟨hi1, him⟩ := Finset.mem_Icc.1 hi
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi1
          exact hω k (by omega)
        have hnull : μ {ω | (∃ m ≤ n, b ≤ |∑ i ∈ Finset.Icc 1 m, X i ω|) ∧
            MeasureTheory.predictableQuadVariation (martingalePartialSum X) ℱ μ n ω ≤ 0} = 0 := by
          rw [measure_eq_zero_iff_ae_notMem]
          filter_upwards [hzero_all] with ω hω ⟨⟨m, hmn, hbm⟩, _⟩
          rw [hω m hmn, abs_zero] at hbm
          linarith
        simp [Measure.real, hnull]
      · have hseq (k : ℕ) :
            μ.real {ω | (∃ m ≤ n, b ≤ |∑ i ∈ Finset.Icc 1 m, X i ω|) ∧
                MeasureTheory.predictableQuadVariation (martingalePartialSum X) ℱ μ n ω ≤ 0} ≤
              2 * Real.exp (-b ^ 2 / (2 * (1 / ((k : ℝ) + 1)) + 2 * c * b / 3)) := by
          have hsub_k : {ω | (∃ m ≤ n, b ≤ |∑ i ∈ Finset.Icc 1 m, X i ω|) ∧
              MeasureTheory.predictableQuadVariation (martingalePartialSum X) ℱ μ n ω ≤ 0} ⊆
              {ω | (∃ m ≤ n, b ≤ |∑ i ∈ Finset.Icc 1 m, X i ω|) ∧
                MeasureTheory.predictableQuadVariation (martingalePartialSum X) ℱ μ n ω ≤
                  1 / ((k : ℝ) + 1)} :=
            fun _ hω ↦ ⟨hω.1, hω.2.trans (by positivity)⟩
          exact (measureReal_mono hsub_k (measure_ne_top μ _)).trans (hpos_v (by positivity))
        have hden0 : 2 * (0 : ℝ) + 2 * c * b / 3 ≠ 0 := by positivity
        have hlim : Tendsto (fun k : ℕ ↦
            2 * Real.exp (-b ^ 2 / (2 * (1 / ((k : ℝ) + 1)) + 2 * c * b / 3))) atTop
            (𝓝 (2 * Real.exp (-b ^ 2 / (2 * 0 + 2 * c * b / 3)))) := by
          have ht0 : Tendsto (fun k : ℕ ↦ 2 * (1 / ((k : ℝ) + 1)) + 2 * c * b / 3) atTop
              (𝓝 (2 * 0 + 2 * c * b / 3)) :=
            (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat).add tendsto_const_nhds
          exact tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
            (tendsto_const_nhds.div ht0 hden0))
        exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hseq
  · exact hpos_v hG_pos

/-- **Lemma 8 (`lem:bernstein_lemma`, `main.tex` line 1198)**: Fixed-horizon strict-tail Freedman
bound `ℙ(|∑_{i=1}^n X_i| > b ∧ ∑_{i=1}^n 𝔼[X_i^2 | ℱ_{i-1}] ≤ G) ≤ 2 exp(-b^2 / (2 G + 2 c b / 3))`.
-/
theorem martingaleDiff_freedman_bound_gt {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} {n : ℕ} {c b G : ℝ}
    (hX_meas : ∀ k < n, StronglyMeasurable[ℱ (k + 1)] (X (k + 1)))
    (hX_mds : ∀ k < n, μ[X (k + 1) | ℱ k] =ᵐ[μ] 0)
    (hc : 0 ≤ c)
    (hX_bdd : ∀ k < n, ∀ᵐ ω ∂μ, |X (k + 1) ω| ≤ c)
    (hb : 0 ≤ b) (hG : 0 ≤ G) :
    μ.real {ω | b < |∑ i ∈ Finset.Icc 1 n, X i ω| ∧
        ∑ i ∈ Finset.Icc 1 n, μ[fun ω' ↦ (X i ω') ^ 2 | ℱ (i - 1)] ω ≤ G} ≤
      2 * Real.exp (-b ^ 2 / (2 * G + 2 * c * b / 3)) := by
  have hsub : {ω | b < |∑ i ∈ Finset.Icc 1 n, X i ω| ∧
      ∑ i ∈ Finset.Icc 1 n, μ[fun ω' ↦ (X i ω') ^ 2 | ℱ (i - 1)] ω ≤ G} ⊆
      {ω | (∃ m ≤ n, b ≤ |∑ i ∈ Finset.Icc 1 m, X i ω|) ∧
        MeasureTheory.predictableQuadVariation (martingalePartialSum X) ℱ μ n ω ≤ G} := by
    intro ω ⟨hgt, hsum⟩
    refine ⟨⟨n, le_rfl, hgt.le⟩, ?_⟩
    rwa [predictableQuadVariation_martingalePartialSum_eq]
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans
    (martingaleDiff_freedman_bound hX_meas hX_mds hc hX_bdd hb hG)

/-! ### Lemma 10 (`lem:huber`): Normalized Inner-Product Lower Bound -/

/-- **Lemma 10 (`lem:huber`, multiplied form without zero-guard)**: On any real inner product space,
`(‖x‖ - 2 * ‖x - y‖) * ‖y‖ ≤ ⟪x, y⟫` for all `x, y : H`. -/
theorem huber_mul_norm_le_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : (‖x‖ - 2 * ‖x - y‖) * ‖y‖ ≤ ⟪x, y⟫ := by
  have htri : ‖x‖ - ‖x - y‖ ≤ ‖y‖ := by linarith [norm_sub_norm_le x y]
  have hmul : (‖x‖ - ‖x - y‖) * ‖y‖ ≤ ‖y‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right htri (norm_nonneg y)]
  have hcs : -‖x - y‖ * ‖y‖ ≤ ⟪x - y, y⟫ := by
    linarith [(abs_le.1 (abs_real_inner_le_norm (x - y) y)).1]
  have hdecomp : ⟪x, y⟫ = ‖y‖ ^ 2 + ⟪x - y, y⟫ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
  linarith

/-- **Lemma 10 (`lem:huber`, `main.tex` line 1215)**: For any `x, y : H` with `y ≠ 0`,
`‖x‖ - 2 * ‖x - y‖ ≤ ⟪x, y⟫ / ‖y‖`. -/
theorem huber_inner_div_norm_ge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : H) {y : H} (hy : y ≠ 0) : ‖x‖ - 2 * ‖x - y‖ ≤ ⟪x, y⟫ / ‖y‖ :=
  (le_div_iff₀ (norm_pos_iff.2 hy)).2 (huber_mul_norm_le_inner x y)

/-- Normalized-vector form of Lemma 10 for `y ≠ 0`:
`‖x‖ - 2 * ‖x - y‖ ≤ ⟪x, NormedSpace.normalize y⟫`. -/
theorem huber_inner_normalize_ge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : H) {y : H} (hy : y ≠ 0) :
    ‖x‖ - 2 * ‖x - y‖ ≤ ⟪x, NormedSpace.normalize y⟫ := by
  rw [NormedSpace.normalize, real_inner_smul_right, inv_mul_eq_div]
  exact huber_inner_div_norm_ge x hy

/-- Unconditional normalized-vector form of Lemma 10 (valid for all `x, y : H`, including `y = 0`):
`‖x‖ - 2 * ‖x - y‖ ≤ ⟪x, NormedSpace.normalize y⟫`. -/
theorem huber_inner_normalize_ge_all {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : ‖x‖ - 2 * ‖x - y‖ ≤ ⟪x, NormedSpace.normalize y⟫ := by
  by_cases hy : y = 0
  · subst hy
    simp only [sub_zero, NormedSpace.normalize, smul_zero, inner_zero_right]
    linarith [norm_nonneg x]
  · exact huber_inner_normalize_ge x hy

/-! ### Conditional-Independence Freezing and Canonical Spherical Stream Space -/

/-- Freezing lemma for conditional expectation: if `Z` is `m`-measurable and `S` is independent of
`m`, then `μ[Φ(Z, S) | m] =ᵐ[μ] fun ω ↦ ∫ v, Φ(Z ω, v) ∂(μ.map S)`. -/
theorem condExp_indep_eq_integral {Ω 𝓩 𝓥 F : Type*} {m m0 : MeasurableSpace Ω} (hm : m ≤ m0)
    {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace 𝓩] [MeasurableSpace 𝓥]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {Z : Ω → 𝓩} (hZ : Measurable[m] Z)
    {S : Ω → 𝓥} (hS : Measurable S) (hindep : Indep m (MeasurableSpace.comap S inferInstance) μ)
    {Φ : 𝓩 × 𝓥 → F} (hΦ : StronglyMeasurable Φ) (hint : Integrable (fun ω ↦ Φ (Z ω, S ω)) μ) :
    μ[fun ω ↦ Φ (Z ω, S ω) | m] =ᵐ[μ] fun ω ↦ ∫ v, Φ (Z ω, v) ∂(μ.map S) := by
  let g : 𝓩 → F := fun z ↦ ∫ v, Φ (z, v) ∂(μ.map S)
  have hg_sm : StronglyMeasurable g := hΦ.integral_prod_right'
  have hB_main (B : Set Ω) (hB : MeasurableSet[m] B) :
      Integrable (B.indicator fun ω ↦ g (Z ω)) μ ∧
        ∫ ω in B, g (Z ω) ∂μ = ∫ ω in B, Φ (Z ω, S ω) ∂μ := by
    let W : Ω → ℝ × 𝓩 := fun ω ↦ (B.indicator 1 ω, Z ω)
    have hW : Measurable[m] W := ((@measurable_const ℝ Ω _ m 1).indicator hB).prodMk hZ
    have hW0 : Measurable W := hW.mono hm le_rfl
    have hmap_WS : μ.map (fun ω ↦ (W ω, S ω)) = (μ.map W).prod (μ.map S) :=
      ((IndepFun_iff_Indep W S μ).2 (indep_of_indep_of_le_left hindep hW.comap_le)
        ).map_prod_eq_prod_map_map hW0.aemeasurable hS.aemeasurable
    let ΦB : (ℝ × 𝓩) × 𝓥 → F := fun p ↦ p.1.1 • Φ (p.1.2, p.2)
    have hΦB_sm : StronglyMeasurable ΦB :=
      (measurable_fst.comp measurable_fst).stronglyMeasurable.smul
        (hΦ.comp_measurable ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hind_rhs (ω : Ω) : B.indicator (fun ω' ↦ Φ (Z ω', S ω')) ω = ΦB (W ω, S ω) := by
      by_cases hω : ω ∈ B <;> simp [W, ΦB, hω]
    have hind_lhs (ω : Ω) : B.indicator (fun ω' ↦ g (Z ω')) ω = (W ω).1 • g (W ω).2 := by
      by_cases hω : ω ∈ B <;> simp [W, hω]
    have hΦB_prod : Integrable ΦB ((μ.map W).prod (μ.map S)) := by
      rw [← hmap_WS]; exact (integrable_map_measure hΦB_sm.aestronglyMeasurable
        (hW0.prodMk hS).aemeasurable).2 ((hint.indicator (hm B hB)).congr (.of_forall hind_rhs))
    have hgW_sm : StronglyMeasurable (fun w : ℝ × 𝓩 ↦ w.1 • g w.2) :=
      measurable_fst.stronglyMeasurable.smul (hg_sm.comp_measurable measurable_snd)
    refine ⟨((integrable_map_measure hgW_sm.aestronglyMeasurable hW0.aemeasurable).1
      (hΦB_prod.integral_prod_left.congr (.of_forall fun w ↦ by
        dsimp [ΦB, g]; rw [integral_smul]))).congr (.of_forall fun ω ↦ (hind_lhs ω).symm), ?_⟩
    rw [← integral_indicator (hm B hB), ← integral_indicator (hm B hB),
      show B.indicator (fun ω' ↦ Φ (Z ω', S ω')) = fun ω ↦ ΦB (W ω, S ω) from funext hind_rhs,
      show B.indicator (fun ω' ↦ g (Z ω')) = fun ω ↦ (W ω).1 • g (W ω).2 from funext hind_lhs,
      ← integral_map (hW0.prodMk hS).aemeasurable
        (by rw [hmap_WS]; exact hΦB_sm.aestronglyMeasurable),
      hmap_WS, integral_prod ΦB hΦB_prod,
      ← integral_map hW0.aemeasurable hgW_sm.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun w ↦ by dsimp [ΦB, g]; rw [integral_smul])
  exact (ae_eq_condExp_of_forall_setIntegral_eq hm hint
    (fun B hB _ ↦ (integrable_indicator_iff (hm B hB)).1 (hB_main B hB).1)
    (fun B hB _ ↦ (hB_main B hB).2) (hg_sm.comp_measurable hZ).aestronglyMeasurable).symm

section SphereStream

/-- Infinite sequence of spherical directions `ℕ → sphere (0 : E) 1` used at a single iteration to
support state-adapted mini-batch sizes of arbitrary positive cardinality. -/
abbrev SphereRow (E : Type*) [NormedAddCommGroup E] := ℕ → sphere (0 : E) 1

/-- Canonical infinite-horizon product sample space `ℕ → ℕ → sphere (0 : E) 1` supplying
independent streams of i.i.d. uniform spherical directions across iterations. -/
abbrev SphereStreamSpace (E : Type*) [NormedAddCommGroup E] := ℕ → SphereRow E

/-- Prefix filtration on `SphereStreamSpace E` where `sphereStreamFiltration E k` is generated by
the first `k` iteration streams `{ω i : i < k}`. -/
def sphereStreamFiltration (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] :
    Filtration ℕ (inferInstance : MeasurableSpace (SphereStreamSpace E)) where
  seq k := MeasurableSpace.comap (Finset.range k).restrict inferInstance
  mono' j k hjk := by
    dsimp only
    have hcomp : (Finset.range j).restrict (π := fun _ : ℕ ↦ SphereRow E) =
        Finset.restrict₂ (Finset.range_mono hjk) ∘ (Finset.range k).restrict := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Finset.measurable_restrict₂ _).comap_le
  le' k := (Finset.measurable_restrict (Finset.range k)).comap_le

/-- Row `i` of `SphereStreamSpace E` is `sphereStreamFiltration E k`-measurable whenever `i < k`. -/
theorem measurable_sphereStream_row_of_lt {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {i k : ℕ} (hik : i < k) :
    Measurable[sphereStreamFiltration E k] (fun ω : SphereStreamSpace E ↦ ω i) :=
  @Measurable.comp (SphereStreamSpace E) ((j : Finset.range k) → SphereRow E) (SphereRow E)
    (sphereStreamFiltration E k) inferInstance inferInstance
    (fun u ↦ u ⟨i, Finset.mem_range.2 hik⟩) (Finset.range k).restrict
    (measurable_pi_apply _) (Measurable.of_comap_le le_rfl)

/-- Row `k` of `SphereStreamSpace E` is `sphereStreamFiltration E (k + 1)`-measurable. -/
theorem measurable_sphereStream_row {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (k : ℕ) :
    Measurable[sphereStreamFiltration E (k + 1)] (fun ω : SphereStreamSpace E ↦ ω k) :=
  measurable_sphereStream_row_of_lt (Nat.lt_succ_self k)

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Product law `Measure.infinitePi (fun _ : ℕ ↦ uniformSphereMeasure E)` of a single iteration's
spherical draw stream. -/
def sphereRowMeasure : Measure (SphereRow E) :=
  Measure.infinitePi (fun _ : ℕ ↦ uniformSphereMeasure E)

/-- Canonical product probability measure on `SphereStreamSpace E`. -/
def sphereStreamMeasure : Measure (SphereStreamSpace E) :=
  Measure.infinitePi (fun _ : ℕ ↦ sphereRowMeasure E)

variable {E}

/-- When `1 ≤ finrank ℝ E`, `sphereRowMeasure E` is a probability measure. -/
theorem isProbabilityMeasure_sphereRowMeasure (h1 : 1 ≤ Module.finrank ℝ E) :
    IsProbabilityMeasure (sphereRowMeasure E) := by
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  unfold sphereRowMeasure
  infer_instance

/-- When `1 ≤ finrank ℝ E`, `sphereStreamMeasure E` is a probability measure. -/
theorem isProbabilityMeasure_sphereStreamMeasure (h1 : 1 ≤ Module.finrank ℝ E) :
    IsProbabilityMeasure (sphereStreamMeasure E) := by
  have := isProbabilityMeasure_sphereRowMeasure (E := E) h1
  unfold sphereStreamMeasure
  infer_instance

/-- Under `sphereStreamMeasure E`, row `k` has marginal law `sphereRowMeasure E`. -/
theorem map_sphereStream_row (h1 : 1 ≤ Module.finrank ℝ E) (k : ℕ) :
    (sphereStreamMeasure E).map (fun ω : SphereStreamSpace E ↦ ω k) = sphereRowMeasure E := by
  have := isProbabilityMeasure_sphereRowMeasure (E := E) h1
  exact Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ sphereRowMeasure E) k

/-- Under `sphereRowMeasure E`, any single coordinate `j` has law `uniformSphereMeasure E`. -/
theorem map_sphereRowMeasure_eval (h1 : 1 ≤ Module.finrank ℝ E) (j : ℕ) :
    (sphereRowMeasure E).map (fun r : SphereRow E ↦ r j) = uniformSphereMeasure E := by
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  exact Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ uniformSphereMeasure E) j

/-- Under `sphereRowMeasure E`, the prefix `(r 0, ..., r (B - 1))` has law
`uniformSphereBatchMeasure E B`. -/
theorem map_sphereRowMeasure_batch (h1 : 1 ≤ Module.finrank ℝ E) (B : ℕ) :
    (sphereRowMeasure E).map (fun (r : SphereRow E) (j : Fin B) ↦ r j.1) =
      NonsmoothOptimization.uniformSphereBatchMeasure E B := by
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  unfold sphereRowMeasure
  rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi,
    NonsmoothOptimization.uniformSphereBatchMeasure_def]

/-- Row `k` is independent of `sphereStreamFiltration E k` under `sphereStreamMeasure E`. -/
theorem indep_sphereStreamFiltration_row (h1 : 1 ≤ Module.finrank ℝ E) (k : ℕ) :
    Indep (sphereStreamFiltration E k)
      (MeasurableSpace.comap (fun ω : SphereStreamSpace E ↦ ω k) inferInstance)
      (sphereStreamMeasure E) := by
  change Indep (MeasurableSpace.comap (Finset.range k).restrict inferInstance)
    (MeasurableSpace.comap (fun ω : SphereStreamSpace E ↦ ω k) inferInstance)
    (sphereStreamMeasure E)
  have := isProbabilityMeasure_sphereRowMeasure (E := E) h1
  have hiid : iIndepFun (fun (i : ℕ) (ω : SphereStreamSpace E) ↦ ω i) (sphereStreamMeasure E) :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ sphereRowMeasure E) (X := fun _ r ↦ r)
      fun _ ↦ measurable_id
  have hdisj : Disjoint (Finset.range k) ({k} : Finset ℕ) :=
    Finset.disjoint_singleton_right.2 Finset.notMem_range_self
  have hfin := hiid.indepFun_finset (Finset.range k) ({k} : Finset ℕ) hdisj
    fun i ↦ measurable_pi_apply i
  have hproj : IndepFun ((Finset.range k).restrict (π := fun _ : ℕ ↦ SphereRow E))
      (fun ω : SphereStreamSpace E ↦ ω k) (sphereStreamMeasure E) :=
    hfin.comp measurable_id (measurable_pi_apply (⟨k, Finset.mem_singleton_self k⟩ :
      ({k} : Finset ℕ)))
  exact (IndepFun_iff_Indep _ _ _).1 hproj

end SphereStream

end Papers.arxiv_2508_13496

end
