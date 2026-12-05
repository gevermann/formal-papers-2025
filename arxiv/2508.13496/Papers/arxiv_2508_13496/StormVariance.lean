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

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2508_13496.Smoothing
public import Papers.arxiv_2508_13496.TechnicalLemmas

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import TauCeti.Probability.Martingale.Basic

/-! # STORM Variance Recursion and Step-Index Analysis (`lem:sum_theta_b`, App. D.2) -/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2508_13496

open Filter Function MeasureTheory Metric Module NonsmoothOptimization ProbabilityTheory Set
  TauCeti TauCeti.Probability Topology VariationalAnalysis
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Pointwise Two-Point Difference Bounds (`eq:almost_sure_smooth-1`) -/
section PointwiseTwoPointBounds
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Pointwise two-point estimator difference Lipschitz bound (`eq:almost_sure_smooth-1`)**. -/
theorem norm_twoPointEstimator_sub_le {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) {w : E} (hw : w ∈ sphere (0 : E) 1)
    (x y : E) : ‖twoPointEstimator f δ x w - twoPointEstimator f δ y w‖ ≤
      ((finrank ℝ E : ℝ) * (α x + β x (δ + ‖x - y‖)) / δ) * ‖x - y‖ := by
  set R : ℝ := δ + ‖x - y‖; have hR : 0 ≤ R := add_nonneg hδ.le (norm_nonneg (x - y))
  have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
  have hlip := lipschitzOnWith_closedBall_of_hasSubgradGrowth hf x hR
  have hmx (s : ℝ) (hs : |s| = δ) : x + s • w ∈ closedBall x R := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hs, hw1]
    linarith [norm_nonneg (x - y)]
  have hmy (s : ℝ) (hs : |s| = δ) : y + s • w ∈ closedBall x R := by
    rw [mem_closedBall, dist_eq_norm, show y + s • w - x = (y - x) + s • w by abel]
    exact (norm_add_le _ _).trans_eq
      (by rw [norm_sub_rev, norm_smul, Real.norm_eq_abs, hs, hw1, mul_one, add_comm])
  have hdiff (s : ℝ) (hs : |s| = δ) :
      |f (x + s • w) - f (y + s • w)| ≤ (α x + β x R) * ‖x - y‖ := by
    have h := hlip.dist_le_mul _ (hmx s hs) _ (hmy s hs)
    change dist _ _ ≤ (α x + β x R) * dist _ _ at h; simpa [Real.dist_eq, dist_eq_norm] using h
  have hpos := hdiff δ (abs_of_pos hδ)
  have hneg : |f (x - δ • w) - f (y - δ • w)| ≤ (α x + β x R) * ‖x - y‖ := by
    simpa [sub_eq_add_neg, neg_smul] using hdiff (-δ) (by rw [abs_neg, abs_of_pos hδ])
  have hfac : twoPointEstimator f δ x w - twoPointEstimator f δ y w = (((finrank ℝ E : ℝ) /
      (2 * δ)) * ((f (x + δ • w) - f (y + δ • w)) - (f (x - δ • w) - f (y - δ • w)))) • w := by
    simp only [twoPointEstimator_def, smul_smul, ← sub_smul]; congr 1; ring
  rw [hfac, norm_smul, hw1, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (finrank ℝ E : ℝ) / (2 * δ))]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (show _ ≤ 2 * ((α x + β x R) * ‖x - y‖) by linarith)) (by positivity)).trans_eq
    (by field_simp [hδ.ne'])
/-- **Equation (`eq:almost_sure_smooth-1`, sharp `α x` form)**: Squared-norm difference bound. -/
theorem norm_twoPointEstimator_sub_sq_le {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) {w : E} (hw : w ∈ sphere (0 : E) 1)
    (x y : E) : ‖twoPointEstimator f δ x w - twoPointEstimator f δ y w‖ ^ 2 ≤
      ((finrank ℝ E : ℝ) ^ 2 * (α x + β x (δ + ‖x - y‖)) ^ 2 / δ ^ 2) * ‖x - y‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_twoPointEstimator_sub_le hf hδ hw x y) 2).trans_eq
    (by ring)
/-- **Equation (`eq:almost_sure_smooth-1`, `2 * α x` weakening)**: Matches `main.tex` line 1239. -/
theorem norm_twoPointEstimator_sub_sq_le_two_mul_alpha {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) {w : E} (hw : w ∈ sphere (0 : E) 1)
    (x y : E) : ‖twoPointEstimator f δ x w - twoPointEstimator f δ y w‖ ^ 2 ≤
      ((finrank ℝ E : ℝ) ^ 2 * (2 * α x + β x (δ + ‖x - y‖)) ^ 2 / δ ^ 2) * ‖x - y‖ ^ 2 := by
  refine (norm_twoPointEstimator_sub_sq_le hf hδ hw x y).trans ?_
  have hle : (α x + β x (δ + ‖x - y‖)) ^ 2 ≤ (2 * α x + β x (δ + ‖x - y‖)) ^ 2 := by
    nlinarith [hf.alpha_nonneg x, hf.beta_nonneg x (add_nonneg hδ.le (norm_nonneg (x - y)))]
  gcongr
end PointwiseTwoPointBounds

/-! ### 2. Standing-Assumption-Compliant Lemma 7 Step-Index Counterexample -/
section CounterexampleHelpers
local notation "E2" => EuclideanSpace ℝ (Fin 2)
/-- Quadratic objective `f(x) = x₀ + (1 / 2) ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)`. -/
def stormCounterexampleFun (x : E2) : ℝ := x.ofLp 0 + (1 / 2) * ‖x‖ ^ 2
/-- Growth modulus `α(x) = 1 + ‖x‖` for `stormCounterexampleFun`. -/
def stormCounterexampleAlpha (x : E2) : ℝ := 1 + ‖x‖
/-- Radius modulus `β(x, r) = r` for `stormCounterexampleFun`. -/
def stormCounterexampleBeta (_ : E2) (r : ℝ) : ℝ := r
/-- Anchor mini-batch estimator `m₀` at `x₀ = 0` with `δ = 1` over `B₀` i.i.d. spherical draws. -/
def stormStepM0 (B₀ : ℕ) (ω : (Fin B₀ → sphere (0 : E2) 1) × (Fin 1 → sphere (0 : E2) 1)) : E2 :=
  (B₀ : ℝ)⁻¹ • ∑ i : Fin B₀, twoPointEstimator stormCounterexampleFun 1 0 (ω.1 i : E2)
/-- Normalized step iterate `x₁ = 0 - η₀ • (m₀ / ‖m₀‖)` following `stormStepM0`. -/
def stormStepX1 (B₀ : ℕ) (η₀ : ℝ)
    (ω : (Fin B₀ → sphere (0 : E2) 1) × (Fin 1 → sphere (0 : E2) 1)) : E2 :=
  (0 : E2) - η₀ • NormedSpace.normalize (stormStepM0 B₀ ω)
/-- Recursive STORM estimator `m₁ = m₀ + (g(x₁, w₁) - g(0, w₁))` with mini-batch size `b₁ = 1`. -/
def stormStepM1 (B₀ : ℕ) (η₀ : ℝ)
    (ω : (Fin B₀ → sphere (0 : E2) 1) × (Fin 1 → sphere (0 : E2) 1)) : E2 :=
  stormStepM0 B₀ ω + (1 : ℝ)⁻¹ • ∑ j : Fin 1,
    (twoPointEstimator stormCounterexampleFun 1 (stormStepX1 B₀ η₀ ω) (ω.2 j : E2) -
      twoPointEstimator stormCounterexampleFun 1 0 (ω.2 j : E2))
/-- `stormCounterexampleFun` satisfies `HasSubgradGrowth` with `stormCounterexampleAlpha/Beta`. -/
theorem hasSubgradGrowth_stormCounterexampleFun :
    HasSubgradGrowth stormCounterexampleFun stormCounterexampleAlpha stormCounterexampleBeta := by
  let e₀ : E2 := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have hfeq (x : E2) : stormCounterexampleFun x = ⟪e₀, x⟫ + (1 / 2) * ‖x‖ ^ 2 := by
    dsimp [stormCounterexampleFun, e₀]; rw [EuclideanSpace.inner_single_left]; simp
  have hgrad (x : E2) : HasGradientAt stormCounterexampleFun (e₀ + x) x := by
    have h1 := ((InnerProductSpace.toDual ℝ E2 e₀).hasFDerivAt (x := x)).congr_fderiv rfl
    have h2 : HasGradientAt (fun z : E2 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
      rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
      filter_upwards [ball_mem_nhds (0 : E2) (mul_pos two_pos hc)] with h hh
      have hlt : ‖h‖ < 2 * c := by simpa [dist_zero_right] using hh
      rw [show (1 / 2 : ℝ) * ‖x + h‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 - ⟪x, h⟫ = (1 / 2 : ℝ) * ‖h‖ ^ 2
        by rw [norm_add_sq_real]; ring, Real.norm_of_nonneg (by positivity)]
      nlinarith [norm_nonneg h]
    rw [hasGradientAt_iff_hasFDerivAt, map_add, funext hfeq]; exact h1.add h2.hasFDerivAt
  have hlip : LipschitzWith 1 (fun x : E2 ↦ e₀ + x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by simp [dist_eq_norm]
  have hb := hasSubgradGrowth_real_iff.1 (hasSubgradGrowth_of_lipschitzWith_gradient hgrad hlip)
  refine hasSubgradGrowth_real_iff.2 ⟨hb.1, continuous_const.add continuous_norm,
    fun _ ↦ by dsimp [stormCounterexampleAlpha]; positivity, continuous_snd.continuousOn,
    fun _ _ hr ↦ hr, fun _ _ _ _ _ hab ↦ hab, fun x ζ hζ ↦ (hb.2.2.2.2.2.2.1 x ζ hζ).trans
      (by rw [stormCounterexampleAlpha, ← he₀]; exact norm_add_le e₀ x), fun x y ↦ by
      simpa [stormCounterexampleAlpha, stormCounterexampleBeta, norm_sub_rev] using
        abs_norm_sub_norm_le x y⟩
private lemma stormCounterexampleFun_eq_shifted_sq (x : E2) : stormCounterexampleFun x =
    -(1 / 2 : ℝ) + (1 / 2) * ‖x + EuclideanSpace.single 0 (1 : ℝ)‖ ^ 2 := by
  let e₀ : E2 := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have hin : ⟪x, e₀⟫ = x.ofLp 0 := by dsimp [e₀]; rw [EuclideanSpace.inner_single_right]; simp
  rw [stormCounterexampleFun, show x + EuclideanSpace.single 0 (1 : ℝ) = x + e₀ from rfl,
    norm_add_sq_real, hin, he₀]; ring
/-- Global lower bound `-(1 / 2) ≤ stormCounterexampleFun x`. -/
theorem stormCounterexampleFun_ge_neg_half (x : E2) : -(1 / 2 : ℝ) ≤ stormCounterexampleFun x := by
  rw [stormCounterexampleFun_eq_shifted_sq x]
  nlinarith [sq_nonneg ‖x + EuclideanSpace.single 0 (1 : ℝ)‖]
/-- Sublevel boundedness (`IsLevelBounded`) of `ballSmoothedFun δ stormCounterexampleFun`. -/
theorem isLevelBounded_ballSmoothedFun_stormCounterexampleFun (δ : ℝ) (hδ : 0 ≤ δ) :
    IsLevelBounded (ballSmoothedFun δ stormCounterexampleFun) := by
  refine isLevelBounded_ballSmoothedFun_of_error_bound
    hasSubgradGrowth_stormCounterexampleFun.locallyLipschitz.continuous hδ
    (Set.singleton_nonempty (-EuclideanSpace.single 0 (1 : ℝ))) Bornology.isBounded_singleton
    (f_star := -(1 / 2 : ℝ)) (σ := 1 / 2) (p := 2) (by norm_num) (by norm_num) fun x ↦ ?_
  rw [Metric.infDist_singleton, dist_eq_norm, sub_neg_eq_add, Real.rpow_two,
    stormCounterexampleFun_eq_shifted_sq x]
private lemma norm_two_inner_smul_sphere_le (v : E2) (u : sphere (0 : E2) 1) :
    ‖(2 * ⟪v, (u : E2)⟫) • (u : E2)‖ ≤ 2 * ‖v‖ := by
  rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
  exact mul_le_mul_of_nonneg_left
    ((abs_real_inner_le_norm v _).trans_eq (by rw [norm_eq_of_mem_sphere u, mul_one])) two_pos.le
private lemma twoPointEstimator_stormCounterexampleFun_eq (x : E2) (u : sphere (0 : E2) 1) :
    twoPointEstimator stormCounterexampleFun 1 x (u : E2) =
      (2 * ⟪EuclideanSpace.single 0 (1 : ℝ) + x, (u : E2)⟫) • (u : E2) := by
  let e₀ : E2 := EuclideanSpace.single 0 1
  have hdiff : stormCounterexampleFun (x + (1 : ℝ) • (u : E2)) -
      stormCounterexampleFun (x - (1 : ℝ) • (u : E2)) = 2 * ⟪e₀ + x, (u : E2)⟫ := by
    simp only [stormCounterexampleFun, one_smul, norm_add_sq_real, norm_sub_sq_real,
      WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply]
    have he₀ : ⟪e₀, (u : E2)⟫ = (u : E2).ofLp 0 := by
      dsimp [e₀]; rw [EuclideanSpace.inner_single_left]; simp
    rw [inner_add_left, he₀]; ring
  rw [twoPointEstimator_def, show (finrank ℝ E2 : ℝ) = 2 by simp, hdiff, smul_smul]; norm_num [e₀]
private lemma memLp_two_inner_smul_sphere (v : E2) : MemLp
    (fun u : sphere (0 : E2) 1 ↦ (2 * ⟪v, (u : E2)⟫) • (u : E2)) 2 (uniformSphereMeasure E2) :=
  MemLp.of_bound (by fun_prop : Continuous _).aestronglyMeasurable (2 * ‖v‖)
    (.of_forall (norm_two_inner_smul_sphere_le v))
private lemma integral_two_inner_smul_sphere_eq (v : E2) :
    ∫ u : sphere (0 : E2) 1, (2 * ⟪v, (u : E2)⟫) • (u : E2) ∂uniformSphereMeasure E2 = v := by
  refine ext_inner_left ℝ fun w ↦ ?_
  rw [← integral_inner ((memLp_two_inner_smul_sphere v).integrable one_le_two) w,
    show (fun u : sphere (0 : E2) 1 ↦ ⟪w, (2 * ⟪v, (u : E2)⟫) • (u : E2)⟫) =
      fun u : sphere (0 : E2) 1 ↦ 2 * (⟪v, (u : E2)⟫ * ⟪w, (u : E2)⟫) from
      funext fun u ↦ by rw [real_inner_smul_right]; ring,
    integral_const_mul, integral_inner_mul_inner_uniformSphereMeasure,
    show (finrank ℝ E2 : ℝ) = 2 by simp, real_inner_comm w v]; ring
private lemma integral_norm_two_inner_smul_sub_sq_sphere_eq (v : E2) : ∫ u : sphere (0 : E2) 1,
    ‖(2 * ⟪v, (u : E2)⟫) • (u : E2) - v‖ ^ 2 ∂uniformSphereMeasure E2 = ‖v‖ ^ 2 := by
  have hvar := integral_norm_sub_mean_sq_eq (memLp_two_inner_smul_sphere v)
  rw [integral_two_inner_smul_sphere_eq v] at hvar; rw [hvar]
  have hpt (u : sphere (0 : E2) 1) :
      ‖(2 * ⟪v, (u : E2)⟫) • (u : E2)‖ ^ 2 = 4 * (⟪v, (u : E2)⟫ * ⟪v, (u : E2)⟫) := by
    rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs, sq_abs]; ring
  have h2nd : ∫ u : sphere (0 : E2) 1, ‖(2 * ⟪v, (u : E2)⟫) • (u : E2)‖ ^ 2
      ∂uniformSphereMeasure E2 = 2 * ‖v‖ ^ 2 := by
    simp_rw [hpt]; rw [integral_const_mul, integral_inner_mul_inner_uniformSphereMeasure,
      real_inner_self_eq_norm_sq, show (finrank ℝ E2 : ℝ) = 2 by simp]; ring
  linarith
private lemma storm_one_step_mse_lower_bound {B₀ : ℕ} (hB₀ : 0 < B₀) {η₀ : ℝ} (hη₀ : 0 ≤ η₀) :
    η₀ ^ 2 * (1 - (B₀ : ℝ)⁻¹) ≤ ∫ ω, ‖gradient (ballSmoothedFun 1 stormCounterexampleFun)
        (stormStepX1 B₀ η₀ ω) - stormStepM1 B₀ η₀ ω‖ ^ 2
      ∂(uniformSphereBatchMeasure E2 B₀).prod (uniformSphereBatchMeasure E2 1) := by
  let e₀ : E2 := EuclideanSpace.single 0 1; let pk (k : Fin 2) : E2 →L[ℝ] ℝ := EuclideanSpace.proj k
  have hpk (k : Fin 2) (v : E2) : v.ofLp k = pk k v := rfl
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have he₀_in (v : E2) : ⟪e₀, v⟫ = v.ofLp 0 := by
    dsimp [e₀]; rw [EuclideanSpace.inner_single_left]; simp
  set μ0 := uniformSphereBatchMeasure E2 B₀; set μ1 := uniformSphereBatchMeasure E2 1
  set μS := uniformSphereMeasure E2; let ξ_zero : sphere (0 : E2) 1 → E2 :=
    fun u ↦ twoPointEstimator stormCounterexampleFun 1 0 u
  have hgrad_sm (x : E2) : gradient (ballSmoothedFun 1 stormCounterexampleFun) x = e₀ + x := by
    rw [gradient_ballSmoothedFun_of_continuous
      hasSubgradGrowth_stormCounterexampleFun.locallyLipschitz.continuous one_pos x]
    simp_rw [twoPointEstimator_stormCounterexampleFun_eq x]
    exact integral_two_inner_smul_sphere_eq (e₀ + x)
  have hξ_eq (u : sphere (0 : E2) 1) : ξ_zero u = (2 * ⟪e₀, (u : E2)⟫) • (u : E2) := by
    simpa [ξ_zero] using twoPointEstimator_stormCounterexampleFun_eq 0 u
  have hξ_lp : MemLp ξ_zero 2 μS :=
    (memLp_two_inner_smul_sphere e₀).ae_eq (.of_forall fun u ↦ (hξ_eq u).symm)
  let m0_fn : (Fin B₀ → sphere (0 : E2) 1) → E2 := fun s0 ↦ (B₀ : ℝ)⁻¹ • ∑ i, ξ_zero (s0 i)
  let x1_fn : (Fin B₀ → sphere (0 : E2) 1) → E2 :=
    fun s0 ↦ (0 : E2) - η₀ • NormedSpace.normalize (m0_fn s0)
  have hm0_var : ∫ s0, ‖m0_fn s0 - e₀‖ ^ 2 ∂μ0 = (B₀ : ℝ)⁻¹ := by
    have hb := integral_norm_empiricalAvg_sub_mean_sq_uniformSphereBatchMeasure E2 hB₀ hξ_lp
    have hm : ∫ u, ξ_zero u ∂μS = e₀ := by
      simp_rw [hξ_eq]; exact integral_two_inner_smul_sphere_eq e₀
    have hv : ∫ u, ‖ξ_zero u - e₀‖ ^ 2 ∂μS = 1 := by
      simp_rw [hξ_eq]; simpa [he₀] using integral_norm_two_inner_smul_sub_sq_sphere_eq e₀
    change (∫ s0, ‖m0_fn s0 - ∫ u, ξ_zero u ∂μS‖ ^ 2 ∂μ0) =
      (B₀ : ℝ)⁻¹ * ∫ u, ‖ξ_zero u - ∫ u', ξ_zero u' ∂μS‖ ^ 2 ∂μS at hb
    rw [hm, hv, mul_one] at hb; exact hb
  have hm0_lp : MemLp m0_fn 2 μ0 := by
    change MemLp m0_fn 2 (uniformSphereBatchMeasure E2 B₀); rw [uniformSphereBatchMeasure_def]
    exact (memLp_finsetSum Finset.univ fun i _ ↦ hξ_lp.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin B₀ ↦ μS) i)).const_smul (B₀ : ℝ)⁻¹
  have hx1_norm (s0 : Fin B₀ → sphere (0 : E2) 1) : ‖x1_fn s0‖ ≤ η₀ := by
    dsimp [x1_fn]; rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hη₀]
    have hn : ‖NormedSpace.normalize (m0_fn s0)‖ ≤ 1 := by
      by_cases hz : m0_fn s0 = 0 <;> simp [hz, NormedSpace.norm_normalize]
    exact (mul_le_mul_of_nonneg_left hn hη₀).trans_eq (mul_one η₀)
  have hm0_norm (s0 : Fin B₀ → sphere (0 : E2) 1) : ‖m0_fn s0‖ ≤ 2 := by
    dsimp [m0_fn]; simp_rw [hξ_eq]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ)) fun i _ ↦
        (norm_two_inner_smul_sphere_le e₀ (s0 i)).trans_eq (by rw [he₀, mul_one])).trans_eq
        (by simp))) (by positivity)).trans_eq (inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hB₀.ne') 2)
  let F : (Fin B₀ → sphere (0 : E2) 1) × (Fin 1 → sphere (0 : E2) 1) → ℝ := fun ω ↦
    ‖gradient (ballSmoothedFun 1 stormCounterexampleFun) (stormStepX1 B₀ η₀ ω) -
      stormStepM1 B₀ η₀ ω‖ ^ 2
  have hF_eq (s0 : Fin B₀ → sphere (0 : E2) 1) (s1 : Fin 1 → sphere (0 : E2) 1) : F (s0, s1) =
      ‖(e₀ - m0_fn s0) - ((2 * ⟪x1_fn s0, (s1 0 : E2)⟫) • (s1 0 : E2) - x1_fn s0)‖ ^ 2 := by
    dsimp only [F, stormStepM1]; rw [show stormStepX1 B₀ η₀ (s0, s1) = x1_fn s0 from rfl,
      show stormStepM0 B₀ (s0, s1) = m0_fn s0 from rfl, hgrad_sm, Fin.sum_univ_one, inv_one,
      one_smul, twoPointEstimator_stormCounterexampleFun_eq _ (s1 0),
      twoPointEstimator_stormCounterexampleFun_eq 0 (s1 0)]
    congr 2; rw [add_zero, inner_add_left, mul_add, add_smul]; abel
  have hF_meas : Measurable F := by
    have hsc (k : Fin 2) : Measurable (fun u : sphere (0 : E2) 1 ↦ (u : E2).ofLp k) :=
      ((pk k).continuous.comp continuous_subtype_val).measurable
    have hm0c (k : Fin 2) : Measurable (fun s0 ↦ (m0_fn s0).ofLp k) := by
      rw [show (fun s0 ↦ (m0_fn s0).ofLp k) = fun s0 : Fin B₀ → sphere (0 : E2) 1 ↦
          (B₀ : ℝ)⁻¹ * ∑ i : Fin B₀, 2 * (s0 i : E2).ofLp 0 * (s0 i : E2).ofLp k by
        ext s0; simp only [m0_fn, hξ_eq, he₀_in, hpk k, map_smul, map_sum, smul_eq_mul]]
      exact (Finset.measurable_sum Finset.univ fun i _ ↦
        (((hsc 0).const_mul 2).mul (hsc k)).comp (measurable_pi_apply i)).const_mul _
    have hm0n : Measurable (fun s0 ↦ ‖m0_fn s0‖) := by
      rw [show (fun s0 ↦ ‖m0_fn s0‖) = fun s0 ↦ Real.sqrt (∑ k : Fin 2, (m0_fn s0).ofLp k ^ 2) by
        ext s0; rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs]]
      exact Real.continuous_sqrt.measurable.comp
        (Finset.measurable_sum Finset.univ fun k _ ↦ (hm0c k).pow_const 2)
    have hx1c (k : Fin 2) : Measurable (fun s0 ↦ (x1_fn s0).ofLp k) := by
      rw [show (fun s0 ↦ (x1_fn s0).ofLp k) =
          fun s0 ↦ -(η₀ * (‖m0_fn s0‖⁻¹ * (m0_fn s0).ofLp k)) by
        ext s0; simp only [x1_fn, NormedSpace.normalize, zero_sub, hpk k, map_neg, map_smul,
          smul_eq_mul]]
      exact ((hm0n.inv.mul (hm0c k)).const_mul η₀).neg
    have huc (k : Fin 2) : Measurable (fun ω : (Fin B₀ → sphere (0 : E2) 1) ×
        (Fin 1 → sphere (0 : E2) 1) ↦ (ω.2 0 : E2).ofLp k) :=
      (hsc k).comp ((measurable_pi_apply 0).comp measurable_snd)
    have hin : Measurable (fun ω : (Fin B₀ → sphere (0 : E2) 1) × (Fin 1 → sphere (0 : E2) 1) ↦
        2 * ∑ k : Fin 2, (x1_fn ω.1).ofLp k * (ω.2 0 : E2).ofLp k) :=
      (Finset.measurable_sum Finset.univ fun k _ ↦
        ((hx1c k).comp measurable_fst).mul (huc k)).const_mul 2
    rw [show F = fun ω ↦ ∑ k : Fin 2, ((e₀.ofLp k - (m0_fn ω.1).ofLp k) -
        ((2 * ∑ j : Fin 2, (x1_fn ω.1).ofLp j * (ω.2 0 : E2).ofLp j) * (ω.2 0 : E2).ofLp k -
          (x1_fn ω.1).ofLp k)) ^ 2 by
      ext ⟨s0, s1⟩; rw [hF_eq s0 s1, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hip : ⟪x1_fn s0, (s1 0 : E2)⟫ = ∑ j : Fin 2, (x1_fn s0).ofLp j * (s1 0 : E2).ofLp j := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simp [mul_comm]
      rw [Real.norm_eq_abs, sq_abs]; simp only [hip, hpk k, map_sub, map_smul, smul_eq_mul]]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_const.sub ((hm0c k).comp measurable_fst)).sub
        ((hin.mul (huc k)).sub ((hx1c k).comp measurable_fst))).pow_const 2
  have hF_int : Integrable F (μ0.prod μ1) := Integrable.of_bound hF_meas.aestronglyMeasurable
    ((3 + 3 * η₀) ^ 2) (.of_forall fun ⟨s0, s1⟩ ↦ by
      rw [hF_eq s0 s1, Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖e₀ - m0_fn s0‖ ≤ 3 := (norm_sub_le _ _).trans (by linarith [he₀, hm0_norm s0])
      have h2 := (norm_two_inner_smul_sphere_le (x1_fn s0) (s1 0)).trans
        (mul_le_mul_of_nonneg_left (hx1_norm s0) two_pos.le)
      have h3 : ‖(2 * ⟪x1_fn s0, (s1 0 : E2)⟫) • (s1 0 : E2) - x1_fn s0‖ ≤ 3 * η₀ :=
        (norm_sub_le _ _).trans (by linarith [hx1_norm s0])
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2)
  have hpt_s0 (s0 : Fin B₀ → sphere (0 : E2) 1) :
      η₀ ^ 2 - η₀ ^ 2 * ‖m0_fn s0 - e₀‖ ^ 2 ≤ ∫ s1, F (s0, s1) ∂μ1 := by
    have hmp : MeasurePreserving (fun s1 : Fin 1 → sphere (0 : E2) 1 ↦ s1 0) μ1 μS := by
      change MeasurePreserving _ (uniformSphereBatchMeasure E2 1) μS
      rw [uniformSphereBatchMeasure_def]; exact measurePreserving_eval (fun _ : Fin 1 ↦ μS) 0
    let g1 : sphere (0 : E2) 1 → E2 :=
      fun u ↦ (e₀ + x1_fn s0 - m0_fn s0) - (2 * ⟪x1_fn s0, (u : E2)⟫) • (u : E2)
    have hg1_lp : MemLp g1 2 μS := (memLp_const _).sub (memLp_two_inner_smul_sphere (x1_fn s0))
    have hg1_mean : ∫ u, g1 u ∂μS = e₀ - m0_fn s0 := by
      dsimp [g1]; rw [integral_sub (integrable_const _)
        ((memLp_two_inner_smul_sphere (x1_fn s0)).integrable one_le_two), integral_const,
        probReal_univ, one_smul, integral_two_inner_smul_sphere_eq]; abel
    have hcomp := hmp.integral_comp
      (MeasurableEquiv.funUnique (Fin 1) (sphere (0 : E2) 1)).measurableEmbedding
      (fun u ↦ ‖g1 u‖ ^ 2)
    rw [show (fun s1 : Fin 1 → sphere (0 : E2) 1 ↦ F (s0, s1)) = fun s1 ↦ ‖g1 (s1 0)‖ ^ 2 by
      ext s1; rw [hF_eq s0 s1]; dsimp [g1]; congr 2; abel, hcomp]
    have hvar := integral_norm_sub_mean_sq_le hg1_lp; rw [hg1_mean] at hvar
    simp_rw [show ∀ u, g1 u - (e₀ - m0_fn s0) =
      -((2 * ⟪x1_fn s0, (u : E2)⟫) • (u : E2) - x1_fn s0) by intro u; dsimp [g1]; abel,
      norm_neg] at hvar
    have hlb : η₀ ^ 2 - η₀ ^ 2 * ‖m0_fn s0 - e₀‖ ^ 2 ≤ ‖x1_fn s0‖ ^ 2 := by
      by_cases hz : m0_fn s0 = 0; · simp [x1_fn, hz, he₀]
      rw [show ‖x1_fn s0‖ = η₀ by dsimp [x1_fn]; rw [zero_sub, norm_neg, norm_smul,
        Real.norm_of_nonneg hη₀, NormedSpace.norm_normalize hz, mul_one]]
      nlinarith [sq_nonneg ‖m0_fn s0 - e₀‖, sq_nonneg η₀]
    linarith [integral_norm_two_inner_smul_sub_sq_sphere_eq (x1_fn s0)]
  have hsq_int : Integrable (fun s0 ↦ ‖m0_fn s0 - e₀‖ ^ 2) μ0 :=
    (hm0_lp.sub (memLp_const e₀)).norm.integrable_sq
  change η₀ ^ 2 * (1 - (B₀ : ℝ)⁻¹) ≤ ∫ ω, F ω ∂(μ0.prod μ1); rw [integral_prod F hF_int]
  have hmono := integral_mono ((integrable_const _).sub (hsq_int.const_mul _))
    hF_int.integral_prod_left hpt_s0
  dsimp only [Pi.sub_apply] at hmono; rw [integral_sub (integrable_const _) (hsq_int.const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hm0_var] at hmono
  linarith
/-- **Lemma 7 Step-Index Counterexample (`lem:sum_theta_b`)**: Certifies standing assumptions
with strictly positive stepsizes `η₀ = 10 > 0` and `η₁ = 1 > 0`, and shows the MSE strictly
exceeds the unrepaired `η_s`-indexed bound at `t = 1`. -/
theorem counterexample_lem_sum_theta_b_step_index :
    HasSubgradGrowth stormCounterexampleFun stormCounterexampleAlpha stormCounterexampleBeta ∧
      (∀ x, -(1 / 2 : ℝ) ≤ stormCounterexampleFun x) ∧
      IsLevelBounded (ballSmoothedFun 1 stormCounterexampleFun) ∧
      (0 < (10 : ℝ) ∧ 0 < (1 : ℝ)) ∧
      16 * Real.sqrt (2 * Real.pi) * (finrank ℝ E2 : ℝ) *
          (2 * stormCounterexampleAlpha 0 + stormCounterexampleBeta 0 (2 * 1)) ^ 2 / 1000 +
        (1 : ℝ) ^ 2 / (1 : ℝ) * ((finrank ℝ E2 : ℝ) ^ 2 *
          (2 * stormCounterexampleAlpha 0 + stormCounterexampleBeta 0 (2 * 1)) ^ 2 / 1 ^ 2) <
        ∫ ω, ‖gradient (ballSmoothedFun 1 stormCounterexampleFun) (stormStepX1 1000 10 ω) -
          stormStepM1 1000 10 ω‖ ^ 2 ∂(uniformSphereBatchMeasure E2 1000).prod
            (uniformSphereBatchMeasure E2 1) := by
  refine ⟨hasSubgradGrowth_stormCounterexampleFun, stormCounterexampleFun_ge_neg_half,
    isLevelBounded_ballSmoothedFun_stormCounterexampleFun 1 zero_le_one,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  have hmse := storm_one_step_mse_lower_bound (B₀ := 1000) (by norm_num) (η₀ := 10) (by norm_num)
  have hsqrt := Real.sqrt_le_iff.2 ⟨by norm_num, show 2 * Real.pi ≤ 3 ^ 2 by
    linarith [Real.pi_lt_four]⟩
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat, stormCounterexampleAlpha,
    norm_zero, add_zero, stormCounterexampleBeta]; linarith
end CounterexampleHelpers
/-! ### 3. Mini-Batch STORM Increment & Conditional Independence Freezing -/
section StormBatchIncrement
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
/-- Centered mini-batch STORM increment over `b` spherical draws. -/
def stormBatchIncrement (f : E → ℝ) (δ : ℝ) (x y : E) {b : ℕ} (v : Fin b → sphere (0 : E) 1) : E :=
  ((b : ℝ)⁻¹ • ∑ j : Fin b, (twoPointEstimator f δ x (v j : E) -
      twoPointEstimator f δ y (v j : E))) -
    (gradient (ballSmoothedFun δ f) x - gradient (ballSmoothedFun δ f) y)

/-- Definitional formula for `stormBatchIncrement`. -/
theorem stormBatchIncrement_def (f : E → ℝ) (δ : ℝ) (x y : E) {b : ℕ}
    (v : Fin b → sphere (0 : E) 1) :
    stormBatchIncrement f δ x y v =
      ((b : ℝ)⁻¹ • ∑ j : Fin b, (twoPointEstimator f δ x (v j : E) -
          twoPointEstimator f δ y (v j : E))) -
        (gradient (ballSmoothedFun δ f) x - gradient (ballSmoothedFun δ f) y) := rfl
/-- At identical points `x = y`, `stormBatchIncrement` vanishes identically. -/
@[simp] theorem stormBatchIncrement_self (f : E → ℝ) (δ : ℝ) (x : E) {b : ℕ}
    (v : Fin b → sphere (0 : E) 1) : stormBatchIncrement f δ x x v = 0 := by
  simp [stormBatchIncrement]
private lemma memLp_twoPointEstimator_sphere {f : E → ℝ} (hf : Continuous f) (δ : ℝ) (x : E) : MemLp
    (fun u : sphere (0 : E) 1 ↦ twoPointEstimator f δ x (u : E)) 2 (uniformSphereMeasure E) := by
  have hc : Continuous (fun u : sphere (0 : E) 1 ↦ twoPointEstimator f δ x (u : E)) := by
    simp only [twoPointEstimator_def]; fun_prop
  obtain ⟨C, hC⟩ := (isCompact_iff_isCompact_univ.1
    (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable C (.of_forall fun u ↦ hC u trivial)
private lemma integral_twoPointEstimator_sub_sphere {f : E → ℝ} (hf : Continuous f)
    {δ : ℝ} (hδ : 0 < δ) (x y : E) :
    ∫ u : sphere (0 : E) 1, (twoPointEstimator f δ x (u : E) - twoPointEstimator f δ y (u : E))
        ∂uniformSphereMeasure E =
      gradient (ballSmoothedFun δ f) x - gradient (ballSmoothedFun δ f) y := by
  rw [integral_sub ((memLp_twoPointEstimator_sphere hf δ x).integrable one_le_two)
      ((memLp_twoPointEstimator_sphere hf δ y).integrable one_le_two),
    ← gradient_ballSmoothedFun_of_continuous hf hδ x,
    ← gradient_ballSmoothedFun_of_continuous hf hδ y]
private lemma continuous_stormBatchIncrement_uncurry {f : E → ℝ} (hf : Continuous f) {δ : ℝ}
    (hδ : 0 < δ) (b : ℕ) : Continuous (fun p : (E × E) × (Fin b → sphere (0 : E) 1) ↦
      stormBatchIncrement f δ p.1.1 p.1.2 p.2) := by
  have hgrad : Continuous (gradient (ballSmoothedFun δ f)) := by
    rw [show gradient (ballSmoothedFun δ f) = fun x : E ↦
        ∫ u : sphere (0 : E) 1, twoPointEstimator f δ x (u : E) ∂uniformSphereMeasure E from
      funext fun x ↦ gradient_ballSmoothedFun_of_continuous hf hδ x]
    exact continuous_integral_twoPointEstimator hf δ
  dsimp [stormBatchIncrement]; simp_rw [twoPointEstimator_def]; fun_prop
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma storm_step_var_mono {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) {x y : E} {η : ℝ} (hη : 0 ≤ η)
    (hxy : ‖x - y‖ ≤ η) :
    ‖x - y‖ ^ 2 * (α y + β y (δ + ‖x - y‖)) ^ 2 ≤ η ^ 2 * (α y + β y (δ + η)) ^ 2 := by
  have hβ := hf.monotoneOn_beta y (mem_Ici.2 (add_nonneg hδ.le (norm_nonneg (x - y))))
    (mem_Ici.2 (add_nonneg hδ.le hη)) (by linarith)
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg (x - y)) hxy 2)
    (by nlinarith [hf.alpha_nonneg y, hf.beta_nonneg y (add_nonneg hδ.le (norm_nonneg (x - y)))])
    (sq_nonneg _) (sq_nonneg _)
/-- Pointwise norm bound on `stormBatchIncrement` for `0 < δ` and `0 < b`. -/
theorem norm_stormBatchIncrement_le {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) (x y : E) {b : ℕ} (hb : 0 < b)
    (v : Fin b → sphere (0 : E) 1) : ‖stormBatchIncrement f δ x y v‖ ≤
      2 * (((finrank ℝ E : ℝ) * (α y + β y (δ + ‖x - y‖)) / δ) * ‖x - y‖) := by
  set B : ℝ := ((finrank ℝ E : ℝ) * (α y + β y (δ + ‖x - y‖)) / δ) * ‖x - y‖
  by_cases hE : Nontrivial E; swap
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.1 hE
    have := hf.alpha_nonneg y; have := hf.beta_nonneg y (add_nonneg hδ.le (norm_nonneg (x - y)))
    rw [Subsingleton.elim (stormBatchIncrement f δ x y v) 0, norm_zero]; positivity
  have hpt (u : sphere (0 : E) 1) :
      ‖twoPointEstimator f δ x (u : E) - twoPointEstimator f δ y (u : E)‖ ≤ B := by
    rw [norm_sub_rev]; simpa [B, norm_sub_rev y x] using norm_twoPointEstimator_sub_le hf hδ u.2 y x
  have havg : ‖(b : ℝ)⁻¹ • ∑ j : Fin b,
      (twoPointEstimator f δ x (v j : E) - twoPointEstimator f δ y (v j : E))‖ ≤ B := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ B) fun j _ ↦ hpt (v j)).trans_eq (by simp)))
      (by positivity)).trans_eq (inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hb.ne') B)
  have hgrad : ‖gradient (ballSmoothedFun δ f) x - gradient (ballSmoothedFun δ f) y‖ ≤ B := by
    rw [← integral_twoPointEstimator_sub_sphere hf.locallyLipschitz.continuous hδ x y]
    exact (norm_integral_le_of_norm_le (integrable_const B) (.of_forall hpt)).trans_eq (by simp)
  exact (norm_sub_le _ _).trans (by linarith)
/-- Unbiasedness of `stormBatchIncrement` under `uniformSphereBatchMeasure E b`. -/
theorem integral_stormBatchIncrement_eq_zero {f : E → ℝ} (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ)
    (x y : E) {b : ℕ} (hb : 0 < b) :
    ∫ v, stormBatchIncrement f δ x y v ∂uniformSphereBatchMeasure E b = 0 := by
  by_cases hE : Nontrivial E; swap
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.1 hE; exact Subsingleton.elim _ 0
  let Δg : sphere (0 : E) 1 → E := fun u ↦ twoPointEstimator f δ x u - twoPointEstimator f δ y u
  have hΔ_int : Integrable Δg (uniformSphereMeasure E) :=
    ((memLp_twoPointEstimator_sphere hf δ x).sub
      (memLp_twoPointEstimator_sphere hf δ y)).integrable one_le_two
  have havg_int : Integrable (fun v : Fin b → sphere (0 : E) 1 ↦ (b : ℝ)⁻¹ • ∑ j, Δg (v j))
      (uniformSphereBatchMeasure E b) := by
    rw [uniformSphereBatchMeasure_def]; exact (integrable_finsetSum Finset.univ fun j _ ↦
      (measurePreserving_eval (fun _ : Fin b ↦ uniformSphereMeasure E)
        j).integrable_comp_of_integrable hΔ_int).smul _
  change ∫ v, (((b : ℝ)⁻¹ • ∑ j, Δg (v j)) - _) ∂uniformSphereBatchMeasure E b = 0
  rw [integral_sub havg_int (integrable_const _),
    integral_empiricalAvg_uniformSphereBatchMeasure E hb hΔ_int, integral_const, probReal_univ,
    one_smul, integral_twoPointEstimator_sub_sphere hf hδ x y, sub_self]
/-- Single-step mini-batch variance bound for `stormBatchIncrement` when `‖x - y‖ ≤ η` (`0 ≤ η`). -/
theorem integral_norm_stormBatchIncrement_sq_le {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) {x y : E} {η : ℝ} (hη : 0 ≤ η)
    (hxy : ‖x - y‖ ≤ η) {b : ℕ} (hb : 0 < b) :
    ∫ v, ‖stormBatchIncrement f δ x y v‖ ^ 2 ∂uniformSphereBatchMeasure E b ≤
      (η ^ 2 / (b : ℝ)) * ((finrank ℝ E : ℝ) ^ 2 / δ ^ 2) * (α y + β y (δ + η)) ^ 2 := by
  by_cases hE : Nontrivial E; swap
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.1 hE
    rw [show (fun v : Fin b → sphere (0 : E) 1 ↦ ‖stormBatchIncrement f δ x y v‖ ^ 2) = 0 by
      ext v; simp [Subsingleton.elim (stormBatchIncrement f δ x y v) 0], Pi.zero_def, integral_zero]
    positivity
  let Δg : sphere (0 : E) 1 → E := fun u ↦ twoPointEstimator f δ x u - twoPointEstimator f δ y u
  have hΔ_lp : MemLp Δg 2 (uniformSphereMeasure E) :=
    (memLp_twoPointEstimator_sphere hf.locallyLipschitz.continuous δ x).sub
      (memLp_twoPointEstimator_sphere hf.locallyLipschitz.continuous δ y)
  have hΔ_mean := integral_twoPointEstimator_sub_sphere hf.locallyLipschitz.continuous hδ x y
  have hbatch := integral_norm_empiricalAvg_sub_mean_sq_uniformSphereBatchMeasure E hb hΔ_lp
  have hvar_le := integral_norm_sub_mean_sq_le hΔ_lp; rw [hΔ_mean] at hbatch hvar_le
  change ∫ v, ‖((b : ℝ)⁻¹ • ∑ j, Δg (v j)) - _‖ ^ 2 ∂uniformSphereBatchMeasure E b ≤ _; rw [hbatch]
  set K : ℝ := ((finrank ℝ E : ℝ) ^ 2 / δ ^ 2) * (η ^ 2 * (α y + β y (δ + η)) ^ 2)
  have h2nd_le : ∫ u, ‖Δg u‖ ^ 2 ∂uniformSphereMeasure E ≤ K := by
    refine (integral_mono hΔ_lp.norm.integrable_sq (integrable_const K) fun u ↦ ?_).trans_eq
      (by simp)
    dsimp only [Δg]; rw [norm_sub_rev]
    refine (norm_twoPointEstimator_sub_sq_le hf hδ u.2 y x).trans ?_; rw [norm_sub_rev y x]
    exact (le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (storm_step_var_mono hf hδ hη hxy) (by positivity))
  exact (mul_le_mul_of_nonneg_left (hvar_le.trans h2nd_le) (by positivity)).trans_eq (by ring)
end StormBatchIncrement

/-! ### 4. Hilbert-Space Orthogonality & Adapted STORM Variance Recursions (`lem:sum_theta_b`) -/
/-- Hilbert-space orthogonality of `m`-measurable `u` and conditionally centered `v` in `L²`. -/
theorem integral_inner_eq_zero_of_condExp_eq_zero {Ω H : Type*} {m m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (hm : m ≤ m0) {u v : Ω → H} (hu_meas : StronglyMeasurable[m] u)
    (hu_lp : MemLp u 2 μ) (hv_lp : MemLp v 2 μ) (hv_cond : μ[v | m] =ᵐ[μ] 0) :
    ∫ ω, ⟪u ω, v ω⟫ ∂μ = 0 := by
  have hpull : μ[fun ω ↦ ⟪u ω, v ω⟫ | m] =ᵐ[μ] fun ω ↦ ⟪u ω, μ[v | m] ω⟫ :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hu_meas
      (memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hu_lp hv_lp))
      (hv_lp.integrable one_le_two)
  have hzero : μ[fun ω ↦ ⟪u ω, v ω⟫ | m] =ᵐ[μ] 0 := by
    filter_upwards [hpull, hv_cond] with ω hp hz
    rw [Pi.zero_apply, hp, hz, Pi.zero_apply, inner_zero_right]
  rw [← integral_condExp hm, integral_congr_ae hzero]; simp
/-- One-step stopped STORM transition package: certifies `MemLp ξ 2 μ`, `μ[ξ | m] =ᵐ[μ] 0`,
`μ[‖ξ‖ ^ 2 | m] ≤ᵐ[μ] ...`, `∫ ω, ⟪e_prev ω, ξ ω⟫ ∂μ = 0`, and the adapted second-moment bound. -/
theorem storm_stopped_increment_orthog_and_sq_le {Ω E : Type*} {m m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hm : m ≤ m0) {f : E → ℝ}
    {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) {b : ℕ}
    (hb : 0 < b) {e_prev x_curr x_prev ξ : Ω → E} {η : Ω → ℝ} {A : Set Ω}
    {S : Ω → Fin b → sphere (0 : E) 1} (he_meas : StronglyMeasurable[m] e_prev)
    (he_lp : MemLp e_prev 2 μ) (hx_curr : StronglyMeasurable[m] x_curr)
    (hx_prev : StronglyMeasurable[m] x_prev) (hA : MeasurableSet[m] A) (hS_meas : Measurable S)
    (hS_indep : Indep m (MeasurableSpace.comap S inferInstance) μ)
    (hS_law : μ.map S = uniformSphereBatchMeasure E b)
    (hξ_eq : ξ =ᵐ[μ] A.indicator (fun ω ↦ stormBatchIncrement f δ (x_curr ω) (x_prev ω) (S ω)))
    (hη_nonneg : ∀ᵐ ω ∂μ, ω ∈ A → 0 ≤ η ω)
    (hx_step : ∀ᵐ ω ∂μ, ω ∈ A → ‖x_curr ω - x_prev ω‖ ≤ η ω)
    (hmod_int : Integrable (A.indicator (fun ω ↦
      (η ω) ^ 2 * (α (x_prev ω) + β (x_prev ω) (δ + η ω)) ^ 2)) μ) :
    MemLp ξ 2 μ ∧ (μ[ξ | m] =ᵐ[μ] 0) ∧ (μ[fun ω ↦ ‖ξ ω‖ ^ 2 | m] ≤ᵐ[μ] A.indicator (fun ω ↦
        (‖x_curr ω - x_prev ω‖ ^ 2 / (b : ℝ)) * ((finrank ℝ E : ℝ) ^ 2 / δ ^ 2) *
          (α (x_prev ω) + β (x_prev ω) (δ + ‖x_curr ω - x_prev ω‖)) ^ 2)) ∧
      ∫ ω, ⟪e_prev ω, ξ ω⟫ ∂μ = 0 ∧
      ∫ ω, ‖ξ ω‖ ^ 2 ∂μ ≤ ((finrank ℝ E : ℝ) ^ 2 / ((b : ℝ) * δ ^ 2)) * ∫ ω, A.indicator
        (fun ω' ↦ (η ω') ^ 2 * (α (x_prev ω') + β (x_prev ω') (δ + η ω')) ^ 2) ω ∂μ := by
  have hdom : ∀ᵐ ω ∂μ, A.indicator (fun ω' ↦ ‖x_curr ω' - x_prev ω'‖ ^ 2 *
      (α (x_prev ω') + β (x_prev ω') (δ + ‖x_curr ω' - x_prev ω'‖)) ^ 2) ω ≤
      A.indicator (fun ω' ↦ (η ω') ^ 2 * (α (x_prev ω') + β (x_prev ω') (δ + η ω')) ^ 2) ω := by
    filter_upwards [hη_nonneg, hx_step] with ω hηω hstω
    by_cases hω : ω ∈ A; swap; · simp [Set.indicator_of_notMem hω]
    simp only [Set.indicator_of_mem hω]; exact storm_step_var_mono hf hδ (hηω hω) (hstω hω)
  let Z : Ω → ℝ × E × E := fun ω ↦ (A.indicator 1 ω, x_curr ω, x_prev ω)
  have hZ : Measurable[m] Z := ((@measurable_const ℝ Ω _ m 1).indicator hA).prodMk
    (hx_curr.measurable.prodMk hx_prev.measurable)
  let Φ : (ℝ × E × E) × (Fin b → sphere (0 : E) 1) → E :=
    fun p ↦ p.1.1 • stormBatchIncrement f δ p.1.2.1 p.1.2.2 p.2
  have hΦ_cont : Continuous Φ := (continuous_fst.comp continuous_fst).smul
    ((continuous_stormBatchIncrement_uncurry hf.locallyLipschitz.continuous hδ b).comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hΦ_eq : (fun ω ↦ Φ (Z ω, S ω)) =
      A.indicator (fun ω ↦ stormBatchIncrement f δ (x_curr ω) (x_prev ω) (S ω)) := by
    ext ω; by_cases hω : ω ∈ A <;> simp [Z, Φ, hω]
  have hsm : StronglyMeasurable (fun ω ↦ Φ (Z ω, S ω)) :=
    hΦ_cont.stronglyMeasurable.comp_measurable ((hZ.mono hm le_rfl).prodMk hS_meas)
  have hlp0 : MemLp (fun ω ↦ Φ (Z ω, S ω)) 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm hsm.aestronglyMeasurable]
    refine Integrable.mono' (hmod_int.const_mul (4 * (finrank ℝ E : ℝ) ^ 2 / δ ^ 2))
      (hsm.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [hdom] with ω hd; rw [Real.norm_of_nonneg (sq_nonneg _), congrFun hΦ_eq ω]
    by_cases hω : ω ∈ A; swap; · simp [Set.indicator_of_notMem hω]
    simp only [Set.indicator_of_mem hω] at hd ⊢
    exact ((pow_le_pow_left₀ (norm_nonneg _)
      (norm_stormBatchIncrement_le hf hδ (x_curr ω) (x_prev ω) hb (S ω)) 2).trans_eq
      (by ring)).trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have hfrz1 := condExp_indep_eq_integral hm hZ hS_meas hS_indep hΦ_cont.stronglyMeasurable
    (hlp0.integrable one_le_two)
  have hfrz2 := condExp_indep_eq_integral (Φ := fun p ↦ ‖Φ p‖ ^ 2) hm hZ hS_meas hS_indep
    (hΦ_cont.norm.pow 2).stronglyMeasurable hlp0.norm.integrable_sq
  have hξ_Φ : ξ =ᵐ[μ] fun ω ↦ Φ (Z ω, S ω) := hξ_eq.trans (.of_forall (congrFun hΦ_eq.symm))
  have hξ_lp : MemLp ξ 2 μ := hlp0.ae_eq hξ_Φ.symm
  have hcond0 : μ[ξ | m] =ᵐ[μ] 0 := by
    filter_upwards [condExp_congr_ae hξ_Φ, hfrz1] with ω hc hω; rw [hc, hω, hS_law]
    simp [Φ, integral_smul,
      integral_stormBatchIncrement_eq_zero hf.locallyLipschitz.continuous hδ _ _ hb]
  let rhs := A.indicator (fun ω ↦ (‖x_curr ω - x_prev ω‖ ^ 2 / (b : ℝ)) *
    ((finrank ℝ E : ℝ) ^ 2 / δ ^ 2) *
      (α (x_prev ω) + β (x_prev ω) (δ + ‖x_curr ω - x_prev ω‖)) ^ 2)
  have hcond_sq : μ[fun ω ↦ ‖ξ ω‖ ^ 2 | m] ≤ᵐ[μ] rhs := by
    have hsq_ae : (fun ω ↦ ‖ξ ω‖ ^ 2) =ᵐ[μ] fun ω ↦ ‖Φ (Z ω, S ω)‖ ^ 2 := by
      filter_upwards [hξ_Φ] with ω hω; rw [hω]
    filter_upwards [condExp_congr_ae hsq_ae, hfrz2] with ω hc hω; rw [hc, hω, hS_law]
    by_cases hAω : ω ∈ A; swap; · simp [rhs, Z, Φ, Set.indicator_of_notMem hAω]
    simp only [rhs, Z, Φ, Set.indicator_of_mem hAω, Pi.one_apply, one_smul]
    exact integral_norm_stormBatchIncrement_sq_le hf hδ (norm_nonneg _) le_rfl hb
  refine ⟨hξ_lp, hcond0, hcond_sq,
    integral_inner_eq_zero_of_condExp_eq_zero hm he_meas he_lp hξ_lp hcond0, ?_⟩
  rw [← integral_condExp hm, ← integral_const_mul]; refine integral_mono_ae integrable_condExp
    (hmod_int.const_mul ((finrank ℝ E : ℝ) ^ 2 / ((b : ℝ) * δ ^ 2))) ?_
  filter_upwards [hcond_sq, hdom] with ω hc hd; refine hc.trans ?_
  by_cases hω : ω ∈ A; swap; · simp [rhs, Set.indicator_of_notMem hω]
  simp only [rhs, Set.indicator_of_mem hω] at hd ⊢
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hd (by positivity))
/-- Hilbert-space variance telescoping for `e s = e (s - 1) + ξ s` with orthogonal increments. -/
theorem variance_recursion_orthog {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {e ξ : ℕ → Ω → H} {t₀ t : ℕ} (ht : t₀ ≤ t)
    {V₀ : ℝ} (he0_lp : MemLp (e t₀) 2 μ) (hξ_lp : ∀ s ∈ Finset.Icc (t₀ + 1) t, MemLp (ξ s) 2 μ)
    (he_rec : ∀ s ∈ Finset.Icc (t₀ + 1) t, ∀ ω, e s ω = e (s - 1) ω + ξ s ω)
    (he0 : ∫ ω, ‖e t₀ ω‖ ^ 2 ∂μ ≤ V₀)
    (horth : ∀ s ∈ Finset.Icc (t₀ + 1) t, ∫ ω, ⟪e (s - 1) ω, ξ s ω⟫ ∂μ = 0) :
    MemLp (e t) 2 μ ∧
      ∫ ω, ‖e t ω‖ ^ 2 ∂μ ≤ V₀ + ∑ s ∈ Finset.Icc (t₀ + 1) t, ∫ ω, ‖ξ s ω‖ ^ 2 ∂μ := by
  induction t, ht using Nat.le_induction with
  | base => simp [he0_lp, he0]
  | succ k htk ih =>
    have hsub := Finset.Icc_subset_Icc_right (a := t₀ + 1) (Nat.le_succ k)
    obtain ⟨hek_lp, hek_var⟩ := ih (fun s hs ↦ hξ_lp s (hsub hs))
      (fun s hs ↦ he_rec s (hsub hs)) (fun s hs ↦ horth s (hsub hs))
    have hmem := Finset.mem_Icc.2 ⟨Nat.succ_le_succ htk, le_rfl⟩
    have hξk1 : MemLp (ξ (k + 1)) 2 μ := hξ_lp (k + 1) hmem
    refine ⟨by rw [show e (k + 1) = e k + ξ (k + 1) from funext (he_rec (k + 1) hmem)]
               exact hek_lp.add hξk1, ?_⟩
    have hin : Integrable (fun ω ↦ 2 * ⟪e k ω, ξ (k + 1) ω⟫) μ :=
      (memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hek_lp hξk1)).const_mul 2
    have h1_int : Integrable (fun ω ↦ ‖e k ω‖ ^ 2 + 2 * ⟪e k ω, ξ (k + 1) ω⟫) μ :=
      hek_lp.norm.integrable_sq.add hin
    have horth_k : ∫ ω, ⟪e k ω, ξ (k + 1) ω⟫ ∂μ = 0 := horth (k + 1) hmem
    simp_rw [show ∀ ω, ‖e (k + 1) ω‖ ^ 2 = (‖e k ω‖ ^ 2 + 2 * ⟪e k ω, ξ (k + 1) ω⟫) +
      ‖ξ (k + 1) ω‖ ^ 2 from fun ω ↦ by rw [he_rec (k + 1) hmem ω]; exact norm_add_sq_real _ _]
    rw [integral_add h1_int hξk1.norm.integrable_sq, integral_add hek_lp.norm.integrable_sq hin,
      integral_const_mul, horth_k, mul_zero, add_zero,
      Finset.sum_Icc_succ_top (Nat.succ_le_succ htk)]; linarith
section StormRecursions
variable {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Iep" => Finset.Icc
private lemma variance_recursion_condExp_sum [IsFiniteMeasure μ] {e ξ : ℕ → Ω → E} {t₀ t : ℕ}
    (ht : t₀ ≤ t) {V₀ : ℝ} (he0_lp : MemLp (e t₀) 2 μ)
    (hξ_lp : ∀ s ∈ Iep (t₀ + 1) t, MemLp (ξ s) 2 μ)
    (he_meas : ∀ s ∈ Iep (t₀ + 1) t, StronglyMeasurable[ℱ (s - 1)] (e (s - 1)))
    (he_rec : ∀ s ∈ Iep (t₀ + 1) t, ∀ ω, e s ω = e (s - 1) ω + ξ s ω)
    (he0 : ∫ ω, ‖e t₀ ω‖ ^ 2 ∂μ ≤ V₀) (hξ_mean : ∀ s ∈ Iep (t₀ + 1) t, μ[ξ s | ℱ (s - 1)] =ᵐ[μ] 0) :
    ∫ ω, ‖e t ω‖ ^ 2 ∂μ ≤
      V₀ + ∑ s ∈ Iep (t₀ + 1) t, ∫ ω, μ[fun ω' ↦ ‖ξ s ω'‖ ^ 2 | ℱ (s - 1)] ω ∂μ := by
  have he_lp_all : ∀ k, t₀ ≤ k → k ≤ t → MemLp (e k) 2 μ := fun k htk hkt ↦ by
    induction k, htk using Nat.le_induction with
    | base => exact he0_lp
    | succ m htm ih =>
      have hm_mem := Finset.mem_Icc.2 ⟨Nat.succ_le_succ htm, hkt⟩
      rw [show e (m + 1) = e m + ξ (m + 1) from funext (he_rec (m + 1) hm_mem)]
      exact (ih (Nat.le_of_succ_le hkt)).add (hξ_lp (m + 1) hm_mem)
  have horth : ∀ s ∈ Iep (t₀ + 1) t, ∫ ω, ⟪e (s - 1) ω, ξ s ω⟫ ∂μ = 0 := fun s hs ↦ by
    obtain ⟨hs1, _⟩ := Finset.mem_Icc.1 hs
    exact integral_inner_eq_zero_of_condExp_eq_zero (ℱ.le (s - 1)) (he_meas s hs)
      (he_lp_all (s - 1) (by omega) (by omega)) (hξ_lp s hs) (hξ_mean s hs)
  refine (variance_recursion_orthog ht he0_lp hξ_lp he_rec he0 horth).2.trans_eq ?_
  congr 1; exact Finset.sum_congr rfl fun s _ ↦ (integral_condExp (ℱ.le (s - 1))).symm
omit [FiniteDimensional ℝ E] in
private lemma condExp_storm_step_ae_le {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {δ : ℝ} (hδ : 0 < δ) {x ξ : ℕ → Ω → E} {η : ℕ → Ω → ℝ}
    {b : ℕ → ℕ} {s : ℕ} (hηs : ∀ᵐ ω ∂μ, 0 ≤ η (s - 1) ω)
    (hst : ∀ᵐ ω ∂μ, ‖x s ω - x (s - 1) ω‖ ≤ η (s - 1) ω)
    (hcv : μ[fun ω' ↦ ‖ξ s ω'‖ ^ 2 | ℱ (s - 1)] ≤ᵐ[μ] fun ω ↦
      (‖x s ω - x (s - 1) ω‖ ^ 2 / (b s : ℝ)) * ((finrank ℝ E : ℝ) ^ 2 / δ ^ 2) *
        (α (x (s - 1) ω) + β (x (s - 1) ω) (δ + ‖x s ω - x (s - 1) ω‖)) ^ 2) :
    μ[fun ω' ↦ ‖ξ s ω'‖ ^ 2 | ℱ (s - 1)] ≤ᵐ[μ] fun ω ↦
      ((finrank ℝ E : ℝ) ^ 2 / ((b s : ℝ) * δ ^ 2)) * ((η (s - 1) ω) ^ 2 *
        (α (x (s - 1) ω) + β (x (s - 1) ω) (δ + η (s - 1) ω)) ^ 2) := by
  filter_upwards [hcv, hηs, hst] with ω hcond hηω hstep
  exact (hcond.trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left (storm_step_var_mono hf hδ hηω hstep) (by positivity))
section PublicStormRecursions
variable {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} {δ V₀ : ℝ} {x e ξ : ℕ → Ω → E} {b : ℕ → ℕ}
  {t₀ t : ℕ}
local notation "Icc1" => Finset.Icc (t₀ + 1) t
local notation "scv(" s ")" => fun ω ↦ (‖x s ω - x (s - 1) ω‖ ^ 2 / (b s : ℝ)) *
  ((finrank ℝ E : ℝ) ^ 2 / δ ^ 2) *
  (α (x (s - 1) ω) + β (x (s - 1) ω) (δ + ‖x s ω - x (s - 1) ω‖)) ^ 2
/-- **Lemma 7 (`lem:sum_theta_b`, adapted random step-size STORM variance recursion)**. -/
theorem variance_recursion_storm_adapted [IsFiniteMeasure μ] (hf : HasSubgradGrowth f α β)
    (hδ : 0 < δ) {η : ℕ → Ω → ℝ} (ht : t₀ ≤ t) (he0_lp : MemLp (e t₀) 2 μ)
    (hξ_lp : ∀ s ∈ Icc1, MemLp (ξ s) 2 μ)
    (he_meas : ∀ s ∈ Icc1, StronglyMeasurable[ℱ (s - 1)] (e (s - 1)))
    (he_rec : ∀ s ∈ Icc1, ∀ ω, e s ω = e (s - 1) ω + ξ s ω) (he0 : ∫ ω, ‖e t₀ ω‖ ^ 2 ∂μ ≤ V₀)
    (hξ_mean : ∀ s ∈ Icc1, μ[ξ s | ℱ (s - 1)] =ᵐ[μ] 0) (hη : ∀ s ∈ Icc1, ∀ᵐ ω ∂μ, 0 ≤ η (s - 1) ω)
    (hx_step : ∀ s ∈ Icc1, ∀ᵐ ω ∂μ, ‖x s ω - x (s - 1) ω‖ ≤ η (s - 1) ω)
    (hmod_int : ∀ s ∈ Icc1, Integrable (fun ω ↦
      (η (s - 1) ω) ^ 2 * (α (x (s - 1) ω) + β (x (s - 1) ω) (δ + η (s - 1) ω)) ^ 2) μ)
    (hξ_cond_var : ∀ s ∈ Icc1, μ[fun ω' ↦ ‖ξ s ω'‖ ^ 2 | ℱ (s - 1)] ≤ᵐ[μ] scv(s)) :
    ∫ ω, ‖e t ω‖ ^ 2 ∂μ ≤ V₀ + ∑ s ∈ Icc1, ((finrank ℝ E : ℝ) ^ 2 / ((b s : ℝ) * δ ^ 2)) *
      ∫ ω, (η (s - 1) ω) ^ 2 * (α (x (s - 1) ω) + β (x (s - 1) ω) (δ + η (s - 1) ω)) ^ 2 ∂μ := by
  refine (variance_recursion_condExp_sum ht he0_lp hξ_lp he_meas he_rec he0 hξ_mean).trans ?_
  gcongr with s hs; rw [← integral_const_mul]
  exact integral_mono_ae integrable_condExp ((hmod_int s hs).const_mul _)
    (condExp_storm_step_ae_le hf hδ (hη s hs) (hx_step s hs) (hξ_cond_var s hs))
/-- Constant per-step bound corollary of `variance_recursion_storm_adapted`. -/
theorem variance_recursion_storm_const_bound [IsProbabilityMeasure μ] (hf : HasSubgradGrowth f α β)
    (hδ : 0 < δ) {η : ℕ → Ω → ℝ} {V_step : ℕ → ℝ} (ht : t₀ ≤ t) (he0_lp : MemLp (e t₀) 2 μ)
    (hξ_lp : ∀ s ∈ Icc1, MemLp (ξ s) 2 μ)
    (he_meas : ∀ s ∈ Icc1, StronglyMeasurable[ℱ (s - 1)] (e (s - 1)))
    (he_rec : ∀ s ∈ Icc1, ∀ ω, e s ω = e (s - 1) ω + ξ s ω) (he0 : ∫ ω, ‖e t₀ ω‖ ^ 2 ∂μ ≤ V₀)
    (hξ_mean : ∀ s ∈ Icc1, μ[ξ s | ℱ (s - 1)] =ᵐ[μ] 0) (hη : ∀ s ∈ Icc1, ∀ᵐ ω ∂μ, 0 ≤ η (s - 1) ω)
    (hx_step : ∀ s ∈ Icc1, ∀ᵐ ω ∂μ, ‖x s ω - x (s - 1) ω‖ ≤ η (s - 1) ω)
    (hV_step : ∀ s ∈ Icc1, ∀ᵐ ω ∂μ, (η (s - 1) ω) ^ 2 *
      ((finrank ℝ E : ℝ) ^ 2 / ((b s : ℝ) * δ ^ 2)) *
        (α (x (s - 1) ω) + β (x (s - 1) ω) (δ + η (s - 1) ω)) ^ 2 ≤ V_step s)
    (hξ_cond_var : ∀ s ∈ Icc1, μ[fun ω' ↦ ‖ξ s ω'‖ ^ 2 | ℱ (s - 1)] ≤ᵐ[μ] scv(s)) :
    ∫ ω, ‖e t ω‖ ^ 2 ∂μ ≤ V₀ + ∑ s ∈ Icc1, V_step s := by
  refine (variance_recursion_condExp_sum ht he0_lp hξ_lp he_meas he_rec he0 hξ_mean).trans ?_
  gcongr with s hs
  refine (integral_mono_ae integrable_condExp (integrable_const (V_step s)) ?_).trans_eq (by simp)
  filter_upwards [condExp_storm_step_ae_le hf hδ (hη s hs) (hx_step s hs) (hξ_cond_var s hs),
    hV_step s hs] with ω h1 h2; linarith
/-- **Lemma 7 (`lem:sum_theta_b`, deterministic step-size STORM variance recursion)**. -/
theorem variance_recursion_storm [IsFiniteMeasure μ] (hf : HasSubgradGrowth f α β) (hδ : 0 < δ)
    {η : ℕ → ℝ} (ht : t₀ ≤ t) (he0_lp : MemLp (e t₀) 2 μ) (hξ_lp : ∀ s ∈ Icc1, MemLp (ξ s) 2 μ)
    (he_meas : ∀ s ∈ Icc1, StronglyMeasurable[ℱ (s - 1)] (e (s - 1)))
    (he_rec : ∀ s ∈ Icc1, ∀ ω, e s ω = e (s - 1) ω + ξ s ω) (he0 : ∫ ω, ‖e t₀ ω‖ ^ 2 ∂μ ≤ V₀)
    (hξ_mean : ∀ s ∈ Icc1, μ[ξ s | ℱ (s - 1)] =ᵐ[μ] 0) (hη : ∀ s ∈ Icc1, 0 ≤ η (s - 1))
    (hx_step : ∀ s ∈ Icc1, ∀ᵐ ω ∂μ, ‖x s ω - x (s - 1) ω‖ ≤ η (s - 1))
    (hmod_int : ∀ s ∈ Icc1,
      Integrable (fun ω ↦ (α (x (s - 1) ω) + β (x (s - 1) ω) (δ + η (s - 1))) ^ 2) μ)
    (hξ_cond_var : ∀ s ∈ Icc1, μ[fun ω' ↦ ‖ξ s ω'‖ ^ 2 | ℱ (s - 1)] ≤ᵐ[μ] scv(s)) :
    ∫ ω, ‖e t ω‖ ^ 2 ∂μ ≤ V₀ + ∑ s ∈ Icc1, ((η (s - 1)) ^ 2 / (b s : ℝ)) *
      ((finrank ℝ E : ℝ) ^ 2 / δ ^ 2) *
        ∫ ω, (α (x (s - 1) ω) + β (x (s - 1) ω) (δ + η (s - 1))) ^ 2 ∂μ := by
  refine (variance_recursion_storm_adapted (η := fun k _ ↦ η k) hf hδ ht he0_lp hξ_lp he_meas
    he_rec he0 hξ_mean (fun s hs ↦ .of_forall fun _ ↦ hη s hs) hx_step
    (fun s hs ↦ (hmod_int s hs).const_mul ((η (s - 1)) ^ 2)) hξ_cond_var).trans_eq ?_
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [integral_const_mul]; ring
/-- Deterministic-modulus specialization of `variance_recursion_storm` on `Q : Set E`. -/
theorem variance_recursion_storm_of_mem [IsProbabilityMeasure μ] (hf : HasSubgradGrowth f α β)
    (hδ : 0 < δ) {η M : ℕ → ℝ} {Q : Set E} (ht : t₀ ≤ t) (he0_lp : MemLp (e t₀) 2 μ)
    (hξ_lp : ∀ s ∈ Icc1, MemLp (ξ s) 2 μ)
    (he_meas : ∀ s ∈ Icc1, StronglyMeasurable[ℱ (s - 1)] (e (s - 1)))
    (he_rec : ∀ s ∈ Icc1, ∀ ω, e s ω = e (s - 1) ω + ξ s ω) (he0 : ∫ ω, ‖e t₀ ω‖ ^ 2 ∂μ ≤ V₀)
    (hξ_mean : ∀ s ∈ Icc1, μ[ξ s | ℱ (s - 1)] =ᵐ[μ] 0) (hη : ∀ s ∈ Icc1, 0 ≤ η (s - 1))
    (hx_step : ∀ s ∈ Icc1, ∀ᵐ ω ∂μ, ‖x s ω - x (s - 1) ω‖ ≤ η (s - 1))
    (hx_mem : ∀ s ∈ Icc1, ∀ᵐ ω ∂μ, x (s - 1) ω ∈ Q)
    (hQ_bdd : ∀ s ∈ Icc1, ∀ z ∈ Q, α z + β z (δ + η (s - 1)) ≤ M (s - 1))
    (hξ_cond_var : ∀ s ∈ Icc1, μ[fun ω' ↦ ‖ξ s ω'‖ ^ 2 | ℱ (s - 1)] ≤ᵐ[μ] scv(s)) :
    ∫ ω, ‖e t ω‖ ^ 2 ∂μ ≤ V₀ + ∑ s ∈ Icc1,
      ((η (s - 1)) ^ 2 / (b s : ℝ)) * ((finrank ℝ E : ℝ) ^ 2 / δ ^ 2) * (M (s - 1)) ^ 2 := by
  refine variance_recursion_storm_const_bound (η := fun k _ ↦ η k) hf hδ ht he0_lp hξ_lp he_meas
    he_rec he0 hξ_mean (fun s hs ↦ .of_forall fun _ ↦ hη s hs) hx_step (fun s hs ↦ ?_) hξ_cond_var
  filter_upwards [hx_mem s hs] with ω hω
  have h0 : 0 ≤ α (x (s - 1) ω) + β (x (s - 1) ω) (δ + η (s - 1)) :=
    add_nonneg (hf.alpha_nonneg _) (hf.beta_nonneg _ (add_nonneg hδ.le (hη s hs)))
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (hQ_bdd s hs _ hω) 2)
    (by positivity)).trans_eq (by ring)
end PublicStormRecursions
end StormRecursions
end Papers.arxiv_2508_13496
end
