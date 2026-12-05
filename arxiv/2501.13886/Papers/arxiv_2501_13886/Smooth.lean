module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taha El Bakkali El Kadi, Omar Saadi, "On
   the Almost Sure Convergence of the Stochastic Three Points Algorithm", arXiv:2501.13886,
   https://arxiv.org/abs/2501.13886. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2501_13886.Setup

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Papers.arxiv_2501_13886.SequenceLemmas

/-!
# Convergence Analysis of Stochastic Three Points for Smooth Functions

Formalizes the almost-sure and expectation gradient convergence theory of the Stochastic Three
Points (STP) optimization algorithm for lower-bounded `L`-smooth objective functions on
`EuclideanSpace ℝ (Fin d)` without convexity assumptions, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_13886.bestGradNorm`, `Papers.arxiv_2501_13886.bestGradNorm_def`,
  `Papers.arxiv_2501_13886.bestGradNorm_one`, `Papers.arxiv_2501_13886.bestGradNorm_le_of_mem`,
  `Papers.arxiv_2501_13886.exists_mem_Icc_eq_bestGradNorm`,
  `Papers.arxiv_2501_13886.le_bestGradNorm_iff`, `Papers.arxiv_2501_13886.bestGradNorm_nonneg`,
  `Papers.arxiv_2501_13886.antitoneOn_bestGradNorm`,
  `Papers.arxiv_2501_13886.bestGradNorm_isTheta_of_isVectorNorm`: best-iterate gradient norm
  functional $\min_{1 \le t \le T} \|\nabla f(\theta^t)\|_{\mathcal{D}}$ and its monotonicity,
  lattice, and finite-dimensional norm-equivalence properties.
* `Papers.arxiv_2501_13886.sum_range_stepSize_mul_integral_gradNorm_le`,
  `Papers.arxiv_2501_13886.tsum_stepSize_mul_integral_gradNorm_le`,
  `Papers.arxiv_2501_13886.summable_stepSize_mul_integral_gradNorm`,
  `Papers.arxiv_2501_13886.ae_summable_stepSize_mul_gradNorm`,
  `Papers.arxiv_2501_13886.summable_and_ae_summable_stepSize_mul_gradNorm`: summability of
  $\sum_{t=1}^\infty \alpha_t \mathbb{E}[\|\nabla f(\theta^t)\|_{\mathcal{D}}]$ and almost-sure
  summability of $\sum_{t=1}^\infty \alpha_t \|\nabla f(\theta^t)\|_{\mathcal{D}}$ under
  square-summable step sizes.
* `Papers.arxiv_2501_13886.ae_tendsto_bestGradNorm_zero`,
  `Papers.arxiv_2501_13886.ae_bestGradNorm_isLittleO_inv_sum`,
  `Papers.arxiv_2501_13886.ae_bestGradNorm_isLittleO_rpow`,
  `Papers.arxiv_2501_13886.ae_bestGradNorm_any_norm_isLittleO_rpow`,
  `Papers.arxiv_2501_13886.ae_bestGradNorm_normSeminorm_isLittleO_rpow`: almost-sure convergence
  rates $o(1 / \sum_{t=1}^T \alpha_t)$ and $o(1 / T^{1/2 - \varepsilon})$ of the best gradient
  iterate in $\|\cdot\|_{\mathcal{D}}$ and in any vector norm on `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2501_13886.ae_tendsto_gradNorm_zero`,
  `Papers.arxiv_2501_13886.ae_tendsto_any_norm_grad_zero`,
  `Papers.arxiv_2501_13886.ae_tendsto_norm_grad_zero`,
  `Papers.arxiv_2501_13886.tendsto_integral_gradNorm_zero`,
  `Papers.arxiv_2501_13886.tendsto_integral_any_norm_grad_zero`,
  `Papers.arxiv_2501_13886.tendsto_integral_norm_grad_zero`,
  `Papers.arxiv_2501_13886.ae_tendsto_and_tendsto_integral_gradNorm_of_rpow_step`: almost-sure
  and $L^1$ convergence to zero of the final-iterate gradient norm $\|\nabla f(\theta^T)\|$.

## Source correspondence

Read against `iclr2025_conference.tex`:

* `\label{Lemma2}` (lines 365–373, 959–990):
  `sum_range_stepSize_mul_integral_gradNorm_le`, `tsum_stepSize_mul_integral_gradNorm_le`,
  `summable_stepSize_mul_integral_gradNorm`, `ae_summable_stepSize_mul_gradNorm`,
  `summable_and_ae_summable_stepSize_mul_gradNorm`.
* `\label{Thm1}` and `\label{Rem4}` (lines 381–398, 409–412, 1043–1069):
  `ae_tendsto_bestGradNorm_zero`, `ae_bestGradNorm_isLittleO_inv_sum`,
  `ae_bestGradNorm_isLittleO_rpow`.
* `\label{Rem3}` (lines 402–408): `bestGradNorm_isTheta_of_isVectorNorm`,
  `ae_bestGradNorm_any_norm_isLittleO_inv_sum`, `ae_bestGradNorm_any_norm_isLittleO_rpow`,
  `ae_bestGradNorm_normSeminorm_isLittleO_rpow`.
* `\label{Thm2}` (lines 435–448, 1119–1144): `ae_tendsto_gradNorm_zero`,
  `ae_tendsto_any_norm_grad_zero`, `ae_tendsto_norm_grad_zero`.
* `\label{Thm3}` (lines 451–463, 1147–1173): `tendsto_integral_gradNorm_zero`,
  `tendsto_integral_any_norm_grad_zero`, `tendsto_integral_norm_grad_zero`.
* `\label{Rem5}` (lines 466–468): `ae_tendsto_and_tendsto_integral_gradNorm_of_rpow_step`.

## Formalization Notes

None in the smooth convergence analysis formalized in this module.
-/

public section

namespace Papers.arxiv_2501_13886

open Asymptotics Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### Section 1: Best-iterate gradient norm functional and norm equivalence -/

section BestGradNorm

variable {d : ℕ}

/-- Minimum `normD`-norm of the gradient `∇ f (θ t)` over the iterates `1 ≤ t ≤ T` (guarded by `0`
at `T = 0`). -/
noncomputable def bestGradNorm (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  if hT : 1 ≤ T then
    ((Finset.Icc 1 T).image (fun t ↦ normD (∇ f (θ t)))).min'
      ((Finset.nonempty_Icc.mpr hT).image _)
  else 0

theorem bestGradNorm_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    bestGradNorm f normD θ T =
      if hT : 1 ≤ T then
        ((Finset.Icc 1 T).image (fun t ↦ normD (∇ f (θ t)))).min'
          ((Finset.nonempty_Icc.mpr hT).image _)
      else 0 := by rfl

@[simp, grind =]
theorem bestGradNorm_zero (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) :
    bestGradNorm f normD θ 0 = 0 := by
  simp [bestGradNorm]

@[simp, grind =]
theorem bestGradNorm_one (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) :
    bestGradNorm f normD θ 1 = normD (∇ f (θ 1)) := by
  simp [bestGradNorm]

/-- Upper bound `bestGradNorm f normD θ T ≤ normD (∇ f (θ t))` for every index `t` with
`1 ≤ t ≤ T`. -/
theorem bestGradNorm_le_of_mem (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) {t T : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    bestGradNorm f normD θ T ≤ normD (∇ f (θ t)) := by
  have hT : 1 ≤ T := ht1.trans htT
  unfold bestGradNorm
  split_ifs
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨ht1, htT⟩))

/-- For `1 ≤ T`, there exists an index `t ∈ Finset.Icc 1 T` attaining `bestGradNorm f normD θ T`. -/
theorem exists_mem_Icc_eq_bestGradNorm (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) {T : ℕ} (hT : 1 ≤ T) :
    ∃ t ∈ Finset.Icc 1 T, normD (∇ f (θ t)) = bestGradNorm f normD θ T := by
  unfold bestGradNorm
  split_ifs
  exact Finset.mem_image.mp (Finset.min'_mem _ _)

/-- Greatest-lower-bound characterization of `bestGradNorm f normD θ T` for `1 ≤ T`. -/
theorem le_bestGradNorm_iff (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) {c : ℝ} {T : ℕ} (hT : 1 ≤ T) :
    c ≤ bestGradNorm f normD θ T ↔
      ∀ t ∈ Finset.Icc 1 T, c ≤ normD (∇ f (θ t)) := by
  refine ⟨fun hc t ht ↦ hc.trans (bestGradNorm_le_of_mem f normD θ
    (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2), fun h ↦ ?_⟩
  obtain ⟨t, ht, heq⟩ := exists_mem_Icc_eq_bestGradNorm f normD θ hT
  exact (h t ht).trans_eq heq

/-- Nonnegativity of `bestGradNorm f normD θ T` for all `T : ℕ`. -/
theorem bestGradNorm_nonneg (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    0 ≤ bestGradNorm f normD θ T := by
  by_cases hT : 1 ≤ T
  · exact (le_bestGradNorm_iff f normD θ hT).mpr fun t _ ↦ apply_nonneg normD _
  · have h0 : T = 0 := by omega
    rw [h0, bestGradNorm_zero]

/-- `T ↦ bestGradNorm f normD θ T` is nonincreasing on `{T | 1 ≤ T}`. -/
theorem antitoneOn_bestGradNorm (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) :
    AntitoneOn (bestGradNorm f normD θ) (Set.Ici 1) := by
  intro T₁ hT₁ T₂ _ hle
  exact (le_bestGradNorm_iff f normD θ hT₁).mpr fun t ht ↦
    bestGradNorm_le_of_mem f normD θ (Finset.mem_Icc.mp ht).1
      ((Finset.mem_Icc.mp ht).2.trans hle)

private lemma exists_pos_seminorm_le_mul_vectorNorm
    (norm₁ : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    {norm₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} (hN₂ : IsVectorNorm norm₂) :
    ∃ K > 0, ∀ v : EuclideanSpace ℝ (Fin d), norm₁ v ≤ K * norm₂ v := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_pos_seminorm_le_mul_norm norm₁
  obtain ⟨c₂, hc₂_pos, hc₂⟩ := hN₂.exists_pos_mul_norm_le
  refine ⟨C₁ / c₂, div_pos hC₁_pos hc₂_pos, fun v ↦ ?_⟩
  calc norm₁ v
      ≤ C₁ * ‖v‖ := hC₁ v
    _ = (C₁ / c₂) * (c₂ * ‖v‖) := by field_simp [hc₂_pos.ne']
    _ ≤ (C₁ / c₂) * norm₂ v :=
        mul_le_mul_of_nonneg_left (hc₂ v) (div_pos hC₁_pos hc₂_pos).le

private lemma bestGradNorm_le_mul_of_le (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (norm₁ norm₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) {K : ℝ}
    (hle : ∀ v, norm₁ v ≤ K * norm₂ v) (T : ℕ) :
    bestGradNorm f norm₁ θ T ≤ K * bestGradNorm f norm₂ θ T := by
  by_cases hT : 1 ≤ T
  · obtain ⟨t, ht, heq⟩ := exists_mem_Icc_eq_bestGradNorm f norm₂ θ hT
    calc bestGradNorm f norm₁ θ T
        ≤ norm₁ (∇ f (θ t)) :=
          bestGradNorm_le_of_mem f norm₁ θ (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2
      _ ≤ K * norm₂ (∇ f (θ t)) := hle _
      _ = K * bestGradNorm f norm₂ θ T := by rw [heq]
  · have h0 : T = 0 := by omega
    simp [h0]

/-- Equivalence of vector norms on `EuclideanSpace ℝ (Fin d)` transfers to asymptotic `=Θ[atTop]`
equivalence of `bestGradNorm`. -/
theorem bestGradNorm_isTheta_of_isVectorNorm (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {norm₁ norm₂ : Seminorm ℝ (EuclideanSpace ℝ (Fin d))}
    (hN₁ : IsVectorNorm norm₁) (hN₂ : IsVectorNorm norm₂)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) :
    (fun T : ℕ ↦ bestGradNorm f norm₁ θ T) =Θ[atTop]
      (fun T : ℕ ↦ bestGradNorm f norm₂ θ T) := by
  obtain ⟨K₁, _, hK₁⟩ := exists_pos_seminorm_le_mul_vectorNorm norm₁ hN₂
  obtain ⟨K₂, _, hK₂⟩ := exists_pos_seminorm_le_mul_vectorNorm norm₂ hN₁
  refine ⟨IsBigO.of_bound K₁ (Eventually.of_forall fun T ↦ ?_),
    IsBigO.of_bound K₂ (Eventually.of_forall fun T ↦ ?_)⟩
  · rw [Real.norm_of_nonneg (bestGradNorm_nonneg f norm₁ θ T),
      Real.norm_of_nonneg (bestGradNorm_nonneg f norm₂ θ T)]
    exact bestGradNorm_le_mul_of_le f norm₁ norm₂ θ hK₁ T
  · rw [Real.norm_of_nonneg (bestGradNorm_nonneg f norm₂ θ T),
      Real.norm_of_nonneg (bestGradNorm_nonneg f norm₁ θ T)]
    exact bestGradNorm_le_mul_of_le f norm₂ norm₁ θ hK₂ T

end BestGradNorm

/-! ### Section 2: Weighted gradient-norm summability and best-iterate convergence rates -/

section SmoothConvergence

variable {d : ℕ} [NeZero d] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {D : Measure (EuclideanSpace ℝ (Fin d))}
  {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {L μD : ℝ}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ₁ : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ}
  {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {hs : ∀ t ≥ 1, Measurable (s t)}
  {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

private lemma sum_range_sub_succ (E : ℕ → ℝ) (N : ℕ) :
    ∑ t ∈ Finset.range N, (E t - E (t + 1)) = E 0 - E N := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- Explicit partial-sum upper bound on the step-size-weighted expected gradient norms for an STP
trajectory on a lower-bounded `L`-smooth objective under square-summable nonnegative step sizes. -/
theorem sum_range_stepSize_mul_integral_gradNorm_le
    (hbdd : BddBelow (Set.range f)) (hf : IsLSmooth L f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    (hα_nonneg : ∀ t ≥ 1, 0 ≤ α t) (hα_sq : Summable (fun t : ℕ ↦ (α (t + 1)) ^ 2))
    (N : ℕ) :
    ∑ t ∈ Finset.range N, α (t + 1) * ∫ ω, normD (∇ f (θ (t + 1) ω)) ∂P ≤
      ((f θ₁ - ⨅ x, f x) + L / 2 * ∑' t : ℕ, (α (t + 1)) ^ 2) / μD := by
  have : IsProbabilityMeasure P := (isIIDSample_iff.mp hS).1
  have hμD : 0 < μD := hD.pos
  have hL : 0 ≤ L := hf.nonneg
  let E : ℕ → ℝ := fun k ↦ ∫ ω, f (θ (k + 1) ω) ∂P
  have hstep : ∀ t : ℕ,
      μD * (α (t + 1) * ∫ ω, normD (∇ f (θ (t + 1) ω)) ∂P) ≤
        (E t - E (t + 1)) + L / 2 * (α (t + 1)) ^ 2 := fun t ↦ by
    have ht1 : 1 ≤ t + 1 := Nat.le_add_left 1 t
    have hdec := integral_stp_succ_le hbdd hf hD hB hS hθ ht1 (hα_nonneg (t + 1) ht1)
    dsimp only [E]
    linarith
  have hsum_step : μD * ∑ t ∈ Finset.range N, α (t + 1) * ∫ ω, normD (∇ f (θ (t + 1) ω)) ∂P ≤
      (E 0 - E N) + L / 2 * ∑ t ∈ Finset.range N, (α (t + 1)) ^ 2 := by
    calc μD * ∑ t ∈ Finset.range N, α (t + 1) * ∫ ω, normD (∇ f (θ (t + 1) ω)) ∂P
        = ∑ t ∈ Finset.range N, μD * (α (t + 1) * ∫ ω, normD (∇ f (θ (t + 1) ω)) ∂P) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ t ∈ Finset.range N, ((E t - E (t + 1)) + L / 2 * (α (t + 1)) ^ 2) :=
          Finset.sum_le_sum fun t _ ↦ hstep t
      _ = (∑ t ∈ Finset.range N, (E t - E (t + 1))) +
            L / 2 * ∑ t ∈ Finset.range N, (α (t + 1)) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (E 0 - E N) + L / 2 * ∑ t ∈ Finset.range N, (α (t + 1)) ^ 2 := by
          rw [sum_range_sub_succ]
  have hE0 : E 0 = f θ₁ := by
    dsimp only [E]
    have hinit : (fun ω ↦ f (θ 1 ω)) = fun _ ↦ f θ₁ := funext fun ω ↦ congrArg f (hθ.init_eq ω)
    rw [hinit]
    simp
  have hEN : ⨅ x, f x ≤ E N := by
    have hle : (fun _ : Ω ↦ ⨅ x, f x) ≤ fun ω ↦ f (θ (N + 1) ω) :=
      fun ω ↦ ciInf_le hbdd (θ (N + 1) ω)
    have hint := integral_mono (μ := P) (integrable_const (⨅ x, f x))
      (hθ.integrable_apply hf.continuous hbdd (Nat.le_add_left 1 N)) hle
    simpa [E] using hint
  have hsq_le : L / 2 * ∑ t ∈ Finset.range N, (α (t + 1)) ^ 2 ≤
      L / 2 * ∑' t : ℕ, (α (t + 1)) ^ 2 :=
    mul_le_mul_of_nonneg_left (hα_sq.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _)
      (by positivity)
  rw [le_div_iff₀ hμD, mul_comm]
  linarith

/-- Under `IsLSmooth`, `IsSearchDistribution`, `IsUnitBallSupported`, and square-summable
nonnegative step sizes, `∑_{t=1}^∞ α_t E[‖∇ f (θ^t)‖_D] < ∞`. -/
theorem summable_stepSize_mul_integral_gradNorm
    (hbdd : BddBelow (Set.range f)) (hf : IsLSmooth L f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    (hα_nonneg : ∀ t ≥ 1, 0 ≤ α t) (hα_sq : Summable (fun t : ℕ ↦ (α (t + 1)) ^ 2)) :
    Summable (fun t : ℕ ↦ α (t + 1) * ∫ ω, normD (∇ f (θ (t + 1) ω)) ∂P) :=
  summable_of_sum_range_le
    (fun t ↦ mul_nonneg (hα_nonneg (t + 1) (Nat.le_add_left 1 t))
      (integral_nonneg fun ω ↦ apply_nonneg normD (∇ f (θ (t + 1) ω))))
    (sum_range_stepSize_mul_integral_gradNorm_le hbdd hf hD hB hS hθ hα_nonneg hα_sq)

/-- Explicit series upper bound on `∑' t, α (t + 1) * ∫ ω, normD (∇ f (θ (t + 1) ω)) ∂P`. -/
theorem tsum_stepSize_mul_integral_gradNorm_le
    (hbdd : BddBelow (Set.range f)) (hf : IsLSmooth L f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    (hα_nonneg : ∀ t ≥ 1, 0 ≤ α t) (hα_sq : Summable (fun t : ℕ ↦ (α (t + 1)) ^ 2)) :
    (∑' t : ℕ, α (t + 1) * ∫ ω, normD (∇ f (θ (t + 1) ω)) ∂P) ≤
      ((f θ₁ - ⨅ x, f x) + L / 2 * ∑' t : ℕ, (α (t + 1)) ^ 2) / μD :=
  (summable_stepSize_mul_integral_gradNorm hbdd hf hD hB hS hθ hα_nonneg
      hα_sq).tsum_le_of_sum_range_le
    (sum_range_stepSize_mul_integral_gradNorm_le hbdd hf hD hB hS hθ hα_nonneg hα_sq)

/-- Under `IsLSmooth`, `IsSearchDistribution`, `IsUnitBallSupported`, and square-summable
nonnegative step sizes, `∑_{t=1}^∞ α_t ‖∇ f (θ^t)‖_D < ∞` almost surely. -/
theorem ae_summable_stepSize_mul_gradNorm
    (hbdd : BddBelow (Set.range f)) (hf : IsLSmooth L f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    (hα_nonneg : ∀ t ≥ 1, 0 ≤ α t) (hα_sq : Summable (fun t : ℕ ↦ (α (t + 1)) ^ 2)) :
    ∀ᵐ ω ∂P, Summable (fun t : ℕ ↦ α (t + 1) * normD (∇ f (θ (t + 1) ω))) := by
  refine MeasureTheory.ae_summable_of_nonneg_of_summable_integral
    (fun t ↦ (hθ.integrable_seminorm_grad hf hS hB normD
      (Nat.le_add_left 1 t)).const_mul (α (t + 1)))
    (fun t ↦ Eventually.of_forall fun ω ↦
      mul_nonneg (hα_nonneg (t + 1) (Nat.le_add_left 1 t)) (apply_nonneg normD _)) ?_
  refine (summable_stepSize_mul_integral_gradNorm hbdd hf hD hB hS hθ hα_nonneg hα_sq).congr
    fun t ↦ ?_
  rw [integral_const_mul]

/-- Combined expectation and almost-sure summability of `t ↦ α_t ‖∇ f (θ^t)‖_D` under
square-summable nonnegative step sizes. -/
theorem summable_and_ae_summable_stepSize_mul_gradNorm
    (hbdd : BddBelow (Set.range f)) (hf : IsLSmooth L f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    (hα_nonneg : ∀ t ≥ 1, 0 ≤ α t) (hα_sq : Summable (fun t : ℕ ↦ (α (t + 1)) ^ 2)) :
    Summable (fun t : ℕ ↦ α (t + 1) * ∫ ω, normD (∇ f (θ (t + 1) ω)) ∂P) ∧
      (∀ᵐ ω ∂P, Summable (fun t : ℕ ↦ α (t + 1) * normD (∇ f (θ (t + 1) ω)))) :=
  ⟨summable_stepSize_mul_integral_gradNorm hbdd hf hD hB hS hθ hα_nonneg hα_sq,
    ae_summable_stepSize_mul_gradNorm hbdd hf hD hB hS hθ hα_nonneg hα_sq⟩

omit [NeZero d] in
private lemma tendsto_bestGradNorm_zero_of_summable
    (θω : ℕ → EuclideanSpace ℝ (Fin d))
    (hα_nonneg : ∀ t ≥ 1, 0 ≤ α t) (hα_div : ¬ Summable (fun t : ℕ ↦ α (t + 1)))
    (hsum : Summable (fun t : ℕ ↦ α (t + 1) * normD (∇ f (θω (t + 1))))) :
    Tendsto (bestGradNorm f normD θω) atTop (𝓝 0) := by
  have hS_atTop : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, α t) atTop atTop :=
    (not_summable_add_one_iff_tendsto_sum_Icc_atTop hα_nonneg).mp hα_div
  let M : ℝ := ∑' k : ℕ, α (k + 1) * normD (∇ f (θω (k + 1)))
  have hdiv_zero : Tendsto (fun T : ℕ ↦ M * (∑ t ∈ Finset.Icc 1 T, α t)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hS_atTop).const_mul M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv_zero
    (Eventually.of_forall (bestGradNorm_nonneg f normD θω)) ?_
  filter_upwards [eventually_ge_atTop 1, hS_atTop.eventually_gt_atTop 0] with T hT hS_pos
  have hprod : bestGradNorm f normD θω T * ∑ t ∈ Finset.Icc 1 T, α t ≤ M := by
    have hsum_eq : ∑ t ∈ Finset.Icc 1 T, α t * normD (∇ f (θω t)) =
        ∑ k ∈ Finset.range T, α (k + 1) * normD (∇ f (θω (k + 1))) := by
      refine Finset.sum_bij (fun t _ ↦ t - 1)
        (fun t ht ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at ht ⊢; omega)
        (fun t₁ ht₁ t₂ ht₂ h ↦ by simp only [Finset.mem_Icc] at ht₁ ht₂; omega)
        (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩, by omega⟩)
        fun t ht ↦ ?_
      have ht1 := (Finset.mem_Icc.mp ht).1
      rw [Nat.sub_add_cancel ht1]
    calc bestGradNorm f normD θω T * ∑ t ∈ Finset.Icc 1 T, α t
        = ∑ t ∈ Finset.Icc 1 T, α t * bestGradNorm f normD θω T := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ ∑ t ∈ Finset.Icc 1 T, α t * normD (∇ f (θω t)) :=
          Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left
            (bestGradNorm_le_of_mem f normD θω (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2)
            (hα_nonneg t (Finset.mem_Icc.mp ht).1)
      _ = ∑ k ∈ Finset.range T, α (k + 1) * normD (∇ f (θω (k + 1))) := hsum_eq
      _ ≤ M := hsum.sum_le_tsum (Finset.range T) fun k _ ↦
          mul_nonneg (hα_nonneg (k + 1) (Nat.le_add_left 1 k)) (apply_nonneg normD _)
  exact (le_div_iff₀ hS_pos).mpr hprod |>.trans_eq (div_eq_mul_inv M _)

/-- Almost-sure convergence to zero of the best gradient iterate `bestGradNorm f normD (θ · ω) T`
when `∑_{t=1}^∞ α_t^2 < ∞` and `∑_{t=1}^∞ α_t = ∞`. -/
theorem ae_tendsto_bestGradNorm_zero
    (hbdd : BddBelow (Set.range f)) (hf : IsLSmooth L f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    (hα_nonneg : ∀ t ≥ 1, 0 ≤ α t) (hα_sq : Summable (fun t : ℕ ↦ (α (t + 1)) ^ 2))
    (hα_div : ¬ Summable (fun t : ℕ ↦ α (t + 1))) :
    ∀ᵐ ω ∂P, Tendsto (fun T : ℕ ↦ bestGradNorm f normD (fun t ↦ θ t ω) T) atTop (𝓝 0) := by
  filter_upwards [ae_summable_stepSize_mul_gradNorm hbdd hf hD hB hS hθ hα_nonneg hα_sq]
    with ω hsum
  exact tendsto_bestGradNorm_zero_of_summable (fun t ↦ θ t ω) hα_nonneg hα_div hsum

/-- Almost-sure best-iterate convergence rate
`min_{1 ≤ t ≤ T} ‖∇ f (θ^t)‖_D = o(1 / ∑_{t=1}^T α_t)` under square-summable non-summable
nonnegative step sizes. -/
theorem ae_bestGradNorm_isLittleO_inv_sum
    (hbdd : BddBelow (Set.range f)) (hf : IsLSmooth L f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    (hα_nonneg : ∀ t ≥ 1, 0 ≤ α t) (hα_sq : Summable (fun t : ℕ ↦ (α (t + 1)) ^ 2))
    (hα_div : ¬ Summable (fun t : ℕ ↦ α (t + 1))) :
    ∀ᵐ ω ∂P, (fun T : ℕ ↦ bestGradNorm f normD (fun t ↦ θ t ω) T) =o[atTop]
      (fun T : ℕ ↦ 1 / ∑ t ∈ Finset.Icc 1 T, α t) := by
  have hS_atTop : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Icc 1 T, α t) atTop atTop :=
    (not_summable_add_one_iff_tendsto_sum_Icc_atTop hα_nonneg).mp hα_div
  have hα_ne : ∀ᶠ T in atTop, ∑ t ∈ Finset.Icc 1 T, α t ≠ 0 := by
    filter_upwards [hS_atTop.eventually_gt_atTop 0] with T hT using hT.ne'
  filter_upwards [ae_summable_stepSize_mul_gradNorm hbdd hf hD hB hS hθ hα_nonneg hα_sq]
    with ω hsum
  let θω : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ θ t ω
  have hsum_best : Summable (fun t : ℕ ↦ α (t + 1) * bestGradNorm f normD θω (t + 1)) :=
    Summable.of_nonneg_of_le
      (fun t ↦ mul_nonneg (hα_nonneg (t + 1) (Nat.le_add_left 1 t))
        (bestGradNorm_nonneg f normD θω (t + 1)))
      (fun t ↦ mul_le_mul_of_nonneg_left
        (bestGradNorm_le_of_mem f normD θω (Nat.le_add_left 1 t) le_rfl)
        (hα_nonneg (t + 1) (Nat.le_add_left 1 t)))
      hsum
  exact isLittleO_inv_sum_Icc_of_summable
    (fun t _ ↦ bestGradNorm_nonneg f normD θω t)
    (antitoneOn_bestGradNorm f normD θω)
    (tendsto_bestGradNorm_zero_of_summable θω hα_nonneg hα_div hsum)
    hsum_best hα_ne

/-- Polynomial-schedule specialization of the almost-sure best-iterate convergence rate: for
`α_t = α₀ / t ^ (1 / 2 + ε)` with `0 < α₀` and `ε ∈ (0, 1 / 2)`, almost surely
`min_{1 ≤ t ≤ T} ‖∇ f (θ^t)‖_D = o(1 / T ^ (1 / 2 - ε))`. -/
theorem ae_bestGradNorm_isLittleO_rpow
    (hbdd : BddBelow (Set.range f)) (hf : IsLSmooth L f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    {α₀ ε : ℝ} (hα₀ : 0 < α₀) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα : ∀ t ≥ 1, α t = α₀ / (t : ℝ) ^ (1 / 2 + ε)) :
    ∀ᵐ ω ∂P, (fun T : ℕ ↦ bestGradNorm f normD (fun t ↦ θ t ω) T) =o[atTop]
      (fun T : ℕ ↦ 1 / (T : ℝ) ^ (1 / 2 - ε)) := by
  have hα_nonneg : ∀ t ≥ 1, 0 ≤ α t := fun t ht ↦ by
    rw [hα t ht]
    exact div_nonneg hα₀.le (Real.rpow_nonneg (Nat.cast_nonneg t) _)
  have hα_sq : Summable (fun t : ℕ ↦ (α (t + 1)) ^ 2) :=
    (summable_sq_div_rpow_half_add α₀ hε).congr fun t ↦ by
      rw [hα (t + 1) (Nat.le_add_left 1 t)]
  have hα_div : ¬ Summable (fun t : ℕ ↦ α (t + 1)) := fun hsum ↦
    not_summable_div_rpow_half_add hα₀ hε
      (hsum.congr fun t ↦ hα (t + 1) (Nat.le_add_left 1 t))
  filter_upwards [ae_bestGradNorm_isLittleO_inv_sum hbdd hf hD hB hS hθ hα_nonneg hα_sq hα_div]
    with ω hω
  exact isLittleO_rpow_of_isLittleO_inv_sum_Icc hα₀ hε hα hω

/-- Norm-equivalence transfer of the general almost-sure best-iterate rate `o(1 / ∑_{t=1}^T α_t)`
to any vector norm `normArb` on `EuclideanSpace ℝ (Fin d)`. -/
theorem ae_bestGradNorm_any_norm_isLittleO_inv_sum
    (hbdd : BddBelow (Set.range f)) (hf : IsLSmooth L f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    {normArb : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} (hN : IsVectorNorm normArb)
    (hα_nonneg : ∀ t ≥ 1, 0 ≤ α t) (hα_sq : Summable (fun t : ℕ ↦ (α (t + 1)) ^ 2))
    (hα_div : ¬ Summable (fun t : ℕ ↦ α (t + 1))) :
    ∀ᵐ ω ∂P, (fun T : ℕ ↦ bestGradNorm f normArb (fun t ↦ θ t ω) T) =o[atTop]
      (fun T : ℕ ↦ 1 / ∑ t ∈ Finset.Icc 1 T, α t) := by
  filter_upwards [ae_bestGradNorm_isLittleO_inv_sum hbdd hf hD hB hS hθ hα_nonneg hα_sq hα_div]
    with ω hω
  exact (bestGradNorm_isTheta_of_isVectorNorm f hN hD.isVectorNorm
    (fun t ↦ θ t ω)).isBigO.trans_isLittleO hω

/-- For any vector norm `normArb` on `EuclideanSpace ℝ (Fin d)` and polynomial step sizes
`α_t = α₀ / t ^ (1 / 2 + ε)` (`0 < α₀`, `ε ∈ (0, 1 / 2)`), almost surely
`min_{1 ≤ t ≤ T} normArb (∇ f (θ^t)) = o(1 / T ^ (1 / 2 - ε))`. -/
theorem ae_bestGradNorm_any_norm_isLittleO_rpow
    (hbdd : BddBelow (Set.range f)) (hf : IsLSmooth L f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    {normArb : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} (hN : IsVectorNorm normArb)
    {α₀ ε : ℝ} (hα₀ : 0 < α₀) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα : ∀ t ≥ 1, α t = α₀ / (t : ℝ) ^ (1 / 2 + ε)) :
    ∀ᵐ ω ∂P, (fun T : ℕ ↦ bestGradNorm f normArb (fun t ↦ θ t ω) T) =o[atTop]
      (fun T : ℕ ↦ 1 / (T : ℝ) ^ (1 / 2 - ε)) := by
  filter_upwards [ae_bestGradNorm_isLittleO_rpow hbdd hf hD hB hS hθ hα₀ hε hα] with ω hω
  exact (bestGradNorm_isTheta_of_isVectorNorm f hN hD.isVectorNorm
    (fun t ↦ θ t ω)).isBigO.trans_isLittleO hω

/-- Euclidean-norm specialization of the almost-sure best-iterate rate: for
`α_t = α₀ / t ^ (1 / 2 + ε)` (`0 < α₀`, `ε ∈ (0, 1 / 2)`), almost surely
`bestGradNorm f (normSeminorm ℝ _) (θ · ω) =o[atTop] (fun T ↦ 1 / T ^ (1 / 2 - ε))`. -/
theorem ae_bestGradNorm_normSeminorm_isLittleO_rpow
    (hbdd : BddBelow (Set.range f)) (hf : IsLSmooth L f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    {α₀ ε : ℝ} (hα₀ : 0 < α₀) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα : ∀ t ≥ 1, α t = α₀ / (t : ℝ) ^ (1 / 2 + ε)) :
    ∀ᵐ ω ∂P,
      (fun T : ℕ ↦ bestGradNorm f (normSeminorm ℝ (EuclideanSpace ℝ (Fin d)))
        (fun t ↦ θ t ω) T) =o[atTop]
        (fun T : ℕ ↦ 1 / (T : ℝ) ^ (1 / 2 - ε)) :=
  ae_bestGradNorm_any_norm_isLittleO_rpow hbdd hf hD hB hS hθ (isVectorNorm_normSeminorm d)
    hα₀ hε hα

/-! ### Section 3: Final-iterate gradient convergence almost surely and in expectation -/

omit [NeZero d] in
private lemma ae_norm_dir_le_one (hS : IsIIDSample P D s) (hB : IsUnitBallSupported D)
    {t : ℕ} (ht : 1 ≤ t) : ∀ᵐ ω ∂P, ‖s t ω‖ ≤ 1 := by
  obtain ⟨_, _, hs_meas, _, hs_law⟩ := isIIDSample_iff.mp hS
  have hB' : ∀ᵐ u ∂D, ‖u‖ ≤ 1 := isUnitBallSupported_iff.mp hB
  have hm : MeasurableSet {u : EuclideanSpace ℝ (Fin d) | ‖u‖ ≤ 1} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  rw [ae_iff] at hB' ⊢
  change P ((s t) ⁻¹' {u : EuclideanSpace ℝ (Fin d) | ‖u‖ ≤ 1}ᶜ) = 0
  rw [← Measure.map_apply (hs_meas t ht) hm.compl, (hs_law t ht).map_eq]
  exact hB'

private lemma ae_abs_sub_gradNorm_le (hf : IsLSmooth L f) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    {C : ℝ} (hC_pos : 0 < C) (hC : ∀ v, normD v ≤ C * ‖v‖)
    {t : ℕ} (ht : 1 ≤ t) (hαt : 0 ≤ α t) :
    ∀ᵐ ω ∂P, |normD (∇ f (θ (t + 1) ω)) - normD (∇ f (θ t ω))| ≤ (C * L) * α t := by
  have hL : 0 ≤ L := hf.nonneg
  filter_upwards [ae_norm_dir_le_one hS hB ht] with ω hω
  calc |normD (∇ f (θ (t + 1) ω)) - normD (∇ f (θ t ω))|
      = ‖normD (∇ f (θ (t + 1) ω)) - normD (∇ f (θ t ω))‖ := (Real.norm_eq_abs _).symm
    _ ≤ normD (∇ f (θ (t + 1) ω) - ∇ f (θ t ω)) := normD.norm_sub_map_le_sub _ _
    _ ≤ C * ‖∇ f (θ (t + 1) ω) - ∇ f (θ t ω)‖ := hC _
    _ ≤ C * (L * ‖θ (t + 1) ω - θ t ω‖) :=
        mul_le_mul_of_nonneg_left (hf.lipschitz_grad _ _) hC_pos.le
    _ ≤ C * (L * (|α t| * ‖s t ω‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hθ.norm_sub_succ_le ht ω) hL) hC_pos.le
    _ = (C * L) * α t * ‖s t ω‖ := by rw [abs_of_nonneg hαt]; ring
    _ ≤ (C * L) * α t := mul_le_of_le_one_right (by positivity) hω

/-- Almost-sure convergence to zero of the final-iterate gradient norm `‖∇ f (θ^T)‖_D` under
`IsLSmooth`, `IsSearchDistribution`, `IsUnitBallSupported`, and square-summable non-summable
nonnegative step sizes. -/
theorem ae_tendsto_gradNorm_zero
    (hbdd : BddBelow (Set.range f)) (hf : IsLSmooth L f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    (hα_nonneg : ∀ t ≥ 1, 0 ≤ α t) (hα_sq : Summable (fun t : ℕ ↦ (α (t + 1)) ^ 2))
    (hα_div : ¬ Summable (fun t : ℕ ↦ α (t + 1))) :
    ∀ᵐ ω ∂P, Tendsto (fun T : ℕ ↦ normD (∇ f (θ T ω))) atTop (𝓝 0) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_pos_seminorm_le_mul_norm normD
  have hae_lip : ∀ᵐ ω ∂P, ∀ t : ℕ, 1 ≤ t →
      |normD (∇ f (θ (t + 1) ω)) - normD (∇ f (θ t ω))| ≤ (C * L) * α t :=
    ae_all_iff.mpr fun t ↦ by
      by_cases ht : 1 ≤ t
      · filter_upwards [ae_abs_sub_gradNorm_le hf hB hS hθ hC_pos hC ht (hα_nonneg t ht)]
          with ω hω _
        exact hω
      · exact Eventually.of_forall fun _ h_absurd ↦ (ht h_absurd).elim
  filter_upwards [ae_summable_stepSize_mul_gradNorm hbdd hf hD hB hS hθ hα_nonneg hα_sq,
    hae_lip] with ω hsum hlip
  exact tendsto_zero_of_summable_mul_of_not_summable_of_abs_sub_le
    hα_nonneg (fun _ _ ↦ apply_nonneg normD _) hsum hα_div
    ⟨C * L, mul_nonneg hC_pos.le hf.nonneg, hlip⟩

/-- Almost-sure convergence to zero of the final-iterate gradient norm `normArb (∇ f (θ^T))` in
any vector norm `normArb` on `EuclideanSpace ℝ (Fin d)`. -/
theorem ae_tendsto_any_norm_grad_zero
    (hbdd : BddBelow (Set.range f)) (hf : IsLSmooth L f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    {normArb : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} (hN : IsVectorNorm normArb)
    (hα_nonneg : ∀ t ≥ 1, 0 ≤ α t) (hα_sq : Summable (fun t : ℕ ↦ (α (t + 1)) ^ 2))
    (hα_div : ¬ Summable (fun t : ℕ ↦ α (t + 1))) :
    ∀ᵐ ω ∂P, Tendsto (fun T : ℕ ↦ normArb (∇ f (θ T ω))) atTop (𝓝 0) := by
  obtain ⟨K, hK_pos, hK⟩ := exists_pos_seminorm_le_mul_vectorNorm normArb hD.isVectorNorm
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_seminorm_le_mul_vectorNorm normD hN
  filter_upwards [ae_tendsto_gradNorm_zero hbdd hf hD hB hS hθ hα_nonneg hα_sq hα_div] with ω hω
  have h_iff : Tendsto (fun T : ℕ ↦ normArb (∇ f (θ T ω))) atTop (𝓝 0) ↔
      Tendsto (fun T : ℕ ↦ normD (∇ f (θ T ω))) atTop (𝓝 0) :=
    ⟨fun h ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h.const_mul c) (fun _ ↦ apply_nonneg normD _) (fun T ↦ hc _),
     fun h ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h.const_mul K) (fun _ ↦ apply_nonneg normArb _) (fun T ↦ hK _)⟩
  exact h_iff.mpr hω

/-- Almost-sure convergence to zero of the Euclidean gradient norm `‖∇ f (θ^T)‖`. -/
theorem ae_tendsto_norm_grad_zero
    (hbdd : BddBelow (Set.range f)) (hf : IsLSmooth L f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    (hα_nonneg : ∀ t ≥ 1, 0 ≤ α t) (hα_sq : Summable (fun t : ℕ ↦ (α (t + 1)) ^ 2))
    (hα_div : ¬ Summable (fun t : ℕ ↦ α (t + 1))) :
    ∀ᵐ ω ∂P, Tendsto (fun T : ℕ ↦ ‖∇ f (θ T ω)‖) atTop (𝓝 0) := by
  simpa only [coe_normSeminorm] using
    ae_tendsto_any_norm_grad_zero hbdd hf hD hB hS hθ (isVectorNorm_normSeminorm d)
      hα_nonneg hα_sq hα_div

/-- Convergence in expectation `E[‖∇ f (θ^T)‖_D] → 0` of the final-iterate gradient norm under
`IsLSmooth`, `IsSearchDistribution`, `IsUnitBallSupported`, and square-summable non-summable
nonnegative step sizes. -/
theorem tendsto_integral_gradNorm_zero
    (hbdd : BddBelow (Set.range f)) (hf : IsLSmooth L f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    (hα_nonneg : ∀ t ≥ 1, 0 ≤ α t) (hα_sq : Summable (fun t : ℕ ↦ (α (t + 1)) ^ 2))
    (hα_div : ¬ Summable (fun t : ℕ ↦ α (t + 1))) :
    Tendsto (fun T : ℕ ↦ ∫ ω, normD (∇ f (θ T ω)) ∂P) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := (isIIDSample_iff.mp hS).1
  obtain ⟨C, hC_pos, hC⟩ := exists_pos_seminorm_le_mul_norm normD
  refine tendsto_zero_of_summable_mul_of_not_summable_of_abs_sub_le
    hα_nonneg (fun t _ ↦ integral_nonneg fun ω ↦ apply_nonneg normD (∇ f (θ t ω)))
    (summable_stepSize_mul_integral_gradNorm hbdd hf hD hB hS hθ hα_nonneg hα_sq) hα_div
    ⟨C * L, mul_nonneg hC_pos.le hf.nonneg, fun t ht ↦ ?_⟩
  have hi_succ : Integrable (fun ω ↦ normD (∇ f (θ (t + 1) ω))) P :=
    hθ.integrable_seminorm_grad hf hS hB normD (by omega)
  have hi_curr : Integrable (fun ω ↦ normD (∇ f (θ t ω))) P :=
    hθ.integrable_seminorm_grad hf hS hB normD ht
  calc |∫ ω, normD (∇ f (θ (t + 1) ω)) ∂P - ∫ ω, normD (∇ f (θ t ω)) ∂P|
      = |∫ ω, (normD (∇ f (θ (t + 1) ω)) - normD (∇ f (θ t ω))) ∂P| := by
        rw [integral_sub hi_succ hi_curr]
    _ ≤ ∫ ω, |normD (∇ f (θ (t + 1) ω)) - normD (∇ f (θ t ω))| ∂P := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun ω ↦ normD (∇ f (θ (t + 1) ω)) - normD (∇ f (θ t ω)))
    _ ≤ ∫ _, (C * L) * α t ∂P :=
        integral_mono_ae (hi_succ.sub hi_curr).abs (integrable_const _)
          (ae_abs_sub_gradNorm_le hf hB hS hθ hC_pos hC ht (hα_nonneg t ht))
    _ = (C * L) * α t := by simp

/-- Convergence in expectation `E[normArb (∇ f (θ^T))] → 0` for any vector norm `normArb` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem tendsto_integral_any_norm_grad_zero
    (hbdd : BddBelow (Set.range f)) (hf : IsLSmooth L f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    {normArb : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} (hN : IsVectorNorm normArb)
    (hα_nonneg : ∀ t ≥ 1, 0 ≤ α t) (hα_sq : Summable (fun t : ℕ ↦ (α (t + 1)) ^ 2))
    (hα_div : ¬ Summable (fun t : ℕ ↦ α (t + 1))) :
    Tendsto (fun T : ℕ ↦ ∫ ω, normArb (∇ f (θ T ω)) ∂P) atTop (𝓝 0) := by
  obtain ⟨K, _, hK⟩ := exists_pos_seminorm_le_mul_vectorNorm normArb hD.isVectorNorm
  obtain ⟨c, _, hc⟩ := exists_pos_seminorm_le_mul_vectorNorm normD hN
  have hD_lim := tendsto_integral_gradNorm_zero hbdd hf hD hB hS hθ hα_nonneg hα_sq hα_div
  have h_iff : Tendsto (fun T : ℕ ↦ ∫ ω, normArb (∇ f (θ T ω)) ∂P) atTop (𝓝 0) ↔
      Tendsto (fun T : ℕ ↦ ∫ ω, normD (∇ f (θ T ω)) ∂P) atTop (𝓝 0) := by
    refine ⟨fun h ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using h.const_mul c)
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ apply_nonneg normD _) ?_,
      fun h ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using h.const_mul K)
        (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ apply_nonneg normArb _) ?_⟩
    · filter_upwards [eventually_ge_atTop 1] with T hT
      rw [← integral_const_mul]
      exact integral_mono (hθ.integrable_seminorm_grad hf hS hB normD hT)
        ((hθ.integrable_seminorm_grad hf hS hB normArb hT).const_mul c) fun ω ↦ hc _
    · filter_upwards [eventually_ge_atTop 1] with T hT
      rw [← integral_const_mul]
      exact integral_mono (hθ.integrable_seminorm_grad hf hS hB normArb hT)
        ((hθ.integrable_seminorm_grad hf hS hB normD hT).const_mul K) fun ω ↦ hK _
  exact h_iff.mpr hD_lim

/-- Convergence in expectation `E[‖∇ f (θ^T)‖] → 0` of the Euclidean gradient norm. -/
theorem tendsto_integral_norm_grad_zero
    (hbdd : BddBelow (Set.range f)) (hf : IsLSmooth L f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    (hα_nonneg : ∀ t ≥ 1, 0 ≤ α t) (hα_sq : Summable (fun t : ℕ ↦ (α (t + 1)) ^ 2))
    (hα_div : ¬ Summable (fun t : ℕ ↦ α (t + 1))) :
    Tendsto (fun T : ℕ ↦ ∫ ω, ‖∇ f (θ T ω)‖ ∂P) atTop (𝓝 0) := by
  simpa only [coe_normSeminorm] using
    tendsto_integral_any_norm_grad_zero hbdd hf hD hB hS hθ (isVectorNorm_normSeminorm d)
      hα_nonneg hα_sq hα_div

/-- Polynomial step-size schedule `α_t = α₀ / t ^ (1 / 2 + ε)` (`0 < α₀`, `ε ∈ (0, 1 / 2)`)
satisfies both step-size summability hypotheses and ensures both almost-sure and expectation
convergence to zero of the final-iterate gradient norm `‖∇ f (θ^T)‖_D`. -/
theorem ae_tendsto_and_tendsto_integral_gradNorm_of_rpow_step
    (hbdd : BddBelow (Set.range f)) (hf : IsLSmooth L f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    {α₀ ε : ℝ} (hα₀ : 0 < α₀) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα : ∀ t ≥ 1, α t = α₀ / (t : ℝ) ^ (1 / 2 + ε)) :
    Summable (fun t : ℕ ↦ (α (t + 1)) ^ 2) ∧
      ¬ Summable (fun t : ℕ ↦ α (t + 1)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun T : ℕ ↦ normD (∇ f (θ T ω))) atTop (𝓝 0)) ∧
      Tendsto (fun T : ℕ ↦ ∫ ω, normD (∇ f (θ T ω)) ∂P) atTop (𝓝 0) := by
  have hα_nonneg : ∀ t ≥ 1, 0 ≤ α t := fun t ht ↦ by
    rw [hα t ht]
    exact div_nonneg hα₀.le (Real.rpow_nonneg (Nat.cast_nonneg t) _)
  have hα_sq : Summable (fun t : ℕ ↦ (α (t + 1)) ^ 2) :=
    (summable_sq_div_rpow_half_add α₀ hε).congr fun t ↦ by
      rw [hα (t + 1) (Nat.le_add_left 1 t)]
  have hα_div : ¬ Summable (fun t : ℕ ↦ α (t + 1)) := fun hsum ↦
    not_summable_div_rpow_half_add hα₀ hε
      (hsum.congr fun t ↦ hα (t + 1) (Nat.le_add_left 1 t))
  exact ⟨hα_sq, hα_div,
    ae_tendsto_gradNorm_zero hbdd hf hD hB hS hθ hα_nonneg hα_sq hα_div,
    tendsto_integral_gradNorm_zero hbdd hf hD hB hS hθ hα_nonneg hα_sq hα_div⟩

end SmoothConvergence

/-! ### Section 4: Joint hypothesis non-vacuity on `EuclideanSpace ℝ (Fin d)` -/

section NonVacuity

private lemma integrable_dirac_of_continuous {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {g : E → ℝ} (hg : Continuous g) (y : E) :
    Integrable g (Measure.dirac y) := by
  have hm : MeasurableSet {z : E | ‖g z‖ ≤ ‖g y‖} :=
    (isClosed_le hg.norm continuous_const).measurableSet
  refine (integrable_const ‖g y‖).mono' hg.aestronglyMeasurable ?_
  rw [ae_iff]
  change Measure.dirac y {z : E | ‖g z‖ ≤ ‖g y‖}ᶜ = 0
  rw [Measure.dirac_apply' y hm.compl]
  simp

private lemma integral_finset_sum_dirac {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {ι : Type*}
    (s : Finset ι) (b : ι → E) {g : E → ℝ} (hg : Continuous g) :
    Integrable g (∑ i ∈ s, Measure.dirac (b i)) ∧
      (∫ z, g z ∂∑ i ∈ s, Measure.dirac (b i)) = ∑ i ∈ s, g (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdir := integrable_dirac_of_continuous hg (b a)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨hdir.add_measure ih.1, ?_⟩
    rw [integral_add_measure hdir ih.1, integral_dirac' g (b a) hg.stronglyMeasurable, ih.2]

/-- Joint consistency of the smooth STP convergence hypotheses in every positive dimension `d`:
the quadratic objective `f x = 1 / 2 * ‖x‖ ^ 2`, uniform coordinate-basis distribution `D`,
canonical infinite product sample `(canonicalMeasure D, canonicalDirections)`, nonzero initial
iterate, and polynomial schedule `α t = 1 / t ^ (3 / 4)` satisfy all assumptions and conclusions
simultaneously. -/
theorem exists_nontrivial_smooth_stp_convergence (d : ℕ) [NeZero d] :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (D : Measure (EuclideanSpace ℝ (Fin d)))
      (μD : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
      (hs : ∀ t ≥ 1, Measurable (canonicalDirections (d := d) t)),
      ∇ f θ₁ ≠ 0 ∧
      BddBelow (Set.range f) ∧
      IsLSmooth 1 f ∧
      IsEuclideanSearchDistribution D μD ∧
      IsUnitBallSupported D ∧
      IsIIDSample (canonicalMeasure D) D canonicalDirections ∧
      IsSTPTrajectory f θ₁ α canonicalDirections hs
        (stpIterate f θ₁ α canonicalDirections) ∧
      (∀ᵐ ω ∂canonicalMeasure D,
        Tendsto (fun T : ℕ ↦ ‖∇ f (stpIterate f θ₁ α canonicalDirections T ω)‖) atTop (𝓝 0)) ∧
      Tendsto (fun T : ℕ ↦ ∫ ω, ‖∇ f (stpIterate f θ₁ α canonicalDirections T ω)‖
        ∂canonicalMeasure D) atTop (𝓝 0) := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ 1 / 2 * ‖x‖ ^ 2
  have hf_grad : ∀ x, ∇ f x = x := fun x ↦ by
    simpa [f] using TauCeti.gradient_mul_norm_sq_add 1 0 x
  have hf_diff : Differentiable ℝ f := fun x ↦
    (TauCeti.hasGradientAt_mul_norm_sq_add 1 0 x).differentiableAt.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [f])
  have hf_smooth : IsLSmooth 1 f := isLSmooth_iff.mpr ⟨hf_diff, fun x y ↦ by simp [hf_grad]⟩
  have hbdd : BddBelow (Set.range f) := ⟨0, forall_mem_range.mpr fun x ↦ by dsimp [f]; positivity⟩
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let D : Measure (EuclideanSpace ℝ (Fin d)) :=
    (d : ℝ≥0∞)⁻¹ • ∑ i : Fin d, Measure.dirac (b i)
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hd_enn_ne : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hD_prob : IsProbabilityMeasure D := by
    refine ⟨?_⟩
    simp [D, Finset.card_univ, ENNReal.inv_mul_cancel hd_enn_ne (ENNReal.natCast_ne_top d)]
  have hB : IsUnitBallSupported D := by
    rw [isUnitBallSupported_iff, ae_iff]
    simp [D, b]
  have hD_search : IsEuclideanSearchDistribution D (1 / (d : ℝ)) := by
    rw [isEuclideanSearchDistribution_iff, isSearchDistribution_iff]
    refine ⟨hD_prob, integrable_norm_sq_of_isUnitBallSupported hB, isVectorNorm_normSeminorm d,
      one_div_pos.mpr hd_pos, fun v ↦ ?_⟩
    have hint_sum : ∫ s, |⟪v, s⟫| ∂D = (1 / (d : ℝ)) * ∑ i : Fin d, |v i| := by
      have hcont : Continuous (fun s : EuclideanSpace ℝ (Fin d) ↦ |⟪v, s⟫|) :=
        continuous_abs.comp (innerSL ℝ v).continuous
      simp only [D, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div,
        smul_eq_mul]
      congr 1
      rw [(integral_finset_sum_dirac Finset.univ b hcont).2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_comm, ← b.repr_apply_apply v i]
      simp [b]
    rw [coe_normSeminorm, hint_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hv_eq : v = ∑ i : Fin d, v i • b i := by simpa [b] using (b.sum_repr v).symm
    calc ‖v‖ = ‖∑ i : Fin d, v i • b i‖ := by rw [← hv_eq]
      _ ≤ ∑ i : Fin d, ‖v i • b i‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, |v i| := Finset.sum_congr rfl fun i _ ↦ by simp [b, norm_smul]
  let θ₁ : EuclideanSpace ℝ (Fin d) := b ⟨0, NeZero.pos d⟩
  have hθ₁_ne : ∇ f θ₁ ≠ 0 := by
    rw [hf_grad]
    intro h0
    simpa [θ₁, b] using congrArg norm h0
  let α : ℕ → ℝ := fun t ↦ 1 / (t : ℝ) ^ (1 / 2 + (1 / 4 : ℝ))
  have hs : ∀ t ≥ 1, Measurable (canonicalDirections (d := d) t) :=
    (isIIDSample_iff.mp (isIIDSample_canonical D)).2.2.1
  have hθ := isSTPTrajectory_stpIterate hf_smooth.continuous θ₁ α canonicalDirections hs
  have hS := isIIDSample_canonical D
  have hε : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  obtain ⟨hα_sq, hα_div, _, _⟩ := ae_tendsto_and_tendsto_integral_gradNorm_of_rpow_step
    hbdd hf_smooth (isEuclideanSearchDistribution_iff.mp hD_search) hB hS hθ zero_lt_one hε
    (fun _ _ ↦ rfl)
  have hα_nonneg : ∀ t ≥ 1, 0 ≤ α t := fun t _ ↦ by dsimp [α]; positivity
  exact ⟨f, D, 1 / (d : ℝ), θ₁, α, hs, hθ₁_ne, hbdd, hf_smooth, hD_search, hB, hS, hθ,
    ae_tendsto_norm_grad_zero hbdd hf_smooth (isEuclideanSearchDistribution_iff.mp hD_search)
      hB hS hθ hα_nonneg hα_sq hα_div,
    tendsto_integral_norm_grad_zero hbdd hf_smooth
      (isEuclideanSearchDistribution_iff.mp hD_search) hB hS hθ hα_nonneg hα_sq hα_div⟩

end NonVacuity

end Papers.arxiv_2501_13886
