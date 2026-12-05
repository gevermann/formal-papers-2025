module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Oikonomou and Nicolas Loizou,
   "Safeguarded Stochastic Polyak Step Sizes for Non-smooth Optimization: Robust Performance
   Without Small (Sub)Gradients", arXiv:2512.02342v3 (2026-06-02 revision),
   https://arxiv.org/abs/2512.02342. Original paper copyright (c) 2025-2026 Dimitris Oikonomou
   and Nicolas Loizou, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.PolyakStepsize
public import Papers.arxiv_2512_02342.Defs
public import Papers.arxiv_2512_02342.Preliminaries

/-!
# Convergence of Safeguarded Stochastic Polyak Step Sizes for the Subgradient Method

This module formalizes the stochastic and deterministic subgradient convergence theory and the
related prior-work comparison guarantees from Dimitris Oikonomou and Nicolas Loizou,
*"Safeguarded Stochastic Polyak Step Sizes for Non-smooth Optimization: Robust Performance
Without Small (Sub)Gradients"*, `arXiv:2512.02342v3` (2026-06-02 revision).

Building on `Papers.arxiv_2512_02342.Defs`, `Papers.arxiv_2512_02342.Preliminaries`, and
`PaperLib.Optimization.FirstOrder.PolyakStepsize`, we establish:

1. **One-step deterministic expansion and expected telescoping bounds**: the exact quadratic
   expansion and Lipschitz–safeguard upper bound `norm_spsSafeStep_sub_sq_sub_le`, the one-step
   expected empirical-risk square inequality `integral_empiricalRisk_sub_sq_spsSafeIter_le`, and
   the `T`-step telescoped sum `sum_integral_empiricalRisk_sub_sq_spsSafeIter_le`.
2. **Main Cesàro convergence guarantee (`SPS_safe`)**: the `O(1 / √T)` convergence bound to a
   `√(max (G ^ 2) M / M) * spsVariance`-neighborhood on arbitrary real inner product spaces
   (`integral_empiricalRisk_spsSafeIter_cesaro_le`), its `EuclideanSpace ℝ (Fin d)` specialization
   (`euclidean_integral_empiricalRisk_spsSafeIter_cesaro_le`), and existential subgradient
   realizability (`exists_subgrad_euclidean_spsSafeIter_cesaro_le`).
3. **Adaptive clipped SSM convergence**: stochastic `O(1 / √T)` neighborhood convergence for
   `clippedSpsIter` (`integral_empiricalRisk_clippedSpsIter_cesaro_le`) via the algebraic
   clipping equivalence at `M = c ^ 2`.
4. **Interpolated and deterministic specializations**: exact `O(1 / √T)` convergence under
   interpolation (`integral_empiricalRisk_spsSafeIter_cesaro_le_of_interpolated`), together with
   deterministic safeguarded subgradient recursion `spsSafeDetIter`, its `n = 1` pathwise bridge
   `spsSafePathIter_fin1_eq_spsSafeDetIter`, and its best-iterate and Cesàro `O(1 / √T)` bounds
   (`inf'_spsSafeDetIter_sub_le`, `spsSafeDetIter_cesaro_sub_le`).
5. **Theoretical comparison bounds and safeguard monotonicity**: stochastic Cesàro guarantees for
   uncapped `SPS` under interpolation (`loizouSpsIter`,
   `integral_empiricalRisk_loizouSpsIter_cesaro_le`), oracle-value `SPS*` without interpolation
   (`spsStarStepsize`, `spsStarStep`, `spsStarIter`,
   `integral_empiricalRisk_spsStarIter_cesaro_le`), capped `SPS_max` without interpolation
   (`spsMaxIter`, `integral_empiricalRisk_spsMaxIter_cesaro_le`), and monotonicity of the
   variance neighborhood factor `M ↦ √(max (G ^ 2) M / M)` (`antitoneOn_neighborhoodFactor`,
   `strictAntiOn_neighborhoodFactor`).

## Main declarations

- **Safeguarded SSM expansion & Cesàro convergence**:
  `Papers.arxiv_2512_02342.norm_spsSafeStep_sub_sq_sub_le`,
  `Papers.arxiv_2512_02342.integral_empiricalRisk_sub_sq_spsSafeIter_le`,
  `Papers.arxiv_2512_02342.sum_integral_empiricalRisk_sub_sq_spsSafeIter_le`,
  `Papers.arxiv_2512_02342.integral_empiricalRisk_spsSafeIter_cesaro_le`,
  `Papers.arxiv_2512_02342.euclidean_integral_empiricalRisk_spsSafeIter_cesaro_le`,
  `Papers.arxiv_2512_02342.exists_subgrad_euclidean_spsSafeIter_cesaro_le`.
- **Adaptive Clipped SSM, Interpolation, and Deterministic SSM**:
  `Papers.arxiv_2512_02342.integral_empiricalRisk_clippedSpsIter_cesaro_le`,
  `Papers.arxiv_2512_02342.integral_empiricalRisk_spsSafeIter_cesaro_le_of_interpolated`,
  `Papers.arxiv_2512_02342.spsSafeDetIter`,
  `Papers.arxiv_2512_02342.spsSafePathIter_fin1_eq_spsSafeDetIter`,
  `Papers.arxiv_2512_02342.inf'_spsSafeDetIter_sub_le`,
  `Papers.arxiv_2512_02342.spsSafeDetIter_cesaro_sub_le`.
- **Prior-work comparison algorithms & safeguard monotonicity**:
  `Papers.arxiv_2512_02342.loizouSpsPathIter`,
  `Papers.arxiv_2512_02342.loizouSpsIter`,
  `Papers.arxiv_2512_02342.integral_empiricalRisk_loizouSpsIter_cesaro_le`,
  `Papers.arxiv_2512_02342.spsStarStepsize`,
  `Papers.arxiv_2512_02342.spsStarStep`,
  `Papers.arxiv_2512_02342.spsStarPathIter`,
  `Papers.arxiv_2512_02342.spsStarIter`,
  `Papers.arxiv_2512_02342.integral_empiricalRisk_spsStarIter_cesaro_le`,
  `Papers.arxiv_2512_02342.spsMaxPathIter`,
  `Papers.arxiv_2512_02342.spsMaxIter`,
  `Papers.arxiv_2512_02342.integral_empiricalRisk_spsMaxIter_cesaro_le`,
  `Papers.arxiv_2512_02342.antitoneOn_neighborhoodFactor`,
  `Papers.arxiv_2512_02342.strictAntiOn_neighborhoodFactor`.

## Source correspondence

`main.tex` (`arXiv:2512.02342v3`, 2026-06-02 revision):
- Section 2.1 (`\label{sec:theoretical_benefit}`, lines 219–238; `\label{eq:sps*}`, line 161;
  `\label{eq:spsmax}`, line 258): `loizouSpsPathIter`, `loizouSpsIter`,
  `integral_empiricalRisk_loizouSpsIter_cesaro_le`, `spsStarStepsize`, `spsStarStep`,
  `spsStarPathIter`, `spsStarIter`, `integral_empiricalRisk_spsStarIter_cesaro_le`,
  `spsMaxPathIter`, `spsMaxIter`, `integral_empiricalRisk_spsMaxIter_cesaro_le`.
- Section 3.1, Theorem 3.1 & Appendix B.2 (`\label{thm:sgd-M-lip}`, lines 314–328 & 569–628):
  `norm_spsSafeStep_sub_sq_sub_le`, `integral_empiricalRisk_sub_sq_spsSafeIter_le`,
  `sum_integral_empiricalRisk_sub_sq_spsSafeIter_le`,
  `integral_empiricalRisk_spsSafeIter_cesaro_le`,
  `euclidean_integral_empiricalRisk_spsSafeIter_cesaro_le`,
  `exists_subgrad_euclidean_spsSafeIter_cesaro_le`,
  `integral_empiricalRisk_clippedSpsIter_cesaro_le`,
  `antitoneOn_neighborhoodFactor`, `strictAntiOn_neighborhoodFactor`.
- Corollary 3.2 (`\label{cor:sgd-M-lip-inter}`, lines 331–337):
  `integral_empiricalRisk_spsSafeIter_cesaro_le_of_interpolated`.
- Corollary 3.3 (`\label{cor:sgd-M-lip-det}`, lines 339–345):
  `spsSafeDetIter`, `spsSafePathIter_fin1_eq_spsSafeDetIter`, `inf'_spsSafeDetIter_sub_le`,
  `spsSafeDetIter_cesaro_sub_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_02342

open Optimization MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

/-! ### Internal finite-prefix, Markovian telescoping, and Cesàro helpers -/

section PrefixHelpers

private def extendFinPrefix {n t : ℕ} [NeZero n] (w : Fin t → Fin n) (s : ℕ) : Fin n :=
  if hs : s < t then w ⟨s, hs⟩ else 0

private lemma extendFinPrefix_lt {n t : ℕ} [NeZero n] (w : Fin t → Fin n) {s : ℕ} (hs : s < t) :
    extendFinPrefix w s = w ⟨s, hs⟩ := by simp [extendFinPrefix, hs]

private def markovIter {H : Type*} {n : ℕ} (step : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) :
    ℕ → H :=
  Nat.rec x₀ fun t x ↦ step (idx t) x

private lemma markovIter_congr {H : Type*} {n : ℕ} (step : Fin n → H → H)
    {idx₁ idx₂ : ℕ → Fin n} (x₀ : H) {t : ℕ} (h : ∀ s < t, idx₁ s = idx₂ s) :
    markovIter step idx₁ x₀ t = markovIter step idx₂ x₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change step (idx₁ t) (markovIter step idx₁ x₀ t) = step (idx₂ t) (markovIter step idx₂ x₀ t)
    rw [ih fun s hs ↦ h s (Nat.lt_succ_of_lt hs), h t (Nat.lt_succ_self t)]

private lemma markovIter_eq_prefix {H Ω : Type*} {n : ℕ} [NeZero n] (step : Fin n → H → H)
    (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) :
    markovIter step (fun s ↦ ξ s ω) x₀ t =
      markovIter step (extendFinPrefix (fun s : Fin t ↦ ξ s ω)) x₀ t :=
  markovIter_congr step x₀ fun _ hs ↦ (extendFinPrefix_lt (fun s : Fin t ↦ ξ s ω) hs).symm

private lemma integrable_markovIter_comp {H Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} [NeZero n] (step : Fin n → H → H) (x₀ : H)
    {ξ : ℕ → Ω → Fin n} (hξ_meas : ∀ s, Measurable (ξ s)) (t : ℕ) (ψ : H → ℝ) :
    Integrable (fun ω ↦ ψ (markovIter step (fun s ↦ ξ s ω) x₀ t)) μ := by
  have heq : (fun ω ↦ ψ (markovIter step (fun s ↦ ξ s ω) x₀ t)) =
      fun ω ↦ ψ (markovIter step (extendFinPrefix (fun s : Fin t ↦ ξ s ω)) x₀ t) := by
    ext ω; rw [markovIter_eq_prefix]
  rw [heq]
  exact integrable_comp_finPrefix hξ_meas fun w ↦ ψ (markovIter step (extendFinPrefix w) x₀ t)

private lemma integrable_sum_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : ℕ → Ω → ℝ} (hu : ∀ t, Integrable (u t) μ) :
    ∀ m : ℕ, Integrable (fun ω ↦ ∑ t ∈ Finset.range m, u t ω) μ
  | 0 => by simp
  | m + 1 => by simp_rw [Finset.sum_range_succ]; exact (integrable_sum_range hu m).add (hu m)

private lemma integral_sum_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : ℕ → Ω → ℝ} (hu : ∀ t, Integrable (u t) μ) :
    ∀ m : ℕ, ∫ ω, (∑ t ∈ Finset.range m, u t ω) ∂μ = ∑ t ∈ Finset.range m, ∫ ω, u t ω ∂μ
  | 0 => by simp
  | m + 1 => by
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrable_sum_range hu m) (hu m), integral_sum_range hu m]

private lemma integral_empiricalRisk_cesaro_le_avg {H Ω : Type*} [AddCommMonoid H] [Module ℝ H]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → H → ℝ} {xStar : H} (step : Fin n → H → H) (x₀ : H)
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    {ξ : ℕ → Ω → Fin n} (hξ_meas : ∀ s, Measurable (ξ s)) {T : ℕ} (hT : 0 < T) :
    ∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ markovIter step (fun s ↦ ξ s ω) x₀ t) T) -
        empiricalRisk f xStar) ∂μ ≤
      (∑ t ∈ Finset.range T,
        ∫ ω, (empiricalRisk f (markovIter step (fun s ↦ ξ s ω) x₀ t) -
          empiricalRisk f xStar) ∂μ) / T := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hint_lhs : Integrable (fun ω ↦ empiricalRisk f
      (iterateAvg (fun t ↦ markovIter step (fun s ↦ ξ s ω) x₀ t) T) -
      empiricalRisk f xStar) μ := by
    have heq : (fun ω ↦ empiricalRisk f
          (iterateAvg (fun t ↦ markovIter step (fun s ↦ ξ s ω) x₀ t) T) -
          empiricalRisk f xStar) =
        fun ω ↦ empiricalRisk f
          (iterateAvg (fun t ↦ markovIter step (extendFinPrefix (fun s : Fin T ↦ ξ s ω)) x₀ t) T) -
          empiricalRisk f xStar := by
      ext ω; congr 2; rw [iterateAvg_def, iterateAvg_def]; congr 1
      exact Finset.sum_congr rfl fun t ht ↦ markovIter_congr step x₀ fun s hs ↦
        (extendFinPrefix_lt (fun r : Fin T ↦ ξ r ω) (hs.trans (Finset.mem_range.mp ht))).symm
    rw [heq]
    exact integrable_comp_finPrefix hξ_meas fun w ↦
      empiricalRisk f (iterateAvg (fun t ↦ markovIter step (extendFinPrefix w) x₀ t) T) -
        empiricalRisk f xStar
  have hint_term : ∀ t : ℕ, Integrable (fun ω ↦
      empiricalRisk f (markovIter step (fun s ↦ ξ s ω) x₀ t) - empiricalRisk f xStar) μ :=
    fun t ↦ integrable_markovIter_comp step x₀ hξ_meas t
      (fun u ↦ empiricalRisk f u - empiricalRisk f xStar)
  have hpw : ∀ ω,
      empiricalRisk f (iterateAvg (fun t ↦ markovIter step (fun s ↦ ξ s ω) x₀ t) T) -
          empiricalRisk f xStar ≤
        (∑ t ∈ Finset.range T,
          (empiricalRisk f (markovIter step (fun s ↦ ξ s ω) x₀ t) -
            empiricalRisk f xStar)) / T := fun ω ↦ by
    have hj := empiricalRisk_iterateAvg_le hf_conv (fun t ↦ markovIter step (fun s ↦ ξ s ω) x₀ t) hT
    have hconst : (∑ _t ∈ Finset.range T, empiricalRisk f xStar) / T = empiricalRisk f xStar := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hT_ne]
    rw [Finset.sum_sub_distrib, sub_div, hconst]; linarith
  refine (integral_mono hint_lhs ((integrable_sum_range hint_term T).div_const T) hpw).trans_eq ?_
  rw [integral_div, integral_sum_range hint_term T]

private lemma integral_empiricalRisk_cesaro_le_sqrt_avg_sq {H Ω : Type*}
    [AddCommMonoid H] [Module ℝ H] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} [NeZero n] {f : Fin n → H → ℝ} {xStar : H}
    (step : Fin n → H → H) (x₀ : H) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    {ξ : ℕ → Ω → Fin n} (hξ_meas : ∀ s, Measurable (ξ s)) {T : ℕ} (hT : 0 < T) :
    ∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ markovIter step (fun s ↦ ξ s ω) x₀ t) T) -
        empiricalRisk f xStar) ∂μ ≤
      Real.sqrt ((∑ t ∈ Finset.range T,
        ∫ ω, (empiricalRisk f (markovIter step (fun s ↦ ξ s ω) x₀ t) -
          empiricalRisk f xStar) ^ 2 ∂μ) / T) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  refine (integral_empiricalRisk_cesaro_le_avg (μ := μ) (f := f) (xStar := xStar) step x₀
    hf_conv hξ_meas hT).trans ((avg_range_le_sqrt_avg_sq hT _).trans (Real.sqrt_le_sqrt ?_))
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ ↦ ?_) hT_pos.le
  exact sq_integral_le_integral_sq
    (integrable_markovIter_comp step x₀ hξ_meas t
      (fun u ↦ empiricalRisk f u - empiricalRisk f xStar))
    (integrable_markovIter_comp step x₀ hξ_meas t
      (fun u ↦ (empiricalRisk f u - empiricalRisk f xStar) ^ 2))

private lemma integral_step_bound_of_avg_le {H Ω : Type*} [SeminormedAddCommGroup H]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {step : Fin n → H → H} {x₀ xStar : H}
    {ξ : ℕ → Ω → Fin n} (hξ_meas : ∀ s, Measurable (ξ s)) (hξ_indep : iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹) {R : H → ℝ} {c : ℝ}
    (hpw : ∀ x : H, R x + (∑ i : Fin n, (‖step i x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2)) / n ≤ c)
    (t : ℕ) :
    ∫ ω, R (markovIter step (fun s ↦ ξ s ω) x₀ t) ∂μ ≤
      (∫ ω, ‖markovIter step (fun s ↦ ξ s ω) x₀ t - xStar‖ ^ 2 ∂μ) -
        (∫ ω, ‖markovIter step (fun s ↦ ξ s ω) x₀ (t + 1) - xStar‖ ^ 2 ∂μ) + c := by
  let Ψ : H → Fin n → ℝ := fun x i ↦ ‖step i x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2
  have hint_t := integrable_markovIter_comp (μ := μ) step x₀ hξ_meas t (fun u ↦ ‖u - xStar‖ ^ 2)
  have hint_t1 :=
    integrable_markovIter_comp (μ := μ) step x₀ hξ_meas (t + 1) (fun u ↦ ‖u - xStar‖ ^ 2)
  have hint_R := integrable_markovIter_comp (μ := μ) step x₀ hξ_meas t R
  have hint_avg :=
    integrable_markovIter_comp (μ := μ) step x₀ hξ_meas t (fun u ↦ (∑ i : Fin n, Ψ u i) / n)
  have hstep_eq :
      (∫ ω, ‖markovIter step (fun s ↦ ξ s ω) x₀ (t + 1) - xStar‖ ^ 2 ∂μ) -
        (∫ ω, ‖markovIter step (fun s ↦ ξ s ω) x₀ t - xStar‖ ^ 2 ∂μ) =
      ∫ ω, ((∑ i : Fin n, Ψ (markovIter step (fun s ↦ ξ s ω) x₀ t) i) / n) ∂μ := by
    rw [← integral_sub hint_t1 hint_t]
    have hlhs : (fun ω ↦ ‖markovIter step (fun s ↦ ξ s ω) x₀ (t + 1) - xStar‖ ^ 2 -
          ‖markovIter step (fun s ↦ ξ s ω) x₀ t - xStar‖ ^ 2) =
        fun ω ↦ Ψ (markovIter step (extendFinPrefix (fun s : Fin t ↦ ξ s ω)) x₀ t) (ξ t ω) := by
      ext ω; change Ψ (markovIter step (fun s ↦ ξ s ω) x₀ t) (ξ t ω) = _
      rw [markovIter_eq_prefix]
    have hrhs : (fun ω ↦ (∑ i : Fin n, Ψ (markovIter step (fun s ↦ ξ s ω) x₀ t) i) / n) =
        fun ω ↦ (∑ i : Fin n,
          Ψ (markovIter step (extendFinPrefix (fun s : Fin t ↦ ξ s ω)) x₀ t) i) / n := by
      ext ω; simp_rw [markovIter_eq_prefix]
    rw [hlhs, hrhs]
    exact integral_comp_finPrefix_step hξ_meas hξ_indep hξ_unif
      (fun w i ↦ Ψ (markovIter step (extendFinPrefix w) x₀ t) i)
  have hint_sum : Integrable (fun ω ↦ R (markovIter step (fun s ↦ ξ s ω) x₀ t) +
      (∑ i : Fin n, Ψ (markovIter step (fun s ↦ ξ s ω) x₀ t) i) / n) μ :=
    hint_R.add hint_avg
  have hmono := integral_mono hint_sum (integrable_const c) fun ω ↦ hpw _
  rw [integral_add hint_R hint_avg, integral_const] at hmono
  simp only [probReal_univ, smul_eq_mul, one_mul] at hmono
  linarith

private lemma sum_integral_le_of_avg_le {H Ω : Type*} [SeminormedAddCommGroup H]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {step : Fin n → H → H} {x₀ xStar : H}
    {ξ : ℕ → Ω → Fin n} (hξ_meas : ∀ s, Measurable (ξ s)) (hξ_indep : iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹) {R : H → ℝ} {c : ℝ}
    (hpw : ∀ x : H, R x + (∑ i : Fin n, (‖step i x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2)) / n ≤ c)
    (T : ℕ) :
    ∑ t ∈ Finset.range T, ∫ ω, R (markovIter step (fun s ↦ ξ s ω) x₀ t) ∂μ ≤
      ‖x₀ - xStar‖ ^ 2 + (T : ℝ) * c := by
  let E : ℕ → ℝ := fun t ↦ ∫ ω, ‖markovIter step (fun s ↦ ξ s ω) x₀ t - xStar‖ ^ 2 ∂μ
  have htele : ∀ m : ℕ, ∑ t ∈ Finset.range m, ∫ ω, R (markovIter step (fun s ↦ ξ s ω) x₀ t) ∂μ ≤
      E 0 - E m + (m : ℝ) * c := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      linarith [integral_step_bound_of_avg_le (μ := μ) (x₀ := x₀) (xStar := xStar)
        hξ_meas hξ_indep hξ_unif hpw m]
  have hT_tele := htele T
  have hE0 : E 0 = ‖x₀ - xStar‖ ^ 2 := by simp [E, markovIter]
  have hET_nn : 0 ≤ E T := integral_nonneg fun _ ↦ sq_nonneg _
  rw [hE0] at hT_tele
  linarith

end PrefixHelpers

/-! ### One-step deterministic expansion and expected telescoping bounds for safeguarded SSM -/

section SpsSafeConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma sub_le_inner_of_mem_hilbertSubdiff {f : H → ℝ} {g x z : H}
    (hg : g ∈ hilbertSubdiff f x) : f x - f z ≤ ⟪g, x - z⟫_ℝ := by
  have h := mem_hilbertSubdiff_iff.mp hg z
  rw [show z - x = -(x - z) by abel, inner_neg_right] at h
  linarith

/-- One-step squared-distance expansion and upper bound for `spsSafeStep`: for any `G`-Lipschitz
function `f : H → ℝ`, lower bound `ℓ_star ≤ f x`, subgradient `g ∈ hilbertSubdiff f x`, safeguard
`0 < M`, and reference point `xStar`,
`‖spsSafeStep M ℓ_star f g x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 ≤
  -(f x - f xStar) ^ 2 / max (G ^ 2) M + (f xStar - ℓ_star) ^ 2 / M`. -/
theorem norm_spsSafeStep_sub_sq_sub_le
    {M ℓ_star G : ℝ} {f : H → ℝ} {g x xStar : H}
    (hf_lip : ∀ u v, |f u - f v| ≤ G * ‖u - v‖)
    (hℓ : ℓ_star ≤ f x)
    (hg : g ∈ hilbertSubdiff f x)
    (hM : 0 < M) :
    ‖spsSafeStep M ℓ_star f g x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 ≤
      -(f x - f xStar) ^ 2 / max (G ^ 2) M + (f xStar - ℓ_star) ^ 2 / M := by
  set D := max (‖g‖ ^ 2) M
  have hD_pos : 0 < D := lt_of_lt_of_le hM (le_max_right _ _)
  have hγ_nn : 0 ≤ spsSafeStepsize M ℓ_star f g x := spsSafeStepsize_nonneg hM hℓ
  have hinner : f x - f xStar ≤ ⟪g, x - xStar⟫_ℝ := sub_le_inner_of_mem_hilbertSubdiff hg
  have hmul_inner : -2 * spsSafeStepsize M ℓ_star f g x * ⟪g, x - xStar⟫_ℝ ≤
      -2 * spsSafeStepsize M ℓ_star f g x * (f x - f xStar) := by nlinarith
  have hquad_le : spsSafeStepsize M ℓ_star f g x ^ 2 * ‖g‖ ^ 2 ≤ (f x - ℓ_star) ^ 2 / D := by
    rw [spsSafeStepsize_def]
    calc ((f x - ℓ_star) / D) ^ 2 * ‖g‖ ^ 2
        ≤ ((f x - ℓ_star) / D) ^ 2 * D := mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)
      _ = (f x - ℓ_star) ^ 2 / D := by have := hD_pos.ne'; field_simp
  have hstep_D : ‖spsSafeStep M ℓ_star f g x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 ≤
      -(f x - f xStar) ^ 2 / D + (f xStar - ℓ_star) ^ 2 / D := by
    rw [spsSafeStep_def, TauCeti.norm_sub_smul_sub_sq]
    have hcomb : -2 * spsSafeStepsize M ℓ_star f g x * (f x - f xStar) + (f x - ℓ_star) ^ 2 / D =
        -(f x - f xStar) ^ 2 / D + (f xStar - ℓ_star) ^ 2 / D := by
      rw [spsSafeStepsize_def]
      calc -2 * ((f x - ℓ_star) / D) * (f x - f xStar) + (f x - ℓ_star) ^ 2 / D
          = (-2 * (f x - ℓ_star) * (f x - f xStar) + (f x - ℓ_star) ^ 2) / D := by ring
        _ = ((f xStar - ℓ_star) ^ 2 - (f x - f xStar) ^ 2) / D := by
            rw [neg_two_mul_add_sq_eq (f xStar) (f x) ℓ_star]
        _ = -(f x - f xStar) ^ 2 / D + (f xStar - ℓ_star) ^ 2 / D := by ring
    linarith
  have hD_le : D ≤ max (G ^ 2) M :=
    max_le_max_right M (norm_sq_le_of_mem_hilbertSubdiff_of_lip hf_lip hg)
  have h1 : -(f x - f xStar) ^ 2 / D ≤ -(f x - f xStar) ^ 2 / max (G ^ 2) M := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hD_pos hD_le
  have h2 : (f xStar - ℓ_star) ^ 2 / D ≤ (f xStar - ℓ_star) ^ 2 / M :=
    div_le_div_of_nonneg_left (sq_nonneg _) hM (le_max_right _ _)
  linarith

/-- One-step expected empirical-risk square bound for `spsSafeIter`: under independent uniform
draws `ξ` on `Fin n`, `G`-Lipschitz components `f i`, lower bounds `ℓ i ≤ f i u`, subgradients
`g i u ∈ hilbertSubdiff (f i) u`, and `0 < M`, the expected squared suboptimality gap at step `t`
is bounded by the one-step decrease in expected squared distance to `xStar` plus the variance floor
`max (G ^ 2) M * spsVariance f ℓ xStar ^ 2 / M`. -/
theorem integral_empiricalRisk_sub_sq_spsSafeIter_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → H → ℝ} {ℓ : Fin n → ℝ} {g : Fin n → H → H}
    {xStar : H} {G M : ℝ} {ξ : ℕ → Ω → Fin n} (x₀ : H) (t : ℕ)
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hℓ : ∀ i u, ℓ i ≤ f i u)
    (hg : ∀ i u, g i u ∈ hilbertSubdiff (f i) u)
    (hM : 0 < M)
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹) :
    ∫ ω, (empiricalRisk f (spsSafeIter M f ℓ g ξ x₀ t ω) - empiricalRisk f xStar) ^ 2 ∂μ ≤
      max (G ^ 2) M * (∫ ω, ‖spsSafeIter M f ℓ g ξ x₀ t ω - xStar‖ ^ 2 ∂μ) -
        max (G ^ 2) M * (∫ ω, ‖spsSafeIter M f ℓ g ξ x₀ (t + 1) ω - xStar‖ ^ 2 ∂μ) +
        max (G ^ 2) M * spsVariance f ℓ xStar ^ 2 / M := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  set K := max (G ^ 2) M
  have hK_pos : 0 < K := lt_of_lt_of_le hM (le_max_right _ _)
  let step : Fin n → H → H := fun i x ↦ spsSafeStep M (ℓ i) (f i) (g i x) x
  have hmarkov : ∀ s ω, spsSafeIter M f ℓ g ξ x₀ s ω = markovIter step (fun r ↦ ξ r ω) x₀ s :=
    fun s ω ↦ by rw [spsSafeIter_def, spsSafePathIter_def]; rfl
  have hpw : ∀ x : H,
      (empiricalRisk f x - empiricalRisk f xStar) ^ 2 / K +
          (∑ i : Fin n, (‖step i x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2)) / n ≤
        spsVariance f ℓ xStar ^ 2 / M := fun x ↦ by
    have hsum_le :
        (∑ i : Fin n, (‖step i x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2)) / n ≤
          (∑ i : Fin n, (-(f i x - f i xStar) ^ 2 / K + (f i xStar - ℓ i) ^ 2 / M)) / n :=
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun i _ ↦
          norm_spsSafeStep_sub_sq_sub_le (hf_lip i) (hℓ i x) (hg i x) hM)
        hn_pos.le
    have hsplit :
        (∑ i : Fin n, (-(f i x - f i xStar) ^ 2 / K + (f i xStar - ℓ i) ^ 2 / M)) / n =
          -(((∑ i : Fin n, (f i x - f i xStar) ^ 2) / n) / K) + spsVariance f ℓ xStar ^ 2 / M := by
      rw [Finset.sum_add_distrib, add_div, sq_spsVariance]
      simp only [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
      ring
    have hdiff : empiricalRisk f x - empiricalRisk f xStar =
        (∑ i : Fin n, (f i x - f i xStar)) / n := by
      simp only [empiricalRisk_def, ← sub_div, Finset.sum_sub_distrib]
    have hjensen : (empiricalRisk f x - empiricalRisk f xStar) ^ 2 / K ≤
        ((∑ i : Fin n, (f i x - f i xStar) ^ 2) / n) / K := by
      rw [hdiff]; exact div_le_div_of_nonneg_right (sq_avg_fin_le_avg_sq _) hK_pos.le
    linarith
  have hstep := integral_step_bound_of_avg_le (μ := μ) (step := step) (x₀ := x₀) (xStar := xStar)
    hξ_meas hξ_indep hξ_unif hpw t
  simp only [← hmarkov, integral_div] at hstep
  have hmul := mul_le_mul_of_nonneg_left hstep hK_pos.le
  have hlhs_rw : K * ((∫ ω, (empiricalRisk f (spsSafeIter M f ℓ g ξ x₀ t ω) -
      empiricalRisk f xStar) ^ 2 ∂μ) / K) =
    ∫ ω, (empiricalRisk f (spsSafeIter M f ℓ g ξ x₀ t ω) - empiricalRisk f xStar) ^ 2 ∂μ :=
    mul_div_cancel₀ _ hK_pos.ne'
  have hrhs_rw : K * ((∫ ω, ‖spsSafeIter M f ℓ g ξ x₀ t ω - xStar‖ ^ 2 ∂μ) -
      (∫ ω, ‖spsSafeIter M f ℓ g ξ x₀ (t + 1) ω - xStar‖ ^ 2 ∂μ) +
      spsVariance f ℓ xStar ^ 2 / M) =
    K * (∫ ω, ‖spsSafeIter M f ℓ g ξ x₀ t ω - xStar‖ ^ 2 ∂μ) -
      K * (∫ ω, ‖spsSafeIter M f ℓ g ξ x₀ (t + 1) ω - xStar‖ ^ 2 ∂μ) +
      K * spsVariance f ℓ xStar ^ 2 / M := by ring
  linarith

/-- Telescoped `T`-step sum of expected squared empirical-risk residuals for `spsSafeIter`:
summing `integral_empiricalRisk_sub_sq_spsSafeIter_le` over `t ∈ Finset.range T` yields
`max (G ^ 2) M * ‖x₀ - xStar‖ ^ 2 + T * (max (G ^ 2) M * spsVariance f ℓ xStar ^ 2 / M)`. -/
theorem sum_integral_empiricalRisk_sub_sq_spsSafeIter_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → H → ℝ} {ℓ : Fin n → ℝ} {g : Fin n → H → H}
    {xStar : H} {G M : ℝ} {ξ : ℕ → Ω → Fin n} (x₀ : H) (T : ℕ)
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hℓ : ∀ i u, ℓ i ≤ f i u)
    (hg : ∀ i u, g i u ∈ hilbertSubdiff (f i) u)
    (hM : 0 < M)
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹) :
    ∑ t ∈ Finset.range T,
        ∫ ω, (empiricalRisk f (spsSafeIter M f ℓ g ξ x₀ t ω) - empiricalRisk f xStar) ^ 2 ∂μ ≤
      max (G ^ 2) M * ‖x₀ - xStar‖ ^ 2 +
        (T : ℝ) * (max (G ^ 2) M * spsVariance f ℓ xStar ^ 2 / M) := by
  set K := max (G ^ 2) M
  set C := K * spsVariance f ℓ xStar ^ 2 / M
  let E : ℕ → ℝ := fun t ↦ ∫ ω, ‖spsSafeIter M f ℓ g ξ x₀ t ω - xStar‖ ^ 2 ∂μ
  have htele : ∀ m : ℕ, ∑ t ∈ Finset.range m,
      ∫ ω, (empiricalRisk f (spsSafeIter M f ℓ g ξ x₀ t ω) - empiricalRisk f xStar) ^ 2 ∂μ ≤
      K * E 0 - K * E m + (m : ℝ) * C := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      linarith [integral_empiricalRisk_sub_sq_spsSafeIter_le (xStar := xStar) x₀ m
        hf_lip hℓ hg hM hξ_meas hξ_indep hξ_unif]
  have hT_tele := htele T
  have hE0 : E 0 = ‖x₀ - xStar‖ ^ 2 := by simp [E]
  have hET_nn : 0 ≤ K * E T :=
    mul_nonneg (le_trans hM.le (le_max_right _ _)) (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [hE0] at hT_tele
  linarith

/-- Cesàro suboptimality convergence guarantee for the safeguarded stochastic subgradient method
`spsSafeIter` on a real inner product space `H`: for globally convex, `G`-Lipschitz components
`f i` with lower bounds `ℓ i`, subgradient selections `g i`, safeguard `0 < M`, i.i.d. uniform
sample draws `ξ`, horizon `0 < T`, and any reference point `xStar : H` (in particular any
minimizer of `empiricalRisk f`),
`𝔼[f(x̄^T) - f(xStar)] ≤ √(max (G ^ 2) M) * ‖x₀ - xStar‖ / √T + √(max (G ^ 2) M / M) * σ²`. -/
theorem integral_empiricalRisk_spsSafeIter_cesaro_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → H → ℝ} {ℓ : Fin n → ℝ} {g : Fin n → H → H}
    {xStar : H} {G M : ℝ} {ξ : ℕ → Ω → Fin n} (x₀ : H) {T : ℕ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hℓ : ∀ i u, ℓ i ≤ f i u)
    (hg : ∀ i u, g i u ∈ hilbertSubdiff (f i) u)
    (hM : 0 < M)
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹)
    (hT : 0 < T) :
    ∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ spsSafeIter M f ℓ g ξ x₀ t ω) T) -
        empiricalRisk f xStar) ∂μ ≤
      Real.sqrt (max (G ^ 2) M) * ‖x₀ - xStar‖ / Real.sqrt T +
        Real.sqrt (max (G ^ 2) M / M) * spsVariance f ℓ xStar := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hK_nn : 0 ≤ max (G ^ 2) M := le_trans hM.le (le_max_right _ _)
  let step : Fin n → H → H := fun i x ↦ spsSafeStep M (ℓ i) (f i) (g i x) x
  have hmarkov : ∀ t ω, spsSafeIter M f ℓ g ξ x₀ t ω = markovIter step (fun s ↦ ξ s ω) x₀ t :=
    fun t ω ↦ by rw [spsSafeIter_def, spsSafePathIter_def]; rfl
  have hrms := integral_empiricalRisk_cesaro_le_sqrt_avg_sq (μ := μ) (f := f) (xStar := xStar)
    step x₀ hf_conv hξ_meas hT
  simp_rw [← hmarkov] at hrms
  have hsum := sum_integral_empiricalRisk_sub_sq_spsSafeIter_le (xStar := xStar) x₀ T
    hf_lip hℓ hg hM hξ_meas hξ_indep hξ_unif
  have hdiv :
      (∑ t ∈ Finset.range T,
          ∫ ω, (empiricalRisk f (spsSafeIter M f ℓ g ξ x₀ t ω) - empiricalRisk f xStar) ^ 2 ∂μ) /
          T ≤
        max (G ^ 2) M * ‖x₀ - xStar‖ ^ 2 / T + max (G ^ 2) M / M * spsVariance f ℓ xStar ^ 2 := by
    refine (div_le_div_of_nonneg_right hsum hT_pos.le).trans_eq ?_
    have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
    field_simp
  calc ∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ spsSafeIter M f ℓ g ξ x₀ t ω) T) -
          empiricalRisk f xStar) ∂μ
      ≤ Real.sqrt (max (G ^ 2) M * ‖x₀ - xStar‖ ^ 2 / T +
          max (G ^ 2) M / M * spsVariance f ℓ xStar ^ 2) :=
        hrms.trans (Real.sqrt_le_sqrt hdiv)
    _ ≤ Real.sqrt (max (G ^ 2) M * ‖x₀ - xStar‖ ^ 2 / T) +
          Real.sqrt (max (G ^ 2) M / M * spsVariance f ℓ xStar ^ 2) :=
        sqrt_add_le_add_sqrt (div_nonneg (mul_nonneg hK_nn (sq_nonneg _)) hT_pos.le)
          (mul_nonneg (div_nonneg hK_nn hM.le) (sq_nonneg _))
    _ = Real.sqrt (max (G ^ 2) M) * ‖x₀ - xStar‖ / Real.sqrt T +
          Real.sqrt (max (G ^ 2) M / M) * spsVariance f ℓ xStar := by
        rw [Real.sqrt_div (mul_nonneg hK_nn (sq_nonneg _)), Real.sqrt_mul hK_nn,
          Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (div_nonneg hK_nn hM.le),
          Real.sqrt_sq (spsVariance_nonneg f ℓ xStar)]

end SpsSafeConvergence

/-! ### Euclidean specializations and automatic subgradient existence -/

section EuclideanSpsSafe

/-- Finite-dimensional specialization of `integral_empiricalRisk_spsSafeIter_cesaro_le` on
`EuclideanSpace ℝ (Fin d)`. The bound holds for every reference point
`xStar : EuclideanSpace ℝ (Fin d)`, and in particular for every minimizer of `empiricalRisk f`. -/
theorem euclidean_integral_empiricalRisk_spsSafeIter_cesaro_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {ℓ : Fin n → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {G M : ℝ} {ξ : ℕ → Ω → Fin n}
    (x₀ : EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hℓ : ∀ i u, ℓ i ≤ f i u)
    (hg : ∀ i u, g i u ∈ hilbertSubdiff (f i) u)
    (hM : 0 < M)
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹)
    (hT : 0 < T) :
    ∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ spsSafeIter M f ℓ g ξ x₀ t ω) T) -
        empiricalRisk f xStar) ∂μ ≤
      Real.sqrt (max (G ^ 2) M) * ‖x₀ - xStar‖ / Real.sqrt T +
        Real.sqrt (max (G ^ 2) M / M) * spsVariance f ℓ xStar :=
  integral_empiricalRisk_spsSafeIter_cesaro_le x₀ hf_conv hf_lip hℓ hg hM
    hξ_meas hξ_indep hξ_unif hT

/-- Existential subgradient convergence on `EuclideanSpace ℝ (Fin d)`: for every finite family of
globally convex, `G`-Lipschitz functions `f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ` with lower
bounds `ℓ`, there exists a global subgradient selection `g` for which `spsSafeIter` achieves the
`O(1 / √T)` safeguarded SPS convergence bound with respect to every reference point `xStar`. -/
theorem exists_subgrad_euclidean_spsSafeIter_cesaro_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {ℓ : Fin n → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {G M : ℝ} {ξ : ℕ → Ω → Fin n}
    (x₀ : EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hℓ : ∀ i u, ℓ i ≤ f i u)
    (hM : 0 < M)
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹)
    (hT : 0 < T) :
    ∃ g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      (∀ i u, g i u ∈ hilbertSubdiff (f i) u) ∧
        ∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ spsSafeIter M f ℓ g ξ x₀ t ω) T) -
            empiricalRisk f xStar) ∂μ ≤
          Real.sqrt (max (G ^ 2) M) * ‖x₀ - xStar‖ / Real.sqrt T +
            Real.sqrt (max (G ^ 2) M / M) * spsVariance f ℓ xStar := by
  obtain ⟨g, hg⟩ := exists_hilbertSubdiff_selection hf_conv
  exact ⟨g, hg, euclidean_integral_empiricalRisk_spsSafeIter_cesaro_le x₀ hf_conv hf_lip hℓ hg
    hM hξ_meas hξ_indep hξ_unif hT⟩

end EuclideanSpsSafe

/-! ### Adaptive Clipped SSM and Interpolated Specializations -/

section ClippedAndInterpolated

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Stochastic Cesàro convergence guarantee for the adaptive clipped subgradient method
`clippedSpsIter` (`0 < c`), obtained from `integral_empiricalRisk_spsSafeIter_cesaro_le` and
`spsSafeIter_eq_clippedSpsIter` at `M = c ^ 2`. -/
theorem integral_empiricalRisk_clippedSpsIter_cesaro_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → H → ℝ} {ℓ : Fin n → ℝ} {g : Fin n → H → H}
    {xStar : H} {G c : ℝ} {ξ : ℕ → Ω → Fin n} (x₀ : H) {T : ℕ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hℓ : ∀ i u, ℓ i ≤ f i u)
    (hg : ∀ i u, g i u ∈ hilbertSubdiff (f i) u)
    (hc : 0 < c)
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹)
    (hT : 0 < T) :
    ∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ clippedSpsIter c f ℓ g ξ x₀ t ω) T) -
        empiricalRisk f xStar) ∂μ ≤
      Real.sqrt (max (G ^ 2) (c ^ 2)) * ‖x₀ - xStar‖ / Real.sqrt T +
        Real.sqrt (max (G ^ 2) (c ^ 2) / c ^ 2) * spsVariance f ℓ xStar := by
  simp_rw [← spsSafeIter_eq_clippedSpsIter hc f ℓ g ξ x₀]
  exact integral_empiricalRisk_spsSafeIter_cesaro_le x₀ hf_conv hf_lip hℓ hg
    (sq_pos_of_pos hc) hξ_meas hξ_indep hξ_unif hT

/-- Under interpolation (`∀ i, f i xStar = ℓ i`), `spsVariance f ℓ xStar = 0`, so `spsSafeIter`
attains exact `O(1 / √T)` Cesàro convergence `√(max (G ^ 2) M) * ‖x₀ - xStar‖ / √T` with zero
asymptotic neighborhood. -/
theorem integral_empiricalRisk_spsSafeIter_cesaro_le_of_interpolated
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → H → ℝ} {ℓ : Fin n → ℝ} {g : Fin n → H → H}
    {xStar : H} {G M : ℝ} {ξ : ℕ → Ω → Fin n} (x₀ : H) {T : ℕ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hℓ : ∀ i u, ℓ i ≤ f i u)
    (hg : ∀ i u, g i u ∈ hilbertSubdiff (f i) u)
    (h_inter : ∀ i, f i xStar = ℓ i)
    (hM : 0 < M)
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹)
    (hT : 0 < T) :
    ∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ spsSafeIter M f ℓ g ξ x₀ t ω) T) -
        empiricalRisk f xStar) ∂μ ≤
      Real.sqrt (max (G ^ 2) M) * ‖x₀ - xStar‖ / Real.sqrt T := by
  have hmain := integral_empiricalRisk_spsSafeIter_cesaro_le (xStar := xStar) x₀
    hf_conv hf_lip hℓ hg hM hξ_meas hξ_indep hξ_unif hT
  rw [spsVariance_eq_zero_iff.mpr h_inter, mul_zero, add_zero] at hmain
  exact hmain

end ClippedAndInterpolated

/-! ### Deterministic Safeguarded Subgradient Method -/

section DeterministicSsmDefs

variable {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- Deterministic safeguarded Polyak subgradient iterate sequence
`x^{t+1} = spsSafeStep M f_star f (g x^t) x^t` starting from `x₀`. -/
noncomputable def spsSafeDetIter (M f_star : ℝ) (f : H → ℝ) (g : H → H) (x₀ : H) : ℕ → H :=
  Nat.rec x₀ fun _ x ↦ spsSafeStep M f_star f (g x) x

theorem spsSafeDetIter_def (M f_star : ℝ) (f : H → ℝ) (g : H → H) (x₀ : H) :
    spsSafeDetIter M f_star f g x₀ =
      Nat.rec x₀ fun _ x ↦ spsSafeStep M f_star f (g x) x := by rfl

@[simp, grind =]
theorem spsSafeDetIter_zero (M f_star : ℝ) (f : H → ℝ) (g : H → H) (x₀ : H) :
    spsSafeDetIter M f_star f g x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem spsSafeDetIter_succ (M f_star : ℝ) (f : H → ℝ) (g : H → H) (x₀ : H) (t : ℕ) :
    spsSafeDetIter M f_star f g x₀ (t + 1) =
      spsSafeStep M f_star f (g (spsSafeDetIter M f_star f g x₀ t))
        (spsSafeDetIter M f_star f g x₀ t) := by rfl

/-- For a single-component (`n = 1`) objective, the pathwise safeguarded SPS iterate sequence
coincides with the deterministic safeguarded subgradient iterate sequence `spsSafeDetIter`. -/
theorem spsSafePathIter_fin1_eq_spsSafeDetIter (M f_star : ℝ) (f : H → ℝ) (g : H → H)
    (idx : ℕ → Fin 1) (x₀ : H) (t : ℕ) :
    spsSafePathIter M (fun _ : Fin 1 ↦ f) (fun _ ↦ f_star) (fun _ ↦ g) idx x₀ t =
      spsSafeDetIter M f_star f g x₀ t := by
  induction t with
  | zero => simp
  | succ t ih => simp [ih]

end DeterministicSsmDefs

section DeterministicSsmConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma sum_spsSafeDetIter_sub_sq_le
    {f : H → ℝ} {g : H → H} {xStar : H} {G M : ℝ} (x₀ : H) (T : ℕ)
    (hf_lip : ∀ u v, |f u - f v| ≤ G * ‖u - v‖) (hxStar : ∀ u, f xStar ≤ f u)
    (hg : ∀ u, g u ∈ hilbertSubdiff f u) (hM : 0 < M) :
    ∑ t ∈ Finset.range T, (f (spsSafeDetIter M (f xStar) f g x₀ t) - f xStar) ^ 2 ≤
      max (G ^ 2) M * ‖x₀ - xStar‖ ^ 2 := by
  set K := max (G ^ 2) M
  have hK_pos : 0 < K := lt_of_lt_of_le hM (le_max_right _ _)
  let x := spsSafeDetIter M (f xStar) f g x₀
  have htele : ∀ m : ℕ, ∑ t ∈ Finset.range m, (f (x t) - f xStar) ^ 2 ≤
      K * ‖x₀ - xStar‖ ^ 2 - K * ‖x m - xStar‖ ^ 2 := fun m ↦ by
    induction m with
    | zero => simp [x]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hstep := norm_spsSafeStep_sub_sq_sub_le (xStar := xStar) hf_lip
        (hxStar (x m)) (hg (x m)) hM
      rw [sub_self, zero_pow two_ne_zero, zero_div, add_zero] at hstep
      have hmul := mul_le_mul_of_nonneg_left hstep hK_pos.le
      have hrw : K * (-(f (x m) - f xStar) ^ 2 / K) = -(f (x m) - f xStar) ^ 2 := by
        have := hK_pos.ne'; field_simp
      have hsucc : x (m + 1) = spsSafeStep M (f xStar) f (g (x m)) (x m) :=
        spsSafeDetIter_succ M (f xStar) f g x₀ m
      rw [hsucc]; linarith
  linarith [htele T, mul_nonneg hK_pos.le (sq_nonneg ‖x T - xStar‖)]

/-- Deterministic safeguarded subgradient best-iterate rate: when `xStar` minimizes a `G`-Lipschitz
objective `f`, `g u ∈ hilbertSubdiff f u` for all `u`, `0 < M`, and `0 < T`,
`min_{t < T} (f(x^t) - f(xStar)) ≤ √(max (G ^ 2) M) * ‖x₀ - xStar‖ / √T`. -/
theorem inf'_spsSafeDetIter_sub_le
    {f : H → ℝ} {g : H → H} {xStar : H} {G M : ℝ} (x₀ : H) {T : ℕ}
    (hf_lip : ∀ u v, |f u - f v| ≤ G * ‖u - v‖)
    (hxStar : ∀ u, f xStar ≤ f u)
    (hg : ∀ u, g u ∈ hilbertSubdiff f u)
    (hM : 0 < M)
    (hT : 0 < T) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.2 hT.ne')
        (fun t ↦ f (spsSafeDetIter M (f xStar) f g x₀ t) - f xStar) ≤
      Real.sqrt (max (G ^ 2) M) * ‖x₀ - xStar‖ / Real.sqrt T := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hK_nn : 0 ≤ max (G ^ 2) M := le_trans hM.le (le_max_right _ _)
  set m := (Finset.range T).inf' (Finset.nonempty_range_iff.2 hT.ne')
    (fun t ↦ f (spsSafeDetIter M (f xStar) f g x₀ t) - f xStar)
  have hm_nn : 0 ≤ m := Finset.le_inf' _ _ fun _ _ ↦ sub_nonneg.mpr (hxStar _)
  have hsum_low : (T : ℝ) * m ^ 2 ≤
      ∑ t ∈ Finset.range T, (f (spsSafeDetIter M (f xStar) f g x₀ t) - f xStar) ^ 2 := by
    calc (T : ℝ) * m ^ 2 = ∑ _t ∈ Finset.range T, m ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun _ ht ↦ pow_le_pow_left₀ hm_nn (Finset.inf'_le _ ht) 2
  have hm_sq : m ^ 2 ≤ max (G ^ 2) M * ‖x₀ - xStar‖ ^ 2 / T := by
    rw [le_div_iff₀ hT_pos]; linarith [sum_spsSafeDetIter_sub_sq_le x₀ T hf_lip hxStar hg hM]
  calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm_nn).symm
    _ ≤ Real.sqrt (max (G ^ 2) M * ‖x₀ - xStar‖ ^ 2 / T) := Real.sqrt_le_sqrt hm_sq
    _ = Real.sqrt (max (G ^ 2) M) * ‖x₀ - xStar‖ / Real.sqrt T := by
        rw [Real.sqrt_div (mul_nonneg hK_nn (sq_nonneg _)), Real.sqrt_mul hK_nn,
          Real.sqrt_sq (norm_nonneg _)]

/-- Deterministic safeguarded subgradient Cesàro average rate: for a globally convex, `G`-Lipschitz
objective `f` minimized at `xStar`, `0 < M`, and `0 < T`,
`f(x̄^T) - f(xStar) ≤ √(max (G ^ 2) M) * ‖x₀ - xStar‖ / √T`. -/
theorem spsSafeDetIter_cesaro_sub_le
    {f : H → ℝ} {g : H → H} {xStar : H} {G M : ℝ} (x₀ : H) {T : ℕ}
    (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_lip : ∀ u v, |f u - f v| ≤ G * ‖u - v‖)
    (hxStar : ∀ u, f xStar ≤ f u)
    (hg : ∀ u, g u ∈ hilbertSubdiff f u)
    (hM : 0 < M)
    (hT : 0 < T) :
    f (iterateAvg (spsSafeDetIter M (f xStar) f g x₀) T) - f xStar ≤
      Real.sqrt (max (G ^ 2) M) * ‖x₀ - xStar‖ / Real.sqrt T := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hK_nn : 0 ≤ max (G ^ 2) M := le_trans hM.le (le_max_right _ _)
  let x := spsSafeDetIter M (f xStar) f g x₀
  have hjensen : f (iterateAvg x T) ≤ (∑ t ∈ Finset.range T, f (x t)) / T := by
    simpa [empiricalRisk_def] using
      empiricalRisk_iterateAvg_le (f := fun _ : Fin 1 ↦ f) (fun _ ↦ hf_conv) x hT
  have havg_le :
      f (iterateAvg x T) - f xStar ≤ (∑ t ∈ Finset.range T, (f (x t) - f xStar)) / T := by
    have hconst : (∑ _t ∈ Finset.range T, f xStar) / T = f xStar := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hT_pos.ne']
    rw [Finset.sum_sub_distrib, sub_div, hconst]; linarith
  calc f (iterateAvg x T) - f xStar
      ≤ (∑ t ∈ Finset.range T, (f (x t) - f xStar)) / T := havg_le
    _ ≤ Real.sqrt ((∑ t ∈ Finset.range T, (f (x t) - f xStar) ^ 2) / T) :=
        avg_range_le_sqrt_avg_sq hT fun t ↦ f (x t) - f xStar
    _ ≤ Real.sqrt (max (G ^ 2) M * ‖x₀ - xStar‖ ^ 2 / T) := Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_right (sum_spsSafeDetIter_sub_sq_le x₀ T hf_lip hxStar hg hM)
          hT_pos.le)
    _ = Real.sqrt (max (G ^ 2) M) * ‖x₀ - xStar‖ / Real.sqrt T := by
        rw [Real.sqrt_div (mul_nonneg hK_nn (sq_nonneg _)), Real.sqrt_mul hK_nn,
          Real.sqrt_sq (norm_nonneg _)]

end DeterministicSsmConvergence

/-! ### Prior-work theoretical comparison bounds for nonsmooth stochastic Polyak methods -/

section PriorWorkDefs

variable {H : Type*} [SeminormedAddCommGroup H]

/-- Oracle-value positive-part Polyak step size `max (f x - f_star) 0 / ‖g‖ ^ 2` (`SPS*`) of
Garrigos, Gower, and Schaipp (2023). -/
noncomputable def spsStarStepsize (f_star : ℝ) (f : H → ℝ) (g x : H) : ℝ :=
  max (f x - f_star) 0 / ‖g‖ ^ 2

theorem spsStarStepsize_def (f_star : ℝ) (f : H → ℝ) (g x : H) :
    spsStarStepsize f_star f g x = max (f x - f_star) 0 / ‖g‖ ^ 2 := by rfl

@[simp, grind =]
theorem spsStarStepsize_zero_grad (f_star : ℝ) (f : H → ℝ) (x : H) :
    spsStarStepsize f_star f (0 : H) x = 0 := by simp [spsStarStepsize_def]

/-- `spsStarStepsize` is unconditionally nonnegative. -/
theorem spsStarStepsize_nonneg (f_star : ℝ) (f : H → ℝ) (g x : H) :
    0 ≤ spsStarStepsize f_star f g x := div_nonneg (le_max_right _ _) (sq_nonneg ‖g‖)

/-- When `M = 0`, `spsSafeStepsize` coincides with `TauCeti.polyakStepsize 1`. -/
theorem spsSafeStepsize_zero_M_eq_polyakStepsize (ℓ_star : ℝ) (f : H → ℝ) (g x : H) :
    spsSafeStepsize 0 ℓ_star f g x = TauCeti.polyakStepsize 1 ℓ_star f g x := by
  rw [spsSafeStepsize_zero_M, TauCeti.polyakStepsize_def, one_mul]

/-- `spsStarStepsize` is the positive part `max (TauCeti.polyakStepsize 1 f_star f g x) 0`. -/
theorem spsStarStepsize_eq_max_polyakStepsize (f_star : ℝ) (f : H → ℝ) (g x : H) :
    spsStarStepsize f_star f g x = max (TauCeti.polyakStepsize 1 f_star f g x) 0 := by
  rw [spsStarStepsize_def, TauCeti.polyakStepsize_def, one_mul]
  rcases le_total (f x - f_star) 0 with h | h
  · rw [max_eq_right h, zero_div, max_eq_right (div_nonpos_of_nonpos_of_nonneg h (sq_nonneg _))]
  · rw [max_eq_left h, max_eq_left (div_nonneg h (sq_nonneg _))]

/-- When `f_star ≤ f x`, `spsStarStepsize` coincides with `TauCeti.polyakStepsize 1`. -/
theorem spsStarStepsize_eq_polyakStepsize_of_le {f_star : ℝ} {f : H → ℝ} (g : H) {x : H}
    (hx : f_star ≤ f x) :
    spsStarStepsize f_star f g x = TauCeti.polyakStepsize 1 f_star f g x := by
  rw [spsStarStepsize_def, TauCeti.polyakStepsize_def, one_mul, max_eq_left (sub_nonneg.mpr hx)]

variable [NormedSpace ℝ H]

/-- Pathwise uncapped Stochastic Polyak Step-Size iterate sequence
`x^{t+1} = TauCeti.polyakStep 1 (ℓ (idx t)) (f (idx t)) (g (idx t) x^t) x^t`
of Loizou, Vaswani, Laradji, and Lacoste-Julien (2021). -/
noncomputable def loizouSpsPathIter {n : ℕ} (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) : ℕ → H :=
  Nat.rec x₀ fun t x ↦ TauCeti.polyakStep 1 (ℓ (idx t)) (f (idx t)) (g (idx t) x) x

theorem loizouSpsPathIter_def {n : ℕ} (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) :
    loizouSpsPathIter f ℓ g idx x₀ =
      Nat.rec x₀ fun t x ↦ TauCeti.polyakStep 1 (ℓ (idx t)) (f (idx t)) (g (idx t) x) x := by rfl

@[simp, grind =]
theorem loizouSpsPathIter_zero {n : ℕ} (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) : loizouSpsPathIter f ℓ g idx x₀ 0 = x₀ := by
  rfl

@[simp, grind =]
theorem loizouSpsPathIter_succ {n : ℕ} (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) :
    loizouSpsPathIter f ℓ g idx x₀ (t + 1) =
      TauCeti.polyakStep 1 (ℓ (idx t)) (f (idx t))
        (g (idx t) (loizouSpsPathIter f ℓ g idx x₀ t)) (loizouSpsPathIter f ℓ g idx x₀ t) := by rfl

/-- `loizouSpsPathIter` at step `t` depends on `idx` only at times `s < t`. -/
theorem loizouSpsPathIter_congr {n : ℕ} (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) {idx₁ idx₂ : ℕ → Fin n} (x₀ : H) {t : ℕ}
    (h : ∀ s < t, idx₁ s = idx₂ s) :
    loizouSpsPathIter f ℓ g idx₁ x₀ t = loizouSpsPathIter f ℓ g idx₂ x₀ t :=
  markovIter_congr (fun i x ↦ TauCeti.polyakStep 1 (ℓ i) (f i) (g i x) x) x₀ h

/-- Stochastic uncapped SPS iterate process driven by random sample indices `ξ : ℕ → Ω → Fin n`. -/
noncomputable def loizouSpsIter {Ω : Type*} {n : ℕ} (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) : H :=
  loizouSpsPathIter f ℓ g (fun s ↦ ξ s ω) x₀ t

theorem loizouSpsIter_def {Ω : Type*} {n : ℕ} (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) :
    loizouSpsIter f ℓ g ξ x₀ t ω = loizouSpsPathIter f ℓ g (fun s ↦ ξ s ω) x₀ t := by rfl

@[simp, grind =]
theorem loizouSpsIter_zero {Ω : Type*} {n : ℕ} (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (ω : Ω) :
    loizouSpsIter f ℓ g ξ x₀ 0 ω = x₀ := by rfl

@[simp, grind =]
theorem loizouSpsIter_succ {Ω : Type*} {n : ℕ} (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) :
    loizouSpsIter f ℓ g ξ x₀ (t + 1) ω =
      TauCeti.polyakStep 1 (ℓ (ξ t ω)) (f (ξ t ω))
        (g (ξ t ω) (loizouSpsIter f ℓ g ξ x₀ t ω)) (loizouSpsIter f ℓ g ξ x₀ t ω) := by rfl

/-- Single `SPS*` subgradient step `x - spsStarStepsize f_star f g x • g`. -/
noncomputable def spsStarStep (f_star : ℝ) (f : H → ℝ) (g x : H) : H :=
  x - spsStarStepsize f_star f g x • g

theorem spsStarStep_def (f_star : ℝ) (f : H → ℝ) (g x : H) :
    spsStarStep f_star f g x = x - spsStarStepsize f_star f g x • g := by rfl

@[simp, grind =]
theorem spsStarStep_zero_grad (f_star : ℝ) (f : H → ℝ) (x : H) :
    spsStarStep f_star f (0 : H) x = x := by simp [spsStarStep_def]

/-- Pathwise `SPS*` iterate sequence driven by sample indices `idx : ℕ → Fin n`, using the
component oracle values `f (idx t) xStar`. -/
noncomputable def spsStarPathIter {n : ℕ} (f : Fin n → H → ℝ) (xStar : H)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) : ℕ → H :=
  Nat.rec x₀ fun t x ↦ spsStarStep (f (idx t) xStar) (f (idx t)) (g (idx t) x) x

theorem spsStarPathIter_def {n : ℕ} (f : Fin n → H → ℝ) (xStar : H)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) :
    spsStarPathIter f xStar g idx x₀ =
      Nat.rec x₀ fun t x ↦ spsStarStep (f (idx t) xStar) (f (idx t)) (g (idx t) x) x := by rfl

@[simp, grind =]
theorem spsStarPathIter_zero {n : ℕ} (f : Fin n → H → ℝ) (xStar : H)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) : spsStarPathIter f xStar g idx x₀ 0 = x₀ := by
  rfl

@[simp, grind =]
theorem spsStarPathIter_succ {n : ℕ} (f : Fin n → H → ℝ) (xStar : H)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) :
    spsStarPathIter f xStar g idx x₀ (t + 1) =
      spsStarStep (f (idx t) xStar) (f (idx t))
        (g (idx t) (spsStarPathIter f xStar g idx x₀ t)) (spsStarPathIter f xStar g idx x₀ t) := by
  rfl

/-- `spsStarPathIter` at step `t` depends on `idx` only at times `s < t`. -/
theorem spsStarPathIter_congr {n : ℕ} (f : Fin n → H → ℝ) (xStar : H)
    (g : Fin n → H → H) {idx₁ idx₂ : ℕ → Fin n} (x₀ : H) {t : ℕ}
    (h : ∀ s < t, idx₁ s = idx₂ s) :
    spsStarPathIter f xStar g idx₁ x₀ t = spsStarPathIter f xStar g idx₂ x₀ t :=
  markovIter_congr (fun i x ↦ spsStarStep (f i xStar) (f i) (g i x) x) x₀ h

/-- Stochastic `SPS*` iterate process driven by random sample indices `ξ : ℕ → Ω → Fin n`. -/
noncomputable def spsStarIter {Ω : Type*} {n : ℕ} (f : Fin n → H → ℝ) (xStar : H)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) : H :=
  spsStarPathIter f xStar g (fun s ↦ ξ s ω) x₀ t

theorem spsStarIter_def {Ω : Type*} {n : ℕ} (f : Fin n → H → ℝ) (xStar : H)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) :
    spsStarIter f xStar g ξ x₀ t ω = spsStarPathIter f xStar g (fun s ↦ ξ s ω) x₀ t := by rfl

@[simp, grind =]
theorem spsStarIter_zero {Ω : Type*} {n : ℕ} (f : Fin n → H → ℝ) (xStar : H)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (ω : Ω) :
    spsStarIter f xStar g ξ x₀ 0 ω = x₀ := by rfl

@[simp, grind =]
theorem spsStarIter_succ {Ω : Type*} {n : ℕ} (f : Fin n → H → ℝ) (xStar : H)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) :
    spsStarIter f xStar g ξ x₀ (t + 1) ω =
      spsStarStep (f (ξ t ω) xStar) (f (ξ t ω))
        (g (ξ t ω) (spsStarIter f xStar g ξ x₀ t ω)) (spsStarIter f xStar g ξ x₀ t ω) := by rfl

/-- Pathwise capped Stochastic Polyak Step-Size (`SPS_max`) iterate sequence
`x^{t+1} = TauCeti.spsStep 1 γ_b (ℓ (idx t)) (f (idx t)) (g (idx t) x^t) x^t`
analyzed in the nonsmooth convex–Lipschitz setting by Orabona and Lozano (2025). -/
noncomputable def spsMaxPathIter {n : ℕ} (γ_b : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) : ℕ → H :=
  Nat.rec x₀ fun t x ↦ TauCeti.spsStep 1 γ_b (ℓ (idx t)) (f (idx t)) (g (idx t) x) x

theorem spsMaxPathIter_def {n : ℕ} (γ_b : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) :
    spsMaxPathIter γ_b f ℓ g idx x₀ =
      Nat.rec x₀ fun t x ↦ TauCeti.spsStep 1 γ_b (ℓ (idx t)) (f (idx t)) (g (idx t) x) x := by
  rfl

@[simp, grind =]
theorem spsMaxPathIter_zero {n : ℕ} (γ_b : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) : spsMaxPathIter γ_b f ℓ g idx x₀ 0 = x₀ := by
  rfl

@[simp, grind =]
theorem spsMaxPathIter_succ {n : ℕ} (γ_b : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (idx : ℕ → Fin n) (x₀ : H) (t : ℕ) :
    spsMaxPathIter γ_b f ℓ g idx x₀ (t + 1) =
      TauCeti.spsStep 1 γ_b (ℓ (idx t)) (f (idx t))
        (g (idx t) (spsMaxPathIter γ_b f ℓ g idx x₀ t)) (spsMaxPathIter γ_b f ℓ g idx x₀ t) := by
  rfl

/-- `spsMaxPathIter` at step `t` depends on `idx` only at times `s < t`. -/
theorem spsMaxPathIter_congr {n : ℕ} (γ_b : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) {idx₁ idx₂ : ℕ → Fin n} (x₀ : H) {t : ℕ}
    (h : ∀ s < t, idx₁ s = idx₂ s) :
    spsMaxPathIter γ_b f ℓ g idx₁ x₀ t = spsMaxPathIter γ_b f ℓ g idx₂ x₀ t :=
  markovIter_congr (fun i x ↦ TauCeti.spsStep 1 γ_b (ℓ i) (f i) (g i x) x) x₀ h

/-- Stochastic capped SPS (`SPS_max`) iterate process driven by random indices
`ξ : ℕ → Ω → Fin n`. -/
noncomputable def spsMaxIter {Ω : Type*} {n : ℕ} (γ_b : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) : H :=
  spsMaxPathIter γ_b f ℓ g (fun s ↦ ξ s ω) x₀ t

theorem spsMaxIter_def {Ω : Type*} {n : ℕ} (γ_b : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) :
    spsMaxIter γ_b f ℓ g ξ x₀ t ω = spsMaxPathIter γ_b f ℓ g (fun s ↦ ξ s ω) x₀ t := by rfl

@[simp, grind =]
theorem spsMaxIter_zero {Ω : Type*} {n : ℕ} (γ_b : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (ω : Ω) :
    spsMaxIter γ_b f ℓ g ξ x₀ 0 ω = x₀ := by rfl

@[simp, grind =]
theorem spsMaxIter_succ {Ω : Type*} {n : ℕ} (γ_b : ℝ) (f : Fin n → H → ℝ) (ℓ : Fin n → ℝ)
    (g : Fin n → H → H) (ξ : ℕ → Ω → Fin n) (x₀ : H) (t : ℕ) (ω : Ω) :
    spsMaxIter γ_b f ℓ g ξ x₀ (t + 1) ω =
      TauCeti.spsStep 1 γ_b (ℓ (ξ t ω)) (f (ξ t ω))
        (g (ξ t ω) (spsMaxIter γ_b f ℓ g ξ x₀ t ω)) (spsMaxIter γ_b f ℓ g ξ x₀ t ω) := by rfl

end PriorWorkDefs

section PriorWorkConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_loizouStep_sub_sq_sub_le {G ℓ_star : ℝ} {f : H → ℝ} {g x xStar : H}
    (hf_lip : ∀ u v, |f u - f v| ≤ G * ‖u - v‖) (hℓ : ℓ_star ≤ f x)
    (hg : g ∈ hilbertSubdiff f x) (h_inter : f xStar = ℓ_star) :
    (f x - f xStar) ^ 2 / G ^ 2 +
      (‖TauCeti.polyakStep 1 ℓ_star f g x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2) ≤ 0 := by
  rcases eq_or_ne g 0 with rfl | hg_ne
  · have hle := sub_le_inner_of_mem_hilbertSubdiff (z := xStar) hg
    rw [inner_zero_left] at hle
    simp [show f x - f xStar = 0 by linarith]
  · have hstep := TauCeti.norm_polyakStep_sub_sq_le (z := xStar) zero_le_one
      (hilbertSubdiff_def f x ▸ hg) h_inter.le hℓ
    have hgn_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg_ne)
    have hdiv : (f x - f xStar) ^ 2 / G ^ 2 ≤ (f x - ℓ_star) ^ 2 / ‖g‖ ^ 2 := by
      rw [h_inter]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hgn_pos
        (norm_sq_le_of_mem_hilbertSubdiff_of_lip hf_lip hg)
    linarith [show (1 : ℝ) * (2 - 1) * (f x - ℓ_star) ^ 2 / ‖g‖ ^ 2 =
      (f x - ℓ_star) ^ 2 / ‖g‖ ^ 2 by ring]

/-- Uncapped Stochastic Polyak Step-Size Cesàro convergence under interpolation (Loizou, Vaswani,
Laradji, and Lacoste-Julien, 2021): for globally convex, `G`-Lipschitz components (`0 ≤ G`) with
lower bounds `ℓ i ≤ f i u` satisfying interpolation `f i xStar = ℓ i` for all `i`,
`𝔼[f(x̄^T) - f(xStar)] ≤ G * ‖x₀ - xStar‖ / √T`. -/
theorem integral_empiricalRisk_loizouSpsIter_cesaro_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → H → ℝ} {ℓ : Fin n → ℝ} {g : Fin n → H → H}
    {xStar : H} {G : ℝ} {ξ : ℕ → Ω → Fin n} (x₀ : H) {T : ℕ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hG : 0 ≤ G)
    (hℓ : ∀ i u, ℓ i ≤ f i u)
    (hg : ∀ i u, g i u ∈ hilbertSubdiff (f i) u)
    (h_inter : ∀ i, f i xStar = ℓ i)
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹)
    (hT : 0 < T) :
    ∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ loizouSpsIter f ℓ g ξ x₀ t ω) T) -
        empiricalRisk f xStar) ∂μ ≤
      G * ‖x₀ - xStar‖ / Real.sqrt T := by
  rcases hG.eq_or_lt with rfl | hG_pos
  · have hzero : ∀ u, empiricalRisk f u - empiricalRisk f xStar = 0 := fun u ↦ by
      have habs := abs_empiricalRisk_sub_le hf_lip u xStar
      rwa [zero_mul, abs_nonpos_iff] at habs
    simp [hzero]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hG2_pos : 0 < G ^ 2 := sq_pos_of_pos hG_pos
    let step : Fin n → H → H := fun i x ↦ TauCeti.polyakStep 1 (ℓ i) (f i) (g i x) x
    have hmarkov : ∀ t ω, loizouSpsIter f ℓ g ξ x₀ t ω = markovIter step (fun s ↦ ξ s ω) x₀ t :=
      fun t ω ↦ by rw [loizouSpsIter_def, loizouSpsPathIter_def]; rfl
    have hpw : ∀ x : H, (empiricalRisk f x - empiricalRisk f xStar) ^ 2 / G ^ 2 +
        (∑ i : Fin n, (‖step i x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2)) / n ≤ 0 := fun x ↦ by
      have hsum : (∑ i : Fin n, ((f i x - f i xStar) ^ 2 / G ^ 2 +
          (‖step i x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2))) / n ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (Finset.sum_nonpos fun i _ ↦
            norm_loizouStep_sub_sq_sub_le (hf_lip i) (hℓ i x) (hg i x) (h_inter i)) hn_pos.le
      have hsplit : (∑ i : Fin n, ((f i x - f i xStar) ^ 2 / G ^ 2 +
          (‖step i x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2))) / n =
          ((∑ i : Fin n, (f i x - f i xStar) ^ 2) / n) / G ^ 2 +
            (∑ i : Fin n, (‖step i x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2)) / n := by
        rw [Finset.sum_add_distrib, add_div, ← Finset.sum_div, div_right_comm]
      have hdiff : empiricalRisk f x - empiricalRisk f xStar =
          (∑ i : Fin n, (f i x - f i xStar)) / n := by
        simp only [empiricalRisk_def, ← sub_div, Finset.sum_sub_distrib]
      have hjensen : (empiricalRisk f x - empiricalRisk f xStar) ^ 2 / G ^ 2 ≤
          ((∑ i : Fin n, (f i x - f i xStar) ^ 2) / n) / G ^ 2 := by
        rw [hdiff]; exact div_le_div_of_nonneg_right (sq_avg_fin_le_avg_sq _) hG2_pos.le
      linarith
    have htele := sum_integral_le_of_avg_le (μ := μ) (step := step) (x₀ := x₀) (xStar := xStar)
      hξ_meas hξ_indep hξ_unif hpw T
    simp only [← hmarkov, integral_div, ← Finset.sum_div, mul_zero, add_zero] at htele
    have hsum : ∑ t ∈ Finset.range T,
        ∫ ω, (empiricalRisk f (loizouSpsIter f ℓ g ξ x₀ t ω) - empiricalRisk f xStar) ^ 2 ∂μ ≤
        G ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left htele hG2_pos.le
      rwa [mul_div_cancel₀ _ hG2_pos.ne'] at hmul
    have hrms := integral_empiricalRisk_cesaro_le_sqrt_avg_sq (μ := μ) (f := f) (xStar := xStar)
      step x₀ hf_conv hξ_meas hT
    simp_rw [← hmarkov] at hrms
    calc ∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ loizouSpsIter f ℓ g ξ x₀ t ω) T) -
            empiricalRisk f xStar) ∂μ
        ≤ Real.sqrt (G ^ 2 * ‖x₀ - xStar‖ ^ 2 / T) :=
          hrms.trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsum hT_pos.le))
      _ = G * ‖x₀ - xStar‖ / Real.sqrt T := by
          rw [Real.sqrt_div (mul_nonneg hG2_pos.le (sq_nonneg _)),
            Real.sqrt_mul hG2_pos.le, Real.sqrt_sq hG_pos.le, Real.sqrt_sq (norm_nonneg _)]

private lemma norm_spsStarStep_sub_sq_sub_le {G : ℝ} {f : H → ℝ} {g x xStar : H}
    (hf_lip : ∀ u v, |f u - f v| ≤ G * ‖u - v‖) (hg : g ∈ hilbertSubdiff f x) :
    max (f x - f xStar) 0 ^ 2 / G ^ 2 +
      (‖spsStarStep (f xStar) f g x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2) ≤ 0 := by
  rcases le_or_gt (f x - f xStar) 0 with hle | hgt
  · simp [spsStarStep_def, spsStarStepsize_def, max_eq_right hle]
  · have hg_ne : g ≠ 0 := by
      rintro rfl
      have hsub := sub_le_inner_of_mem_hilbertSubdiff (z := xStar) hg
      rw [inner_zero_left] at hsub; linarith
    have hgn_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg_ne)
    have hmax : max (f x - f xStar) 0 = f x - f xStar := max_eq_left hgt.le
    have hinner : f x - f xStar ≤ ⟪g, x - xStar⟫_ℝ := sub_le_inner_of_mem_hilbertSubdiff hg
    set γ := (f x - f xStar) / ‖g‖ ^ 2
    have hγ_pos : 0 < γ := div_pos hgt hgn_pos
    rw [spsStarStep_def, TauCeti.norm_sub_smul_sub_sq, spsStarStepsize_def, hmax]
    have hmul : -2 * γ * ⟪g, x - xStar⟫_ℝ ≤ -2 * γ * (f x - f xStar) := by nlinarith
    have halg : -2 * γ * (f x - f xStar) + γ ^ 2 * ‖g‖ ^ 2 = -((f x - f xStar) ^ 2 / ‖g‖ ^ 2) := by
      have := hgn_pos.ne'; simp only [γ]; field_simp; ring
    have hdiv : (f x - f xStar) ^ 2 / G ^ 2 ≤ (f x - f xStar) ^ 2 / ‖g‖ ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) hgn_pos
        (norm_sq_le_of_mem_hilbertSubdiff_of_lip hf_lip hg)
    linarith

/-- Oracle-value `SPS*` Cesàro convergence without interpolation (Garrigos, Gower, and Schaipp,
2023): for globally convex, `G`-Lipschitz components (`0 ≤ G`), subgradient selections `g i`,
i.i.d. uniform draws `ξ`, horizon `0 < T`, and any reference point `xStar : H`,
`𝔼[f(x̄^T) - f(xStar)] ≤ G * ‖x₀ - xStar‖ / √T`. -/
theorem integral_empiricalRisk_spsStarIter_cesaro_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → H → ℝ} {xStar : H} {g : Fin n → H → H}
    {G : ℝ} {ξ : ℕ → Ω → Fin n} (x₀ : H) {T : ℕ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hG : 0 ≤ G)
    (hg : ∀ i u, g i u ∈ hilbertSubdiff (f i) u)
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹)
    (hT : 0 < T) :
    ∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ spsStarIter f xStar g ξ x₀ t ω) T) -
        empiricalRisk f xStar) ∂μ ≤
      G * ‖x₀ - xStar‖ / Real.sqrt T := by
  rcases hG.eq_or_lt with rfl | hG_pos
  · have hzero : ∀ u, empiricalRisk f u - empiricalRisk f xStar = 0 := fun u ↦ by
      have habs := abs_empiricalRisk_sub_le hf_lip u xStar
      rwa [zero_mul, abs_nonpos_iff] at habs
    simp [hzero]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hG2_pos : 0 < G ^ 2 := sq_pos_of_pos hG_pos
    let step : Fin n → H → H := fun i x ↦ spsStarStep (f i xStar) (f i) (g i x) x
    have hmarkov : ∀ t ω, spsStarIter f xStar g ξ x₀ t ω = markovIter step (fun s ↦ ξ s ω) x₀ t :=
      fun t ω ↦ by rw [spsStarIter_def, spsStarPathIter_def]; rfl
    have hpw : ∀ x : H, max (empiricalRisk f x - empiricalRisk f xStar) 0 ^ 2 / G ^ 2 +
        (∑ i : Fin n, (‖step i x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2)) / n ≤ 0 := fun x ↦ by
      have hsum : (∑ i : Fin n, (max (f i x - f i xStar) 0 ^ 2 / G ^ 2 +
          (‖step i x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2))) / n ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (Finset.sum_nonpos fun i _ ↦ norm_spsStarStep_sub_sq_sub_le (hf_lip i) (hg i x))
          hn_pos.le
      have hsplit : (∑ i : Fin n, (max (f i x - f i xStar) 0 ^ 2 / G ^ 2 +
          (‖step i x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2))) / n =
          ((∑ i : Fin n, max (f i x - f i xStar) 0 ^ 2) / n) / G ^ 2 +
            (∑ i : Fin n, (‖step i x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2)) / n := by
        rw [Finset.sum_add_distrib, add_div, ← Finset.sum_div, div_right_comm]
      have hmax_le : max (empiricalRisk f x - empiricalRisk f xStar) 0 ≤
          (∑ i : Fin n, max (f i x - f i xStar) 0) / n := by
        have hdiff : empiricalRisk f x - empiricalRisk f xStar =
            (∑ i : Fin n, (f i x - f i xStar)) / n := by
          simp only [empiricalRisk_def, ← sub_div, Finset.sum_sub_distrib]
        rw [hdiff]
        exact max_le (div_le_div_of_nonneg_right
            (Finset.sum_le_sum fun _ _ ↦ le_max_left _ _) hn_pos.le)
          (div_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) hn_pos.le)
      have hjensen : max (empiricalRisk f x - empiricalRisk f xStar) 0 ^ 2 / G ^ 2 ≤
          ((∑ i : Fin n, max (f i x - f i xStar) 0 ^ 2) / n) / G ^ 2 :=
        div_le_div_of_nonneg_right ((pow_le_pow_left₀ (le_max_right _ _) hmax_le 2).trans
          (sq_avg_fin_le_avg_sq fun i ↦ max (f i x - f i xStar) 0)) hG2_pos.le
      linarith
    have htele := sum_integral_le_of_avg_le (μ := μ) (step := step) (x₀ := x₀) (xStar := xStar)
      hξ_meas hξ_indep hξ_unif hpw T
    simp only [← hmarkov, integral_div, ← Finset.sum_div, mul_zero, add_zero] at htele
    have hsum : ∑ t ∈ Finset.range T,
        ∫ ω, max (empiricalRisk f (spsStarIter f xStar g ξ x₀ t ω) -
          empiricalRisk f xStar) 0 ^ 2 ∂μ ≤ G ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left htele hG2_pos.le
      rwa [mul_div_cancel₀ _ hG2_pos.ne'] at hmul
    have hces := integral_empiricalRisk_cesaro_le_avg (μ := μ) (f := f) (xStar := xStar)
      step x₀ hf_conv hξ_meas hT
    simp_rw [← hmarkov] at hces
    set avg := (∑ t ∈ Finset.range T,
      ∫ ω, (empiricalRisk f (spsStarIter f xStar g ξ x₀ t ω) - empiricalRisk f xStar) ∂μ) / T
    have hpos_sq : max avg 0 ^ 2 ≤ G ^ 2 * ‖x₀ - xStar‖ ^ 2 / T := by
      refine (posPart_avg_range_sq_le_avg_posPart_sq hT _).trans
        ((div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ ↦ ?_) hT_pos.le).trans
          (div_le_div_of_nonneg_right hsum hT_pos.le))
      refine posPart_integral_sq_le_integral_posPart_sq ?_ ?_
      · simpa only [hmarkov] using integrable_markovIter_comp step x₀ hξ_meas t
          (fun u ↦ empiricalRisk f u - empiricalRisk f xStar)
      · simpa only [hmarkov] using integrable_markovIter_comp step x₀ hξ_meas t
          (fun u ↦ max (empiricalRisk f u - empiricalRisk f xStar) 0 ^ 2)
    calc ∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ spsStarIter f xStar g ξ x₀ t ω) T) -
            empiricalRisk f xStar) ∂μ
        ≤ max avg 0 := hces.trans (le_max_left _ _)
      _ = Real.sqrt (max avg 0 ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
      _ ≤ Real.sqrt (G ^ 2 * ‖x₀ - xStar‖ ^ 2 / T) := Real.sqrt_le_sqrt hpos_sq
      _ = G * ‖x₀ - xStar‖ / Real.sqrt T := by
          rw [Real.sqrt_div (mul_nonneg hG2_pos.le (sq_nonneg _)),
            Real.sqrt_mul hG2_pos.le, Real.sqrt_sq hG_pos.le, Real.sqrt_sq (norm_nonneg _)]

private lemma norm_spsMaxStep_sub_sq_add_mul_le
    {G γ_b ℓ_star θ : ℝ} {f : H → ℝ} {g x xStar : H}
    (hf_lip : ∀ u v, |f u - f v| ≤ G * ‖u - v‖) (hG : 0 < G) (hℓ_x : ℓ_star ≤ f x)
    (hℓ_star : ℓ_star ≤ f xStar) (hg : g ∈ hilbertSubdiff f x) (hγ_b : 0 < γ_b)
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ γ_b) :
    θ * (f x - f xStar) + (‖TauCeti.spsStep 1 γ_b ℓ_star f g x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2) ≤
      θ ^ 2 * G ^ 2 / 4 + 2 * γ_b * (f xStar - ℓ_star) := by
  have hv_nn : 0 ≤ f xStar - ℓ_star := sub_nonneg.mpr hℓ_star
  rcases eq_or_ne g 0 with rfl | hg_ne
  · have hsub := sub_le_inner_of_mem_hilbertSubdiff (z := xStar) hg
    rw [inner_zero_left] at hsub
    have hmul : θ * (f x - f xStar) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ_pos.le hsub
    have hrhs_nn : 0 ≤ θ ^ 2 * G ^ 2 / 4 + 2 * γ_b * (f xStar - ℓ_star) := by positivity
    simp only [TauCeti.spsStep_zero_grad, sub_self, add_zero]; linarith
  · set α := TauCeti.spsStepsize 1 γ_b ℓ_star f g x
    set u := f x - ℓ_star
    have hu_nn : 0 ≤ u := sub_nonneg.mpr hℓ_x
    have hα_nn : 0 ≤ α := TauCeti.spsStepsize_nonneg g zero_le_one hγ_b.le hℓ_x
    have hα_cap : α ≤ γ_b := TauCeti.spsStepsize_le_cap 1 ℓ_star f g x hγ_b.le
    have hinner : f x - f xStar ≤ ⟪g, x - xStar⟫_ℝ := sub_le_inner_of_mem_hilbertSubdiff hg
    have hmul_inner : -2 * α * ⟪g, x - xStar⟫_ℝ ≤ -2 * α * u + 2 * γ_b * (f xStar - ℓ_star) := by
      nlinarith
    have hquad : α ^ 2 * ‖g‖ ^ 2 ≤ α * u := by
      have hle := TauCeti.spsStepsize_mul_norm_sq_le γ_b g zero_lt_one hℓ_x
      rw [div_one] at hle
      calc α ^ 2 * ‖g‖ ^ 2 = α * (α * ‖g‖ ^ 2) := by ring
        _ ≤ α * u := mul_le_mul_of_nonneg_left hle hα_nn
    have hgn_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg_ne)
    have hmin_le_α : min (u / G ^ 2) γ_b ≤ α := by
      rw [show α = TauCeti.spsStepsize 1 γ_b ℓ_star f g x from rfl,
        TauCeti.spsStepsize_of_ne_zero 1 γ_b ℓ_star f x hg_ne,
        TauCeti.spsUncappedStepsize_def, one_mul]
      exact min_le_min_right γ_b
        (div_le_div_of_nonneg_left hu_nn hgn_pos
          (norm_sq_le_of_mem_hilbertSubdiff_of_lip hf_lip hg))
    have hmin_prod : min (u ^ 2 / G ^ 2) (γ_b * u) ≤ α * u := by
      have hmul := mul_le_mul_of_nonneg_right hmin_le_α hu_nn
      rcases le_total (u / G ^ 2) γ_b with h | h
      · rw [min_eq_left h] at hmul
        exact (min_le_left _ _).trans (by linarith [show u ^ 2 / G ^ 2 = u / G ^ 2 * u by ring])
      · rw [min_eq_right h] at hmul; exact (min_le_right _ _).trans hmul
    have hyoung : θ * u - θ ^ 2 * G ^ 2 / 4 ≤ min (u ^ 2 / G ^ 2) (γ_b * u) := by
      refine le_min ?_ ?_
      · have hid : u ^ 2 / G ^ 2 - (θ * u - θ ^ 2 * G ^ 2 / 4) = (u / G - θ * G / 2) ^ 2 := by
          have := hG.ne'; field_simp; ring
        linarith [sq_nonneg (u / G - θ * G / 2)]
      · linarith [mul_le_mul_of_nonneg_right hθ_le hu_nn,
          show 0 ≤ θ ^ 2 * G ^ 2 / 4 by positivity]
    have hdiff_le : θ * (f x - f xStar) ≤ θ * u := by nlinarith
    rw [TauCeti.spsStep_def, TauCeti.norm_sub_smul_sub_sq]; linarith

/-- Capped Stochastic Polyak Step-Size (`SPS_max`) Cesàro convergence without interpolation
(Orabona and Lozano, 2025): for globally convex, `G`-Lipschitz components (`0 ≤ G`) with lower
bounds `ℓ i ≤ f i u`, subgradient selections `g i`, step-size cap `0 < γ_b`, i.i.d. uniform draws
`ξ`, horizon `0 < T`, and any reference point `xStar : H`,
`𝔼[f(x̄^T) - f(xStar)] ≤ G * ‖x₀ - xStar‖ / √T + ‖x₀ - xStar‖ ^ 2 / (γ_b * T) +
  2 * σ̂² + G * √(2 * γ_b * σ̂²)`, where `σ̂² = classicalSpsVariance f ℓ xStar`. -/
theorem integral_empiricalRisk_spsMaxIter_cesaro_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {f : Fin n → H → ℝ} {ℓ : Fin n → ℝ} {g : Fin n → H → H}
    {xStar : H} {G γ_b : ℝ} {ξ : ℕ → Ω → Fin n} (x₀ : H) {T : ℕ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i u v, |f i u - f i v| ≤ G * ‖u - v‖)
    (hG : 0 ≤ G)
    (hℓ : ∀ i u, ℓ i ≤ f i u)
    (hg : ∀ i u, g i u ∈ hilbertSubdiff (f i) u)
    (hγ_b : 0 < γ_b)
    (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ_unif : ∀ s (i : Fin n), μ (ξ s ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹)
    (hT : 0 < T) :
    ∫ ω, (empiricalRisk f (iterateAvg (fun t ↦ spsMaxIter γ_b f ℓ g ξ x₀ t ω) T) -
        empiricalRisk f xStar) ∂μ ≤
      G * ‖x₀ - xStar‖ / Real.sqrt T +
        ‖x₀ - xStar‖ ^ 2 / (γ_b * T) +
        2 * classicalSpsVariance f ℓ xStar +
        G * Real.sqrt (2 * γ_b * classicalSpsVariance f ℓ xStar) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hσ_nn : 0 ≤ classicalSpsVariance f ℓ xStar := by
    rw [classicalSpsVariance_def]
    exact div_nonneg (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hℓ i xStar)) hn_pos.le
  rcases hG.eq_or_lt with rfl | hG_pos
  · have hzero : ∀ u, empiricalRisk f u - empiricalRisk f xStar = 0 := fun u ↦ by
      have habs := abs_empiricalRisk_sub_le hf_lip u xStar
      rwa [zero_mul, abs_nonpos_iff] at habs
    simp only [hzero, integral_zero, zero_mul, zero_div, zero_add, add_zero]; positivity
  · let step : Fin n → H → H := fun i x ↦ TauCeti.spsStep 1 γ_b (ℓ i) (f i) (g i x) x
    have hmarkov : ∀ t ω, spsMaxIter γ_b f ℓ g ξ x₀ t ω = markovIter step (fun s ↦ ξ s ω) x₀ t :=
      fun t ω ↦ by rw [spsMaxIter_def, spsMaxPathIter_def]; rfl
    have hces := integral_empiricalRisk_cesaro_le_avg (μ := μ) (f := f) (xStar := xStar)
      step x₀ hf_conv hξ_meas hT
    simp_rw [← hmarkov] at hces
    set avg := (∑ t ∈ Finset.range T,
      ∫ ω, (empiricalRisk f (spsMaxIter γ_b f ℓ g ξ x₀ t ω) - empiricalRisk f xStar) ∂μ) / T
    set A := ‖x₀ - xStar‖ ^ 2 / T + 2 * γ_b * classicalSpsVariance f ℓ xStar
    have hθ_bound : ∀ θ : ℝ, 0 < θ → θ ≤ γ_b → avg ≤ A / θ + θ * G ^ 2 / 4 := by
      intro θ hθ_pos hθ_le
      have hpw : ∀ x : H, θ * (empiricalRisk f x - empiricalRisk f xStar) +
          (∑ i : Fin n, (‖step i x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2)) / n ≤
          θ ^ 2 * G ^ 2 / 4 + 2 * γ_b * classicalSpsVariance f ℓ xStar := fun x ↦ by
        have hsum_le : (∑ i : Fin n, (θ * (f i x - f i xStar) +
            (‖step i x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2))) / n ≤
            (∑ i : Fin n, (θ ^ 2 * G ^ 2 / 4 + 2 * γ_b * (f i xStar - ℓ i))) / n :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦
            norm_spsMaxStep_sub_sq_add_mul_le (hf_lip i) hG_pos (hℓ i x) (hℓ i xStar)
              (hg i x) hγ_b hθ_pos hθ_le) hn_pos.le
        have hlhs_eq : (∑ i : Fin n, (θ * (f i x - f i xStar) +
            (‖step i x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2))) / n =
            θ * (empiricalRisk f x - empiricalRisk f xStar) +
              (∑ i : Fin n, (‖step i x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2)) / n := by
          rw [Finset.sum_add_distrib, add_div, ← Finset.mul_sum, mul_div_assoc]; congr 2
          simp only [empiricalRisk_def, ← sub_div, Finset.sum_sub_distrib]
        have hrhs_eq : (∑ i : Fin n, (θ ^ 2 * G ^ 2 / 4 + 2 * γ_b * (f i xStar - ℓ i))) / n =
            θ ^ 2 * G ^ 2 / 4 + 2 * γ_b * classicalSpsVariance f ℓ xStar := by
          have := hn_pos.ne'
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum, classicalSpsVariance_def]; field_simp
        linarith
      have htele := sum_integral_le_of_avg_le (μ := μ) (step := step) (x₀ := x₀) (xStar := xStar)
        hξ_meas hξ_indep hξ_unif hpw T
      simp only [← hmarkov, integral_const_mul, ← Finset.mul_sum] at htele
      have hdiv := div_le_div_of_nonneg_right htele (mul_pos hθ_pos hT_pos).le
      have hlhs_rw : (θ * ∑ t ∈ Finset.range T,
          ∫ ω, (empiricalRisk f (spsMaxIter γ_b f ℓ g ξ x₀ t ω) - empiricalRisk f xStar) ∂μ) /
          (θ * T) = avg := by
        have := hθ_pos.ne'; have := hT_pos.ne'; simp only [avg]; field_simp
      have hrhs_rw : (‖x₀ - xStar‖ ^ 2 +
          (T : ℝ) * (θ ^ 2 * G ^ 2 / 4 + 2 * γ_b * classicalSpsVariance f ℓ xStar)) / (θ * T) =
          A / θ + θ * G ^ 2 / 4 := by
        have := hθ_pos.ne'; have := hT_pos.ne'; simp only [A]; field_simp; ring
      linarith
    have hA_nn : 0 ≤ A := by positivity
    have hopt : avg ≤ G * Real.sqrt A + A / γ_b := by
      rcases hA_nn.eq_or_lt with hA0 | hA_pos
      · rw [← hA0, Real.sqrt_zero, mul_zero, zero_div, add_zero]
        by_contra! havg_pos
        set θ := min γ_b (2 * avg / G ^ 2)
        have hb := hθ_bound θ (lt_min hγ_b (by positivity)) (min_le_left _ _)
        rw [← hA0, zero_div, zero_add] at hb
        have hmul := mul_le_mul_of_nonneg_right (min_le_right γ_b (2 * avg / G ^ 2))
          (by positivity : 0 ≤ G ^ 2 / 4)
        have hrw : (2 * avg / G ^ 2) * (G ^ 2 / 4) = avg / 2 := by
          have := (sq_pos_of_pos hG_pos).ne'; field_simp; ring
        linarith
      · set θ₀ := 2 * Real.sqrt A / G
        have hsqrtA_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
        set θ := min γ_b θ₀
        have hb := hθ_bound θ (lt_min hγ_b (by positivity)) (min_le_left _ _)
        have hθ₀_quad : θ₀ * G ^ 2 / 4 = G * Real.sqrt A / 2 := by
          have := hG_pos.ne'; simp only [θ₀]; field_simp; ring
        rcases le_total θ₀ γ_b with hle | hge
        · rw [show θ = θ₀ from min_eq_right hle] at hb
          have hθ₀_first : A / θ₀ = G * Real.sqrt A / 2 := by
            have := hG_pos.ne'; have := hsqrtA_pos.ne'; simp only [θ₀]
            calc A / (2 * Real.sqrt A / G) = Real.sqrt A ^ 2 / (2 * Real.sqrt A / G) := by
                  rw [Real.sq_sqrt hA_pos.le]
              _ = G * Real.sqrt A / 2 := by field_simp
          linarith [div_nonneg hA_pos.le hγ_b.le]
        · rw [show θ = γ_b from min_eq_left hge] at hb
          linarith [show γ_b * G ^ 2 / 4 ≤ θ₀ * G ^ 2 / 4 by nlinarith [sq_nonneg G],
            show 0 ≤ G * Real.sqrt A by positivity]
    have hsqrt_split : G * Real.sqrt A ≤ G * ‖x₀ - xStar‖ / Real.sqrt T +
        G * Real.sqrt (2 * γ_b * classicalSpsVariance f ℓ xStar) := by
      have hsub := mul_le_mul_of_nonneg_left
        (sqrt_add_le_add_sqrt (x := ‖x₀ - xStar‖ ^ 2 / T)
          (y := 2 * γ_b * classicalSpsVariance f ℓ xStar)
          (div_nonneg (sq_nonneg ‖x₀ - xStar‖) hT_pos.le) (by positivity)) hG_pos.le
      rwa [mul_add, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
        ← mul_div_assoc] at hsub
    have hdiv_split : A / γ_b = ‖x₀ - xStar‖ ^ 2 / (γ_b * T) + 2 * classicalSpsVariance f ℓ xStar :=
      by have := hγ_b.ne'; have := hT_pos.ne'; simp only [A]; field_simp
    linarith

end PriorWorkConvergence

/-! ### Monotonicity of the variance neighborhood factor in the safeguard `M` -/

section NeighborhoodMonotonicity

/-- For any `G : ℝ`, the asymptotic variance factor `M ↦ √(max (G ^ 2) M / M)` of safeguarded SPS
is nonincreasing on `(0, ∞)`. -/
theorem antitoneOn_neighborhoodFactor (G : ℝ) :
    AntitoneOn (fun M : ℝ ↦ Real.sqrt (max (G ^ 2) M / M)) (Set.Ioi 0) := by
  intro M₁ hM₁ M₂ hM₂ hle; dsimp only
  have hM₁_pos : 0 < M₁ := hM₁
  have hM₂_pos : 0 < M₂ := hM₂
  have hrw : ∀ {M : ℝ}, 0 < M → max (G ^ 2) M / M = max (G ^ 2 / M) 1 := fun {M} hM ↦ by
    rcases le_total (G ^ 2) M with h | h
    · rw [max_eq_right h, div_self hM.ne', max_eq_right (div_le_one_of_le₀ h hM.le)]
    · rw [max_eq_left h, max_eq_left ((one_le_div hM).mpr h)]
  rw [hrw hM₁_pos, hrw hM₂_pos]
  exact Real.sqrt_le_sqrt
    (max_le_max_right 1 (div_le_div_of_nonneg_left (sq_nonneg G) hM₁_pos hle))

/-- When `0 < G`, the asymptotic variance factor `M ↦ √(max (G ^ 2) M / M)` is strictly decreasing
on `(0, G ^ 2]`. -/
theorem strictAntiOn_neighborhoodFactor {G : ℝ} (hG : 0 < G) :
    StrictAntiOn (fun M : ℝ ↦ Real.sqrt (max (G ^ 2) M / M)) (Set.Ioc 0 (G ^ 2)) := by
  intro M₁ hM₁ M₂ hM₂ hlt; dsimp only
  rw [max_eq_left hM₁.2, max_eq_left hM₂.2]
  exact Real.sqrt_lt_sqrt (div_pos (sq_pos_of_pos hG) hM₂.1).le
    (div_lt_div_of_pos_left (sq_pos_of_pos hG) hM₁.1 hlt)

end NeighborhoodMonotonicity

end Papers.arxiv_2512_02342
