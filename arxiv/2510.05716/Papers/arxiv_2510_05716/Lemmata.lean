module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Krabbe, "A Note on
   "Quasi-Maximum-Likelihood Estimation in Conditionally Heteroscedastic Time Series: A
   Stochastic Recurrence Equations Approach"", arXiv:2510.05716,
   https://arxiv.org/abs/2510.05716. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.LindenstraussErgodic
public import Papers.arxiv_2510_05716.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Supporting Lemmata for Exponential Almost Sure Convergence and Logarithmic Moments

This module proves the three supporting lemmata from Section `\ref{sec:lemmata}` of Frederik
Krabbe's note (`arXiv:2510.05716`, `note_3.tex`, originally
Lemmata 2.1, 2.2, and 2.4 in Straumann & Mikosch 2006), together with integer iterates of
measurable equivalences and the discrete Birkhoff pointwise ergodic bridge:

1. **Lemma 1 (`tendstoExpAE_mul_of_identDistrib`, `tendstoExpAE_mul_of_stationary`)**:
   If `(X_t)` and `(Y_t)` are nonnegative random variables with `(Y_t)` identically distributed
   (in particular, stationary), `𝔼[log⁺ Y_0] < ∞`, and `X_t → 0` e.a.s., then `X_t Y_t → 0` e.a.s.
2. **Lemma 2 (`integral_posLog_add_le`, `integral_posLog_mul_le`)**:
   For nonnegative random variables `X, Y ≥ 0` with `𝔼[log⁺ X] < ∞` and `𝔼[log⁺ Y] < ∞`,
   `𝔼[log⁺(X + Y)] ≤ 2 log 2 + 𝔼[log⁺ X] + 𝔼[log⁺ Y]` and
   `𝔼[log⁺(X Y)] ≤ 𝔼[log⁺ X] + 𝔼[log⁺ Y]`.
3. **Integer equivalence iterates (`zpowEquiv`)**, **Birkhoff pointwise ergodic bridge
   (`tendsto_birkhoffAverage_ae_of_ergodic_equiv`)**, and **Lemma 3
   (`tendstoExpAE_finset_prod_of_hasNegLogExpectation`)**:
   For a stationary and ergodic sequence `(X_t)` of nonnegative random variables with
   `-∞ ≤ 𝔼[log X_0] < 0`, the cumulative products `∏_{t=0}^n X_t → 0` e.a.s. as `n → ∞`.

## Main declarations

- `Papers.«arxiv-2510.05716».tendstoExpAE_mul_of_identDistrib`
- `Papers.«arxiv-2510.05716».tendstoExpAE_mul_of_stationary`
- `Papers.«arxiv-2510.05716».integrable_posLog_add`
- `Papers.«arxiv-2510.05716».integral_posLog_add_le`
- `Papers.«arxiv-2510.05716».integrable_posLog_mul`
- `Papers.«arxiv-2510.05716».integral_posLog_mul_le`
- `Papers.«arxiv-2510.05716».zpowEquiv`
- `Papers.«arxiv-2510.05716».tendsto_birkhoffAverage_ae_of_ergodic_equiv`
- `Papers.«arxiv-2510.05716».tendstoExpAE_finset_prod_of_hasNegLogExpectation`
- `Papers.«arxiv-2510.05716».tendstoExpAE_shifted_finset_prod_of_hasNegLogExpectation`

## Source correspondence

- `note_3.tex`, Section `\ref{sec:lemmata}`, Lemma `\ref{lem:1}`
  (lines 315–320): `tendstoExpAE_mul_of_identDistrib`, `tendstoExpAE_mul_of_stationary`.
- `note_3.tex`, Section `\ref{sec:lemmata}`, Lemma `\ref{lem:2}`
  (lines 322–331): `integral_posLog_add_le`, `integral_posLog_mul_le`.
- `note_3.tex`, Section `\ref{sec:lemmata}`, Lemma `\ref{lem:3}`
  (lines 333–338): `tendstoExpAE_finset_prod_of_hasNegLogExpectation`.

-/

@[expose] public section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal Pointwise symmDiff

namespace Papers.arxiv_2510_05716

/-! ### 1. Lemma 1 (Straumann–Mikosch Lemma 2.1): e.a.s. stability under stationary factors -/

section Lemma1

private lemma tsum_measure_nat_add_one_le_lt_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf_meas : Measurable f)
    (hf_lint : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ < ⊤) :
    (∑' t : ℕ, μ {ω : Ω | ((t + 1 : ℕ) : ℝ) ≤ f ω}) < ⊤ := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine lt_of_le_of_lt (iSup_le fun N ↦ ?_) hf_lint
  let ind : ℕ → Ω → ℝ≥0∞ := fun t ↦ {ω : Ω | ((t + 1 : ℕ) : ℝ) ≤ f ω}.indicator 1
  have hind_meas : ∀ t : ℕ, Measurable (ind t) := fun t ↦
    measurable_const.indicator (measurableSet_le measurable_const hf_meas)
  have hsum_eq : ∑ t ∈ Finset.range N, μ {ω : Ω | ((t + 1 : ℕ) : ℝ) ≤ f ω} =
      ∫⁻ ω, ∑ t ∈ Finset.range N, ind t ω ∂μ := by
    induction N with
    | zero => simp
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      rw [lintegral_add_right _ (hind_meas N), ih,
        lintegral_indicator (measurableSet_le measurable_const hf_meas)]
      simp [ind]
  rw [hsum_eq]
  refine lintegral_mono fun ω ↦ ?_
  let S : Finset ℕ := (Finset.range N).filter fun t ↦ ((t + 1 : ℕ) : ℝ) ≤ f ω
  have hcard_eq : ∑ t ∈ Finset.range N, ind t ω = (S.card : ℝ≥0∞) := by
    simp [ind, S, Finset.sum_indicator_eq_sum_filter]
  rw [hcard_eq]
  by_cases hS : S.Nonempty
  · let t_max : ℕ := S.max' hS
    have ht_mem : t_max ∈ S := Finset.max'_mem S hS
    have hsub : S ⊆ Finset.range (t_max + 1) := fun t ht ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S t ht))
    have hcard_le : S.card ≤ t_max + 1 :=
      (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
    have ht_le_f : ((t_max + 1 : ℕ) : ℝ) ≤ f ω :=
      (Finset.mem_filter.mp ht_mem).2
    have hreal_le : (S.card : ℝ) ≤ f ω :=
      (Nat.cast_le.mpr hcard_le).trans ht_le_f
    simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hreal_le
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    simp [hS]

/-- **Lemma 1 (Straumann & Mikosch 2006, Lemma 2.1, identically distributed form)**:
If `(X_t)_{t ∈ ℕ}` and `(Y_t)_{t ∈ ℕ}` are nonnegative real random variables such that `(Y_t)`
are identically distributed with `𝔼[log⁺ Y_0] < ∞` and `X_t → 0` e.a.s. as `t → ∞`, then
`X_t Y_t → 0` e.a.s. as `t → ∞`. -/
theorem tendstoExpAE_mul_of_identDistrib {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ}
    (hX_nn : ∀ t ω, 0 ≤ X t ω) (hY_nn : ∀ t ω, 0 ≤ Y t ω)
    (hY_meas : ∀ t, Measurable (Y t))
    (hY_law : ∀ t, Measure.map (Y t) μ = Measure.map (Y 0) μ)
    (hY_int : Integrable (fun ω ↦ log⁺ (Y 0 ω)) μ)
    (hX : TendstoExpAE μ X) :
    TendstoExpAE μ (fun t ω ↦ X t ω * Y t ω) := by
  obtain ⟨γ, hγ, haeX⟩ := hX
  have hγ_pos : 0 < γ := by linarith
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos hγ
  set δ : ℝ := Real.log γ / 2
  have hδ_pos : 0 < δ := half_pos hlogγ_pos
  have hδ_lt : δ < Real.log γ := half_lt_self hlogγ_pos
  set γ' : ℝ := γ * Real.exp (-δ)
  have hγ'_gt : 1 < γ' := by
    have h1 : 0 < Real.log γ - δ := by linarith
    have h2 : 1 < Real.exp (Real.log γ - δ) := Real.one_lt_exp_iff.mpr h1
    have heq : γ' = Real.exp (Real.log γ - δ) := by
      rw [Real.exp_sub, Real.exp_log hγ_pos, div_eq_mul_inv, ← Real.exp_neg]
    rwa [heq]
  have hγ'_pos : 0 < γ' := by linarith
  let f : Ω → ℝ := fun ω ↦ log⁺ (Y 0 ω) / δ
  have hf_meas : Measurable f := (Real.continuous_posLog.measurable.comp (hY_meas 0)).div_const δ
  have hf_nn : ∀ ω, 0 ≤ f ω := fun ω ↦ div_nonneg posLog_nonneg hδ_pos.le
  have hf_int : Integrable f μ := hY_int.div_const δ
  have hf_lint : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ < ⊤ :=
    hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf_nn) |>.mp hf_int.hasFiniteIntegral
  have hsum_base : (∑' t : ℕ, μ {ω : Ω | ((t + 1 : ℕ) : ℝ) ≤ f ω}) < ⊤ :=
    tsum_measure_nat_add_one_le_lt_top hf_meas hf_lint
  have hsum_t : (∑' t : ℕ, μ {ω : Ω | ((t + 1 : ℕ) : ℝ) * δ ≤ log⁺ (Y t ω)}) < ⊤ := by
    have hcongr : (∑' t : ℕ, μ {ω : Ω | ((t + 1 : ℕ) : ℝ) * δ ≤ log⁺ (Y t ω)}) =
        ∑' t : ℕ, μ {ω : Ω | ((t + 1 : ℕ) : ℝ) ≤ f ω} := by
      refine tsum_congr fun t ↦ ?_
      have hset_0 : MeasurableSet {x : ℝ | ((t + 1 : ℕ) : ℝ) ≤ log⁺ x / δ} :=
        measurableSet_le measurable_const (Real.continuous_posLog.measurable.div_const δ)
      have hpre_t : {ω : Ω | ((t + 1 : ℕ) : ℝ) * δ ≤ log⁺ (Y t ω)} =
          Y t ⁻¹' {x : ℝ | ((t + 1 : ℕ) : ℝ) * δ ≤ log⁺ x} := rfl
      have hpre_0 : {ω : Ω | ((t + 1 : ℕ) : ℝ) ≤ f ω} =
          Y 0 ⁻¹' {x : ℝ | ((t + 1 : ℕ) : ℝ) ≤ log⁺ x / δ} := rfl
      have heq_set : {x : ℝ | ((t + 1 : ℕ) : ℝ) * δ ≤ log⁺ x} =
          {x : ℝ | ((t + 1 : ℕ) : ℝ) ≤ log⁺ x / δ} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        exact (le_div_iff₀ hδ_pos).symm
      rw [hpre_0, hpre_t, heq_set, ← Measure.map_apply (hY_meas t) hset_0, hY_law t,
        Measure.map_apply (hY_meas 0) hset_0]
    rwa [hcongr]
  have hae_bc : ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, log⁺ (Y t ω) < ((t + 1 : ℕ) : ℝ) * δ := by
    have hbc := ae_eventually_notMem hsum_t.ne
    filter_upwards [hbc] with ω hω
    exact hω.mono fun t ht ↦ not_le.mp ht
  refine ⟨γ', hγ'_gt, ?_⟩
  filter_upwards [haeX, hae_bc] with ω hωX hωY
  have hscaled := (tendsto_const_nhds (x := Real.exp δ)).mul hωX
  rw [mul_zero] at hscaled
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscaled
    (Eventually.of_forall fun t ↦ mul_nonneg (pow_nonneg hγ'_pos.le t)
      (mul_nonneg (hX_nn t ω) (hY_nn t ω))) ?_
  refine hωY.mono fun t ht ↦ ?_
  have hYt_le : Y t ω ≤ Real.exp (((t + 1 : ℕ) : ℝ) * δ) := by
    have hlog_le : Real.log (Y t ω) ≤ log⁺ (Y t ω) := le_max_right 0 _
    have hlog_lt : Real.log (Y t ω) < ((t + 1 : ℕ) : ℝ) * δ := lt_of_le_of_lt hlog_le ht
    rcases eq_or_lt_of_le (hY_nn t ω) with h0 | hpos
    · rw [← h0]
      exact (Real.exp_pos _).le
    · exact (Real.log_lt_iff_lt_exp hpos).mp hlog_lt |>.le
  have hpow_eq : γ' ^ t * Real.exp (((t + 1 : ℕ) : ℝ) * δ) = Real.exp δ * γ ^ t := by
    have hexp_split : Real.exp (((t + 1 : ℕ) : ℝ) * δ) = Real.exp δ * (Real.exp δ) ^ t := by
      push_cast
      rw [add_mul, one_mul, Real.exp_add, mul_comm (Real.exp ((t : ℝ) * δ)), Real.exp_nat_mul]
    calc γ' ^ t * Real.exp (((t + 1 : ℕ) : ℝ) * δ)
        = (γ ^ t * (Real.exp (-δ)) ^ t) * (Real.exp δ * (Real.exp δ) ^ t) := by
          dsimp [γ']
          rw [mul_pow, hexp_split]
      _ = Real.exp δ * (γ ^ t * (Real.exp (-δ) * Real.exp δ) ^ t) := by
          rw [mul_pow]
          ring
      _ = Real.exp δ * γ ^ t := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_pow, mul_one]
  calc γ' ^ t * (X t ω * Y t ω)
      ≤ γ' ^ t * (X t ω * Real.exp (((t + 1 : ℕ) : ℝ) * δ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hYt_le (hX_nn t ω)) (pow_nonneg hγ'_pos.le t)
    _ = (γ' ^ t * Real.exp (((t + 1 : ℕ) : ℝ) * δ)) * X t ω := by ring
    _ = Real.exp δ * (γ ^ t * X t ω) := by rw [hpow_eq, mul_assoc]

/-- **Lemma 1 (Straumann & Mikosch 2006, Lemma 2.1, stationary shift form)**:
If `(Y_t)` is generated by a measure-preserving map `T : Ω → Ω` (`Y t ω = Y₀ (T^[t] ω)`) with
`0 ≤ Y₀ ω` and `𝔼[log⁺ Y₀] < ∞`, and `(X_t)` is nonnegative with `X_t → 0` e.a.s., then
`X_t Y_t → 0` e.a.s. -/
theorem tendstoExpAE_mul_of_stationary {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {X : ℕ → Ω → ℝ} {Y₀ : Ω → ℝ}
    (hX_nn : ∀ t ω, 0 ≤ X t ω) (hY₀_nn : ∀ ω, 0 ≤ Y₀ ω)
    (hY₀_meas : Measurable Y₀) (hY₀_int : Integrable (fun ω ↦ log⁺ (Y₀ ω)) μ)
    (hX : TendstoExpAE μ X) :
    TendstoExpAE μ (fun t ω ↦ X t ω * Y₀ ((T^[t]) ω)) :=
  tendstoExpAE_mul_of_identDistrib hX_nn (fun t ω ↦ hY₀_nn ((T^[t]) ω))
    (fun t ↦ hY₀_meas.comp (hT.measurable.iterate t))
    (fun t ↦ by
      change Measure.map (Y₀ ∘ (T^[t])) μ = Measure.map Y₀ μ
      rw [← Measure.map_map hY₀_meas (hT.measurable.iterate t), (hT.iterate t).map_eq])
    hY₀_int hX

end Lemma1

/-! ### 2. Lemma 2 (Straumann–Mikosch Lemma 2.2): `log⁺` sum and product moment bounds -/

section Lemma2

/-- Pointwise bound `log⁺ (x + y) ≤ 2 log 2 + log⁺ x + log⁺ y` for nonnegative reals `x, y ≥ 0`. -/
theorem posLog_add_le_two_mul_log_two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    log⁺ (x + y) ≤ 2 * Real.log 2 + log⁺ x + log⁺ y := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hmax_le : x + y ≤ 2 * max 1 (max x y) := by
    have hx' : x ≤ max 1 (max x y) := (le_max_left x y).trans (le_max_right 1 _)
    have hy' : y ≤ max 1 (max x y) := (le_max_right x y).trans (le_max_right 1 _)
    linarith
  have h1 : log⁺ (x + y) ≤ log⁺ (2 * max 1 (max x y)) :=
    Real.posLog_le_posLog (by linarith) hmax_le
  have h2 : log⁺ (2 * max 1 (max x y)) ≤ log⁺ 2 + log⁺ (max 1 (max x y)) :=
    Real.posLog_mul
  have hlog2_eq : log⁺ 2 = Real.log 2 := by
    rw [Real.posLog_eq_log (by norm_num)]
  have h3 : log⁺ (max 1 (max x y)) ≤ log⁺ x + log⁺ y := by
    have hnn_max : 0 ≤ max 1 (max x y) := by positivity
    rw [Real.posLog_eq_log_max_one hnn_max, max_eq_right (le_max_left 1 _)]
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy]
      have hly : Real.log (max 1 y) = log⁺ y := (Real.posLog_eq_log_max_one hy).symm
      linarith [posLog_nonneg (x := x)]
    · rw [max_eq_left hyx]
      have hlx : Real.log (max 1 x) = log⁺ x := (Real.posLog_eq_log_max_one hx).symm
      linarith [posLog_nonneg (x := y)]
  linarith

/-- Integrability of `log⁺ (X + Y)` for nonnegative random variables with finite `𝔼[log⁺ X]` and
`𝔼[log⁺ Y]`. -/
theorem integrable_posLog_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hX_meas : AEStronglyMeasurable X μ) (hY_meas : AEStronglyMeasurable Y μ)
    (hX_nn : ∀ ω, 0 ≤ X ω) (hY_nn : ∀ ω, 0 ≤ Y ω)
    (hX_int : Integrable (fun ω ↦ log⁺ (X ω)) μ)
    (hY_int : Integrable (fun ω ↦ log⁺ (Y ω)) μ) :
    Integrable (fun ω ↦ log⁺ (X ω + Y ω)) μ := by
  have hdom : Integrable (fun ω ↦ 2 * Real.log 2 + log⁺ (X ω) + log⁺ (Y ω)) μ :=
    ((integrable_const (2 * Real.log 2)).add hX_int).add hY_int
  refine Integrable.mono' hdom
    (Real.continuous_posLog.comp_aestronglyMeasurable (hX_meas.add hY_meas))
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg posLog_nonneg]
  exact posLog_add_le_two_mul_log_two (hX_nn ω) (hY_nn ω)

/-- **Lemma 2(a) (Straumann & Mikosch 2006, Lemma 2.2)**:
For nonnegative random variables `X, Y ≥ 0` with `𝔼[log⁺ X] < ∞` and `𝔼[log⁺ Y] < ∞`,
`𝔼[log⁺(X + Y)] ≤ 2 log 2 + 𝔼[log⁺ X] + 𝔼[log⁺ Y]`. -/
theorem integral_posLog_add_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX_meas : AEStronglyMeasurable X μ) (hY_meas : AEStronglyMeasurable Y μ)
    (hX_nn : ∀ ω, 0 ≤ X ω) (hY_nn : ∀ ω, 0 ≤ Y ω)
    (hX_int : Integrable (fun ω ↦ log⁺ (X ω)) μ)
    (hY_int : Integrable (fun ω ↦ log⁺ (Y ω)) μ) :
    ∫ ω, log⁺ (X ω + Y ω) ∂μ ≤
      2 * Real.log 2 + (∫ ω, log⁺ (X ω) ∂μ) + (∫ ω, log⁺ (Y ω) ∂μ) := by
  have hint_lhs := integrable_posLog_add hX_meas hY_meas hX_nn hY_nn hX_int hY_int
  have hint_c : Integrable (fun _ : Ω ↦ 2 * Real.log 2) μ := integrable_const _
  have hint_rhs : Integrable (fun ω ↦ 2 * Real.log 2 + log⁺ (X ω) + log⁺ (Y ω)) μ :=
    (hint_c.add hX_int).add hY_int
  calc ∫ ω, log⁺ (X ω + Y ω) ∂μ
      ≤ ∫ ω, (2 * Real.log 2 + log⁺ (X ω) + log⁺ (Y ω)) ∂μ :=
        integral_mono hint_lhs hint_rhs fun ω ↦ posLog_add_le_two_mul_log_two (hX_nn ω) (hY_nn ω)
    _ = (∫ ω, (2 * Real.log 2 + log⁺ (X ω)) ∂μ) + (∫ ω, log⁺ (Y ω) ∂μ) :=
        integral_add (hint_c.add hX_int) hY_int
    _ = 2 * Real.log 2 + (∫ ω, log⁺ (X ω) ∂μ) + (∫ ω, log⁺ (Y ω) ∂μ) := by
        rw [integral_add hint_c hX_int, integral_const]
        simp

/-- Integrability of `log⁺ (X * Y)` for random variables with finite `𝔼[log⁺ X]` and
`𝔼[log⁺ Y]`. -/
theorem integrable_posLog_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ}
    (hX_meas : AEStronglyMeasurable X μ) (hY_meas : AEStronglyMeasurable Y μ)
    (hX_int : Integrable (fun ω ↦ log⁺ (X ω)) μ)
    (hY_int : Integrable (fun ω ↦ log⁺ (Y ω)) μ) :
    Integrable (fun ω ↦ log⁺ (X ω * Y ω)) μ := by
  refine Integrable.mono' (hX_int.add hY_int)
    (Real.continuous_posLog.comp_aestronglyMeasurable (hX_meas.mul hY_meas))
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg posLog_nonneg]
  exact Real.posLog_mul

/-- **Lemma 2(b) (Straumann & Mikosch 2006, Lemma 2.2)**:
For random variables `X, Y` with `𝔼[log⁺ X] < ∞` and `𝔼[log⁺ Y] < ∞`,
`𝔼[log⁺(X Y)] ≤ 𝔼[log⁺ X] + 𝔼[log⁺ Y]`. -/
theorem integral_posLog_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ}
    (hX_meas : AEStronglyMeasurable X μ) (hY_meas : AEStronglyMeasurable Y μ)
    (hX_int : Integrable (fun ω ↦ log⁺ (X ω)) μ)
    (hY_int : Integrable (fun ω ↦ log⁺ (Y ω)) μ) :
    ∫ ω, log⁺ (X ω * Y ω) ∂μ ≤ (∫ ω, log⁺ (X ω) ∂μ) + (∫ ω, log⁺ (Y ω) ∂μ) := by
  have hint_lhs := integrable_posLog_mul hX_meas hY_meas hX_int hY_int
  calc ∫ ω, log⁺ (X ω * Y ω) ∂μ
      ≤ ∫ ω, (log⁺ (X ω) + log⁺ (Y ω)) ∂μ :=
        integral_mono hint_lhs (hX_int.add hY_int) fun _ ↦ Real.posLog_mul
    _ = (∫ ω, log⁺ (X ω) ∂μ) + (∫ ω, log⁺ (Y ω) ∂μ) := integral_add hX_int hY_int

end Lemma2

/-! ### 3. Integer iterates of measurable equivalences, Birkhoff bridge, and Lemma 3 -/

section ZpowEquiv

/-- Natural-number iterates `θ^n` of a measurable equivalence `θ : Ω ≃ᵐ Ω`. -/
def natPowEquiv {Ω : Type*} [MeasurableSpace Ω] (θ : Ω ≃ᵐ Ω) : ℕ → (Ω ≃ᵐ Ω)
  | 0 => MeasurableEquiv.refl Ω
  | n + 1 => (natPowEquiv θ n).trans θ

private lemma natPowEquiv_apply {Ω : Type*} [MeasurableSpace Ω] (θ : Ω ≃ᵐ Ω) (n : ℕ) (ω : Ω) :
    natPowEquiv θ n ω = (θ^[n]) ω := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change θ (natPowEquiv θ n ω) = (θ^[n + 1]) ω
    rw [ih, Function.iterate_succ_apply']

private lemma natPowEquiv_measurePreserving {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {θ : Ω ≃ᵐ Ω} (hθ : MeasurePreserving θ μ μ) (n : ℕ) :
    MeasurePreserving (natPowEquiv θ n) μ μ := by
  induction n with
  | zero => exact MeasurePreserving.id μ
  | succ n ih => exact ih.trans hθ

/-- Integer iterates `θ^z` of a measurable equivalence `θ : Ω ≃ᵐ Ω`. -/
def zpowEquiv {Ω : Type*} [MeasurableSpace Ω] (θ : Ω ≃ᵐ Ω) : ℤ → (Ω ≃ᵐ Ω)
  | Int.ofNat n => natPowEquiv θ n
  | Int.negSucc n => natPowEquiv θ.symm (n + 1)

@[simp]
theorem zpowEquiv_zero {Ω : Type*} [MeasurableSpace Ω] (θ : Ω ≃ᵐ Ω) :
    zpowEquiv θ 0 = MeasurableEquiv.refl Ω := rfl

@[simp]
theorem zpowEquiv_one {Ω : Type*} [MeasurableSpace Ω] (θ : Ω ≃ᵐ Ω) :
    zpowEquiv θ 1 = θ := by
  ext ω
  rfl

@[simp]
theorem zpowEquiv_neg_one {Ω : Type*} [MeasurableSpace Ω] (θ : Ω ≃ᵐ Ω) :
    zpowEquiv θ (-1) = θ.symm := by
  ext ω
  rfl

theorem zpowEquiv_natCast_apply {Ω : Type*} [MeasurableSpace Ω] (θ : Ω ≃ᵐ Ω) (n : ℕ) (ω : Ω) :
    zpowEquiv θ (n : ℤ) ω = (θ^[n]) ω :=
  natPowEquiv_apply θ n ω

theorem zpowEquiv_neg_natCast_apply {Ω : Type*} [MeasurableSpace Ω] (θ : Ω ≃ᵐ Ω) (n : ℕ)
    (ω : Ω) : zpowEquiv θ (-(n : ℤ)) ω = (θ.symm^[n]) ω := by
  cases n with
  | zero => rfl
  | succ n => exact natPowEquiv_apply θ.symm (n + 1) ω

theorem zpowEquiv_add_one {Ω : Type*} [MeasurableSpace Ω] (θ : Ω ≃ᵐ Ω) (z : ℤ) :
    zpowEquiv θ (z + 1) = (zpowEquiv θ z).trans θ := by
  cases z with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      ext ω
      change ω = θ (θ.symm ω)
      simp
    | succ n =>
      ext ω
      rw [MeasurableEquiv.trans_apply]
      change natPowEquiv θ.symm (n + 1) ω = θ (natPowEquiv θ.symm (n + 2) ω)
      rw [natPowEquiv_apply, natPowEquiv_apply]
      conv_rhs => rw [Function.iterate_succ_apply']
      simp

theorem zpowEquiv_sub_one {Ω : Type*} [MeasurableSpace Ω] (θ : Ω ≃ᵐ Ω) (z : ℤ) :
    zpowEquiv θ (z - 1) = (zpowEquiv θ z).trans θ.symm := by
  cases z with
  | ofNat n =>
    cases n with
    | zero =>
      ext ω
      rfl
    | succ n =>
      have hsub : Int.ofNat (n + 1) - 1 = Int.ofNat n := by simp
      rw [hsub]
      ext ω
      rw [MeasurableEquiv.trans_apply]
      change natPowEquiv θ n ω = θ.symm (natPowEquiv θ (n + 1) ω)
      rw [natPowEquiv_apply, natPowEquiv_apply]
      conv_rhs => rw [Function.iterate_succ_apply']
      simp
  | negSucc n => rfl

theorem zpowEquiv_add {Ω : Type*} [MeasurableSpace Ω] (θ : Ω ≃ᵐ Ω) (z₁ z₂ : ℤ) :
    zpowEquiv θ (z₁ + z₂) = (zpowEquiv θ z₁).trans (zpowEquiv θ z₂) := by
  induction z₂ using Int.induction_on with
  | zero =>
    ext ω
    simp
  | succ k ih =>
    rw [← add_assoc, zpowEquiv_add_one, ih, zpowEquiv_add_one]
    ext ω
    rfl
  | pred k ih =>
    have hsub : z₁ + (-(k : ℤ) - 1) = (z₁ + -(k : ℤ)) - 1 := by omega
    rw [hsub, zpowEquiv_sub_one, ih, zpowEquiv_sub_one]
    ext ω
    rfl

theorem zpowEquiv_apply_add {Ω : Type*} [MeasurableSpace Ω] (θ : Ω ≃ᵐ Ω) (z₁ z₂ : ℤ) (ω : Ω) :
    zpowEquiv θ (z₁ + z₂) ω = zpowEquiv θ z₂ (zpowEquiv θ z₁ ω) := by
  rw [zpowEquiv_add, MeasurableEquiv.trans_apply]

theorem zpowEquiv_measurePreserving {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {θ : Ω ≃ᵐ Ω} (hθ : MeasurePreserving θ μ μ) (z : ℤ) :
    MeasurePreserving (zpowEquiv θ z) μ μ := by
  cases z with
  | ofNat n => exact natPowEquiv_measurePreserving hθ n
  | negSucc n => exact natPowEquiv_measurePreserving hθ.symm (n + 1)

theorem ergodic_zpowEquiv_neg_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {θ : Ω ≃ᵐ Ω} (herg : Ergodic θ μ) :
    Ergodic (zpowEquiv θ (-1)) μ := by
  rw [zpowEquiv_neg_one]
  refine ⟨herg.toMeasurePreserving.symm, ⟨fun {s} hs hinv ↦ herg.aeconst_set hs ?_⟩⟩
  have h1 : θ ⁻¹' (θ.symm ⁻¹' s) =ᵐ[μ] θ ⁻¹' s :=
    herg.toMeasurePreserving.quasiMeasurePreserving.preimage_ae_eq hinv
  have h2 : θ ⁻¹' (θ.symm ⁻¹' s) = s := by
    ext ω
    simp
  rw [h2] at h1
  exact h1.symm

end ZpowEquiv

section Lemma3

private def intIntervalFinset (n : ℕ) : Finset (Multiplicative ℤ) :=
  (Finset.Ico (0 : ℤ) ((n : ℤ) + 1)).image Multiplicative.ofAdd

private lemma card_intIntervalFinset (n : ℕ) : (intIntervalFinset n).card = n + 1 := by
  dsimp [intIntervalFinset]
  rw [Finset.card_image_of_injective _ Multiplicative.ofAdd.injective, Int.card_Ico]
  omega

private lemma isCompactLeftFolnerSeq_intInterval :
    IsCompactLeftFolnerSeq (Measure.count : Measure (Multiplicative ℤ))
      (fun n ↦ (intIntervalFinset n : Set (Multiplicative ℤ))) := by
  refine ⟨fun n ↦ (intIntervalFinset n).finite_toSet.isCompact, fun n ↦ ?_, fun K hKc hKne ↦ ?_⟩
  · rw [Measure.count_apply_finset, card_intIntervalFinset]
    exact Nat.cast_pos.mpr (Nat.succ_pos n)
  · have hKf : K.Finite := hKc.finite_of_discrete
    let Kfin : Finset (Multiplicative ℤ) := hKf.toFinset
    let K₀ : Finset ℤ := Kfin.image Multiplicative.toAdd
    obtain ⟨k₀, hk₀⟩ := hKne
    have hk₀_mem : Multiplicative.toAdd k₀ ∈ K₀ :=
      Finset.mem_image_of_mem _ (hKf.mem_toFinset.mpr hk₀)
    let B : ℤ := ∑ z ∈ K₀, |z|
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hB : ∀ z ∈ K₀, |z| ≤ B := fun z hz ↦
      Finset.single_le_sum (f := fun w ↦ |w|) (fun _ _ ↦ abs_nonneg _) hz
    let bound : ℝ := ((Finset.Ico (-B) (B + 1)).card : ℝ) +
      ((Finset.Ico ((0 : ℤ) - B) ((0 : ℤ) + B + 1)).card : ℝ)
    have hsd_le : ∀ n : ℕ,
        (Measure.count (symmDiff (K * (intIntervalFinset n : Set (Multiplicative ℤ)))
          (intIntervalFinset n : Set (Multiplicative ℤ)))).toReal ≤ bound := by
      intro n
      let V₀ : Finset ℤ :=
        Finset.Ico (-B) (B + 1) ∪ Finset.Ico ((n : ℤ) + 1 - B) ((n : ℤ) + 1 + B)
      let V : Finset (Multiplicative ℤ) := V₀.image Multiplicative.ofAdd
      have hsub : symmDiff (K * (intIntervalFinset n : Set (Multiplicative ℤ)))
          (intIntervalFinset n : Set (Multiplicative ℤ)) ⊆ (V : Set (Multiplicative ℤ)) := by
        intro x hx
        rw [Set.mem_symmDiff] at hx
        suffices hx0 : Multiplicative.toAdd x ∈ V₀ by
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨Multiplicative.toAdd x, hx0, ofAdd_toAdd x⟩)
        rcases hx with ⟨⟨k, hk, f, hf, rfl⟩, hnot⟩ | ⟨hf, hnot⟩
        · have hk0 : Multiplicative.toAdd k ∈ K₀ :=
            Finset.mem_image_of_mem _ (hKf.mem_toFinset.mpr hk)
          change f ∈ (intIntervalFinset n : Set (Multiplicative ℤ)) at hf
          rw [Finset.mem_coe] at hf
          simp only [intIntervalFinset, Finset.mem_image] at hf
          rcases hf with ⟨w, hw, hwf⟩
          have hxk : Multiplicative.toAdd (k * f) = Multiplicative.toAdd k + w := by
            rw [← hwf, toAdd_mul, toAdd_ofAdd]
          rw [hxk]
          have hnotI : Multiplicative.toAdd k + w ∉ Finset.Ico (0 : ℤ) ((n : ℤ) + 1) :=
            fun hin ↦ hnot <| by
              change k * f ∈ (intIntervalFinset n : Set (Multiplicative ℤ))
              rw [Finset.mem_coe]
              simp only [intIntervalFinset, Finset.mem_image]
              exact ⟨_, hin, by rw [ofAdd_add, ofAdd_toAdd, hwf]⟩
          rw [Finset.mem_Ico] at hw hnotI
          have hBk := abs_le.mp (hB _ hk0)
          by_cases hlt : Multiplicative.toAdd k + w < 0
          · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        · change x ∈ (intIntervalFinset n : Set (Multiplicative ℤ)) at hf
          rw [Finset.mem_coe] at hf
          simp only [intIntervalFinset, Finset.mem_image] at hf
          rcases hf with ⟨w, hw, rfl⟩
          rw [toAdd_ofAdd]
          have hnotI : w - Multiplicative.toAdd k₀ ∉ Finset.Ico (0 : ℤ) ((n : ℤ) + 1) :=
            fun hin ↦ hnot <| by
              refine Set.mem_mul.mpr ⟨k₀, hk₀, Multiplicative.ofAdd (w - Multiplicative.toAdd k₀),
                ?_, ?_⟩
              · rw [Finset.mem_coe]
                simp only [intIntervalFinset, Finset.mem_image]
                exact ⟨_, hin, rfl⟩
              · rw [← ofAdd_toAdd k₀, ← ofAdd_add]
                congr 1
                simp [add_sub_cancel]
          rw [Finset.mem_Ico] at hw hnotI
          have hBk := abs_le.mp (hB _ hk₀_mem)
          by_cases hlt : w - Multiplicative.toAdd k₀ < 0
          · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      have hm_le : Measure.count (symmDiff (K * (intIntervalFinset n : Set (Multiplicative ℤ)))
          (intIntervalFinset n : Set (Multiplicative ℤ))) ≤ (V.card : ℝ≥0∞) :=
        (measure_mono hsub).trans_eq (Measure.count_apply_finset V)
      have hV_card : (V.card : ℝ) ≤ bound := by
        have h1 : V.card ≤ V₀.card := Finset.card_image_le
        have h2 : V₀.card ≤ (Finset.Ico (-B) (B + 1)).card +
            (Finset.Ico ((n : ℤ) + 1 - B) ((n : ℤ) + 1 + B)).card :=
          Finset.card_union_le _ _
        have h3 : (Finset.Ico ((n : ℤ) + 1 - B) ((n : ℤ) + 1 + B)).card ≤
            (Finset.Ico ((0 : ℤ) - B) ((0 : ℤ) + B + 1)).card := by
          rw [Int.card_Ico, Int.card_Ico]
          omega
        have hle_nat : V.card ≤ (Finset.Ico (-B) (B + 1)).card +
            (Finset.Ico ((0 : ℤ) - B) ((0 : ℤ) + B + 1)).card :=
          h1.trans (h2.trans (Nat.add_le_add_left h3 _))
        have hle_real : (V.card : ℝ) ≤ ((Finset.Ico (-B) (B + 1)).card : ℝ) +
            ((Finset.Ico ((0 : ℤ) - B) ((0 : ℤ) + B + 1)).card : ℝ) := by
          exact_mod_cast hle_nat
        exact hle_real
      exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hm_le).trans hV_card
    have hratio : ∀ n : ℕ,
        (Measure.count (symmDiff (K * (intIntervalFinset n : Set (Multiplicative ℤ)))
          (intIntervalFinset n : Set (Multiplicative ℤ)))).toReal /
          (Measure.count (intIntervalFinset n : Set (Multiplicative ℤ))).toReal ≤
          bound / ((n : ℝ) + 1) := by
      intro n
      have hden : (Measure.count (intIntervalFinset n : Set (Multiplicative ℤ))).toReal =
          (n : ℝ) + 1 := by
        rw [Measure.count_apply_finset, card_intIntervalFinset, ENNReal.toReal_natCast]
        push_cast
        ring
      rw [hden]
      exact div_le_div_of_nonneg_right (hsd_le n) (by positivity)
    have h0 : Tendsto (fun n : ℕ ↦ bound / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ ?_) hratio
    exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private lemma isTemperedSeq_intInterval :
    IsTemperedSeq (Measure.count : Measure (Multiplicative ℤ))
      (fun n ↦ (intIntervalFinset n : Set (Multiplicative ℤ))) := by
  refine ⟨2, by norm_num, fun n ↦ ?_⟩
  let W₀ : Finset ℤ := Finset.Ico (-(n : ℤ)) ((n : ℤ) + 1)
  let W : Finset (Multiplicative ℤ) := W₀.image Multiplicative.ofAdd
  have hsub : (⋃ k < n, ((intIntervalFinset k : Set (Multiplicative ℤ))⁻¹ *
      (intIntervalFinset n : Set (Multiplicative ℤ)))) ⊆ (W : Set (Multiplicative ℤ)) := by
    intro x hx
    rw [mem_iUnion] at hx
    rcases hx with ⟨k, hx⟩
    rw [mem_iUnion] at hx
    rcases hx with ⟨hkn, a, ha, b, hb, rfl⟩
    rw [Set.mem_inv] at ha
    rw [Finset.mem_coe] at ha hb
    dsimp [intIntervalFinset] at ha hb
    rw [Finset.mem_image] at ha hb
    rcases ha with ⟨u, hu, hua⟩
    rcases hb with ⟨v, hv, rfl⟩
    rw [Finset.mem_Ico] at hu hv
    have ha_eq : a = Multiplicative.ofAdd (-u) := by
      rw [← inv_inv a, ← hua, ← ofAdd_neg]
    subst ha_eq
    dsimp only
    rw [← ofAdd_add, Finset.mem_coe]
    exact Finset.mem_image.mpr ⟨-u + v, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
  have hcard : W.card ≤ 2 * (n + 1) := by
    have h1 : W.card ≤ W₀.card := Finset.card_image_le
    have h2 : W₀.card = 2 * n + 1 := by
      rw [Int.card_Ico]
      omega
    omega
  calc Measure.count (⋃ k < n, ((intIntervalFinset k : Set (Multiplicative ℤ))⁻¹ *
        (intIntervalFinset n : Set (Multiplicative ℤ))))
      ≤ Measure.count (W : Set (Multiplicative ℤ)) := measure_mono hsub
    _ = (W.card : ℝ≥0∞) := Measure.count_apply_finset W
    _ ≤ ((2 * (n + 1) : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr hcard
    _ = (2 : ℝ≥0∞) * Measure.count (intIntervalFinset n : Set (Multiplicative ℤ)) := by
        rw [Measure.count_apply_finset, card_intIntervalFinset]
        push_cast
        ring

/-- **Birkhoff Pointwise Ergodic Theorem** for an ergodic measurable equivalence `θ : Ω ≃ᵐ Ω`
on a probability space `(Ω, μ)`: for every `Integrable f μ`,
`(n + 1)⁻¹ * ∑ k ∈ range (n + 1), f ((θ^[k]) ω) → ∫ x, f x ∂μ` almost surely as `n → ∞`. -/
theorem tendsto_birkhoffAverage_ae_of_ergodic_equiv {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {θ : Ω ≃ᵐ Ω}
    (herg : Ergodic θ μ) {f : Ω → ℝ} (hf : Integrable f μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), f ((θ^[k]) ω))
      atTop (𝓝 (∫ x, f x ∂μ)) := by
  let _ : MulAction (Multiplicative ℤ) Ω :=
    { smul := fun g ω ↦ zpowEquiv θ (Multiplicative.toAdd g) ω
      one_smul := fun _ ↦ rfl
      mul_smul := fun g₁ g₂ ω ↦ by
        change zpowEquiv θ (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂) ω =
          zpowEquiv θ (Multiplicative.toAdd g₁) (zpowEquiv θ (Multiplicative.toAdd g₂) ω)
        rw [add_comm, zpowEquiv_apply_add] }
  have _ : Countable (Multiplicative ℤ) :=
    Function.Injective.countable (f := Multiplicative.toAdd) fun _ _ h ↦ h
  have hmeas_smul : MeasurableSMul₂ (Multiplicative ℤ) Ω :=
    ⟨measurable_from_prod_countable_right fun g ↦
      (zpowEquiv θ (Multiplicative.toAdd g)).measurable⟩
  have hinv_smul : SMulInvariantMeasure (Multiplicative ℤ) Ω μ :=
    ⟨fun g {s} hs ↦ (zpowEquiv_measurePreserving herg.toMeasurePreserving
      (Multiplicative.toAdd g)).measure_preimage hs.nullMeasurableSet⟩
  have herg_smul : ErgodicSMul (Multiplicative ℤ) Ω μ :=
    ⟨fun {s} hm hinv ↦ herg.aeconst_set hm.nullMeasurableSet (by
      have h1 := hinv (Multiplicative.ofAdd 1)
      have heq : ((Multiplicative.ofAdd 1 : Multiplicative ℤ) • ·) ⁻¹' s = θ ⁻¹' s := by
        ext ω
        change zpowEquiv θ 1 ω ∈ s ↔ θ ω ∈ s
        rw [zpowEquiv_one]
      rwa [heq] at h1)⟩
  have hbirk := tendsto_folnerAverage_count_ae_of_ergodicSMul_prob
    isCompactLeftFolnerSeq_intInterval isTemperedSeq_intInterval hf
  filter_upwards [hbirk] with ω hω
  refine hω.congr fun n ↦ ?_
  have hcard : ((intIntervalFinset n).card : ℝ) = (n : ℝ) + 1 := by
    rw [card_intIntervalFinset]
    push_cast
    ring
  rw [hcard]
  congr 1
  dsimp [intIntervalFinset]
  rw [Finset.sum_image (fun a _ b _ hab ↦ Multiplicative.ofAdd.injective hab)]
  have himg : Finset.Ico (0 : ℤ) ((n : ℤ) + 1) = (Finset.range (n + 1)).image Nat.cast := by
    ext z
    simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hz0, hzn⟩
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz0
      exact ⟨k, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨Nat.cast_nonneg k, by omega⟩
  rw [himg, Finset.sum_image (fun a _ b _ hab ↦ Nat.cast_injective hab)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change f (zpowEquiv θ (k : ℤ) ω) = f ((θ^[k]) ω)
  rw [zpowEquiv_natCast_apply]

/-- **Lemma 3 (Straumann & Mikosch 2006, Lemma 2.4)**:
Let `(X_t)_{t ∈ ℕ}` be a stationary and ergodic sequence of nonnegative real random variables
generated by an ergodic equivalence `θ : Ω ≃ᵐ Ω` (`X t ω = X₀ ((θ^[t]) ω)`), satisfying
`-∞ ≤ 𝔼[log X₀] < 0` (`HasNegLogExpectation μ X₀`). Then `∏_{t=0}^n X_t → 0` e.a.s. as
`n → ∞`. -/
theorem tendstoExpAE_finset_prod_of_hasNegLogExpectation {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {θ : Ω ≃ᵐ Ω}
    (herg : Ergodic θ μ) {X₀ : Ω → ℝ}
    (hX₀_meas : Measurable X₀) (hX₀_nn : ∀ ω, 0 ≤ X₀ ω)
    (hneg : HasNegLogExpectation μ X₀) :
    TendstoExpAE μ (fun (n : ℕ) (ω : Ω) ↦ ∏ t ∈ Finset.range (n + 1), X₀ ((θ^[t]) ω)) := by
  obtain ⟨M, hM⟩ :=
    (hasNegLogExpectation_iff_exists_trunc_lt_zero hX₀_meas.aestronglyMeasurable
      (Eventually.of_forall hX₀_nn) hneg.1).mp hneg
  let g : Ω → ℝ := fun ω ↦ Real.log (max (X₀ ω) (Real.exp (-(M : ℝ))))
  set c : ℝ := ∫ ω, g ω ∂μ
  have hc_neg : c < 0 := hM
  have hg_meas : Measurable g := Real.measurable_log.comp (hX₀_meas.max measurable_const)
  have hg_int : Integrable g μ := by
    refine Integrable.mono' (hneg.1.add (integrable_const (M : ℝ))) hg_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    dsimp only [Pi.add_apply, g]
    refine ⟨?_, ?_⟩
    · have hpos : 0 < Real.exp (-(M : ℝ)) := Real.exp_pos _
      have h1 : -(M : ℝ) ≤ Real.log (max (X₀ ω) (Real.exp (-(M : ℝ)))) := by
        calc -(M : ℝ) = Real.log (Real.exp (-(M : ℝ))) := (Real.log_exp _).symm
          _ ≤ Real.log (max (X₀ ω) (Real.exp (-(M : ℝ)))) := Real.log_le_log hpos (le_max_right _ _)
      linarith [posLog_nonneg (x := X₀ ω)]
    · have hpos : 0 < max (X₀ ω) (Real.exp (-(M : ℝ))) :=
        lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
      have hexp_le : Real.exp (-(M : ℝ)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith [show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M]
      have hmax : max (X₀ ω) (Real.exp (-(M : ℝ))) ≤ max 1 (X₀ ω) :=
        max_le (le_max_right 1 _) (hexp_le.trans (le_max_left 1 _))
      have h1 : Real.log (max (X₀ ω) (Real.exp (-(M : ℝ)))) ≤ log⁺ (X₀ ω) := by
        rw [Real.posLog_eq_log_max_one (hX₀_nn ω)]
        exact Real.log_le_log hpos hmax
      linarith [show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M]
  have hbirk := tendsto_birkhoffAverage_ae_of_ergodic_equiv herg hg_int
  set γ : ℝ := Real.exp (-c / 2)
  have hγ_gt : 1 < γ := Real.one_lt_exp_iff.mpr (by linarith)
  have hγ_pos : 0 < γ := by linarith
  refine ⟨γ, hγ_gt, ?_⟩
  filter_upwards [hbirk] with ω hω
  have hev34 : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.range (n + 1), g ((θ^[t]) ω) < 3 * c / 4 :=
    hω.eventually (gt_mem_nhds (by linarith))
  have hexp_tend : Tendsto (fun n : ℕ ↦ Real.exp (((n : ℝ) + 1) * (c / 4) + -c / 2))
      atTop (𝓝 0) := by
    have hlin : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (c / 4)) atTop atBot :=
      Filter.Tendsto.atTop_mul_const_of_neg (by linarith : c / 4 < 0)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right atTop (-c / 2) hlin)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tend
    (Eventually.of_forall fun n ↦ mul_nonneg (pow_nonneg hγ_pos.le n)
      (Finset.prod_nonneg fun t _ ↦ hX₀_nn ((θ^[t]) ω))) ?_
  refine hev34.mono fun n hn ↦ ?_
  have hprod_le : ∏ t ∈ Finset.range (n + 1), X₀ ((θ^[t]) ω) ≤
      Real.exp (∑ t ∈ Finset.range (n + 1), g ((θ^[t]) ω)) := by
    have hstep : ∀ k : ℕ, ∏ t ∈ Finset.range k, X₀ ((θ^[t]) ω) ≤
        Real.exp (∑ t ∈ Finset.range k, g ((θ^[t]) ω)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
        have hpos : 0 < max (X₀ ((θ^[k]) ω)) (Real.exp (-(M : ℝ))) :=
          lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
        have hk_le : X₀ ((θ^[k]) ω) ≤ Real.exp (g ((θ^[k]) ω)) := by
          calc X₀ ((θ^[k]) ω)
              ≤ max (X₀ ((θ^[k]) ω)) (Real.exp (-(M : ℝ))) := le_max_left _ _
            _ = Real.exp (g ((θ^[k]) ω)) := (Real.exp_log hpos).symm
        exact mul_le_mul ih hk_le (hX₀_nn _) (Real.exp_nonneg _)
    exact hstep (n + 1)
  have hsum_le : ∑ t ∈ Finset.range (n + 1), g ((θ^[t]) ω) ≤ ((n : ℝ) + 1) * (3 * c / 4) := by
    have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact (inv_mul_lt_iff₀ hpos_n).mp hn |>.le
  have hpow_eq : γ ^ n = Real.exp ((n : ℝ) * (-c / 2)) := by
    rw [← Real.exp_nat_mul]
  calc γ ^ n * ∏ t ∈ Finset.range (n + 1), X₀ ((θ^[t]) ω)
      ≤ Real.exp ((n : ℝ) * (-c / 2)) *
          Real.exp (∑ t ∈ Finset.range (n + 1), g ((θ^[t]) ω)) := by
        rw [hpow_eq]
        exact mul_le_mul_of_nonneg_left hprod_le (Real.exp_nonneg _)
    _ = Real.exp ((n : ℝ) * (-c / 2) + ∑ t ∈ Finset.range (n + 1), g ((θ^[t]) ω)) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (((n : ℝ) + 1) * (c / 4) + -c / 2) := by
        refine Real.exp_le_exp.mpr ?_
        linarith

/-- Uniform-rate shifted version of Lemma 3 for Proposition 3 (`eq:wts1` and `eq:wts2`):
if `X₀ ≥ 0` satisfies `HasNegLogExpectation μ X₀` under an ergodic equivalence `θ`, then there
exists a deterministic `γ > 1` such that almost surely, for EVERY starting index `K₀ : ℕ`,
`γ ^ n * ∏ t ∈ Finset.Ico K₀ (n + 1), X₀ ((θ^[t]) ω) → 0` as `n → ∞`. -/
theorem tendstoExpAE_shifted_finset_prod_of_hasNegLogExpectation {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {θ : Ω ≃ᵐ Ω}
    (herg : Ergodic θ μ) {X₀ : Ω → ℝ}
    (hX₀_meas : Measurable X₀) (hX₀_nn : ∀ ω, 0 ≤ X₀ ω)
    (hneg : HasNegLogExpectation μ X₀) :
    ∃ γ : ℝ, 1 < γ ∧ ∀ᵐ ω ∂μ, ∀ K₀ : ℕ,
      Tendsto (fun n : ℕ ↦ γ ^ n * ∏ t ∈ Finset.Ico K₀ (n + 1), X₀ ((θ^[t]) ω))
        atTop (𝓝 0) := by
  obtain ⟨γ, hγ, hae0⟩ := tendstoExpAE_finset_prod_of_hasNegLogExpectation herg hX₀_meas hX₀_nn hneg
  have hγ_pos : 0 < γ := by linarith
  have hae_all : ∀ᵐ ω ∂μ, ∀ K₀ : ℕ,
      Tendsto (fun m : ℕ ↦ γ ^ m * ∏ j ∈ Finset.range (m + 1), X₀ ((θ^[j]) ((θ^[K₀]) ω)))
        atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro K₀
    have hmp : MeasurePreserving (θ^[K₀]) μ μ := herg.toMeasurePreserving.iterate K₀
    exact hmp.quasiMeasurePreserving.ae hae0
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [hae_all] with ω hω K₀
  have hshift := (tendsto_const_nhds (x := γ ^ K₀)).mul ((hω K₀).comp (tendsto_sub_atTop_nat K₀))
  rw [mul_zero] at hshift
  refine hshift.congr' ?_
  filter_upwards [eventually_ge_atTop K₀] with n hn
  dsimp only [Function.comp_apply]
  have hpow_eq : γ ^ K₀ * γ ^ (n - K₀) = γ ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  have hprod_eq : ∏ j ∈ Finset.range (n - K₀ + 1), X₀ ((θ^[j]) ((θ^[K₀]) ω)) =
      ∏ t ∈ Finset.Ico K₀ (n + 1), X₀ ((θ^[t]) ω) := by
    have himg : Finset.Ico K₀ (n + 1) = (Finset.range (n - K₀ + 1)).image (fun j ↦ j + K₀) := by
      ext t
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨ht1, ht2⟩
        exact ⟨t - K₀, by omega, Nat.sub_add_cancel ht1⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [himg, Finset.prod_image (fun a _ b _ hab ↦ by omega)]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [← Function.iterate_add_apply]
  rw [← mul_assoc, hpow_eq, hprod_eq]

end Lemma3

end Papers.arxiv_2510_05716
