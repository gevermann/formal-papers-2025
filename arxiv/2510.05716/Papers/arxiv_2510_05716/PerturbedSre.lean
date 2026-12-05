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

public import Papers.arxiv_2510_05716.BackwardContraction
public import Papers.arxiv_2510_05716.Basic
public import Papers.arxiv_2510_05716.ExistenceUniqueness
public import Papers.arxiv_2510_05716.Lemmata
public import Papers.arxiv_2510_05716.LipschitzIterates

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Perturbation Helpers and Inductive Backward Orbit Estimates

This module develops the logarithmic-moment perturbation lemmas and inductive backward orbit
estimates used in the proof of Proposition 3 in Section `\ref{sec:proofs}` of Frederik Krabbe's
note (`arXiv:2510.05716`, `note_3.tex`):

1. **Product stability and log-expectation perturbation helpers**:
   - `TendstoExpAE.mul`: pointwise product of two nonnegative e.a.s.-convergent sequences converges
     to `0` e.a.s.
   - `exists_add_pos_hasNegLogExpectation` and `exists_add_pos_between_log_hasNegLogExpectation`:
     monotone and intermediate-value perturbation lemmas for `-∞ ≤ 𝔼[log X] < 0`.
   - `tendstoExpAE_finset_prod_of_ae_le_add`: Lemma 3 stability under additive e.a.s.
     perturbations `U_k ≤ W₀(T^{k+1} ω) + D_k` with `D_k → 0` e.a.s.
2. **Inductive backward orbit perturbation (`tendstoExpAE_iterBackward_apply_sub` and
   `tendstoExpAE_lipConstOn_iterBackward_sub_of_affine`)**:
   Proves Equation `\eqref{eq:C2}` (`‖Φhat_t^{(n)}(y) - Φ_t^{(n)}(y)‖ → 0` e.a.s.) in full
   nonlinear generality and Equation `\eqref{eq:C3}` (`Λ(Φhat_t^{(n)} - Φ_t^{(n)}) → 0` e.a.s.) in
   the affine case.

## Main declarations

- `Papers.«arxiv-2510.05716».TendstoExpAE.mul`
- `Papers.«arxiv-2510.05716».exists_add_pos_hasNegLogExpectation`
- `Papers.«arxiv-2510.05716».exists_add_pos_between_log_hasNegLogExpectation`
- `Papers.«arxiv-2510.05716».tendstoExpAE_finset_prod_of_ae_le_add`
- `Papers.«arxiv-2510.05716».integrable_posLog_norm_iterBackward_sub`
- `Papers.«arxiv-2510.05716».integrable_posLog_lipConstOn_iterBackward`
- `Papers.«arxiv-2510.05716».tendstoExpAE_iterBackward_apply_sub`
- `Papers.«arxiv-2510.05716».tendstoExpAE_lipConstOn_iterBackward_sub_of_affine`

## Source correspondence

- `note_3.tex`, Section `\ref{sec:proofs}`, lines 193–218 and
  244–253 (Equations `\eqref{eq:C2}` and `\eqref{eq:C3}`).

## Formalization notes

See `README.md#formalization-notes` regarding Eq. (13) (lines 198–200 and 215)
in the general nonlinear case `r ≥ 2`.
-/

@[expose] public section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_05716

/-! ### 1. Product stability and logarithmic-moment perturbation lemmas -/

section PerturbationHelpers

/-- If `X, Y : ℕ → Ω → ℝ` are nonnegative and both converge to `0` exponentially fast almost
surely, then their pointwise product `X * Y` converges to `0` e.a.s. -/
theorem TendstoExpAE.mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} (hX_nn : ∀ t ω, 0 ≤ X t ω) (hY_nn : ∀ t ω, 0 ≤ Y t ω)
    (hX : TendstoExpAE μ X) (hY : TendstoExpAE μ Y) :
    TendstoExpAE μ (fun t ω ↦ X t ω * Y t ω) := by
  classical
  have haeY := hY.ae_tendsto_zero
  let C : Ω → ℝ := fun ω ↦
    if h : BddAbove (range fun t : ℕ ↦ Y t ω) then max 0 (sSup (range fun t : ℕ ↦ Y t ω)) else 0
  have hprod := hX.mul_ae_const C
  refine hprod.mono ?_
  filter_upwards [haeY] with ω hωY
  obtain ⟨B, hB⟩ := hωY.bddAbove_range
  have hbdd : BddAbove (range fun t : ℕ ↦ Y t ω) := ⟨B, hB⟩
  refine Eventually.of_forall fun t ↦ ?_
  refine ⟨mul_nonneg (hX_nn t ω) (hY_nn t ω), ?_⟩
  have hYt_le : Y t ω ≤ C ω := by
    by_cases hbdd' : BddAbove (range fun t : ℕ ↦ Y t ω)
    · simp only [C, hbdd', ↓reduceDIte]
      exact (le_csSup hbdd' ⟨t, rfl⟩).trans (le_max_right 0 _)
    · exact False.elim (hbdd' hbdd)
  calc X t ω * Y t ω
      ≤ X t ω * C ω := mul_le_mul_of_nonneg_left hYt_le (hX_nn t ω)
    _ = C ω * X t ω := mul_comm _ _

/-- If `X ≥ 0` satisfies `-∞ ≤ 𝔼[log X] < 0`, then there exists `ε > 0` such that
`-∞ ≤ 𝔼[log (X + ε)] < 0`. -/
theorem exists_add_pos_hasNegLogExpectation {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_nn : ∀ ω, 0 ≤ X ω)
    (hneg : HasNegLogExpectation μ X) :
    ∃ ε : ℝ, 0 < ε ∧ HasNegLogExpectation μ (fun ω ↦ X ω + ε) := by
  obtain ⟨M, hM⟩ :=
    (hasNegLogExpectation_iff_exists_trunc_lt_zero hX_meas.aestronglyMeasurable
      (Eventually.of_forall hX_nn) hneg.1).mp hneg
  let f : ℕ → Ω → ℝ := fun k ω ↦ Real.log (max (X ω + 1 / ((k : ℝ) + 1)) (Real.exp (-(M : ℝ))))
  let fLim : Ω → ℝ := fun ω ↦ Real.log (max (X ω) (Real.exp (-(M : ℝ))))
  have hf_meas : ∀ k : ℕ, AEStronglyMeasurable (f k) μ := by
    intro k
    have hcont : Continuous (fun x : ℝ ↦ Real.log (max (x + 1 / ((k : ℝ) + 1))
        (Real.exp (-(M : ℝ))))) :=
      Real.continuousOn_log.comp_continuous
        ((continuous_id.add continuous_const).max continuous_const) fun _ ↦
        (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)).ne'
    exact hcont.comp_aestronglyMeasurable hX_meas.aestronglyMeasurable
  let bound : Ω → ℝ := fun ω ↦ (M : ℝ) + log⁺ (X ω + 1)
  have hbound_int : Integrable bound μ := by
    have h1 : Integrable (fun ω ↦ log⁺ (X ω + 1)) μ := by
      have hdom : Integrable (fun ω ↦ 2 * Real.log 2 + log⁺ (X ω) + log⁺ 1) μ :=
        ((integrable_const _).add hneg.1).add (integrable_const _)
      refine Integrable.mono' hdom
        (Real.continuous_posLog.comp_aestronglyMeasurable
          (hX_meas.aestronglyMeasurable.add aestronglyMeasurable_const))
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg posLog_nonneg]
      exact posLog_add_le_two_mul_log_two (hX_nn ω) zero_le_one
    exact (integrable_const _).add h1
  have hbound_le : ∀ k : ℕ, ∀ᵐ ω ∂μ, ‖f k ω‖ ≤ bound ω := by
    intro k
    refine Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    dsimp only [f, bound]
    refine ⟨?_, ?_⟩
    · have hpos : 0 < Real.exp (-(M : ℝ)) := Real.exp_pos _
      have h1 : -(M : ℝ) ≤ Real.log (max (X ω + 1 / ((k : ℝ) + 1)) (Real.exp (-(M : ℝ)))) := by
        calc -(M : ℝ) = Real.log (Real.exp (-(M : ℝ))) := (Real.log_exp _).symm
          _ ≤ Real.log (max (X ω + 1 / ((k : ℝ) + 1)) (Real.exp (-(M : ℝ)))) :=
            Real.log_le_log hpos (le_max_right _ _)
      linarith [posLog_nonneg (x := X ω + 1)]
    · have hpos : 0 < max (X ω + 1 / ((k : ℝ) + 1)) (Real.exp (-(M : ℝ))) :=
        lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
      have hstep : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
      have hexp_le : Real.exp (-(M : ℝ)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith [show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M]
      have hmax : max (X ω + 1 / ((k : ℝ) + 1)) (Real.exp (-(M : ℝ))) ≤ max 1 (X ω + 1) :=
        max_le ((by linarith : X ω + 1 / ((k : ℝ) + 1) ≤ X ω + 1).trans (le_max_right 1 _))
          (hexp_le.trans (le_max_left 1 _))
      have h1 : Real.log (max (X ω + 1 / ((k : ℝ) + 1)) (Real.exp (-(M : ℝ)))) ≤
          log⁺ (X ω + 1) := by
        rw [Real.posLog_eq_log_max_one (by linarith [hX_nn ω])]
        exact Real.log_le_log hpos hmax
      linarith [show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M]
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ f k ω) atTop (𝓝 (fLim ω)) := by
    refine Eventually.of_forall fun ω ↦ ?_
    have hcont : Continuous (fun x : ℝ ↦ Real.log (max x (Real.exp (-(M : ℝ))))) :=
      Real.continuousOn_log.comp_continuous (continuous_id.max continuous_const) fun _ ↦
        (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)).ne'
    have hadd : Tendsto (fun k : ℕ ↦ X ω + 1 / ((k : ℝ) + 1)) atTop (𝓝 (X ω)) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h0
    exact hcont.continuousAt.tendsto.comp hadd
  have htend_int : Tendsto (fun k : ℕ ↦ ∫ ω, f k ω ∂μ) atTop (𝓝 (∫ ω, fLim ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence bound hf_meas hbound_int hbound_le hlim
  obtain ⟨k, hk⟩ := (htend_int.eventually (gt_mem_nhds hM)).exists
  let ε : ℝ := 1 / ((k : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  refine ⟨ε, hε_pos, ?_⟩
  have hpos_eps : Integrable (fun ω ↦ log⁺ (X ω + ε)) μ := by
    have hdom : Integrable (fun ω ↦ 2 * Real.log 2 + log⁺ (X ω) + log⁺ ε) μ :=
      ((integrable_const _).add hneg.1).add (integrable_const _)
    refine Integrable.mono' hdom
      (Real.continuous_posLog.comp_aestronglyMeasurable
        (hX_meas.aestronglyMeasurable.add aestronglyMeasurable_const))
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg posLog_nonneg]
    exact posLog_add_le_two_mul_log_two (hX_nn ω) hε_pos.le
  exact (hasNegLogExpectation_iff_exists_trunc_lt_zero
    (hX_meas.add measurable_const).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ add_nonneg (hX_nn ω) hε_pos.le) hpos_eps).mpr ⟨M, hk⟩

/-- Given `X ≥ 0` with `-∞ ≤ 𝔼[log X] < 0` and any `γ₁ ∈ (0, 1)`, there exists `ε̃ > 0` such that
`Real.log γ₁ < ∫ ω, Real.log (X ω + ε̃) ∂μ < 0`, so both `X + ε̃` and `γ₁ / (X + ε̃)` satisfy
`HasNegLogExpectation`. -/
theorem exists_add_pos_between_log_hasNegLogExpectation {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_nn : ∀ ω, 0 ≤ X ω)
    (hneg : HasNegLogExpectation μ X) {γ₁ : ℝ} (hγ₁_pos : 0 < γ₁) (hγ₁_lt : γ₁ < 1) :
    ∃ ε : ℝ, 0 < ε ∧
      HasNegLogExpectation μ (fun ω ↦ X ω + ε) ∧
      HasNegLogExpectation μ (fun ω ↦ γ₁ / (X ω + ε)) := by
  obtain ⟨ε₀, hε₀_pos, hneg₀⟩ := exists_add_pos_hasNegLogExpectation hX_meas hX_nn hneg
  let ε₁ : ℝ := min ε₀ (1 / 2)
  have hε₁_pos : 0 < ε₁ := lt_min hε₀_pos (by norm_num)
  have hε₁_le_one : ε₁ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hpos1_int : Integrable (fun ω ↦ log⁺ (X ω + 1)) μ := by
    have hdom : Integrable (fun ω ↦ 2 * Real.log 2 + log⁺ (X ω) + log⁺ 1) μ :=
      ((integrable_const _).add hneg.1).add (integrable_const _)
    refine Integrable.mono' hdom
      (Real.continuous_posLog.comp_aestronglyMeasurable
        (hX_meas.aestronglyMeasurable.add aestronglyMeasurable_const))
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg posLog_nonneg]
    exact posLog_add_le_two_mul_log_two (hX_nn ω) zero_le_one
  let bound : Ω → ℝ := fun ω ↦ |Real.log ε₁| + log⁺ (X ω + 1)
  have hbound_int : Integrable bound μ := (integrable_const _).add hpos1_int
  have hlog_bound : ∀ c ∈ Icc ε₁ 1, ∀ ω : Ω, ‖Real.log (X ω + c)‖ ≤ bound ω := by
    intro c hc ω
    rw [Real.norm_eq_abs, abs_le]
    dsimp only [bound]
    refine ⟨?_, ?_⟩
    · have h1 : Real.log ε₁ ≤ Real.log (X ω + c) :=
        Real.log_le_log hε₁_pos (by linarith [hX_nn ω, hc.1])
      linarith [neg_abs_le (Real.log ε₁), posLog_nonneg (x := X ω + 1)]
    · have h1 : Real.log (X ω + c) ≤ log⁺ (X ω + 1) := by
        rw [Real.posLog_eq_log_max_one (by linarith [hX_nn ω])]
        exact Real.log_le_log (by linarith [hX_nn ω, hε₁_pos, hc.1])
          ((by linarith [hc.2] : X ω + c ≤ X ω + 1).trans (le_max_right 1 _))
      linarith [abs_nonneg (Real.log ε₁)]
  have hlog_meas : ∀ c : ℝ, AEStronglyMeasurable (fun ω ↦ Real.log (X ω + c)) μ := fun c ↦
    (Real.measurable_log.comp (hX_meas.add measurable_const)).aestronglyMeasurable
  have hlog_int : ∀ c ∈ Icc ε₁ 1, Integrable (fun ω ↦ Real.log (X ω + c)) μ := fun c hc ↦
    Integrable.mono' hbound_int (hlog_meas c) (Eventually.of_forall (hlog_bound c hc))
  let h : ℝ → ℝ := fun c ↦ ∫ ω, Real.log (X ω + c) ∂μ
  have hh_cont : ContinuousOn h (Icc ε₁ 1) := by
    rw [Metric.continuousOn_iff]
    intro c₀ hc₀ η hη
    by_contra hnot
    push Not at hnot
    have hex : ∀ k : ℕ, ∃ c ∈ Icc ε₁ 1,
        dist c c₀ < 1 / ((k : ℝ) + 1) ∧ η ≤ dist (h c) (h c₀) := fun k ↦
      hnot (1 / ((k : ℝ) + 1)) (by positivity)
    choose c hc_mem hc_dist hc_far using hex
    have hc_tend : Tendsto c atTop (𝓝 c₀) := by
      rw [Metric.tendsto_atTop]
      intro r hr
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / r)
      refine ⟨K, fun k hk ↦ lt_trans (hc_dist k) ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < (K : ℝ) * r := (div_lt_iff₀ hr).mp hK
      have h2 : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      nlinarith
    have hlim : ∀ᵐ ω ∂μ, Tendsto (fun k : ℕ ↦ Real.log (X ω + c k)) atTop
        (𝓝 (Real.log (X ω + c₀))) := by
      refine Eventually.of_forall fun ω ↦ ?_
      have hpos : X ω + c₀ ≠ 0 := by linarith [hX_nn ω, hε₁_pos, hc₀.1]
      exact (Real.continuousAt_log hpos).tendsto.comp (tendsto_const_nhds.add hc_tend)
    have htend_h := tendsto_integral_of_dominated_convergence bound
      (fun k ↦ hlog_meas (c k)) hbound_int
      (fun k ↦ Eventually.of_forall (hlog_bound (c k) (hc_mem k))) hlim
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend_h η hη)
    exact not_lt_of_ge (hc_far K) (hK K le_rfl)
  have hh_eps1_lt : h ε₁ < 0 := by
    obtain ⟨M₀, hM₀⟩ :=
      (hasNegLogExpectation_iff_exists_trunc_lt_zero
        (hX_meas.add measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ add_nonneg (hX_nn ω) hε₀_pos.le) hneg₀.1).mp hneg₀
    have hint_trunc : Integrable
        (fun ω ↦ Real.log (max (X ω + ε₀) (Real.exp (-(M₀ : ℝ))))) μ := by
      have hcont : Continuous (fun x : ℝ ↦ Real.log (max (x + ε₀) (Real.exp (-(M₀ : ℝ))))) :=
        Real.continuousOn_log.comp_continuous
          ((continuous_id.add continuous_const).max continuous_const) fun _ ↦
          (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)).ne'
      have hdom : Integrable (fun ω ↦ (M₀ : ℝ) + log⁺ (X ω + ε₀)) μ :=
        (integrable_const _).add hneg₀.1
      refine Integrable.mono' hdom
        (hcont.comp_aestronglyMeasurable hX_meas.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      refine ⟨?_, ?_⟩
      · have hpos : 0 < Real.exp (-(M₀ : ℝ)) := Real.exp_pos _
        have h1 : -(M₀ : ℝ) ≤ Real.log (max (X ω + ε₀) (Real.exp (-(M₀ : ℝ)))) := by
          calc -(M₀ : ℝ) = Real.log (Real.exp (-(M₀ : ℝ))) := (Real.log_exp _).symm
            _ ≤ Real.log (max (X ω + ε₀) (Real.exp (-(M₀ : ℝ)))) :=
              Real.log_le_log hpos (le_max_right _ _)
        linarith [posLog_nonneg (x := X ω + ε₀)]
      · have hpos : 0 < max (X ω + ε₀) (Real.exp (-(M₀ : ℝ))) :=
          lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
        have hexp_le : Real.exp (-(M₀ : ℝ)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          linarith [show (0 : ℝ) ≤ (M₀ : ℝ) from Nat.cast_nonneg M₀]
        have hmax : max (X ω + ε₀) (Real.exp (-(M₀ : ℝ))) ≤ max 1 (X ω + ε₀) :=
          max_le (le_max_right 1 _) (hexp_le.trans (le_max_left 1 _))
        have h1 : Real.log (max (X ω + ε₀) (Real.exp (-(M₀ : ℝ)))) ≤ log⁺ (X ω + ε₀) := by
          rw [Real.posLog_eq_log_max_one (by linarith [hX_nn ω])]
          exact Real.log_le_log hpos hmax
        linarith [show (0 : ℝ) ≤ (M₀ : ℝ) from Nat.cast_nonneg M₀]
    have hle : h ε₁ ≤ ∫ ω, Real.log (max (X ω + ε₀) (Real.exp (-(M₀ : ℝ)))) ∂μ := by
      refine integral_mono (hlog_int ε₁ ⟨le_rfl, hε₁_le_one⟩) hint_trunc fun ω ↦ ?_
      exact Real.log_le_log (by linarith [hX_nn ω])
        ((by linarith [min_le_left ε₀ (1 / 2 : ℝ)] : X ω + ε₁ ≤ X ω + ε₀).trans
          (le_max_left _ _))
    exact lt_of_le_of_lt hle hM₀
  have hh_one_ge : 0 ≤ h 1 :=
    integral_nonneg fun ω ↦ Real.log_nonneg (by linarith [hX_nn ω])
  have hlogγ₁_neg : Real.log γ₁ < 0 := Real.log_neg hγ₁_pos hγ₁_lt
  let target : ℝ := max (h ε₁) (Real.log γ₁) / 2
  have hmax_neg : max (h ε₁) (Real.log γ₁) < 0 := max_lt hh_eps1_lt hlogγ₁_neg
  have htarget_mem : target ∈ Icc (h ε₁) (h 1) := by
    dsimp [target]
    refine ⟨?_, ?_⟩
    · have h1 : h ε₁ ≤ max (h ε₁) (Real.log γ₁) := le_max_left _ _
      linarith
    · linarith
  obtain ⟨ε, hε_mem, hε_eq⟩ := intermediate_value_Icc hε₁_le_one hh_cont htarget_mem
  have hε_pos : 0 < ε := lt_of_lt_of_le hε₁_pos hε_mem.1
  have hlogγ₁_lt_target : Real.log γ₁ < target := by
    dsimp [target]
    have h1 : Real.log γ₁ ≤ max (h ε₁) (Real.log γ₁) := le_max_right _ _
    linarith
  have htarget_neg : target < 0 := by
    dsimp [target]
    linarith
  refine ⟨ε, hε_pos, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := exists_nat_gt (-Real.log ε₁)
    have hnegM : -(M : ℝ) < Real.log ε₁ := by linarith
    have hexpM : Real.exp (-(M : ℝ)) ≤ ε₁ :=
      (Real.exp_lt_exp.mpr hnegM).le.trans_eq (Real.exp_log hε₁_pos)
    have hpos_eps : Integrable (fun ω ↦ log⁺ (X ω + ε)) μ := by
      have hdom : Integrable (fun ω ↦ 2 * Real.log 2 + log⁺ (X ω) + log⁺ ε) μ :=
        ((integrable_const _).add hneg.1).add (integrable_const _)
      refine Integrable.mono' hdom
        (Real.continuous_posLog.comp_aestronglyMeasurable
          (hX_meas.aestronglyMeasurable.add aestronglyMeasurable_const))
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg posLog_nonneg]
      exact posLog_add_le_two_mul_log_two (hX_nn ω) hε_pos.le
    refine (hasNegLogExpectation_iff_exists_trunc_lt_zero
      (hX_meas.add measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ add_nonneg (hX_nn ω) hε_pos.le) hpos_eps).mpr ⟨M, ?_⟩
    have hmax_eq : (fun ω ↦ Real.log (max (X ω + ε) (Real.exp (-(M : ℝ))))) =
        fun ω ↦ Real.log (X ω + ε) := by
      ext ω
      rw [max_eq_left (hexpM.trans (by linarith [hX_nn ω, hε_mem.1]))]
    simp only [Pi.add_apply]
    rw [hmax_eq]
    change h ε < 0
    rw [hε_eq]
    exact htarget_neg
  · let Y₀ : Ω → ℝ := fun ω ↦ γ₁ / (X ω + ε)
    have hY₀_meas : Measurable Y₀ :=
      measurable_const.div (hX_meas.add measurable_const)
    have hY₀_pos : ∀ ω, 0 < Y₀ ω := fun ω ↦ div_pos hγ₁_pos (by linarith [hX_nn ω])
    have hlogY₀_eq : ∀ ω, Real.log (Y₀ ω) = Real.log γ₁ - Real.log (X ω + ε) := fun ω ↦
      Real.log_div hγ₁_pos.ne' (by linarith [hX_nn ω])
    have hlogY₀_int : Integrable (fun ω ↦ Real.log (Y₀ ω)) μ := by
      have heq : (fun ω ↦ Real.log (Y₀ ω)) = fun ω ↦ Real.log γ₁ - Real.log (X ω + ε) :=
        funext hlogY₀_eq
      rw [heq]
      exact (integrable_const _).sub (hlog_int ε hε_mem)
    have hposY₀_int : Integrable (fun ω ↦ log⁺ (Y₀ ω)) μ := by
      refine Integrable.mono' hlogY₀_int.norm
        (Real.continuous_posLog.comp_aestronglyMeasurable hY₀_meas.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg posLog_nonneg, Real.posLog_apply]
      exact max_le (norm_nonneg _) (le_abs_self _)
    have hinvY₀_int : Integrable (fun ω ↦ log⁺ (Y₀ ω)⁻¹) μ := by
      refine Integrable.mono' hlogY₀_int.norm
        (Real.continuous_posLog.comp_aestronglyMeasurable hY₀_meas.inv.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg posLog_nonneg, Real.posLog_apply, Real.log_inv]
      exact max_le (norm_nonneg _) (neg_le_abs _)
    have hlint_inv : (∫⁻ ω, if Y₀ ω ≤ 0 then ⊤ else ENNReal.ofReal (log⁺ (Y₀ ω)⁻¹) ∂μ) =
        ENNReal.ofReal (∫ ω, log⁺ (Y₀ ω)⁻¹ ∂μ) := by
      have hcongr : (fun ω ↦ if Y₀ ω ≤ 0 then (⊤ : ℝ≥0∞) else ENNReal.ofReal (log⁺ (Y₀ ω)⁻¹)) =
          fun ω ↦ ENNReal.ofReal (log⁺ (Y₀ ω)⁻¹) := by
        ext ω
        rw [ite_eq_right_iff]
        intro hle
        exact False.elim ((not_le.mpr (hY₀_pos ω)) hle)
      rw [hcongr, ofReal_integral_eq_lintegral_ofReal hinvY₀_int
        (Eventually.of_forall fun _ ↦ posLog_nonneg)]
    have hlint_pos : (∫⁻ ω, ENNReal.ofReal (log⁺ (Y₀ ω)) ∂μ) =
        ENNReal.ofReal (∫ ω, log⁺ (Y₀ ω) ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hposY₀_int
        (Eventually.of_forall fun _ ↦ posLog_nonneg)).symm
    rw [hasNegLogExpectation_def]
    refine ⟨hposY₀_int, ?_⟩
    rw [hlint_pos, hlint_inv, ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (integral_nonneg fun _ ↦ posLog_nonneg)]
    have hsub_eq : (∫ ω, log⁺ (Y₀ ω) ∂μ) - (∫ ω, log⁺ (Y₀ ω)⁻¹ ∂μ) =
        ∫ ω, Real.log (Y₀ ω) ∂μ := by
      rw [← integral_sub hposY₀_int hinvY₀_int]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      exact Real.posLog_sub_posLog_inv
    have hint_neg : ∫ ω, Real.log (Y₀ ω) ∂μ < 0 := by
      have heq : (fun ω ↦ Real.log (Y₀ ω)) = fun ω ↦ Real.log γ₁ - Real.log (X ω + ε) :=
        funext hlogY₀_eq
      rw [heq, integral_sub (integrable_const _) (hlog_int ε hε_mem), integral_const]
      simp only [probReal_univ, one_smul]
      change Real.log γ₁ - h ε < 0
      rw [hε_eq]
      linarith
    linarith

/-- Perturbed Lemma 3: if `T : Ω ≃ᵐ Ω` is ergodic, `W₀ ≥ 0` satisfies `-∞ ≤ 𝔼[log W₀] < 0`,
`0 ≤ U_k ≤ W₀(T^{k+1} ω) + D_k` a.s. for all `k`, and `D_k → 0` e.a.s., then
`∏_{k ∈ range n} U_k → 0` e.a.s. as `n → ∞`. -/
theorem tendstoExpAE_finset_prod_of_ae_le_add {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω ≃ᵐ Ω} (hergT : Ergodic T μ)
    {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀) (hW₀_nn : ∀ ω, 0 ≤ W₀ ω)
    (hW₀_neg : HasNegLogExpectation μ W₀)
    {U D : ℕ → Ω → ℝ} (hU_nn : ∀ k ω, 0 ≤ U k ω)
    (hU_le : ∀ᵐ ω ∂μ, ∀ k : ℕ, U k ω ≤ W₀ ((T^[k + 1]) ω) + D k ω)
    (hD : TendstoExpAE μ D) :
    TendstoExpAE μ (fun (n : ℕ) (ω : Ω) ↦ ∏ k ∈ Finset.range n, U k ω) := by
  classical
  obtain ⟨ε, hε_pos, hneg_eps⟩ := exists_add_pos_hasNegLogExpectation hW₀_meas hW₀_nn hW₀_neg
  have hprod0 := tendstoExpAE_finset_prod_of_hasNegLogExpectation hergT
    (hW₀_meas.add measurable_const) (fun ω ↦ add_nonneg (hW₀_nn ω) hε_pos.le) hneg_eps
  have hprod1 : TendstoExpAE μ
      (fun (n : ℕ) (ω : Ω) ↦ ∏ k ∈ Finset.range n, (W₀ ((T^[k + 1]) ω) + ε)) := by
    have hscaled := hprod0.mul_ae_const (fun _ : Ω ↦ ε⁻¹)
    refine hscaled.mono (Eventually.of_forall fun ω ↦ Eventually.of_forall fun n ↦ ?_)
    refine ⟨Finset.prod_nonneg fun k _ ↦ add_nonneg (hW₀_nn _) hε_pos.le, ?_⟩
    simp only [Pi.add_apply]
    rw [Finset.prod_range_succ']
    simp only [Function.iterate_zero, id_eq]
    have h0_ge : ε ≤ W₀ ω + ε := le_add_of_nonneg_left (hW₀_nn ω)
    calc ∏ k ∈ Finset.range n, (W₀ ((T^[k + 1]) ω) + ε)
        = ε⁻¹ * (ε * ∏ k ∈ Finset.range n, (W₀ ((T^[k + 1]) ω) + ε)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hε_pos.ne', one_mul]
      _ ≤ ε⁻¹ * ((∏ k ∈ Finset.range n, (W₀ ((T^[k + 1]) ω) + ε)) * (W₀ ω + ε)) := by
          rw [mul_comm (∏ k ∈ Finset.range n, (W₀ ((T^[k + 1]) ω) + ε)) (W₀ ω + ε)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h0_ge
              (Finset.prod_nonneg fun k _ ↦ add_nonneg (hW₀_nn _) hε_pos.le))
            (inv_nonneg.mpr hε_pos.le)
  let N₀ : Ω → ℕ := fun ω ↦
    if h : ∃ N : ℕ, ∀ k ≥ N, D k ω ≤ ε then Nat.find h else 0
  let C : Ω → ℝ := fun ω ↦ ∏ k ∈ Finset.range (N₀ ω), max 1 (U k ω / ε)
  have hprodC := hprod1.mul_ae_const C
  refine hprodC.mono ?_
  filter_upwards [hU_le, hD.ae_tendsto_zero] with ω hUω hDω
  have hex : ∃ N : ℕ, ∀ k ≥ N, D k ω ≤ ε := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hDω ε hε_pos
    refine ⟨N, fun k hk ↦ ?_⟩
    have h1 := hN k hk
    rw [Real.dist_eq, sub_zero] at h1
    exact (le_abs_self _).trans h1.le
  have hN₀_spec : ∀ k ≥ N₀ ω, D k ω ≤ ε := by
    by_cases hex' : ∃ N : ℕ, ∀ k ≥ N, D k ω ≤ ε
    · simp only [N₀, hex', ↓reduceDIte]
      exact Nat.find_spec hex'
    · exact False.elim (hex' hex)
  refine Eventually.of_forall fun n ↦ ?_
  refine ⟨Finset.prod_nonneg fun k _ ↦ hU_nn k ω, ?_⟩
  have hterm : ∀ k ∈ Finset.range n,
      U k ω ≤ (if k < N₀ ω then max 1 (U k ω / ε) else 1) * (W₀ ((T^[k + 1]) ω) + ε) := by
    intro k _
    split_ifs with hk
    · have h1 : U k ω ≤ (U k ω / ε) * (W₀ ((T^[k + 1]) ω) + ε) := by
        calc U k ω = (U k ω / ε) * ε := (div_mul_cancel₀ _ hε_pos.ne').symm
          _ ≤ (U k ω / ε) * (W₀ ((T^[k + 1]) ω) + ε) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hW₀_nn _))
              (div_nonneg (hU_nn k ω) hε_pos.le)
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _)
        (add_nonneg (hW₀_nn _) hε_pos.le))
    · push Not at hk
      rw [one_mul]
      exact (hUω k).trans (add_le_add_right (hN₀_spec k hk) _)
  have hprod_le : ∏ k ∈ Finset.range n, U k ω ≤
      (∏ k ∈ Finset.range n, if k < N₀ ω then max 1 (U k ω / ε) else 1) *
        ∏ k ∈ Finset.range n, (W₀ ((T^[k + 1]) ω) + ε) := by
    rw [← Finset.prod_mul_distrib]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      refine mul_le_mul (ih fun k hk ↦ hterm k (Finset.mem_range.mpr (Nat.lt_succ_of_lt
        (Finset.mem_range.mp hk)))) (hterm n (Finset.mem_range.mpr (Nat.lt_succ_self n)))
        (hU_nn n ω) (Finset.prod_nonneg fun k _ ↦ mul_nonneg
          (by split_ifs <;> [exact zero_le_one.trans (le_max_left 1 _); exact zero_le_one])
          (add_nonneg (hW₀_nn _) hε_pos.le))
  have hfac_le : (∏ k ∈ Finset.range n, if k < N₀ ω then max 1 (U k ω / ε) else 1) ≤ C ω := by
    dsimp [C]
    have hfilter : (∏ k ∈ Finset.range n, if k < N₀ ω then max 1 (U k ω / ε) else 1) =
        ∏ k ∈ (Finset.range n).filter (fun k ↦ k < N₀ ω), max 1 (U k ω / ε) := by
      rw [Finset.prod_filter]
    rw [hfilter]
    have hsub : (Finset.range n).filter (fun k ↦ k < N₀ ω) ⊆ Finset.range (N₀ ω) := by
      intro k hk
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
    rw [← Finset.prod_sdiff hsub]
    refine le_mul_of_one_le_left
      (Finset.prod_nonneg fun k _ ↦ zero_le_one.trans (le_max_left 1 _)) ?_
    exact Finset.prod_induction _ (fun x ↦ 1 ≤ x)
      (fun a b ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl (fun _ _ ↦ le_max_left 1 _)
  calc ∏ k ∈ Finset.range n, U k ω
      ≤ (∏ k ∈ Finset.range n, if k < N₀ ω then max 1 (U k ω / ε) else 1) *
          ∏ k ∈ Finset.range n, (W₀ ((T^[k + 1]) ω) + ε) := hprod_le
    _ ≤ C ω * ∏ k ∈ Finset.range n, (W₀ ((T^[k + 1]) ω) + ε) :=
        mul_le_mul_of_nonneg_right hfac_le
          (Finset.prod_nonneg fun k _ ↦ add_nonneg (hW₀_nn _) hε_pos.le)

end PerturbationHelpers

/-! ### 2. Inductive backward orbit perturbation (`eq:C2` and affine `eq:C3`) -/

section BackwardPerturbation

private lemma shiftMap_regularity
    {Ω B : Type*} [MeasurableSpace Ω] {θ : Ω ≃ᵐ Ω}
    [NormedAddCommGroup B] [MeasurableSpace B]
    {Y : Set B} {Φ₀ : Ω → B → B}
    (hΦ₀_maps : ∀ ω, MapsTo (Φ₀ ω) Y Y)
    (hΦ₀_meas : ∀ x ∈ Y, Measurable (fun ω ↦ Φ₀ ω x))
    (hΦ₀_lip : ∀ ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φ₀ ω) Y) :
    (∀ u : ℤ, ∀ ω, MapsTo (shiftMap Φ₀ θ u ω) Y Y) ∧
    (∀ u : ℤ, ∀ x ∈ Y, Measurable (fun ω ↦ shiftMap Φ₀ θ u ω x)) ∧
    (∀ u : ℤ, ∀ ω, ∃ K : ℝ≥0, LipschitzOnWith K (shiftMap Φ₀ θ u ω) Y) :=
  ⟨fun u ω ↦ hΦ₀_maps (zpowEquiv θ u ω),
   fun u x hx ↦ (hΦ₀_meas x hx).comp (zpowEquiv θ u).measurable,
   fun u ω ↦ hΦ₀_lip (zpowEquiv θ u ω)⟩

/-- Finite logarithmic moment of backward orbit displacements `‖Φ_0^{(n)}(y) - y‖` for all
`n : ℕ` under `𝔼[log⁺ ‖Φ_0(y) - y‖] < ∞` and `𝔼[log⁺ Λ(Φ_0)] < ∞`. -/
theorem integrable_posLog_norm_iterBackward_sub
    {Ω B : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : Ω ≃ᵐ Ω} (herg : Ergodic θ μ)
    [NormedAddCommGroup B] [TopologicalSpace.SeparableSpace B]
    [MeasurableSpace B] [BorelSpace B]
    {Y : Set B} {Φ₀ : Ω → B → B}
    (hΦ₀_maps : ∀ ω, MapsTo (Φ₀ ω) Y Y)
    (hΦ₀_meas : ∀ x ∈ Y, Measurable (fun ω ↦ Φ₀ ω x))
    (hΦ₀_lip : ∀ ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φ₀ ω) Y)
    {y : B} (hy : y ∈ Y)
    (hlog_diff : Integrable (fun ω ↦ log⁺ ‖Φ₀ ω y - y‖) μ)
    (hlog_lip₀ : Integrable (fun ω ↦ log⁺ (lipConstOn Y (Φ₀ ω))) μ)
    (n : ℕ) :
    Integrable (fun ω ↦ log⁺ ‖iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) n 0 y - y‖) μ := by
  obtain ⟨hΦ_maps, hΦ_meas, hΦ_lip⟩ := shiftMap_regularity (θ := θ) hΦ₀_maps hΦ₀_meas hΦ₀_lip
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hshift : Integrable
        (fun ω ↦ log⁺ ‖iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) n (-1) y - y‖) μ := by
      have hmp := zpowEquiv_measurePreserving herg.toMeasurePreserving (-1 : ℤ)
      have heq : (fun ω ↦ log⁺ ‖iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) n (-1) y - y‖) =
          (fun ω ↦ log⁺ ‖iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) n 0 y - y‖) ∘
            zpowEquiv θ (-1 : ℤ) := by
        ext ω
        dsimp [Function.comp_apply]
        congr 3
        exact congr_fun (iterBackward_shift Φ₀ θ n (-1) ω) y
      rw [heq]
      exact (hmp.integrable_comp_emb (zpowEquiv θ (-1 : ℤ)).measurableEmbedding).mpr ih
    have hmul_int : Integrable
        (fun ω ↦ log⁺ (lipConstOn Y (Φ₀ ω) *
          ‖iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) n (-1) y - y‖)) μ :=
      integrable_posLog_mul
        (measurable_lipConstOn hΦ₀_meas hΦ₀_lip).aestronglyMeasurable
        ((measurable_iterBackward_apply hΦ_maps hΦ_meas hΦ_lip n (-1) hy).sub
          measurable_const).norm.aestronglyMeasurable
        hlog_lip₀ hshift
    have hsum_int : Integrable
        (fun ω ↦ log⁺ (lipConstOn Y (Φ₀ ω) *
          ‖iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) n (-1) y - y‖ + ‖Φ₀ ω y - y‖)) μ :=
      integrable_posLog_add
        ((measurable_lipConstOn hΦ₀_meas hΦ₀_lip).mul
          ((measurable_iterBackward_apply hΦ_maps hΦ_meas hΦ_lip n (-1) hy).sub
            measurable_const).norm).aestronglyMeasurable
        ((hΦ₀_meas y hy).sub measurable_const).norm.aestronglyMeasurable
        (fun ω ↦ mul_nonneg (lipConstOn_nonneg Y _) (norm_nonneg _))
        (fun _ ↦ norm_nonneg _)
        hmul_int hlog_diff
    refine Integrable.mono' hsum_int
      (Real.continuous_posLog.comp_aestronglyMeasurable
        ((measurable_iterBackward_apply hΦ_maps hΦ_meas hΦ_lip (n + 1) 0 hy).sub
          measurable_const).norm.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg posLog_nonneg]
    have hnn : -1 ≤ ‖iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) (n + 1) 0 y - y‖ :=
      by linarith [norm_nonneg (iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) (n + 1) 0 y - y)]
    refine Real.posLog_le_posLog hnn ?_
    rw [iterBackward_succ, Function.comp_apply, zero_sub]
    change ‖Φ₀ ω (iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) n (-1) y) - y‖ ≤ _
    calc ‖Φ₀ ω (iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) n (-1) y) - y‖
        ≤ ‖Φ₀ ω (iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) n (-1) y) - Φ₀ ω y‖ + ‖Φ₀ ω y - y‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ lipConstOn Y (Φ₀ ω) * ‖iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) n (-1) y - y‖ +
            ‖Φ₀ ω y - y‖ := by
          gcongr
          exact norm_sub_le_lipConstOn_mul (hΦ₀_lip ω)
            (iterBackward_mapsTo (fun u ↦ hΦ_maps u ω) n (-1) hy) hy

/-- Finite logarithmic moment `𝔼[log⁺ Λ(Φ_0^{(n)})] < ∞` for all `n : ℕ`. -/
theorem integrable_posLog_lipConstOn_iterBackward
    {Ω B : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : Ω ≃ᵐ Ω} (herg : Ergodic θ μ)
    [NormedAddCommGroup B] [TopologicalSpace.SeparableSpace B]
    [MeasurableSpace B] [BorelSpace B]
    {Y : Set B} {Φ₀ : Ω → B → B}
    (hΦ₀_maps : ∀ ω, MapsTo (Φ₀ ω) Y Y)
    (hΦ₀_meas : ∀ x ∈ Y, Measurable (fun ω ↦ Φ₀ ω x))
    (hΦ₀_lip : ∀ ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φ₀ ω) Y)
    (hlog_lip₀ : Integrable (fun ω ↦ log⁺ (lipConstOn Y (Φ₀ ω))) μ)
    (n : ℕ) :
    Integrable (fun ω ↦ log⁺ (lipConstOn Y (iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) n 0))) μ := by
  obtain ⟨hΦ_maps, hΦ_meas, hΦ_lip⟩ := shiftMap_regularity (θ := θ) hΦ₀_maps hΦ₀_meas hΦ₀_lip
  have hsum_int : ∀ s : Finset ℕ,
      Integrable (fun ω ↦ ∑ i ∈ s, log⁺ (lipConstOn Y (shiftMap Φ₀ θ (0 - (i : ℤ)) ω))) μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hmp := zpowEquiv_measurePreserving herg.toMeasurePreserving (0 - (a : ℤ))
      have ha_int :
          Integrable (fun ω ↦ log⁺ (lipConstOn Y (shiftMap Φ₀ θ (0 - (a : ℤ)) ω))) μ :=
        (hmp.integrable_comp_emb (zpowEquiv θ (0 - (a : ℤ))).measurableEmbedding).mpr hlog_lip₀
      exact ha_int.add ih
  refine Integrable.mono' (hsum_int (Finset.range n))
    (Real.continuous_posLog.comp_aestronglyMeasurable
      (measurable_lipConstOn
        (fun x hx ↦ measurable_iterBackward_apply hΦ_maps hΦ_meas hΦ_lip n 0 hx)
        (fun ω ↦ iterBackward_exists_lipschitzOnWith (fun u ↦ hΦ_maps u ω)
          (fun u ↦ hΦ_lip u ω) n 0)).aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg posLog_nonneg]
  calc log⁺ (lipConstOn Y (iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) n 0))
      ≤ log⁺ (∏ i ∈ Finset.range n, lipConstOn Y (shiftMap Φ₀ θ (0 - (i : ℤ)) ω)) :=
        Real.posLog_le_posLog
          (by linarith [lipConstOn_nonneg Y (iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) n 0)])
          (lipConstOn_iterBackward_le_prod (fun u ↦ hΦ_maps u ω) (fun u ↦ hΦ_lip u ω) n 0)
    _ ≤ ∑ i ∈ Finset.range n, log⁺ (lipConstOn Y (shiftMap Φ₀ θ (0 - (i : ℤ)) ω)) := by
        induction Finset.range n using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          exact Real.posLog_mul.trans (add_le_add_right ih _)

/-- **Equation `\eqref{eq:C2}` (`note_3.tex`, line 195)**:
Under `𝔼[log⁺ ‖Φ_0(y) - y‖] < ∞`, `𝔼[log⁺ Λ(Φ_0)] < ∞`, `‖Φhat_t(y) - Φ_t(y)‖ → 0` e.a.s.,
and `Λ(Φhat_t - Φ_t) → 0` e.a.s., we have `‖Φhat_t^{(n)}(y) - Φ_t^{(n)}(y)‖ → 0` e.a.s. as
`t → ∞` for every `n : ℕ`. -/
theorem tendstoExpAE_iterBackward_apply_sub
    {Ω B : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : Ω ≃ᵐ Ω} (herg : Ergodic θ μ)
    [NormedAddCommGroup B] [TopologicalSpace.SeparableSpace B]
    [MeasurableSpace B] [BorelSpace B]
    {Y : Set B} {Φ₀ : Ω → B → B} {Φhat : ℤ → Ω → B → B}
    (hΦ₀_maps : ∀ ω, MapsTo (Φ₀ ω) Y Y)
    (hΦ₀_meas : ∀ x ∈ Y, Measurable (fun ω ↦ Φ₀ ω x))
    (hΦ₀_lip : ∀ ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φ₀ ω) Y)
    (hΦhat_maps : ∀ t : ℤ, ∀ ω, MapsTo (Φhat t ω) Y Y)
    (hΦhat_lip : ∀ t : ℤ, ∀ ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φhat t ω) Y)
    {y : B} (hy : y ∈ Y)
    (hlog_diff : Integrable (fun ω ↦ log⁺ ‖Φ₀ ω y - y‖) μ)
    (hlog_lip₀ : Integrable (fun ω ↦ log⁺ (lipConstOn Y (Φ₀ ω))) μ)
    (hpert_pt : TendstoExpAE μ
      (fun (t : ℕ) (ω : Ω) ↦ ‖Φhat (t : ℤ) ω y - shiftMap Φ₀ θ (t : ℤ) ω y‖))
    (hpert_lip : TendstoExpAE μ
      (fun (t : ℕ) (ω : Ω) ↦
        lipConstOn Y (fun x ↦ Φhat (t : ℤ) ω x - shiftMap Φ₀ θ (t : ℤ) ω x)))
    (n : ℕ) :
    TendstoExpAE μ (fun (t : ℕ) (ω : Ω) ↦
      ‖iterBackward (fun u ↦ Φhat u ω) n (t : ℤ) y -
        iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) n (t : ℤ) y‖) := by
  let Φ : ℤ → Ω → B → B := fun u ω ↦ shiftMap Φ₀ θ u ω
  obtain ⟨hΦ_maps, hΦ_meas, hΦ_lip⟩ := shiftMap_regularity (θ := θ) hΦ₀_maps hΦ₀_meas hΦ₀_lip
  induction n with
  | zero =>
    simp
  | succ n ih =>
    let D_prev : ℤ → Ω → ℝ := fun s ω ↦
      ‖iterBackward (fun u ↦ Φhat u ω) n s y - iterBackward (fun u ↦ Φ u ω) n s y‖
    have hD_shift : TendstoExpAE μ (fun t : ℕ ↦ D_prev ((t : ℤ) - 1)) :=
      ih.shift_int (-1)
    let L_diff : ℕ → Ω → ℝ := fun t ω ↦
      lipConstOn Y (fun x ↦ Φhat (t : ℤ) ω x - Φ (t : ℤ) ω x)
    have hterm1 : TendstoExpAE μ (fun t ω ↦ L_diff t ω * D_prev ((t : ℤ) - 1) ω) :=
      TendstoExpAE.mul (fun _ _ ↦ lipConstOn_nonneg Y _) (fun _ _ ↦ norm_nonneg _)
        hpert_lip hD_shift
    have hterm2 : TendstoExpAE μ
        (fun (t : ℕ) (ω : Ω) ↦ lipConstOn Y (Φ₀ ((θ^[t]) ω)) * D_prev ((t : ℤ) - 1) ω) := by
      have heq : (fun (t : ℕ) (ω : Ω) ↦
            lipConstOn Y (Φ₀ ((θ^[t]) ω)) * D_prev ((t : ℤ) - 1) ω) =
          fun (t : ℕ) (ω : Ω) ↦ D_prev ((t : ℤ) - 1) ω * lipConstOn Y (Φ₀ ((θ^[t]) ω)) :=
        funext fun t ↦ funext fun ω ↦ mul_comm _ _
      rw [heq]
      exact tendstoExpAE_mul_of_stationary (Y₀ := fun ω ↦ lipConstOn Y (Φ₀ ω))
        herg.toMeasurePreserving
        (fun _ _ ↦ norm_nonneg _) (fun _ ↦ lipConstOn_nonneg Y _)
        (measurable_lipConstOn hΦ₀_meas hΦ₀_lip) hlog_lip₀ hD_shift
    let W₀ : Ω → ℝ := fun ω ↦ ‖iterBackward (fun u ↦ Φ u ω) n 0 y - y‖
    have hW₀_meas : Measurable W₀ :=
      ((measurable_iterBackward_apply hΦ_maps hΦ_meas hΦ_lip n 0 hy).sub measurable_const).norm
    have hW₀_int : Integrable (fun ω ↦ log⁺ (W₀ ω)) μ :=
      integrable_posLog_norm_iterBackward_sub herg hΦ₀_maps hΦ₀_meas hΦ₀_lip hy
        hlog_diff hlog_lip₀ n
    have hterm3 : TendstoExpAE μ
        (fun t ω ↦ L_diff t ω * ‖iterBackward (fun u ↦ Φ u ω) n ((t : ℤ) - 1) y - y‖) := by
      have heq : (fun t ω ↦ L_diff t ω * ‖iterBackward (fun u ↦ Φ u ω) n ((t : ℤ) - 1) y - y‖) =
          fun t ω ↦ L_diff t ω * W₀ (zpowEquiv θ ((t : ℤ) - 1) ω) := by
        ext t ω
        dsimp [W₀]
        congr 3
        exact congr_fun (iterBackward_shift Φ₀ θ n ((t : ℤ) - 1) ω) y
      rw [heq]
      have hmp0 := zpowEquiv_measurePreserving herg.toMeasurePreserving ((0 : ℕ) - (1 : ℤ))
      have hW₀_int0 : Integrable (fun ω ↦ log⁺ (W₀ (zpowEquiv θ ((0 : ℕ) - (1 : ℤ)) ω))) μ :=
        (hmp0.integrable_comp_emb
          (zpowEquiv θ ((0 : ℕ) - (1 : ℤ))).measurableEmbedding).mpr hW₀_int
      refine tendstoExpAE_mul_of_identDistrib
        (fun _ _ ↦ lipConstOn_nonneg Y _)
        (fun _ _ ↦ norm_nonneg _)
        (fun t ↦ hW₀_meas.comp (zpowEquiv θ ((t : ℤ) - 1)).measurable)
        (fun t ↦ ?_) hW₀_int0 hpert_lip
      have hmp1 := zpowEquiv_measurePreserving herg.toMeasurePreserving ((t : ℤ) - 1)
      change Measure.map (W₀ ∘ zpowEquiv θ ((t : ℤ) - 1)) μ =
        Measure.map (W₀ ∘ zpowEquiv θ ((0 : ℕ) - (1 : ℤ))) μ
      rw [← Measure.map_map hW₀_meas hmp1.measurable, hmp1.map_eq,
        ← Measure.map_map hW₀_meas hmp0.measurable, hmp0.map_eq]
    have hsum := ((hterm1.add hterm2).add hterm3).add hpert_pt
    refine hsum.mono (Eventually.of_forall fun ω ↦ Eventually.of_forall fun t ↦ ?_)
    refine ⟨norm_nonneg _, ?_⟩
    rw [iterBackward_succ, iterBackward_succ, Function.comp_apply, Function.comp_apply]
    let xhat : B := iterBackward (fun u ↦ Φhat u ω) n ((t : ℤ) - 1) y
    let xtrue : B := iterBackward (fun u ↦ Φ u ω) n ((t : ℤ) - 1) y
    have hxhat_mem : xhat ∈ Y := iterBackward_mapsTo (fun u ↦ hΦhat_maps u ω) n _ hy
    have hxtrue_mem : xtrue ∈ Y := iterBackward_mapsTo (fun u ↦ hΦ_maps u ω) n _ hy
    have htri : ‖Φhat (t : ℤ) ω xhat - Φ (t : ℤ) ω xtrue‖ ≤
        ‖Φhat (t : ℤ) ω xhat - Φhat (t : ℤ) ω xtrue‖ +
          ‖(Φhat (t : ℤ) ω xtrue - Φ (t : ℤ) ω xtrue) - (Φhat (t : ℤ) ω y - Φ (t : ℤ) ω y)‖ +
          ‖Φhat (t : ℤ) ω y - Φ (t : ℤ) ω y‖ := by
      have h1 : Φhat (t : ℤ) ω xhat - Φ (t : ℤ) ω xtrue =
          (Φhat (t : ℤ) ω xhat - Φhat (t : ℤ) ω xtrue) +
            ((Φhat (t : ℤ) ω xtrue - Φ (t : ℤ) ω xtrue) - (Φhat (t : ℤ) ω y - Φ (t : ℤ) ω y)) +
            (Φhat (t : ℤ) ω y - Φ (t : ℤ) ω y) := by abel
      rw [h1]
      exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    have hb1 : ‖Φhat (t : ℤ) ω xhat - Φhat (t : ℤ) ω xtrue‖ ≤
        lipConstOn Y (Φhat (t : ℤ) ω) * ‖xhat - xtrue‖ :=
      norm_sub_le_lipConstOn_mul (hΦhat_lip (t : ℤ) ω) hxhat_mem hxtrue_mem
    have hb2 : ‖(Φhat (t : ℤ) ω xtrue - Φ (t : ℤ) ω xtrue) -
        (Φhat (t : ℤ) ω y - Φ (t : ℤ) ω y)‖ ≤
        L_diff t ω * ‖xtrue - y‖ :=
      norm_sub_le_lipConstOn_mul
        (exists_lipschitzOnWith_sub (hΦhat_lip (t : ℤ) ω) (hΦ_lip (t : ℤ) ω)) hxtrue_mem hy
    have hLhat_le : lipConstOn Y (Φhat (t : ℤ) ω) ≤
        L_diff t ω + lipConstOn Y (Φ₀ ((θ^[t]) ω)) := by
      have hdecomp : Φhat (t : ℤ) ω =
          fun x ↦ (Φhat (t : ℤ) ω x - Φ (t : ℤ) ω x) + Φ (t : ℤ) ω x :=
        funext fun x ↦ (sub_add_cancel _ _).symm
      have h1 : lipConstOn Y (Φhat (t : ℤ) ω) ≤ L_diff t ω + lipConstOn Y (Φ (t : ℤ) ω) := by
        conv_lhs => rw [hdecomp]
        exact lipConstOn_add_le
          (exists_lipschitzOnWith_sub (hΦhat_lip (t : ℤ) ω) (hΦ_lip (t : ℤ) ω))
          (hΦ_lip (t : ℤ) ω)
      have h2 : Φ (t : ℤ) ω = Φ₀ ((θ^[t]) ω) := by
        dsimp [Φ]
        rw [shiftMap_def, zpowEquiv_natCast_apply]
      rwa [h2] at h1
    have hmul_le : lipConstOn Y (Φhat (t : ℤ) ω) * ‖xhat - xtrue‖ ≤
        L_diff t ω * ‖xhat - xtrue‖ + lipConstOn Y (Φ₀ ((θ^[t]) ω)) * ‖xhat - xtrue‖ := by
      calc lipConstOn Y (Φhat (t : ℤ) ω) * ‖xhat - xtrue‖
          ≤ (L_diff t ω + lipConstOn Y (Φ₀ ((θ^[t]) ω))) * ‖xhat - xtrue‖ :=
            mul_le_mul_of_nonneg_right hLhat_le (norm_nonneg _)
        _ = L_diff t ω * ‖xhat - xtrue‖ + lipConstOn Y (Φ₀ ((θ^[t]) ω)) * ‖xhat - xtrue‖ :=
            add_mul _ _ _
    dsimp [D_prev, xhat, xtrue] at htri hb1 hb2 hmul_le ⊢
    linarith

/-- **Equation `\eqref{eq:C3}` (`note_3.tex`, line 199) in the affine case**:
If each `Φhat t ω` satisfies the affine difference-of-differences bound
`‖(Φhat t ω a - Φhat t ω b) - (Φhat t ω c - Φhat t ω d)‖ ≤ Λ(Φhat t ω) ‖(a - b) - (c - d)‖`
on `Y`, then `Λ(Φhat_t^{(n)} - Φ_t^{(n)}) → 0` e.a.s. as `t → ∞` for every `n : ℕ`. -/
theorem tendstoExpAE_lipConstOn_iterBackward_sub_of_affine
    {Ω B : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : Ω ≃ᵐ Ω} (herg : Ergodic θ μ)
    [NormedAddCommGroup B] [TopologicalSpace.SeparableSpace B]
    [MeasurableSpace B] [BorelSpace B]
    {Y : Set B} {Φ₀ : Ω → B → B} {Φhat : ℤ → Ω → B → B}
    (hΦ₀_maps : ∀ ω, MapsTo (Φ₀ ω) Y Y)
    (hΦ₀_meas : ∀ x ∈ Y, Measurable (fun ω ↦ Φ₀ ω x))
    (hΦ₀_lip : ∀ ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φ₀ ω) Y)
    (hΦhat_maps : ∀ t : ℤ, ∀ ω, MapsTo (Φhat t ω) Y Y)
    (hΦhat_lip : ∀ t : ℤ, ∀ ω, ∃ K : ℝ≥0, LipschitzOnWith K (Φhat t ω) Y)
    (hΦhat_aff : ∀ t : ℤ, ∀ ω, ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, ∀ d ∈ Y,
      ‖(Φhat t ω a - Φhat t ω b) - (Φhat t ω c - Φhat t ω d)‖ ≤
        lipConstOn Y (Φhat t ω) * ‖(a - b) - (c - d)‖)
    (hlog_lip₀ : Integrable (fun ω ↦ log⁺ (lipConstOn Y (Φ₀ ω))) μ)
    (hpert_lip : TendstoExpAE μ
      (fun (t : ℕ) (ω : Ω) ↦
        lipConstOn Y (fun x ↦ Φhat (t : ℤ) ω x - shiftMap Φ₀ θ (t : ℤ) ω x)))
    (n : ℕ) :
    TendstoExpAE μ (fun (t : ℕ) (ω : Ω) ↦
      lipConstOn Y (fun x ↦
        iterBackward (fun u ↦ Φhat u ω) n (t : ℤ) x -
          iterBackward (fun u ↦ shiftMap Φ₀ θ u ω) n (t : ℤ) x)) := by
  let Φ : ℤ → Ω → B → B := fun u ω ↦ shiftMap Φ₀ θ u ω
  obtain ⟨hΦ_maps, hΦ_meas, hΦ_lip⟩ := shiftMap_regularity (θ := θ) hΦ₀_maps hΦ₀_meas hΦ₀_lip
  induction n with
  | zero =>
    have h0 : (fun (t : ℕ) (ω : Ω) ↦
        lipConstOn Y (fun x ↦
          iterBackward (fun u ↦ Φhat u ω) 0 (t : ℤ) x -
            iterBackward (fun u ↦ Φ u ω) 0 (t : ℤ) x)) = fun _ _ ↦ 0 := by
      ext t ω
      have hzero_fn : (fun x ↦
          iterBackward (fun u ↦ Φhat u ω) 0 (t : ℤ) x -
            iterBackward (fun u ↦ Φ u ω) 0 (t : ℤ) x) = fun _ ↦ (0 : B) := by
        ext x
        simp
      rw [hzero_fn]
      exact le_antisymm
        (lipConstOn_le_of_lipschitzOnWith (LipschitzWith.const (0 : B)).lipschitzOnWith)
        (lipConstOn_nonneg Y _)
    rw [h0]
    exact tendstoExpAE_zero μ
  | succ n ih =>
    let D_lip_prev : ℤ → Ω → ℝ := fun s ω ↦
      lipConstOn Y (fun x ↦
        iterBackward (fun u ↦ Φhat u ω) n s x - iterBackward (fun u ↦ Φ u ω) n s x)
    have hD_shift : TendstoExpAE μ (fun t : ℕ ↦ D_lip_prev ((t : ℤ) - 1)) :=
      ih.shift_int (-1)
    let L_diff : ℕ → Ω → ℝ := fun t ω ↦
      lipConstOn Y (fun x ↦ Φhat (t : ℤ) ω x - Φ (t : ℤ) ω x)
    have hterm1 : TendstoExpAE μ (fun t ω ↦ L_diff t ω * D_lip_prev ((t : ℤ) - 1) ω) :=
      TendstoExpAE.mul (fun _ _ ↦ lipConstOn_nonneg Y _) (fun _ _ ↦ lipConstOn_nonneg Y _)
        hpert_lip hD_shift
    have hterm2 : TendstoExpAE μ
        (fun (t : ℕ) (ω : Ω) ↦ lipConstOn Y (Φ₀ ((θ^[t]) ω)) * D_lip_prev ((t : ℤ) - 1) ω) := by
      have heq : (fun (t : ℕ) (ω : Ω) ↦
            lipConstOn Y (Φ₀ ((θ^[t]) ω)) * D_lip_prev ((t : ℤ) - 1) ω) =
          fun (t : ℕ) (ω : Ω) ↦ D_lip_prev ((t : ℤ) - 1) ω * lipConstOn Y (Φ₀ ((θ^[t]) ω)) :=
        funext fun t ↦ funext fun ω ↦ mul_comm _ _
      rw [heq]
      exact tendstoExpAE_mul_of_stationary (Y₀ := fun ω ↦ lipConstOn Y (Φ₀ ω))
        herg.toMeasurePreserving
        (fun _ _ ↦ lipConstOn_nonneg Y _) (fun _ ↦ lipConstOn_nonneg Y _)
        (measurable_lipConstOn hΦ₀_meas hΦ₀_lip) hlog_lip₀ hD_shift
    let L₀ : Ω → ℝ := fun ω ↦ lipConstOn Y (iterBackward (fun u ↦ Φ u ω) n 0)
    have hL₀_meas : Measurable L₀ :=
      measurable_lipConstOn
        (fun x hx ↦ measurable_iterBackward_apply hΦ_maps hΦ_meas hΦ_lip n 0 hx)
        (fun ω ↦ iterBackward_exists_lipschitzOnWith (fun u ↦ hΦ_maps u ω)
          (fun u ↦ hΦ_lip u ω) n 0)
    have hL₀_int : Integrable (fun ω ↦ log⁺ (L₀ ω)) μ :=
      integrable_posLog_lipConstOn_iterBackward herg hΦ₀_maps hΦ₀_meas hΦ₀_lip hlog_lip₀ n
    have hterm3 : TendstoExpAE μ
        (fun t ω ↦ L_diff t ω *
          lipConstOn Y (iterBackward (fun u ↦ Φ u ω) n ((t : ℤ) - 1))) := by
      have heq : (fun t ω ↦ L_diff t ω *
            lipConstOn Y (iterBackward (fun u ↦ Φ u ω) n ((t : ℤ) - 1))) =
          fun t ω ↦ L_diff t ω * L₀ (zpowEquiv θ ((t : ℤ) - 1) ω) := by
        ext t ω
        dsimp [L₀]
        congr 2
        exact funext fun x ↦ congr_fun (iterBackward_shift Φ₀ θ n ((t : ℤ) - 1) ω) x
      rw [heq]
      have hmp0 := zpowEquiv_measurePreserving herg.toMeasurePreserving ((0 : ℕ) - (1 : ℤ))
      have hL₀_int0 : Integrable (fun ω ↦ log⁺ (L₀ (zpowEquiv θ ((0 : ℕ) - (1 : ℤ)) ω))) μ :=
        (hmp0.integrable_comp_emb
          (zpowEquiv θ ((0 : ℕ) - (1 : ℤ))).measurableEmbedding).mpr hL₀_int
      refine tendstoExpAE_mul_of_identDistrib
        (fun _ _ ↦ lipConstOn_nonneg Y _)
        (fun _ _ ↦ lipConstOn_nonneg Y _)
        (fun t ↦ hL₀_meas.comp (zpowEquiv θ ((t : ℤ) - 1)).measurable)
        (fun t ↦ ?_) hL₀_int0 hpert_lip
      have hmp1 := zpowEquiv_measurePreserving herg.toMeasurePreserving ((t : ℤ) - 1)
      change Measure.map (L₀ ∘ zpowEquiv θ ((t : ℤ) - 1)) μ =
        Measure.map (L₀ ∘ zpowEquiv θ ((0 : ℕ) - (1 : ℤ))) μ
      rw [← Measure.map_map hL₀_meas hmp1.measurable, hmp1.map_eq,
        ← Measure.map_map hL₀_meas hmp0.measurable, hmp0.map_eq]
    have hsum := (hterm1.add hterm2).add hterm3
    refine hsum.mono (Eventually.of_forall fun ω ↦ Eventually.of_forall fun t ↦ ?_)
    refine ⟨lipConstOn_nonneg Y _, ?_⟩
    let ghat : B → B := iterBackward (fun u ↦ Φhat u ω) n ((t : ℤ) - 1)
    let gtrue : B → B := iterBackward (fun u ↦ Φ u ω) n ((t : ℤ) - 1)
    have hghat_maps : MapsTo ghat Y Y := iterBackward_mapsTo (fun u ↦ hΦhat_maps u ω) n _
    have hgtrue_maps : MapsTo gtrue Y Y := iterBackward_mapsTo (fun u ↦ hΦ_maps u ω) n _
    have hghat_lip : ∃ K : ℝ≥0, LipschitzOnWith K ghat Y :=
      iterBackward_exists_lipschitzOnWith (fun u ↦ hΦhat_maps u ω) (fun u ↦ hΦhat_lip u ω) n _
    have hgtrue_lip : ∃ K : ℝ≥0, LipschitzOnWith K gtrue Y :=
      iterBackward_exists_lipschitzOnWith (fun u ↦ hΦ_maps u ω) (fun u ↦ hΦ_lip u ω) n _
    have hstep1 : lipConstOn Y (fun x ↦ Φhat (t : ℤ) ω (ghat x) - Φ (t : ℤ) ω (gtrue x)) ≤
        lipConstOn Y (fun x ↦ Φhat (t : ℤ) ω (ghat x) - Φhat (t : ℤ) ω (gtrue x)) +
          lipConstOn Y (fun x ↦ Φhat (t : ℤ) ω (gtrue x) - Φ (t : ℤ) ω (gtrue x)) := by
      have hdecomp : (fun x ↦ Φhat (t : ℤ) ω (ghat x) - Φ (t : ℤ) ω (gtrue x)) =
          fun x ↦ (Φhat (t : ℤ) ω (ghat x) - Φhat (t : ℤ) ω (gtrue x)) +
            (Φhat (t : ℤ) ω (gtrue x) - Φ (t : ℤ) ω (gtrue x)) :=
        funext fun x ↦ by abel
      rw [hdecomp]
      exact lipConstOn_add_le
        (exists_lipschitzOnWith_sub
          (let ⟨K₁, hK₁⟩ := hΦhat_lip (t : ℤ) ω
           let ⟨K₂, hK₂⟩ := hghat_lip
           ⟨K₁ * K₂, hK₁.comp hK₂ hghat_maps⟩)
          (let ⟨K₁, hK₁⟩ := hΦhat_lip (t : ℤ) ω
           let ⟨K₂, hK₂⟩ := hgtrue_lip
           ⟨K₁ * K₂, hK₁.comp hK₂ hgtrue_maps⟩))
        (exists_lipschitzOnWith_sub
          (let ⟨K₁, hK₁⟩ := hΦhat_lip (t : ℤ) ω
           let ⟨K₂, hK₂⟩ := hgtrue_lip
           ⟨K₁ * K₂, hK₁.comp hK₂ hgtrue_maps⟩)
          (let ⟨K₁, hK₁⟩ := hΦ_lip (t : ℤ) ω
           let ⟨K₂, hK₂⟩ := hgtrue_lip
           ⟨K₁ * K₂, hK₁.comp hK₂ hgtrue_maps⟩))
    have hstep2 : lipConstOn Y (fun x ↦ Φhat (t : ℤ) ω (ghat x) - Φhat (t : ℤ) ω (gtrue x)) ≤
        lipConstOn Y (Φhat (t : ℤ) ω) * D_lip_prev ((t : ℤ) - 1) ω := by
      let S := (fun p : B × B ↦
        ‖(Φhat (t : ℤ) ω (ghat p.1) - Φhat (t : ℤ) ω (gtrue p.1)) -
          (Φhat (t : ℤ) ω (ghat p.2) - Φhat (t : ℤ) ω (gtrue p.2))‖ / ‖p.1 - p.2‖) ''
        {p : B × B | p.1 ∈ Y ∧ p.2 ∈ Y ∧ p.1 ≠ p.2}
      rcases S.eq_empty_or_nonempty with hS | hS
      · rw [lipConstOn_def]
        change sSup S ≤ _
        rw [hS, Real.sSup_empty]
        exact mul_nonneg (lipConstOn_nonneg Y _) (lipConstOn_nonneg Y _)
      · refine csSup_le hS ?_
        rintro _ ⟨⟨x, z⟩, ⟨hx, hz, hxz⟩, rfl⟩
        have hdist_pos : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
        rw [div_le_iff₀ hdist_pos, mul_assoc]
        calc ‖(Φhat (t : ℤ) ω (ghat x) - Φhat (t : ℤ) ω (gtrue x)) -
                (Φhat (t : ℤ) ω (ghat z) - Φhat (t : ℤ) ω (gtrue z))‖
            ≤ lipConstOn Y (Φhat (t : ℤ) ω) * ‖(ghat x - gtrue x) - (ghat z - gtrue z)‖ :=
              hΦhat_aff (t : ℤ) ω _ (hghat_maps hx) _ (hgtrue_maps hx)
                _ (hghat_maps hz) _ (hgtrue_maps hz)
          _ ≤ lipConstOn Y (Φhat (t : ℤ) ω) * (D_lip_prev ((t : ℤ) - 1) ω * ‖x - z‖) :=
              mul_le_mul_of_nonneg_left
                (norm_sub_le_lipConstOn_mul
                  (exists_lipschitzOnWith_sub hghat_lip hgtrue_lip) hx hz)
                (lipConstOn_nonneg Y _)
    have hstep3 : lipConstOn Y (fun x ↦ Φhat (t : ℤ) ω (gtrue x) - Φ (t : ℤ) ω (gtrue x)) ≤
        L_diff t ω * lipConstOn Y gtrue :=
      lipConstOn_comp_sub_comp_le hgtrue_maps (hΦhat_lip (t : ℤ) ω) (hΦ_lip (t : ℤ) ω) hgtrue_lip
    have hLhat_le : lipConstOn Y (Φhat (t : ℤ) ω) ≤
        L_diff t ω + lipConstOn Y (Φ₀ ((θ^[t]) ω)) := by
      have hdecomp : Φhat (t : ℤ) ω =
          fun x ↦ (Φhat (t : ℤ) ω x - Φ (t : ℤ) ω x) + Φ (t : ℤ) ω x :=
        funext fun x ↦ (sub_add_cancel _ _).symm
      have h1 : lipConstOn Y (Φhat (t : ℤ) ω) ≤ L_diff t ω + lipConstOn Y (Φ (t : ℤ) ω) := by
        conv_lhs => rw [hdecomp]
        exact lipConstOn_add_le
          (exists_lipschitzOnWith_sub (hΦhat_lip (t : ℤ) ω) (hΦ_lip (t : ℤ) ω))
          (hΦ_lip (t : ℤ) ω)
      have h2 : Φ (t : ℤ) ω = Φ₀ ((θ^[t]) ω) := by
        dsimp [Φ]
        rw [shiftMap_def, zpowEquiv_natCast_apply]
      rwa [h2] at h1
    have hmul_le : lipConstOn Y (Φhat (t : ℤ) ω) * D_lip_prev ((t : ℤ) - 1) ω ≤
        L_diff t ω * D_lip_prev ((t : ℤ) - 1) ω +
          lipConstOn Y (Φ₀ ((θ^[t]) ω)) * D_lip_prev ((t : ℤ) - 1) ω := by
      calc lipConstOn Y (Φhat (t : ℤ) ω) * D_lip_prev ((t : ℤ) - 1) ω
          ≤ (L_diff t ω + lipConstOn Y (Φ₀ ((θ^[t]) ω))) * D_lip_prev ((t : ℤ) - 1) ω :=
            mul_le_mul_of_nonneg_right hLhat_le (lipConstOn_nonneg Y _)
        _ = L_diff t ω * D_lip_prev ((t : ℤ) - 1) ω +
              lipConstOn Y (Φ₀ ((θ^[t]) ω)) * D_lip_prev ((t : ℤ) - 1) ω := add_mul _ _ _
    change lipConstOn Y (fun x ↦ Φhat (t : ℤ) ω (ghat x) - Φ (t : ℤ) ω (gtrue x)) ≤ _
    dsimp [gtrue] at hstep3
    linarith

end BackwardPerturbation

end Papers.arxiv_2510_05716
