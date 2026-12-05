module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Hammerl, Wen-long Jin, Ravi
   Seshadri, Thomas Kjær Rasmussen, Otto Anker Nielsen, "Risk Aware Reservoir Control for Safer
   Urban Traffic Networks", arXiv:2508.06790, https://arxiv.org/abs/2508.06790. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ScalarLinear
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Hawkes Accident Safety, Capacity Degradation, Kolmogorov Forward System, and Mean-Variance MPC

This module formalizes the stochastic safety model, capacity degradation feedback, Kolmogorov
forward equations, piecewise-deterministic intensity ODEs, counting-process moment ODEs, and
deterministic mean-variance MPC reformulation of Hammerl, Jin, Seshadri, Rasmussen, and Nielsen
(`arXiv:2508.06790`).

## Main declarations

- **Live-accident load and capacity degradation**: `liveAccidentLoad`,
  `hasDerivAt_liveAccidentLoad_of_notMem`, `hasDerivAt_liveAccidentLoad_between`,
  `liveAccidentLoad_insert_between`, `tendsto_liveAccidentLoad_insert_nhdsGT`,
  `capacityReductionFactor`, `lipschitzOnWith_capacityReductionFactor`,
  `accidentAdjustedSpeed`.
- **Self-exciting intensity, bounds, and between-jump ODEs**: `accidentIntensity`,
  `markovIntensityOfLoad`, `accidentIntensityTraj`, `accidentIntensity_le_of_jam_card`,
  `hasDerivAt_accidentIntensity_const_between`, `hasDerivAt_accidentIntensityTraj_between`,
  `surrogateIntensityRHS`, `surrogateIntensitySol`, `existsUnique_surrogateIntensitySolOn`,
  `exists_accidentIntensity_gt_paper_envelope`, `exists_deriv_accidentIntensity_ne_line403_rhs`.
- **Kolmogorov forward system**: `kolmogorovForwardRHS`, `poissonCountProb`,
  `hasDerivWithinAt_poissonCountProb`, `IsKolmogorovForwardSolOn`,
  `eq_poissonCountProb_of_isKolmogorovForwardSolOn`,
  `existsUnique_kolmogorovForwardSolOn_of_continuousOn`.
- **Counting-process moments, covariance, and MPC equivalence**: `runningDelayProxy`,
  `meanVarianceObjective`, `stochasticMPCCost`, `deterministicMPCCost`,
  `hasSum_natCast_mul_poissonCountProb`, `hasSum_sq_mul_poissonCountProb`,
  `hasSum_centered_sq_mul_poissonCountProb`, `IsMeanMomentSolOn`, `IsSecondMomentSolOn`,
  `isMeanAndSecondMomentSolOn_iff`, `meanMomentSol`, `secondMomentSol`,
  `existsUnique_isMeanMomentSolOn_of_continuousOn`,
  `existsUnique_isSecondMomentSolOn_of_isMeanMomentSolOn`,
  `existsUnique_isMeanAndSecondMomentSolOn_of_continuousOn`,
  `stochasticMPCCost_eq_deterministicMPCCost_add`,
  `integral_two_mul_add_one_mul`, `exists_positive_selfExcitation_covariance_ne`.

## Source correspondence

Correspondence with `trb_template.tex`:

- `\label{eq:intensity}` (lines 166–174): `accidentIntensity`, `markovIntensityOfLoad`,
  `accidentIntensityTraj`, `accidentIntensity_nonneg`.
- Live-accident load (line 178): `liveAccidentLoad`, `liveAccidentLoad_eq_mul_exp_of_Ico`,
  `liveAccidentLoad_insert_between`, `tendsto_liveAccidentLoad_insert_nhdsGT`.
- `\label{eq:degradation}` and `\tag{\ref{eq:speed}'}` (lines 180–191):
  `capacityReductionFactor`, `capacityReductionFactor_mem_Ioc`,
  `capacityReductionFactor_strictAntiOn`, `lipschitzOnWith_capacityReductionFactor`,
  `accidentAdjustedSpeed`.
- `\label{eq:kolmogorov}` (lines 193–203): `kolmogorovForwardRHS`, `poissonCountProb`,
  `hasDerivWithinAt_poissonCountProb`, `eq_poissonCountProb_of_isKolmogorovForwardSolOn`.
- Recursive Markovian intensity ODE and piecewise-deterministic well-posedness (line 207,
  lines 401–416): `hasDerivAt_accidentIntensity_const_between`,
  `hasDerivAt_accidentIntensityTraj_between`, `surrogateIntensityRHS`, `surrogateIntensitySol`,
  `existsUnique_surrogateIntensitySolOn`, `accidentIntensity_le_of_jam_card`,
  `trajectory_le_add_mul`.
- `\label{eq:objective}` and `\label{eq:mpc-problem}` (lines 232–249, 292–316):
  `runningDelayProxy`, `meanVarianceObjective`, `stochasticMPCCost`,
  `stochasticMPCCost_shift_const`.
- `\label{eq:meanODE}`, and `\label{eq:deterministic-cost}`
  (lines 318–370): `IsMeanMomentSolOn`, `IsSecondMomentSolOn`,
  `isMeanAndSecondMomentSolOn_iff`, `meanMomentSol`, `secondMomentSol`,
  `existsUnique_isMeanAndSecondMomentSolOn_of_continuousOn`, `deterministicMPCCost`,
  `stochasticMPCCost_eq_deterministicMPCCost_add`.

## Formalization Notes & formalization note

Three discrepancies identified in `trb_template.tex`:

1. **Line 403 (`\dot\lambda_r(t)` between jumps)**: Differentiating `\eqref{eq:intensity}` between
   jumps yields `-\gamma_r (\lambda_r - \alpha_r N_r - \eta_r |v_A - v_B|) + \alpha_r \dot N_r +
   \eta_r \frac{d}{dt}|v_A - v_B|` (`hasDerivAt_accidentIntensityTraj_between`), reducing to line
   207 when `N_r, v_A, v_B` are constant (`hasDerivAt_accidentIntensity_const_between`). Line 403
   writes `-\gamma_r \lambda_r + \alpha_r \dot N_r + \eta_r |v_A - v_B|`, omitting
   `+\gamma_r \alpha_r N_r + \gamma_r \eta_r |v_A - v_B|` and replacing
   `\frac{d}{dt}|v_A - v_B|` by `|v_A - v_B|` (`exists_deriv_accidentIntensity_ne_line403_rhs`).
2. **Line 411 (`\lambda_r(t) \le \alpha_r \overline D_r + \eta_r v_{f,\max} + \beta_r t`)**:
   `\overline D_r` bounds the inflow rate `D_r(t)` rather than `N_r(t)` (bounded by jam capacity
   `L_r \rho_{j,r}` or `N_r(0) + \overline D_r t`), and `\beta_r a_r(t)` is bounded pathwise by
   `\beta_r N_r^{\mathrm{acc}}(t^-)` rather than `\beta_r t`
   (`exists_accidentIntensity_gt_paper_envelope`).
3. **Lines 344–351 (`\eqref{eq:secondODE}`)**: Factoring
   `\mathbb{E}[(2\Delta N(t^-) + 1)(\lambda_A + \lambda_B)]` into
   `(2m(t) + 1)(\lambda_A + \lambda_B)` omits
   `2\,\mathrm{Cov}(\Delta N(t^-), \lambda_A + \lambda_B)`, which vanishes for deterministic
   Poisson intensities (`s = m^2 + m`, `\mathrm{Var} = m`) but is strictly positive whenever
   `\beta_r > 0` (`integral_two_mul_add_one_mul`, `exists_positive_selfExcitation_covariance_ne`).

Formalization convention note (line 355): writing `\mathbb{E}[N^{\mathrm{acc}}(t_k + H_p)] =
m(t_k + H_p)` sets the increment baseline `N^{\mathrm{acc}}(t_k)` to zero, which shifts the
objective by the control-independent constant `c_S N^{\mathrm{acc}}(t_k)`
(`stochasticMPCCost_eq_deterministicMPCCost_add`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2508_06790

/-! ### Private Calculus Helpers -/

private lemma hasDerivWithinAt_intervalIntegral_Icc {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt (fun u ↦ ∫ s in a..u, f s) (f t) (Set.Icc a b) t := by
  let f' : ℝ → ℝ := fun u ↦ f (Set.projIcc a b hab u)
  have hf' : Continuous f' :=
    hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun u ↦ Subtype.mem _
  have hderiv := (hf'.integral_hasStrictDerivAt a t).hasDerivAt.hasDerivWithinAt (s := Set.Icc a b)
  have hcongr : (fun u ↦ ∫ s in a..u, f s) =ᶠ[𝓝[Set.Icc a b] t] fun u ↦ ∫ s in a..u, f' s := by
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun u hu ↦ ?_
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hsub : Set.uIcc a u ⊆ Set.Icc a b := ordConnected_Icc.uIcc_subset ⟨le_rfl, hab⟩ hu
    exact congrArg f (congrArg Subtype.val (Set.projIcc_of_mem hab (hsub hs))).symm
  have hval : ∫ s in a..t, f s = ∫ s in a..t, f' s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hsub : Set.uIcc a t ⊆ Set.Icc a b := ordConnected_Icc.uIcc_subset ⟨le_rfl, hab⟩ ht
    exact congrArg f (congrArg Subtype.val (Set.projIcc_of_mem hab (hsub hs))).symm
  have hpt : f' t = f t := congrArg f (congrArg Subtype.val (Set.projIcc_of_mem hab ht))
  exact (hderiv.congr_of_eventuallyEq hcongr hval).congr_deriv hpt

private lemma eq_at_left_of_hasDerivWithinAt_zero_Icc {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f 0 (Set.Icc a b) t)
    {t : ℝ} (ht : t ∈ Set.Icc a b) : f t = f a := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf (fun _ _ ↦ norm_zero.le)
    (convex_Icc a b) ⟨le_rfl, hab⟩ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  exact h

/-! ### 1. Live-Accident Load and Capacity Degradation -/

/-- Live-accident load accumulating exponentially decayed contributions of past accidents
strictly preceding time `t`. -/
def liveAccidentLoad (γ : ℝ) (events : Finset ℝ) (t : ℝ) : ℝ :=
  ∑ s ∈ events with s < t, Real.exp (-γ * (t - s))

/-- Definitional unfolding of `liveAccidentLoad`. -/
theorem liveAccidentLoad_def (γ : ℝ) (events : Finset ℝ) (t : ℝ) :
    liveAccidentLoad γ events t = ∑ s ∈ events with s < t, Real.exp (-γ * (t - s)) := (rfl)

/-- Pointwise evaluation of `liveAccidentLoad`. -/
@[simp, grind =]
theorem liveAccidentLoad_apply (γ : ℝ) (events : Finset ℝ) (t : ℝ) :
    liveAccidentLoad γ events t = ∑ s ∈ events with s < t, Real.exp (-γ * (t - s)) := (rfl)

/-- When no past accidents have occurred, the live-accident load vanishes. -/
theorem liveAccidentLoad_empty (γ t : ℝ) : liveAccidentLoad γ ∅ t = 0 := by simp

/-- The live-accident load is always nonnegative. -/
theorem liveAccidentLoad_nonneg (γ : ℝ) (events : Finset ℝ) (t : ℝ) :
    0 ≤ liveAccidentLoad γ events t :=
  Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le

/-- Monotonicity of `liveAccidentLoad` with respect to event history inclusion. -/
theorem liveAccidentLoad_mono_events (γ : ℝ) {events₁ events₂ : Finset ℝ}
    (hsub : events₁ ⊆ events₂) (t : ℝ) :
    liveAccidentLoad γ events₁ t ≤ liveAccidentLoad γ events₂ t :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub)
    fun _ _ _ ↦ (Real.exp_pos _).le

/-- For nonnegative decay rate `γ`, the live-accident load is bounded above by the number of
past accident times strictly before `t`. -/
theorem liveAccidentLoad_le_card {γ : ℝ} (hγ : 0 ≤ γ) (events : Finset ℝ) (t : ℝ) :
    liveAccidentLoad γ events t ≤ ((events.filter (· < t)).card : ℝ) := by
  rw [liveAccidentLoad_def]
  calc
    ∑ s ∈ events with s < t, Real.exp (-γ * (t - s))
      ≤ ∑ s ∈ events with s < t, (1 : ℝ) := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ)
            (sub_nonneg.mpr (Finset.mem_filter.mp hs).2.le))
    _ = ((events.filter (· < t)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- For nonnegative decay rate `γ`, the live-accident load is bounded by total event count. -/
theorem liveAccidentLoad_le_total_card {γ : ℝ} (hγ : 0 ≤ γ) (events : Finset ℝ) (t : ℝ) :
    liveAccidentLoad γ events t ≤ (events.card : ℝ) :=
  (liveAccidentLoad_le_card hγ events t).trans
    (by exact_mod_cast Finset.card_filter_le events (· < t))

private lemma filter_lt_eq_of_no_events_Ico {events : Finset ℝ} {τ₁ τ₂ t : ℝ}
    (hno : ∀ s ∈ events, s < τ₁ ∨ τ₂ ≤ s) (ht : t ∈ Set.Ico τ₁ τ₂) :
    events.filter (· < t) = events.filter (· < τ₁) := by
  ext s; simp only [Finset.mem_filter]
  refine ⟨fun ⟨hs, hst⟩ ↦ ⟨hs, ?_⟩, fun ⟨hs, hs1⟩ ↦ ⟨hs, hs1.trans_le ht.1⟩⟩
  rcases hno s hs with h | h
  · exact h
  · exact absurd (ht.2.trans_le h) hst.not_gt

private lemma filter_lt_eq_of_no_events_Ioo {events : Finset ℝ} {τ₁ τ₂ t : ℝ}
    (hno : ∀ s ∈ events, s ≤ τ₁ ∨ τ₂ ≤ s) (ht : t ∈ Set.Ioo τ₁ τ₂) :
    events.filter (· < t) = events.filter (· ≤ τ₁) := by
  ext s; simp only [Finset.mem_filter]
  refine ⟨fun ⟨hs, hst⟩ ↦ ⟨hs, ?_⟩, fun ⟨hs, hs1⟩ ↦ ⟨hs, hs1.trans_lt ht.1⟩⟩
  rcases hno s hs with h | h
  · exact h
  · exact absurd (ht.2.trans_le h) hst.not_gt

/-- Between jumps on a left-closed interval `[τ₁, τ₂)` containing no elements of `events`,
the live-accident load decays purely exponentially from `τ₁`. -/
theorem liveAccidentLoad_eq_mul_exp_of_Ico (γ : ℝ) {events : Finset ℝ} {τ₁ τ₂ t : ℝ}
    (hno : ∀ s ∈ events, s < τ₁ ∨ τ₂ ≤ s) (ht : t ∈ Set.Ico τ₁ τ₂) :
    liveAccidentLoad γ events t = liveAccidentLoad γ events τ₁ * Real.exp (-γ * (t - τ₁)) := by
  rw [liveAccidentLoad_def, liveAccidentLoad_def, filter_lt_eq_of_no_events_Ico hno ht,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Real.exp_add]; congr 1; ring

/-- Between jumps on an open interval `(τ₁, τ₂)` containing no elements of `events`, the
live-accident load satisfies exponential decay between any pair of points in `(τ₁, τ₂)`. -/
theorem liveAccidentLoad_eq_mul_exp_of_Ioo (γ : ℝ) {events : Finset ℝ} {τ₁ τ₂ t₁ t₂ : ℝ}
    (hno : ∀ s ∈ events, s ≤ τ₁ ∨ τ₂ ≤ s) (ht₁ : t₁ ∈ Set.Ioo τ₁ τ₂)
    (ht₂ : t₂ ∈ Set.Ioo τ₁ τ₂) :
    liveAccidentLoad γ events t₂ =
      liveAccidentLoad γ events t₁ * Real.exp (-γ * (t₂ - t₁)) := by
  rw [liveAccidentLoad_def, liveAccidentLoad_def, filter_lt_eq_of_no_events_Ioo hno ht₂,
    filter_lt_eq_of_no_events_Ioo hno ht₁, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Real.exp_add]; congr 1; ring

/-- Away from accident timestamps, `liveAccidentLoad` is differentiable and satisfies the linear
decay ODE `a'(t) = -γ * a(t)`. -/
theorem hasDerivAt_liveAccidentLoad_of_notMem (γ : ℝ) {events : Finset ℝ} {t : ℝ}
    (ht : t ∉ events) :
    HasDerivAt (liveAccidentLoad γ events) (-γ * liveAccidentLoad γ events t) t := by
  have hclosed : IsClosed (events : Set ℝ) := events.finite_toSet.isClosed
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl t ht
  have hcongr : liveAccidentLoad γ events =ᶠ[𝓝 t]
      (fun u ↦ ∑ s ∈ events with s < t, Real.exp (-γ * (u - s))) := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds t hε) fun u hu ↦ ?_
    have hfilt : events.filter (· < u) = events.filter (· < t) := by
      ext s; simp only [Finset.mem_filter]
      refine ⟨fun ⟨hs, hsu⟩ ↦ ⟨hs, ?_⟩, fun ⟨hs, hst⟩ ↦ ⟨hs, ?_⟩⟩
      · by_contra hts
        have hut : dist u t < ε := Metric.mem_ball.mp hu
        rw [Real.dist_eq] at hut
        exact hball (Metric.mem_ball.mpr (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hts))]
          linarith [le_abs_self (u - t)])) hs
      · by_contra hus
        have hut : dist u t < ε := Metric.mem_ball.mp hu
        rw [Real.dist_eq] at hut
        exact hball (Metric.mem_ball.mpr (by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst.le)]
          linarith [neg_le_abs (u - t)])) hs
    exact show ∑ s ∈ events with s < u, Real.exp (-γ * (u - s)) =
        ∑ s ∈ events with s < t, Real.exp (-γ * (u - s)) by rw [hfilt]
  have hsum : HasDerivAt (fun u ↦ ∑ s ∈ events with s < t, Real.exp (-γ * (u - s)))
      (-γ * liveAccidentLoad γ events t) t := by
    have hterm : ∀ s ∈ events.filter (· < t),
        HasDerivAt (fun u ↦ Real.exp (-γ * (u - s))) (-γ * Real.exp (-γ * (t - s))) t := by
      intro s _
      have hlin : HasDerivAt (fun u ↦ -γ * (u - s)) (-γ) t := by
        simpa using ((hasDerivAt_id t).sub_const s).const_mul (-γ)
      simpa [mul_comm] using hlin.exp
    convert HasDerivAt.fun_sum hterm using 1
    rw [liveAccidentLoad_def, Finset.mul_sum]
  exact hsum.congr_of_eventuallyEq hcongr

/-- On any open interval `(τ₁, τ₂)` disjoint from `events`, `liveAccidentLoad` satisfies
`a'(t) = -γ * a(t)`. -/
theorem hasDerivAt_liveAccidentLoad_between (γ : ℝ) {events : Finset ℝ} {τ₁ τ₂ t : ℝ}
    (hno : ∀ s ∈ events, s ≤ τ₁ ∨ τ₂ ≤ s) (ht : t ∈ Set.Ioo τ₁ τ₂) :
    HasDerivAt (liveAccidentLoad γ events) (-γ * liveAccidentLoad γ events t) t := by
  refine hasDerivAt_liveAccidentLoad_of_notMem γ fun hmem ↦ ?_
  rcases hno t hmem with h | h
  · exact h.not_gt ht.1
  · exact h.not_gt ht.2

/-- Inserting an accident timestamp `τ` leaves the live-accident load at `τ` unchanged. -/
theorem liveAccidentLoad_insert_self (γ : ℝ) (events : Finset ℝ) (τ : ℝ) :
    liveAccidentLoad γ (insert τ events) τ = liveAccidentLoad γ events τ := by
  rw [liveAccidentLoad_def, liveAccidentLoad_def]
  congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨h, hst⟩ ↦ ⟨h.resolve_left fun h' ↦ lt_irrefl _ (h' ▸ hst), hst⟩,
    fun ⟨hs, hst⟩ ↦ ⟨Or.inr hs, hst⟩⟩

/-- Adding a new accident at `τ < t` increments the live-accident load at `t` by
`exp (-γ * (t - τ))`. -/
theorem liveAccidentLoad_insert_of_lt (γ : ℝ) {events : Finset ℝ} {τ t : ℝ}
    (hnot : τ ∉ events) (hlt : τ < t) :
    liveAccidentLoad γ (insert τ events) t =
      liveAccidentLoad γ events t + Real.exp (-γ * (t - τ)) := by
  rw [liveAccidentLoad_def, liveAccidentLoad_def]
  have hfilt : (insert τ events).filter (· < t) = insert τ (events.filter (· < t)) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h, hst⟩ ↦ h.elim Or.inl fun hs ↦ Or.inr ⟨hs, hst⟩,
      fun h ↦ h.elim (fun h' ↦ ⟨Or.inl h', h' ▸ hlt⟩) fun ⟨hs, hst⟩ ↦ ⟨Or.inr hs, hst⟩⟩
  rw [hfilt, Finset.sum_insert fun h ↦ hnot (Finset.mem_filter.mp h).1, add_comm]

/-- Between jump `τ` and `t > τ` (with no other jumps in `[τ, t)`), the updated load decays from
`a(τ) + 1`. -/
theorem liveAccidentLoad_insert_between (γ : ℝ) {events : Finset ℝ} {τ t : ℝ}
    (hnot : τ ∉ events) (hlt : τ < t) (hno : ∀ s ∈ events, s < τ ∨ t ≤ s) :
    liveAccidentLoad γ (insert τ events) t =
      (liveAccidentLoad γ events τ + 1) * Real.exp (-γ * (t - τ)) := by
  have hfilt : events.filter (· < t) = events.filter (· < τ) := by
    ext s; simp only [Finset.mem_filter]
    refine ⟨fun ⟨hs, hst⟩ ↦ ⟨hs, ?_⟩, fun ⟨hs, hsτ⟩ ↦ ⟨hs, hsτ.trans hlt⟩⟩
    rcases hno s hs with h | h
    · exact h
    · exact absurd h hst.not_ge
  rw [liveAccidentLoad_insert_of_lt γ hnot hlt, liveAccidentLoad_def, liveAccidentLoad_def, hfilt,
    add_mul, Finset.sum_mul, one_mul]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Real.exp_add]; congr 1; ring

/-- Right limit at a newly inserted accident timestamp `τ ∉ events`: the live-accident load jumps
up by `+1`. -/
theorem tendsto_liveAccidentLoad_insert_nhdsGT (γ : ℝ) {events : Finset ℝ} {τ : ℝ}
    (hnot : τ ∉ events) :
    Tendsto (liveAccidentLoad γ (insert τ events)) (𝓝[>] τ)
      (𝓝 (liveAccidentLoad γ events τ + 1)) := by
  have hcont : ContinuousAt (liveAccidentLoad γ events) τ :=
    (hasDerivAt_liveAccidentLoad_of_notMem γ hnot).continuousAt
  have hexp : Tendsto (fun t ↦ Real.exp (-γ * (t - τ))) (𝓝[>] τ) (𝓝 1) := by
    have hc : ContinuousAt (fun t ↦ Real.exp (-γ * (t - τ))) τ := by fun_prop
    simpa [sub_self, mul_zero, Real.exp_zero] using hc.continuousWithinAt.tendsto
  refine (hcont.continuousWithinAt.tendsto.add hexp).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (liveAccidentLoad_insert_of_lt γ hnot ht).symm

/-- Dimensionless capacity reduction factor `χ_r(t) = 1 / (1 + κ_r a_r(t))`. -/
def capacityReductionFactor (κ a : ℝ) : ℝ := (1 + κ * a)⁻¹

/-- Definitional unfolding of `capacityReductionFactor`. -/
theorem capacityReductionFactor_def (κ a : ℝ) :
    capacityReductionFactor κ a = (1 + κ * a)⁻¹ := (rfl)

/-- Pointwise evaluation of `capacityReductionFactor`. -/
@[simp, grind =]
theorem capacityReductionFactor_apply (κ a : ℝ) :
    capacityReductionFactor κ a = (1 + κ * a)⁻¹ := (rfl)

/-- Fraction presentation of `capacityReductionFactor`. -/
theorem capacityReductionFactor_eq_one_div (κ a : ℝ) :
    capacityReductionFactor κ a = 1 / (1 + κ * a) := by rw [capacityReductionFactor_def, one_div]

/-- At zero live-accident load, no capacity degradation occurs. -/
theorem capacityReductionFactor_zero_right (κ : ℝ) : capacityReductionFactor κ 0 = 1 := by simp

/-- At zero sensitivity `κ = 0`, no capacity degradation occurs. -/
theorem capacityReductionFactor_zero_left (a : ℝ) : capacityReductionFactor 0 a = 1 := by simp

/-- For `κ ≥ 0` and `a ≥ 0`, the capacity reduction factor is strictly positive. -/
theorem capacityReductionFactor_pos {κ a : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) :
    0 < capacityReductionFactor κ a := inv_pos.mpr (by nlinarith)

/-- For `κ ≥ 0` and `a ≥ 0`, the capacity reduction factor is at most `1`. -/
theorem capacityReductionFactor_le_one {κ a : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) :
    capacityReductionFactor κ a ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)

/-- For `κ ≥ 0` and `a ≥ 0`, the capacity reduction factor lies in `(0, 1]`. -/
theorem capacityReductionFactor_mem_Ioc {κ a : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) :
    capacityReductionFactor κ a ∈ Set.Ioc 0 1 :=
  ⟨capacityReductionFactor_pos hκ ha, capacityReductionFactor_le_one hκ ha⟩

/-- For strictly positive sensitivity `κ > 0`, the capacity reduction factor is strictly
decreasing on `[0, ∞)`. -/
theorem capacityReductionFactor_strictAntiOn {κ : ℝ} (hκ : 0 < κ) :
    StrictAntiOn (capacityReductionFactor κ) (Set.Ici 0) := fun _ ha₁ _ _ hlt ↦
  inv_strictAnti₀ (by nlinarith [Set.mem_Ici.mp ha₁]) (by nlinarith)

/-- For `κ ≥ 0`, the capacity reduction factor is antitone on `[0, ∞)`. -/
theorem capacityReductionFactor_antitoneOn {κ : ℝ} (hκ : 0 ≤ κ) :
    AntitoneOn (capacityReductionFactor κ) (Set.Ici 0) := fun _ ha₁ _ _ hle ↦
  inv_anti₀ (by nlinarith [Set.mem_Ici.mp ha₁]) (by nlinarith)

/-- On `[0, ∞)`, `a ↦ capacityReductionFactor κ a` is globally Lipschitz with constant `κ`. -/
theorem lipschitzOnWith_capacityReductionFactor {κ : ℝ} (hκ : 0 ≤ κ) :
    LipschitzOnWith κ.toNNReal (capacityReductionFactor κ) (Set.Ici 0) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro a₁ ha₁ a₂ ha₂
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hκ]
  have h₁ : 1 ≤ 1 + κ * a₁ := by nlinarith [Set.mem_Ici.mp ha₁]
  have h₂ : 1 ≤ 1 + κ * a₂ := by nlinarith [Set.mem_Ici.mp ha₂]
  have h₁_pos : 0 < 1 + κ * a₁ := by linarith
  have h₂_pos : 0 < 1 + κ * a₂ := by linarith
  have hdiff : capacityReductionFactor κ a₁ - capacityReductionFactor κ a₂ =
      κ * (a₂ - a₁) / ((1 + κ * a₁) * (1 + κ * a₂)) := by
    rw [capacityReductionFactor_def, capacityReductionFactor_def]; field_simp; ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos h₁_pos h₂_pos), abs_mul,
    abs_of_nonneg hκ, abs_sub_comm]
  exact div_le_self (mul_nonneg hκ (abs_nonneg _)) (by nlinarith)

/-- Accident-adjusted reservoir speed `V_r(t) = χ_r(t) V_0(ρ_r(t))`. -/
def accidentAdjustedSpeed (κ a : ℝ) (V0 : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  capacityReductionFactor κ a * V0 ρ

/-- Definitional unfolding of `accidentAdjustedSpeed`. -/
theorem accidentAdjustedSpeed_def (κ a : ℝ) (V0 : ℝ → ℝ) (ρ : ℝ) :
    accidentAdjustedSpeed κ a V0 ρ = capacityReductionFactor κ a * V0 ρ := (rfl)

/-- Pointwise evaluation of `accidentAdjustedSpeed`. -/
@[simp, grind =]
theorem accidentAdjustedSpeed_apply (κ a : ℝ) (V0 : ℝ → ℝ) (ρ : ℝ) :
    accidentAdjustedSpeed κ a V0 ρ = capacityReductionFactor κ a * V0 ρ := (rfl)

/-- Nonnegativity of `accidentAdjustedSpeed` for nonnegative baseline speed and parameters. -/
theorem accidentAdjustedSpeed_nonneg {κ a : ℝ} {V0 : ℝ → ℝ} {ρ : ℝ}
    (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hV : 0 ≤ V0 ρ) :
    0 ≤ accidentAdjustedSpeed κ a V0 ρ :=
  mul_nonneg (capacityReductionFactor_pos hκ ha).le hV

/-- Accident-induced capacity degradation never increases speed above the baseline `V0 ρ`. -/
theorem accidentAdjustedSpeed_le_baseline {κ a : ℝ} {V0 : ℝ → ℝ} {ρ : ℝ}
    (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hV : 0 ≤ V0 ρ) :
    accidentAdjustedSpeed κ a V0 ρ ≤ V0 ρ :=
  mul_le_of_le_one_left hV (capacityReductionFactor_le_one hκ ha)

/-- Monotonicity of `accidentAdjustedSpeed` in density is inherited from `V0`. -/
theorem accidentAdjustedSpeed_antitoneOn {κ a : ℝ} {V0 : ℝ → ℝ} {s : Set ℝ}
    (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hV : AntitoneOn V0 s) :
    AntitoneOn (accidentAdjustedSpeed κ a V0) s :=
  fun _ h₁ _ h₂ hle ↦ mul_le_mul_of_nonneg_left (hV h₁ h₂ hle)
    (capacityReductionFactor_pos hκ ha).le

/-! ### 2. Self-Exciting Hawkes Intensity, Bounds, and Recursive ODEs -/

/-- Self-exciting Hawkes accident intensity combining exposure, accident clustering, and
inter-reservoir speed dispersion. -/
def accidentIntensity (α β γ η : ℝ) (events : Finset ℝ) (N vA vB t : ℝ) : ℝ :=
  α * N + β * liveAccidentLoad γ events t + η * |vA - vB|

/-- Definitional unfolding of `accidentIntensity`. -/
theorem accidentIntensity_def (α β γ η : ℝ) (events : Finset ℝ) (N vA vB t : ℝ) :
    accidentIntensity α β γ η events N vA vB t =
      α * N + β * liveAccidentLoad γ events t + η * |vA - vB| := (rfl)

/-- Pointwise evaluation of `accidentIntensity`. -/
@[simp, grind =]
theorem accidentIntensity_apply (α β γ η : ℝ) (events : Finset ℝ) (N vA vB t : ℝ) :
    accidentIntensity α β γ η events N vA vB t =
      α * N + β * liveAccidentLoad γ events t + η * |vA - vB| := (rfl)

/-- Markovian state-augmented intensity expression parameterized directly by the live-accident
load `a`. -/
def markovIntensityOfLoad (α β η N a vA vB : ℝ) : ℝ :=
  α * N + β * a + η * |vA - vB|

/-- Definitional unfolding of `markovIntensityOfLoad`. -/
theorem markovIntensityOfLoad_def (α β η N a vA vB : ℝ) :
    markovIntensityOfLoad α β η N a vA vB = α * N + β * a + η * |vA - vB| := (rfl)

/-- Pointwise evaluation of `markovIntensityOfLoad`. -/
@[simp, grind =]
theorem markovIntensityOfLoad_apply (α β η N a vA vB : ℝ) :
    markovIntensityOfLoad α β η N a vA vB = α * N + β * a + η * |vA - vB| := (rfl)

/-- Equivalence between `accidentIntensity` and `markovIntensityOfLoad` evaluated at the live
accident load. -/
theorem accidentIntensity_eq_markovIntensityOfLoad (α β γ η : ℝ) (events : Finset ℝ)
    (N vA vB t : ℝ) :
    accidentIntensity α β γ η events N vA vB t =
      markovIntensityOfLoad α β η N (liveAccidentLoad γ events t) vA vB := (rfl)

/-- When `β ≠ 0`, the live-accident load `a` is uniquely recovered from the augmented state
`(λ, N, vA, vB)`. -/
theorem markovIntensityOfLoad_eq_iff {α β η N a vA vB lam : ℝ} (hβ : β ≠ 0) :
    markovIntensityOfLoad α β η N a vA vB = lam ↔
      a = (lam - α * N - η * |vA - vB|) / β := by
  rw [markovIntensityOfLoad_def]
  constructor
  · intro h; field_simp; linarith
  · intro h; rw [h]; field_simp; ring

/-- Time-varying trajectory evaluation of `accidentIntensity`. -/
def accidentIntensityTraj (α β γ η : ℝ) (events : Finset ℝ) (N vA vB : ℝ → ℝ) (t : ℝ) : ℝ :=
  accidentIntensity α β γ η events (N t) (vA t) (vB t) t

/-- Definitional unfolding of `accidentIntensityTraj`. -/
theorem accidentIntensityTraj_def (α β γ η : ℝ) (events : Finset ℝ) (N vA vB : ℝ → ℝ)
    (t : ℝ) :
    accidentIntensityTraj α β γ η events N vA vB t =
      accidentIntensity α β γ η events (N t) (vA t) (vB t) t := (rfl)

/-- Pointwise evaluation of `accidentIntensityTraj`. -/
@[simp, grind =]
theorem accidentIntensityTraj_apply (α β γ η : ℝ) (events : Finset ℝ) (N vA vB : ℝ → ℝ)
    (t : ℝ) :
    accidentIntensityTraj α β γ η events N vA vB t =
      α * N t + β * liveAccidentLoad γ events t + η * |vA t - vB t| := (rfl)

/-- Nonnegativity of `accidentIntensity` for nonnegative parameters and trip count. -/
theorem accidentIntensity_nonneg {α β η N : ℝ} (γ : ℝ) (events : Finset ℝ) (vA vB t : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hη : 0 ≤ η) (hN : 0 ≤ N) :
    0 ≤ accidentIntensity α β γ η events N vA vB t := by
  rw [accidentIntensity_def]
  have h1 : 0 ≤ α * N := mul_nonneg hα hN
  have h2 : 0 ≤ β * liveAccidentLoad γ events t :=
    mul_nonneg hβ (liveAccidentLoad_nonneg γ events t)
  have h3 : 0 ≤ η * |vA - vB| := mul_nonneg hη (abs_nonneg _)
  linarith

/-- Speed difference between two nonnegative speeds bounded by `vfMax` is at most `vfMax`. -/
theorem abs_sub_le_of_nonneg_of_le {vA vB vfMax : ℝ} (hA0 : 0 ≤ vA) (hAM : vA ≤ vfMax)
    (hB0 : 0 ≤ vB) (hBM : vB ≤ vfMax) : |vA - vB| ≤ vfMax :=
  abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Exact pathwise upper bound on `accidentIntensity` given occupancy bound `Nmax`, speed
dispersion bound `vfMax`, and cumulative event count before `t`. -/
theorem accidentIntensity_le_of_bounds {α β γ η N Nmax vA vB vfMax t : ℝ}
    (events : Finset ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hη : 0 ≤ η)
    (hN : N ≤ Nmax) (hv : |vA - vB| ≤ vfMax) :
    accidentIntensity α β γ η events N vA vB t ≤
      α * Nmax + η * vfMax + β * ((events.filter (· < t)).card : ℝ) := by
  rw [accidentIntensity_def]
  have h1 : α * N ≤ α * Nmax := mul_le_mul_of_nonneg_left hN hα
  have h2 : β * liveAccidentLoad γ events t ≤ β * ((events.filter (· < t)).card : ℝ) :=
    mul_le_mul_of_nonneg_left (liveAccidentLoad_le_card hγ events t) hβ
  have h3 : η * |vA - vB| ≤ η * vfMax := mul_le_mul_of_nonneg_left hv hη
  linarith

/-- Jam-capacity pathwise upper bound on `accidentIntensity` for nonnegative speeds in
`[0, vfMax]` and occupancy `N ≤ L * ρj`. -/
theorem accidentIntensity_le_of_jam_card {α β γ η N L ρj vA vB vfMax t : ℝ}
    (events : Finset ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hη : 0 ≤ η)
    (hN : N ≤ L * ρj) (hvA0 : 0 ≤ vA) (hvAM : vA ≤ vfMax) (hvB0 : 0 ≤ vB) (hvBM : vB ≤ vfMax) :
    accidentIntensity α β γ η events N vA vB t ≤
      α * (L * ρj) + η * vfMax + β * ((events.filter (· < t)).card : ℝ) :=
  accidentIntensity_le_of_bounds events hα hβ hγ hη hN
    (abs_sub_le_of_nonneg_of_le hvA0 hvAM hvB0 hvBM)

/-- Mean-value trajectory bound: if `N'(τ) ≤ Dbar` on `[0, t]`, then `N t ≤ N 0 + Dbar * t`. -/
theorem trajectory_le_add_mul {N dN : ℝ → ℝ} {Dbar t : ℝ} (ht : 0 ≤ t)
    (hderiv : ∀ τ ∈ Set.Icc 0 t, HasDerivWithinAt N (dN τ) (Set.Icc 0 t) τ)
    (hbd : ∀ τ ∈ Set.Icc 0 t, dN τ ≤ Dbar) :
    N t ≤ N 0 + Dbar * t := by
  have hdiff : ∀ τ ∈ Set.Icc 0 t, HasDerivWithinAt (fun u ↦ N u - Dbar * u) (dN τ - Dbar)
      (Set.Icc 0 t) τ := fun τ hτ ↦
    (hderiv τ hτ).sub (by simpa using ((hasDerivAt_id τ).const_mul Dbar).hasDerivWithinAt)
  have hcont : ContinuousOn (fun u ↦ N u - Dbar * u) (Set.Icc 0 t) :=
    fun τ hτ ↦ (hdiff τ hτ).continuousWithinAt
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hcont
    (fun τ hτ ↦ (hdiff τ (interior_subset hτ)).mono interior_subset)
    fun τ hτ ↦ sub_nonpos.mpr (hbd τ (interior_subset hτ))
  have hle0 := hanti (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  linarith

/-- Counterexample showing that the naive pathwise envelope `α * Dbar + η * vfMax + β * t` can be
violated even when `0 ≤ N ≤ Dbar`, `0 ≤ vA, vB ≤ vfMax`, and parameters are strictly positive,
because multiple accidents can cluster before time `t`. -/
theorem exists_accidentIntensity_gt_paper_envelope :
    ∃ (α β γ η Dbar vfMax N vA vB t : ℝ) (events : Finset ℝ),
      0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < η ∧ 0 < Dbar ∧ 0 < vfMax ∧
      0 ≤ N ∧ N ≤ Dbar ∧ 0 ≤ vA ∧ vA ≤ vfMax ∧ 0 ≤ vB ∧ vB ≤ vfMax ∧ 0 ≤ t ∧
      α * Dbar + η * vfMax + β * t < accidentIntensity α β γ η events N vA vB t := by
  refine ⟨1, 1, 1, 1, 1, 1, 1, 1, 0, 1 / 2, {0, 1 / 4}, ?_⟩
  refine ⟨one_pos, one_pos, one_pos, one_pos, one_pos, one_pos,
    zero_le_one, le_rfl, zero_le_one, le_rfl, le_rfl, zero_le_one, by norm_num, ?_⟩
  have hne : (0 : ℝ) ≠ 1 / 4 := by norm_num
  have hfilt : ({0, 1 / 4} : Finset ℝ).filter (· < (1 / 2 : ℝ)) = {0, 1 / 4} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with rfl | rfl <;> norm_num⟩⟩
  rw [accidentIntensity_def, liveAccidentLoad_def, hfilt, Finset.sum_pair hne]
  have hexp1 : (1 / 2 : ℝ) < Real.exp (-1 * (1 / 2 - 0)) := by
    have := Real.add_one_lt_exp (show (-1 / 2 : ℝ) ≠ 0 by norm_num); linarith
  have hexp2 : (3 / 4 : ℝ) < Real.exp (-1 * (1 / 2 - 1 / 4)) := by
    have := Real.add_one_lt_exp (show (-1 / 4 : ℝ) ≠ 0 by norm_num); linarith
  norm_num at *; linarith

/-- Exact derivative of the time-varying Hawkes intensity `accidentIntensityTraj` away from
accident times. -/
theorem hasDerivAt_accidentIntensityTraj_between {α β γ η : ℝ} {events : Finset ℝ}
    {N vA vB : ℝ → ℝ} {t dN dv : ℝ} (ht : t ∉ events)
    (hN : HasDerivAt N dN t) (hv : HasDerivAt (fun τ ↦ |vA τ - vB τ|) dv t) :
    HasDerivAt (accidentIntensityTraj α β γ η events N vA vB)
      (-γ * (accidentIntensityTraj α β γ η events N vA vB t - α * N t - η * |vA t - vB t|) +
        α * dN + η * dv) t := by
  have ha := (hasDerivAt_liveAccidentLoad_of_notMem γ ht).const_mul β
  have hsum := ((hN.const_mul α).add ha).add (hv.const_mul η)
  convert hsum using 1
  · ext τ; simp
  · simp only [accidentIntensityTraj_apply]; ring

/-- Between jumps with constant occupancy `N` and speeds `vA, vB`, the intensity satisfies
`λ'(t) = -γ * (λ(t) - α * N - η * |vA - vB|)`. -/
theorem hasDerivAt_accidentIntensity_const_between (α β γ η : ℝ) {events : Finset ℝ}
    (N vA vB : ℝ) {t : ℝ} (ht : t ∉ events) :
    HasDerivAt (accidentIntensity α β γ η events N vA vB)
      (-γ * (accidentIntensity α β γ η events N vA vB t - α * N - η * |vA - vB|)) t := by
  have h := hasDerivAt_accidentIntensityTraj_between (α := α) (β := β) (γ := γ) (η := η)
    (N := fun _ ↦ N) (vA := fun _ ↦ vA) (vB := fun _ ↦ vB) ht
    (hasDerivAt_const t N) (hasDerivAt_const t |vA - vB|)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  change -γ * (accidentIntensity α β γ η events N vA vB t - α * N - η * |vA - vB|) +
      α * 0 + η * 0 =
    -γ * (accidentIntensity α β γ η events N vA vB t - α * N - η * |vA - vB|)
  ring

/-- Between jumps when `vA t ≠ vB t`, the exact derivative of `accidentIntensityTraj` resolves
`|vA - vB|'` via the sign of `vA t - vB t`. -/
theorem hasDerivAt_accidentIntensityTraj_between_of_ne {α β γ η : ℝ} {events : Finset ℝ}
    {N vA vB : ℝ → ℝ} {t dN dvA dvB : ℝ} (ht : t ∉ events) (hne : vA t ≠ vB t)
    (hN : HasDerivAt N dN t) (hvA : HasDerivAt vA dvA t) (hvB : HasDerivAt vB dvB t) :
    HasDerivAt (accidentIntensityTraj α β γ η events N vA vB)
      (-γ * (accidentIntensityTraj α β γ η events N vA vB t - α * N t - η * |vA t - vB t|) +
        α * dN + η * (if vB t < vA t then dvA - dvB else -(dvA - dvB))) t := by
  have hsub : HasDerivAt (fun τ ↦ vA τ - vB τ) (dvA - dvB) t := hvA.sub hvB
  have habs : HasDerivAt (fun τ ↦ |vA τ - vB τ|)
      (if vB t < vA t then dvA - dvB else -(dvA - dvB)) t := by
    split_ifs with hgt
    · have hev : (fun τ ↦ |vA τ - vB τ|) =ᶠ[𝓝 t] fun τ ↦ vA τ - vB τ := by
        filter_upwards [hsub.continuousAt.eventually (isOpen_Ioi.mem_nhds (sub_pos.mpr hgt))]
          with τ hτ using abs_of_pos hτ
      exact hsub.congr_of_eventuallyEq hev
    · have hlt : vA t < vB t := lt_of_le_of_ne (not_lt.mp hgt) hne
      have hev : (fun τ ↦ |vA τ - vB τ|) =ᶠ[𝓝 t] fun τ ↦ -(vA τ - vB τ) := by
        filter_upwards [hsub.continuousAt.eventually (isOpen_Iio.mem_nhds (sub_neg.mpr hlt))]
          with τ hτ using abs_of_neg hτ
      exact hsub.neg.congr_of_eventuallyEq hev
  exact hasDerivAt_accidentIntensityTraj_between ht hN habs

/-- Surrogate between-jump intensity vector field `-γ * λ + α * dN(t) + η * |speedDiff(t)|`. -/
def surrogateIntensityRHS (γ α η : ℝ) (dN speedDiff : ℝ → ℝ) (t lam : ℝ) : ℝ :=
  -γ * lam + α * dN t + η * |speedDiff t|

/-- Definitional unfolding of `surrogateIntensityRHS`. -/
theorem surrogateIntensityRHS_def (γ α η : ℝ) (dN speedDiff : ℝ → ℝ) (t lam : ℝ) :
    surrogateIntensityRHS γ α η dN speedDiff t lam =
      -γ * lam + α * dN t + η * |speedDiff t| := (rfl)

/-- Pointwise evaluation of `surrogateIntensityRHS`. -/
@[simp, grind =]
theorem surrogateIntensityRHS_apply (γ α η : ℝ) (dN speedDiff : ℝ → ℝ) (t lam : ℝ) :
    surrogateIntensityRHS γ α η dN speedDiff t lam =
      -γ * lam + α * dN t + η * |speedDiff t| := (rfl)

/-- For every `t`, the vector field `surrogateIntensityRHS` is globally Lipschitz in `λ` with
constant `‖γ‖₊`. -/
theorem lipschitzWith_surrogateIntensityRHS (γ α η : ℝ) (dN speedDiff : ℝ → ℝ) (t : ℝ) :
    LipschitzWith ‖γ‖₊ (surrogateIntensityRHS γ α η dN speedDiff t) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro lam₁ lam₂
  rw [surrogateIntensityRHS_def, surrogateIntensityRHS_def, Real.dist_eq, Real.dist_eq, coe_nnNorm,
    Real.norm_eq_abs]
  have h : (-γ * lam₁ + α * dN t + η * |speedDiff t|) -
      (-γ * lam₂ + α * dN t + η * |speedDiff t|) = (-γ) * (lam₁ - lam₂) := by ring
  rw [h, abs_mul, abs_neg]

/-- Variation-of-constants solution to the linear non-homogeneous intensity ODE
`λ'(t) = -γ * λ(t) + α * dN(t) + η * |speedDiff(t)|` starting at `λ₀`. -/
def surrogateIntensitySol (γ α η lam0 : ℝ) (dN speedDiff : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-γ * t) *
    (lam0 + ∫ s in (0 : ℝ)..t, Real.exp (γ * s) * (α * dN s + η * |speedDiff s|))

/-- Definitional unfolding of `surrogateIntensitySol`. -/
theorem surrogateIntensitySol_def (γ α η lam0 : ℝ) (dN speedDiff : ℝ → ℝ) (t : ℝ) :
    surrogateIntensitySol γ α η lam0 dN speedDiff t =
      Real.exp (-γ * t) *
        (lam0 + ∫ s in (0 : ℝ)..t, Real.exp (γ * s) * (α * dN s + η * |speedDiff s|)) := (rfl)

/-- At `t = 0`, `surrogateIntensitySol` equals the initial condition `lam0`. -/
@[simp, grind =]
theorem surrogateIntensitySol_zero (γ α η lam0 : ℝ) (dN speedDiff : ℝ → ℝ) :
    surrogateIntensitySol γ α η lam0 dN speedDiff 0 = lam0 := by
  simp [surrogateIntensitySol_def]

/-- `surrogateIntensitySol` solves the linear non-homogeneous ODE on `[0, T]` whenever `dN` and
`speedDiff` are continuous on `[0, T]`. -/
theorem hasDerivWithinAt_surrogateIntensitySol {γ α η lam0 T : ℝ} (hT : 0 ≤ T)
    {dN speedDiff : ℝ → ℝ} (hdN : ContinuousOn dN (Set.Icc 0 T))
    (hsd : ContinuousOn speedDiff (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (surrogateIntensitySol γ α η lam0 dN speedDiff)
      (surrogateIntensityRHS γ α η dN speedDiff t
        (surrogateIntensitySol γ α η lam0 dN speedDiff t)) (Set.Icc 0 T) t := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (γ * s) * (α * dN s + η * |speedDiff s|)
  have hf_cont : ContinuousOn f (Set.Icc 0 T) :=
    (Continuous.continuousOn (by fun_prop)).mul
      ((continuousOn_const.mul hdN).add (continuousOn_const.mul hsd.abs))
  have hint := (hasDerivWithinAt_intervalIntegral_Icc hT hf_cont ht).const_add lam0
  have hexp : HasDerivWithinAt (fun u ↦ Real.exp (-γ * u)) (-γ * Real.exp (-γ * t))
      (Set.Icc 0 T) t := by
    have hlin : HasDerivAt (fun u ↦ -γ * u) (-γ) t := by
      simpa using (hasDerivAt_id t).const_mul (-γ)
    simpa [mul_comm] using hlin.exp.hasDerivWithinAt (s := Set.Icc 0 T)
  have hprod := hexp.fun_mul hint
  have hsol_eq : (fun u ↦ Real.exp (-γ * u) * (lam0 + ∫ s in (0 : ℝ)..u, f s)) =
      surrogateIntensitySol γ α η lam0 dN speedDiff := rfl
  rw [hsol_eq] at hprod
  refine hprod.congr_deriv ?_
  rw [surrogateIntensityRHS_def, surrogateIntensitySol_def]
  have he : Real.exp (-γ * t) * Real.exp (γ * t) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  dsimp only [f]
  calc
    -γ * Real.exp (-γ * t) * (lam0 + ∫ s in (0 : ℝ)..t, Real.exp (γ * s) *
        (α * dN s + η * |speedDiff s|)) +
        Real.exp (-γ * t) * (Real.exp (γ * t) * (α * dN t + η * |speedDiff t|))
      = -γ * (Real.exp (-γ * t) * (lam0 + ∫ s in (0 : ℝ)..t, Real.exp (γ * s) *
          (α * dN s + η * |speedDiff s|))) +
          (Real.exp (-γ * t) * Real.exp (γ * t)) * (α * dN t + η * |speedDiff t|) := by ring
    _ = -γ * (Real.exp (-γ * t) * (lam0 + ∫ s in (0 : ℝ)..t, Real.exp (γ * s) *
          (α * dN s + η * |speedDiff s|))) + α * dN t + η * |speedDiff t| := by
          rw [he, one_mul]; ring

/-- Uniqueness and global boundedness of the solution to `surrogateIntensityRHS` on `[0, T]`. -/
theorem existsUnique_surrogateIntensitySolOn {γ α η lam0 T : ℝ} (hT : 0 ≤ T)
    {dN speedDiff : ℝ → ℝ} (hdN : ContinuousOn dN (Set.Icc 0 T))
    (hsd : ContinuousOn speedDiff (Set.Icc 0 T)) :
    ∃ sol : ℝ → ℝ,
      sol 0 = lam0 ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt sol
        (surrogateIntensityRHS γ α η dN speedDiff t (sol t)) (Set.Icc 0 T) t) ∧
      (∀ g : ℝ → ℝ, g 0 = lam0 →
        (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt g
          (surrogateIntensityRHS γ α η dN speedDiff t (g t)) (Set.Icc 0 T) t) →
        ∀ t ∈ Set.Icc 0 T, g t = sol t) := by
  refine ⟨surrogateIntensitySol γ α η lam0 dN speedDiff,
    surrogateIntensitySol_zero γ α η lam0 dN speedDiff,
    fun t ht ↦ hasDerivWithinAt_surrogateIntensitySol hT hdN hsd ht, ?_⟩
  intro g hg0 hg t ht
  have hdiff : ∀ u ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun x ↦ g x - surrogateIntensitySol γ α η lam0 dN speedDiff x)
        ((-γ) • (g u - surrogateIntensitySol γ α η lam0 dN speedDiff u)) (Set.Icc 0 T) u := by
    intro u hu
    have hsol_u := hasDerivWithinAt_surrogateIntensitySol
      (γ := γ) (α := α) (η := η) (lam0 := lam0) hT hdN hsd hu
    have hd := (hg u hu).fun_sub hsol_u
    convert hd using 1
    rw [surrogateIntensityRHS_def, surrogateIntensityRHS_def, smul_eq_mul]; ring
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Icc
    (g := fun _ ↦ -γ) continuousOn_const hdiff (Set.left_mem_Icc.mpr hT) ht
  have hinit : g 0 - surrogateIntensitySol γ α η lam0 dN speedDiff 0 = 0 := by
    rw [hg0, surrogateIntensitySol_zero, sub_self]
  rw [hinit, smul_zero, sub_eq_zero] at hsol
  exact hsol

/-- Nonnegativity and linear-in-time uniform upper bound for `surrogateIntensitySol` on `[0, T]`
under nonnegative parameters and bounded forcing. -/
theorem surrogateIntensitySol_mem_Icc {γ α η lam0 Dbar vfMax T t : ℝ}
    (ht : t ∈ Set.Icc 0 T) (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hη : 0 ≤ η) (hlam : 0 ≤ lam0)
    {dN speedDiff : ℝ → ℝ} (hdN : ContinuousOn dN (Set.Icc 0 T))
    (hsd : ContinuousOn speedDiff (Set.Icc 0 T))
    (hbdN : ∀ s ∈ Set.Icc 0 T, 0 ≤ dN s ∧ dN s ≤ Dbar)
    (hbdsd : ∀ s ∈ Set.Icc 0 T, |speedDiff s| ≤ vfMax) :
    surrogateIntensitySol γ α η lam0 dN speedDiff t ∈
      Set.Icc 0 (lam0 + (α * Dbar + η * vfMax) * t) := by
  rw [surrogateIntensitySol_def]
  have ht0 : 0 ≤ t := ht.1
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  let f : ℝ → ℝ := fun s ↦ Real.exp (γ * s) * (α * dN s + η * |speedDiff s|)
  have hf_cont : ContinuousOn f (Set.Icc 0 T) :=
    (Continuous.continuousOn (by fun_prop)).mul
      ((continuousOn_const.mul hdN).add (continuousOn_const.mul hsd.abs))
  have hf_int : IntervalIntegrable f volume 0 t :=
    (hf_cont.mono hsub).intervalIntegrable_of_Icc ht0
  have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, f s :=
    intervalIntegral.integral_nonneg ht0 fun s hs ↦ mul_nonneg (Real.exp_pos _).le
      (add_nonneg (mul_nonneg hα (hbdN s (hsub hs)).1) (mul_nonneg hη (abs_nonneg _)))
  have hle_exp : ∫ s in (0 : ℝ)..t, f s ≤
      ∫ _s in (0 : ℝ)..t, Real.exp (γ * t) * (α * Dbar + η * vfMax) := by
    refine intervalIntegral.integral_mono_on ht0 hf_int intervalIntegrable_const fun s hs ↦ ?_
    have hsT := hsub hs
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hγ))
      (add_le_add (mul_le_mul_of_nonneg_left (hbdN s hsT).2 hα)
        (mul_le_mul_of_nonneg_left (hbdsd s hsT) hη))
      (add_nonneg (mul_nonneg hα (hbdN s hsT).1) (mul_nonneg hη (abs_nonneg _)))
      (Real.exp_pos _).le
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle_exp
  refine ⟨mul_nonneg (Real.exp_pos _).le (add_nonneg hlam hint_nonneg), ?_⟩
  have hexp_le_one : Real.exp (-γ * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) ht0)
  have he : Real.exp (-γ * t) * Real.exp (γ * t) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  calc
    Real.exp (-γ * t) * (lam0 + ∫ s in (0 : ℝ)..t, f s)
      ≤ Real.exp (-γ * t) * (lam0 + t * (Real.exp (γ * t) * (α * Dbar + η * vfMax))) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hle_exp lam0) (Real.exp_pos _).le
    _ = Real.exp (-γ * t) * lam0 +
          (Real.exp (-γ * t) * Real.exp (γ * t)) * ((α * Dbar + η * vfMax) * t) := by ring
    _ ≤ 1 * lam0 + 1 * ((α * Dbar + η * vfMax) * t) := by
          rw [he]
          exact add_le_add_left (mul_le_mul_of_nonneg_right hexp_le_one hlam)
            ((1 : ℝ) * ((α * Dbar + η * vfMax) * t))
    _ = lam0 + (α * Dbar + η * vfMax) * t := by ring

/-- Counterexample showing that differentiating `accidentIntensity` between jumps disagrees with
`surrogateIntensityRHS` even for constant `N₀ > 0`, `vA = vB = 0`, and `events = ∅`. -/
theorem exists_deriv_accidentIntensity_ne_line403_rhs {α β γ η N0 : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hN : 0 < N0) :
    HasDerivAt (accidentIntensity α β γ η ∅ N0 0 0) 0 0 ∧
      surrogateIntensityRHS γ α η (fun _ ↦ 0) (fun _ ↦ 0) 0
        (accidentIntensity α β γ η ∅ N0 0 0 0) ≠ 0 := by
  have hderiv := hasDerivAt_accidentIntensity_const_between α β γ η (events := ∅) N0 0 0
    (t := 0) (Finset.notMem_empty 0)
  have hrhs : -γ * (accidentIntensity α β γ η ∅ N0 0 0 0 - α * N0 - η * |(0 : ℝ) - 0|) = 0 := by
    simp
  rw [hrhs] at hderiv
  refine ⟨hderiv, ?_⟩
  rw [surrogateIntensityRHS_def, accidentIntensity_def, liveAccidentLoad_empty]
  simp only [sub_self, abs_zero, mul_zero, add_zero]
  have hpos : 0 < γ * (α * N0) := mul_pos hγ (mul_pos hα hN)
  linarith

/-! ### 3. Kolmogorov Forward System for Inhomogeneous Counting Probabilities -/

/-- Right-hand side of the Kolmogorov forward system for a counting process with rate `lam`. -/
def kolmogorovForwardRHS (lam : ℝ → ℝ) (p : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, t => -lam t * p 0 t
  | n + 1, t => lam t * p n t - lam t * p (n + 1) t

/-- Zero-count evaluation of `kolmogorovForwardRHS`. -/
@[simp, grind =]
theorem kolmogorovForwardRHS_zero (lam : ℝ → ℝ) (p : ℕ → ℝ → ℝ) (t : ℝ) :
    kolmogorovForwardRHS lam p 0 t = -lam t * p 0 t := (rfl)

/-- Positive-count evaluation of `kolmogorovForwardRHS`. -/
@[simp, grind =]
theorem kolmogorovForwardRHS_succ (lam : ℝ → ℝ) (p : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) :
    kolmogorovForwardRHS lam p (n + 1) t = lam t * p n t - lam t * p (n + 1) t := (rfl)

/-- Inhomogeneous Poisson probability `exp (-Λ(t)) * Λ(t)^n / n!` of observing `n` counts by
time `t`. -/
def poissonCountProb (Λ : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-Λ t) * (Λ t) ^ n / (n ! : ℝ)

/-- Definitional unfolding of `poissonCountProb`. -/
theorem poissonCountProb_def (Λ : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    poissonCountProb Λ n t = Real.exp (-Λ t) * (Λ t) ^ n / (n ! : ℝ) := (rfl)

/-- Pointwise evaluation of `poissonCountProb`. -/
@[simp, grind =]
theorem poissonCountProb_apply (Λ : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    poissonCountProb Λ n t = Real.exp (-Λ t) * (Λ t) ^ n / (n ! : ℝ) := (rfl)

/-- Zero-count probability equals `exp (-Λ t)`. -/
theorem poissonCountProb_zero_count (Λ : ℝ → ℝ) (t : ℝ) :
    poissonCountProb Λ 0 t = Real.exp (-Λ t) := by simp

/-- Initial condition at `t = 0` when `Λ 0 = 0`: probability `1` at `n = 0`. -/
theorem poissonCountProb_at_zero_zero {Λ : ℝ → ℝ} (hΛ : Λ 0 = 0) :
    poissonCountProb Λ 0 0 = 1 := by simp [hΛ]

/-- Initial condition at `t = 0` when `Λ 0 = 0`: probability `0` for `n + 1`. -/
theorem poissonCountProb_at_zero_succ {Λ : ℝ → ℝ} (hΛ : Λ 0 = 0) (n : ℕ) :
    poissonCountProb Λ (n + 1) 0 = 0 := by simp [hΛ]

/-- Nonnegativity of `poissonCountProb` when `0 ≤ Λ t`. -/
theorem poissonCountProb_nonneg {Λ : ℝ → ℝ} {t : ℝ} (hΛ : 0 ≤ Λ t) (n : ℕ) :
    0 ≤ poissonCountProb Λ n t := by rw [poissonCountProb_def]; positivity

/-- The Poisson counting probabilities sum to `1`. -/
theorem hasSum_poissonCountProb (Λ : ℝ → ℝ) (t : ℝ) :
    HasSum (fun n : ℕ ↦ poissonCountProb Λ n t) 1 := by
  convert (NormedSpace.expSeries_div_hasSum_exp (Λ t)).mul_left (Real.exp (-Λ t)) using 1
  · funext n; rw [poissonCountProb_def, mul_div_assoc]
  · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- `∑' n, poissonCountProb Λ n t = 1`. -/
theorem tsum_poissonCountProb (Λ : ℝ → ℝ) (t : ℝ) :
    ∑' n : ℕ, poissonCountProb Λ n t = 1 := (hasSum_poissonCountProb Λ t).tsum_eq

/-- Exact agreement with Mathlib's `ProbabilityTheory.poissonMeasure` when `0 ≤ Λ t`. -/
theorem poissonCountProb_eq_poissonMeasure_real {Λ : ℝ → ℝ} {t : ℝ} (hΛ : 0 ≤ Λ t) (n : ℕ) :
    poissonCountProb Λ n t = (poissonMeasure ⟨Λ t, hΛ⟩).real {n} := by
  let r : ℝ≥0 := ⟨Λ t, hΛ⟩
  change poissonCountProb Λ n t = Po(r).real {n}
  rw [poissonCountProb_def, poissonMeasure_real_singleton]
  rfl

/-- `poissonCountProb Λ` satisfies the Kolmogorov forward differential equation whenever
`Λ'(t) = lam(t)` within `s`. -/
theorem hasDerivWithinAt_poissonCountProb {Λ lam : ℝ → ℝ} {s : Set ℝ} {t : ℝ}
    (hΛ : HasDerivWithinAt Λ (lam t) s t) (n : ℕ) :
    HasDerivWithinAt (poissonCountProb Λ n) (kolmogorovForwardRHS lam (poissonCountProb Λ) n t)
      s t := by
  have hexp : HasDerivWithinAt (fun u ↦ Real.exp (-Λ u)) (-lam t * Real.exp (-Λ t)) s t := by
    simpa [mul_comm] using hΛ.neg.exp
  cases n with
  | zero =>
    have hcongr : poissonCountProb Λ 0 = fun u ↦ Real.exp (-Λ u) := by ext u; simp
    rw [hcongr, kolmogorovForwardRHS_zero, poissonCountProb_zero_count]
    exact hexp
  | succ n =>
    have hpow : HasDerivWithinAt (fun u ↦ (Λ u) ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * (Λ t) ^ n * lam t) s t := by
      simpa using hΛ.fun_pow (n + 1)
    have hprod := (hexp.fun_mul hpow).div_const ((n + 1)! : ℝ)
    have hfun : (fun x ↦ Real.exp (-Λ x) * (Λ x) ^ (n + 1) / ((n + 1)! : ℝ)) =
        poissonCountProb Λ (n + 1) := rfl
    rw [hfun] at hprod
    refine hprod.congr_deriv ?_
    rw [kolmogorovForwardRHS_succ, poissonCountProb_def, poissonCountProb_def]
    have hfac : ((n + 1)! : ℝ) = ((n + 1 : ℕ) : ℝ) * (n ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hn1 : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hnf : (n ! : ℝ) ≠ 0 := by positivity
    rw [hfac]; field_simp; ring

/-- Unconstrained derivative version of `hasDerivWithinAt_poissonCountProb`. -/
theorem hasDerivAt_poissonCountProb {Λ lam : ℝ → ℝ} {t : ℝ} (hΛ : HasDerivAt Λ (lam t) t)
    (n : ℕ) :
    HasDerivAt (poissonCountProb Λ n) (kolmogorovForwardRHS lam (poissonCountProb Λ) n t) t := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_poissonCountProb hΛ.hasDerivWithinAt n

/-- Solution predicate for the Kolmogorov forward system on `[0, T]` starting at `n = 0` with
probability `1`. -/
def IsKolmogorovForwardSolOn (lam : ℝ → ℝ) (T : ℝ) (p : ℕ → ℝ → ℝ) : Prop :=
  p 0 0 = 1 ∧ (∀ n : ℕ, p (n + 1) 0 = 0) ∧
    ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (p n) (kolmogorovForwardRHS lam p n t) (Set.Icc 0 T) t

/-- Definitional unfolding of `IsKolmogorovForwardSolOn`. -/
theorem isKolmogorovForwardSolOn_def (lam : ℝ → ℝ) (T : ℝ) (p : ℕ → ℝ → ℝ) :
    IsKolmogorovForwardSolOn lam T p ↔
      p 0 0 = 1 ∧ (∀ n : ℕ, p (n + 1) 0 = 0) ∧
        ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt (p n) (kolmogorovForwardRHS lam p n t) (Set.Icc 0 T) t := Iff.rfl

/-- `poissonCountProb Λ` solves `IsKolmogorovForwardSolOn` when `Λ 0 = 0` and `Λ' = lam`. -/
theorem poissonCountProb_isKolmogorovForwardSolOn {Λ lam : ℝ → ℝ} {T : ℝ}
    (hΛ0 : Λ 0 = 0) (hΛ : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt Λ (lam t) (Set.Icc 0 T) t) :
    IsKolmogorovForwardSolOn lam T (poissonCountProb Λ) :=
  ⟨poissonCountProb_at_zero_zero hΛ0, poissonCountProb_at_zero_succ hΛ0,
    fun n t ht ↦ hasDerivWithinAt_poissonCountProb (hΛ t ht) n⟩

/-- Uniqueness of the lower-triangular Kolmogorov forward ODE hierarchy on `[0, T]`: every
solution coincides with `poissonCountProb Λ` for every count `n : ℕ` and time `t ∈ [0, T]`. -/
theorem eq_poissonCountProb_of_isKolmogorovForwardSolOn {Λ lam : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hlam : ContinuousOn lam (Set.Icc 0 T)) (hΛ0 : Λ 0 = 0)
    (hΛ : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt Λ (lam t) (Set.Icc 0 T) t)
    {p : ℕ → ℝ → ℝ} (hp : IsKolmogorovForwardSolOn lam T p) (n : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    p n t = poissonCountProb Λ n t := by
  have hpoi := poissonCountProb_isKolmogorovForwardSolOn hΛ0 hΛ
  induction n generalizing t with
  | zero =>
    have hdiff : ∀ u ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun x ↦ p 0 x - poissonCountProb Λ 0 x)
          ((-lam u) • (p 0 u - poissonCountProb Λ 0 u)) (Set.Icc 0 T) u := by
      intro u hu
      have hd := (hp.2.2 0 u hu).fun_sub (hpoi.2.2 0 u hu)
      convert hd using 1
      rw [kolmogorovForwardRHS_zero, kolmogorovForwardRHS_zero, smul_eq_mul]; ring
    have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Icc
      hlam.neg hdiff (Set.left_mem_Icc.mpr hT) ht
    have hinit : p 0 0 - poissonCountProb Λ 0 0 = 0 := by rw [hp.1, hpoi.1, sub_self]
    rw [hinit, smul_zero, sub_eq_zero] at hsol; exact hsol
  | succ n ih =>
    have hdiff : ∀ u ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun x ↦ p (n + 1) x - poissonCountProb Λ (n + 1) x)
          ((-lam u) • (p (n + 1) u - poissonCountProb Λ (n + 1) u)) (Set.Icc 0 T) u := by
      intro u hu
      have hd := (hp.2.2 (n + 1) u hu).fun_sub (hpoi.2.2 (n + 1) u hu)
      convert hd using 1
      rw [kolmogorovForwardRHS_succ, kolmogorovForwardRHS_succ, ih hu, smul_eq_mul]; ring
    have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Icc
      hlam.neg hdiff (Set.left_mem_Icc.mpr hT) ht
    have hinit : p (n + 1) 0 - poissonCountProb Λ (n + 1) 0 = 0 := by
      rw [hp.2.1 n, hpoi.2.1 n, sub_self]
    rw [hinit, smul_zero, sub_eq_zero] at hsol; exact hsol

/-- Existence and uniqueness of the Kolmogorov forward ODE solution on `[0, T]` for continuous
intensity `lam`. -/
theorem existsUnique_kolmogorovForwardSolOn_of_continuousOn {lam : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hlam : ContinuousOn lam (Set.Icc 0 T)) :
    ∃ p : ℕ → ℝ → ℝ,
      IsKolmogorovForwardSolOn lam T p ∧
      (∀ q : ℕ → ℝ → ℝ, IsKolmogorovForwardSolOn lam T q →
        ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, q n t = p n t) := by
  let Λ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, lam s
  have hΛ0 : Λ 0 = 0 := intervalIntegral.integral_same
  have hΛ : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt Λ (lam t) (Set.Icc 0 T) t :=
    fun t ht ↦ hasDerivWithinAt_intervalIntegral_Icc hT hlam ht
  exact ⟨poissonCountProb Λ, poissonCountProb_isKolmogorovForwardSolOn hΛ0 hΛ,
    fun q hq n t ht ↦ eq_poissonCountProb_of_isKolmogorovForwardSolOn hT hlam hΛ0 hΛ hq n ht⟩

/-! ### 4. Counting-Process Moments, Covariance, and Deterministic MPC Equivalence -/

/-- Instantaneous running delay proxy `C_T(t) = N_A(t) + N_B(t)`. -/
def runningDelayProxy (NA NB : ℝ) : ℝ := NA + NB

/-- Definitional unfolding of `runningDelayProxy`. -/
theorem runningDelayProxy_def (NA NB : ℝ) : runningDelayProxy NA NB = NA + NB := (rfl)

/-- Pointwise evaluation of `runningDelayProxy`. -/
@[simp, grind =]
theorem runningDelayProxy_apply (NA NB : ℝ) : runningDelayProxy NA NB = NA + NB := (rfl)

/-- Mean-variance objective combining cumulative delay, expected accidents, and accident
variance weighted by `θ`. -/
def meanVarianceObjective (cT cS θ delayIntegral meanAcc varAcc : ℝ) : ℝ :=
  cT * delayIntegral + cS * meanAcc + θ * varAcc

/-- Definitional unfolding of `meanVarianceObjective`. -/
theorem meanVarianceObjective_def (cT cS θ delayIntegral meanAcc varAcc : ℝ) :
    meanVarianceObjective cT cS θ delayIntegral meanAcc varAcc =
      cT * delayIntegral + cS * meanAcc + θ * varAcc := (rfl)

/-- Pointwise evaluation of `meanVarianceObjective`. -/
@[simp, grind =]
theorem meanVarianceObjective_apply (cT cS θ delayIntegral meanAcc varAcc : ℝ) :
    meanVarianceObjective cT cS θ delayIntegral meanAcc varAcc =
      cT * delayIntegral + cS * meanAcc + θ * varAcc := (rfl)

/-- Setting `θ = 0` recovers the risk-neutral objective. -/
theorem meanVarianceObjective_riskNeutral (cT cS delayIntegral meanAcc varAcc : ℝ) :
    meanVarianceObjective cT cS 0 delayIntegral meanAcc varAcc =
      cT * delayIntegral + cS * meanAcc := by simp

/-- Monotonicity of `meanVarianceObjective` in the risk-aversion parameter `θ` when variance is
nonnegative. -/
theorem meanVarianceObjective_mono_theta {cT cS θ₁ θ₂ delayIntegral meanAcc varAcc : ℝ}
    (hθ : θ₁ ≤ θ₂) (hvar : 0 ≤ varAcc) :
    meanVarianceObjective cT cS θ₁ delayIntegral meanAcc varAcc ≤
      meanVarianceObjective cT cS θ₂ delayIntegral meanAcc varAcc := by
  rw [meanVarianceObjective_def, meanVarianceObjective_def]; gcongr

/-- Stochastic receding-horizon MPC objective on a probability space `(Ω, P)`. -/
def stochasticMPCCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (cT cS θ tk Hp : ℝ) (NA NB : Ω → ℝ → ℝ) (NaccEnd : Ω → ℝ) : ℝ :=
  (∫ ω, (∫ t in tk..(tk + Hp), cT * runningDelayProxy (NA ω t) (NB ω t)) ∂P) +
    cS * (∫ ω, NaccEnd ω ∂P) + θ * Var[NaccEnd; P]

/-- Definitional unfolding of `stochasticMPCCost`. -/
theorem stochasticMPCCost_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (cT cS θ tk Hp : ℝ) (NA NB : Ω → ℝ → ℝ) (NaccEnd : Ω → ℝ) :
    stochasticMPCCost P cT cS θ tk Hp NA NB NaccEnd =
      (∫ ω, (∫ t in tk..(tk + Hp), cT * runningDelayProxy (NA ω t) (NB ω t)) ∂P) +
        cS * (∫ ω, NaccEnd ω ∂P) + θ * Var[NaccEnd; P] := (rfl)

/-- Adding a constant measured baseline count `Nacc_tk` to `ΔN` shifts `stochasticMPCCost` by
`cS * Nacc_tk` while leaving variance unchanged. -/
theorem stochasticMPCCost_shift_const {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (cT cS θ tk Hp : ℝ) (NA NB : Ω → ℝ → ℝ) (ΔN : Ω → ℝ)
    (hΔN : Integrable ΔN P) (Nacc_tk : ℝ) :
    stochasticMPCCost P cT cS θ tk Hp NA NB (fun ω ↦ Nacc_tk + ΔN ω) =
      stochasticMPCCost P cT cS θ tk Hp NA NB ΔN + cS * Nacc_tk := by
  rw [stochasticMPCCost_def, stochasticMPCCost_def, integral_add (integrable_const Nacc_tk) hΔN,
    integral_const, probReal_univ, one_smul, variance_const_add hΔN.aestronglyMeasurable]; ring

/-- Deterministic mean-variance MPC objective using the augmented moment states `(m, s)`. -/
def deterministicMPCCost (cT cS θ tk Hp : ℝ) (NA NB m s : ℝ → ℝ) : ℝ :=
  (∫ t in tk..(tk + Hp), cT * runningDelayProxy (NA t) (NB t)) +
    cS * m (tk + Hp) + θ * (s (tk + Hp) - (m (tk + Hp)) ^ 2)

/-- Definitional unfolding of `deterministicMPCCost`. -/
theorem deterministicMPCCost_def (cT cS θ tk Hp : ℝ) (NA NB m s : ℝ → ℝ) :
    deterministicMPCCost cT cS θ tk Hp NA NB m s =
      (∫ t in tk..(tk + Hp), cT * runningDelayProxy (NA t) (NB t)) +
        cS * m (tk + Hp) + θ * (s (tk + Hp) - (m (tk + Hp)) ^ 2) := (rfl)

/-- Pointwise evaluation of `deterministicMPCCost`. -/
@[simp, grind =]
theorem deterministicMPCCost_apply (cT cS θ tk Hp : ℝ) (NA NB m s : ℝ → ℝ) :
    deterministicMPCCost cT cS θ tk Hp NA NB m s =
      (∫ t in tk..(tk + Hp), cT * (NA t + NB t)) +
        cS * m (tk + Hp) + θ * (s (tk + Hp) - (m (tk + Hp)) ^ 2) := (rfl)

/-- First moment series of `poissonCountProb`: `∑ n, n * p_n(t) = Λ(t)`. -/
theorem hasSum_natCast_mul_poissonCountProb (Λ : ℝ → ℝ) (t : ℝ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * poissonCountProb Λ n t) (Λ t) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  convert (hasSum_poissonCountProb Λ t).mul_left (Λ t) using 1
  · funext n; rw [poissonCountProb_def, poissonCountProb_def, Nat.factorial_succ, pow_succ]
    have : ((n + 1 : ℕ) : ℝ) * (n ! : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  · ring

/-- `∑' n, n * poissonCountProb Λ n t = Λ t`. -/
theorem tsum_natCast_mul_poissonCountProb (Λ : ℝ → ℝ) (t : ℝ) :
    ∑' n : ℕ, (n : ℝ) * poissonCountProb Λ n t = Λ t :=
  (hasSum_natCast_mul_poissonCountProb Λ t).tsum_eq

private lemma hasSum_descTwo_mul_poissonCountProb (Λ : ℝ → ℝ) (t : ℝ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1) * poissonCountProb Λ n t) ((Λ t) ^ 2) := by
  rw [← hasSum_nat_add_iff' 2,
    show ∑ i ∈ Finset.range 2, (i : ℝ) * ((i : ℝ) - 1) * poissonCountProb Λ i t = 0 by
      simp [Finset.sum_range_succ], sub_zero]
  convert (hasSum_poissonCountProb Λ t).mul_left ((Λ t) ^ 2) using 1
  · funext n; rw [poissonCountProb_def, poissonCountProb_def, Nat.factorial_succ,
      Nat.factorial_succ]; push_cast
    have : ((n : ℝ) + 1) * ((n : ℝ) + 2) * (n ! : ℝ) ≠ 0 := by positivity
    field_simp; ring
  · ring

/-- Second moment series of `poissonCountProb`: `∑ n, n^2 * p_n(t) = Λ(t)^2 + Λ(t)`. -/
theorem hasSum_sq_mul_poissonCountProb (Λ : ℝ → ℝ) (t : ℝ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * poissonCountProb Λ n t) ((Λ t) ^ 2 + Λ t) := by
  convert (hasSum_descTwo_mul_poissonCountProb Λ t).add
    (hasSum_natCast_mul_poissonCountProb Λ t) using 1; funext n; ring

/-- `∑' n, n^2 * poissonCountProb Λ n t = Λ t ^ 2 + Λ t`. -/
theorem tsum_sq_mul_poissonCountProb (Λ : ℝ → ℝ) (t : ℝ) :
    ∑' n : ℕ, (n : ℝ) ^ 2 * poissonCountProb Λ n t = (Λ t) ^ 2 + Λ t :=
  (hasSum_sq_mul_poissonCountProb Λ t).tsum_eq

/-- Centered second moment (variance) series of `poissonCountProb`:
`∑ n, (n - Λ(t))^2 * p_n(t) = Λ(t)`. -/
theorem hasSum_centered_sq_mul_poissonCountProb (Λ : ℝ → ℝ) (t : ℝ) :
    HasSum (fun n : ℕ ↦ ((n : ℝ) - Λ t) ^ 2 * poissonCountProb Λ n t) (Λ t) := by
  convert ((hasSum_sq_mul_poissonCountProb Λ t).sub
    ((hasSum_natCast_mul_poissonCountProb Λ t).mul_left (2 * Λ t))).add
    ((hasSum_poissonCountProb Λ t).mul_left ((Λ t) ^ 2)) using 1
  · funext n; ring
  · ring

/-- `∑' n, (n - Λ t)^2 * poissonCountProb Λ n t = Λ t`. -/
theorem tsum_centered_sq_mul_poissonCountProb (Λ : ℝ → ℝ) (t : ℝ) :
    ∑' n : ℕ, ((n : ℝ) - Λ t) ^ 2 * poissonCountProb Λ n t = Λ t :=
  (hasSum_centered_sq_mul_poissonCountProb Λ t).tsum_eq

/-- Expectation of a Poisson-distributed natural-number count equals the rate `r`. -/
theorem integral_natCast_of_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Nacc : Ω → ℕ} {r : ℝ≥0} (hN : HasLaw Nacc (poissonMeasure r) P) :
    ∫ ω, (Nacc ω : ℝ) ∂P = r := by
  have hmap : ∫ ω, (Nat.cast : ℕ → ℝ) (Nacc ω) ∂P = ∫ n : ℕ, (n : ℝ) ∂(P.map Nacc) :=
    (integral_map hN.aemeasurable .of_discrete).symm
  rw [hN.map_eq, TauCeti.Probability.integral_natCast_poissonMeasure] at hmap; exact hmap

/-- Second raw moment of a Poisson-distributed natural-number count equals `r^2 + r`. -/
theorem integral_sq_natCast_of_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Nacc : Ω → ℕ} {r : ℝ≥0} (hN : HasLaw Nacc (poissonMeasure r) P) :
    ∫ ω, (Nacc ω : ℝ) ^ 2 ∂P = (r : ℝ) ^ 2 + r := by
  have h1 : ∫ ω, (Nacc ω : ℝ) ^ 2 ∂P = ∫ n : ℕ, (n : ℝ) ^ 2 ∂(P.map Nacc) :=
    (integral_map (f := fun n : ℕ ↦ (n : ℝ) ^ 2) hN.aemeasurable .of_discrete).symm
  have h2 : ∫ n : ℕ, (n : ℝ) ^ 2 ∂Po(r) = ∫ x : ℝ, x ^ 2 ∂Po(ℝ, r) :=
    (integral_map (f := fun x : ℝ ↦ x ^ 2) .of_discrete (by fun_prop)).symm
  rw [hN.map_eq] at h1
  exact h1.trans (h2.trans (TauCeti.Probability.integral_sq_map_cast_poissonMeasure r))

/-- Variance of a Poisson-distributed natural-number count equals the rate `r`. -/
theorem variance_natCast_of_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Nacc : Ω → ℕ} {r : ℝ≥0} (hN : HasLaw Nacc (poissonMeasure r) P) :
    Var[fun ω ↦ (Nacc ω : ℝ); P] = r := by
  rw [show (fun ω ↦ (Nacc ω : ℝ)) = (Nat.cast : ℕ → ℝ) ∘ Nacc from rfl,
    ← variance_map .of_discrete hN.aemeasurable, hN.map_eq,
    TauCeti.Probability.variance_natCast_poissonMeasure]

/-- Solution predicate for the first-moment ODE `m'(t) = λ_A(t) + λ_B(t)` on `[tk, tk + Hp]`
with `m(tk) = 0`. -/
def IsMeanMomentSolOn (lamA lamB : ℝ → ℝ) (tk Hp : ℝ) (m : ℝ → ℝ) : Prop :=
  m tk = 0 ∧ ∀ t ∈ Set.Icc tk (tk + Hp),
    HasDerivWithinAt m (lamA t + lamB t) (Set.Icc tk (tk + Hp)) t

/-- Definitional unfolding of `IsMeanMomentSolOn`. -/
theorem isMeanMomentSolOn_def (lamA lamB : ℝ → ℝ) (tk Hp : ℝ) (m : ℝ → ℝ) :
    IsMeanMomentSolOn lamA lamB tk Hp m ↔
      m tk = 0 ∧ ∀ t ∈ Set.Icc tk (tk + Hp),
        HasDerivWithinAt m (lamA t + lamB t) (Set.Icc tk (tk + Hp)) t := Iff.rfl

/-- Solution predicate for the second-moment ODE `s'(t) = (2 m(t) + 1) (λ_A(t) + λ_B(t))` on
`[tk, tk + Hp]` with `s(tk) = 0`. -/
def IsSecondMomentSolOn (lamA lamB m : ℝ → ℝ) (tk Hp : ℝ) (s : ℝ → ℝ) : Prop :=
  s tk = 0 ∧ ∀ t ∈ Set.Icc tk (tk + Hp),
    HasDerivWithinAt s ((2 * m t + 1) * (lamA t + lamB t)) (Set.Icc tk (tk + Hp)) t

/-- Definitional unfolding of `IsSecondMomentSolOn`. -/
theorem isSecondMomentSolOn_def (lamA lamB m : ℝ → ℝ) (tk Hp : ℝ) (s : ℝ → ℝ) :
    IsSecondMomentSolOn lamA lamB m tk Hp s ↔
      s tk = 0 ∧ ∀ t ∈ Set.Icc tk (tk + Hp),
        HasDerivWithinAt s ((2 * m t + 1) * (lamA t + lamB t)) (Set.Icc tk (tk + Hp)) t := Iff.rfl

/-- Uniqueness of the first-moment ODE solution on `[tk, tk + Hp]`. -/
theorem eq_integral_of_isMeanMomentSolOn {lamA lamB m : ℝ → ℝ} {tk Hp : ℝ} (hHp : 0 ≤ Hp)
    (hA : ContinuousOn lamA (Set.Icc tk (tk + Hp)))
    (hB : ContinuousOn lamB (Set.Icc tk (tk + Hp)))
    (hm : IsMeanMomentSolOn lamA lamB tk Hp m) {t : ℝ} (ht : t ∈ Set.Icc tk (tk + Hp)) :
    m t = ∫ τ in tk..t, (lamA τ + lamB τ) := by
  have hab : tk ≤ tk + Hp := le_add_of_nonneg_right hHp
  have hconst := eq_at_left_of_hasDerivWithinAt_zero_Icc hab (fun u hu ↦ by
    simpa [sub_self] using
      (hm.2 u hu).fun_sub (hasDerivWithinAt_intervalIntegral_Icc hab (hA.add hB) hu)) ht
  simpa [hm.1, intervalIntegral.integral_same, sub_eq_zero] using hconst

/-- Characterization of `IsMeanMomentSolOn` via the integral of `λ_A + λ_B`. -/
theorem isMeanMomentSolOn_iff_eq_integral {lamA lamB m : ℝ → ℝ} {tk Hp : ℝ} (hHp : 0 ≤ Hp)
    (hA : ContinuousOn lamA (Set.Icc tk (tk + Hp)))
    (hB : ContinuousOn lamB (Set.Icc tk (tk + Hp))) :
    IsMeanMomentSolOn lamA lamB tk Hp m ↔
      ∀ t ∈ Set.Icc tk (tk + Hp), m t = ∫ τ in tk..t, (lamA τ + lamB τ) := by
  have hab : tk ≤ tk + Hp := le_add_of_nonneg_right hHp
  refine ⟨fun hm t ht ↦ eq_integral_of_isMeanMomentSolOn hHp hA hB hm ht, fun heq ↦
    ⟨by rw [heq tk (Set.left_mem_Icc.mpr hab), intervalIntegral.integral_same], fun t ht ↦
      (hasDerivWithinAt_intervalIntegral_Icc hab (hA.add hB) ht).congr
        (fun u hu ↦ heq u hu) (heq t ht)⟩⟩

/-- Closed-form solution of the second-moment ODE: `s(t) = m(t)^2 + m(t)` on `[tk, tk + Hp]`. -/
theorem eq_sq_add_of_isSecondMomentSolOn {lamA lamB m s : ℝ → ℝ} {tk Hp : ℝ} (hHp : 0 ≤ Hp)
    (hm : IsMeanMomentSolOn lamA lamB tk Hp m)
    (hs : IsSecondMomentSolOn lamA lamB m tk Hp s) {t : ℝ} (ht : t ∈ Set.Icc tk (tk + Hp)) :
    s t = (m t) ^ 2 + m t := by
  have hconst := eq_at_left_of_hasDerivWithinAt_zero_Icc (le_add_of_nonneg_right hHp) (fun u hu ↦ by
    have hsq : HasDerivWithinAt (fun x ↦ (m x) ^ 2 + m x)
        ((2 * m u + 1) * (lamA u + lamB u)) (Set.Icc tk (tk + Hp)) u := by
      convert ((hm.2 u hu).fun_pow 2).fun_add (hm.2 u hu) using 1; ring
    simpa [sub_self] using (hs.2 u hu).fun_sub hsq) ht
  simpa [hs.1, hm.1, sub_eq_zero] using hconst

/-- Exact Poisson dispersion identity for the moment ODEs: `s(t) - m(t)^2 = m(t)`. -/
theorem secondMoment_sub_mean_sq_eq_mean {lamA lamB m s : ℝ → ℝ} {tk Hp : ℝ} (hHp : 0 ≤ Hp)
    (hm : IsMeanMomentSolOn lamA lamB tk Hp m)
    (hs : IsSecondMomentSolOn lamA lamB m tk Hp s) {t : ℝ} (ht : t ∈ Set.Icc tk (tk + Hp)) :
    s t - (m t) ^ 2 = m t := by
  rw [eq_sq_add_of_isSecondMomentSolOn hHp hm hs ht]; ring

/-- Nonnegativity of `s(t) - m(t)^2` when `0 ≤ λ_A + λ_B` on `[tk, tk + Hp]`. -/
theorem secondMoment_sub_mean_sq_nonneg {lamA lamB m s : ℝ → ℝ} {tk Hp : ℝ} (hHp : 0 ≤ Hp)
    (hA : ContinuousOn lamA (Set.Icc tk (tk + Hp)))
    (hB : ContinuousOn lamB (Set.Icc tk (tk + Hp)))
    (hnonneg : ∀ t ∈ Set.Icc tk (tk + Hp), 0 ≤ lamA t + lamB t)
    (hm : IsMeanMomentSolOn lamA lamB tk Hp m)
    (hs : IsSecondMomentSolOn lamA lamB m tk Hp s) {t : ℝ} (ht : t ∈ Set.Icc tk (tk + Hp)) :
    0 ≤ s t - (m t) ^ 2 := by
  rw [secondMoment_sub_mean_sq_eq_mean hHp hm hs ht,
    eq_integral_of_isMeanMomentSolOn hHp hA hB hm ht]
  exact intervalIntegral.integral_nonneg ht.1 fun τ hτ ↦ hnonneg τ ⟨hτ.1, hτ.2.trans ht.2⟩

/-- Full closed-form equivalence for the coupled moment ODE system `(m, s)`. -/
theorem isMeanAndSecondMomentSolOn_iff {lamA lamB m s : ℝ → ℝ} {tk Hp : ℝ} (hHp : 0 ≤ Hp)
    (hA : ContinuousOn lamA (Set.Icc tk (tk + Hp)))
    (hB : ContinuousOn lamB (Set.Icc tk (tk + Hp))) :
    (IsMeanMomentSolOn lamA lamB tk Hp m ∧ IsSecondMomentSolOn lamA lamB m tk Hp s) ↔
      ∀ t ∈ Set.Icc tk (tk + Hp),
        m t = (∫ τ in tk..t, (lamA τ + lamB τ)) ∧ s t = (m t) ^ 2 + m t := by
  refine ⟨fun ⟨hm, hs⟩ t ht ↦ ⟨eq_integral_of_isMeanMomentSolOn hHp hA hB hm ht,
      eq_sq_add_of_isSecondMomentSolOn hHp hm hs ht⟩, fun heq ↦ ?_⟩
  have hm := (isMeanMomentSolOn_iff_eq_integral hHp hA hB).mpr fun t ht ↦ (heq t ht).1
  refine ⟨hm, by rw [(heq tk (Set.left_mem_Icc.mpr (le_add_of_nonneg_right hHp))).2, hm.1]; ring,
    fun t ht ↦ ?_⟩
  have hd : HasDerivWithinAt (fun x ↦ (m x) ^ 2 + m x)
      ((2 * m t + 1) * (lamA t + lamB t)) (Set.Icc tk (tk + Hp)) t := by
    convert ((hm.2 t ht).fun_pow 2).fun_add (hm.2 t ht) using 1; ring
  exact hd.congr (fun u hu ↦ (heq u hu).2) (heq t ht).2

/-- Explicit FTC solution `m(t) = ∫_{tk}^{t} (λ_A(τ) + λ_B(τ)) dτ` of the first-moment ODE. -/
def meanMomentSol (lamA lamB : ℝ → ℝ) (tk t : ℝ) : ℝ := ∫ τ in tk..t, (lamA τ + lamB τ)

/-- Definitional unfolding of `meanMomentSol`. -/
theorem meanMomentSol_def (lamA lamB : ℝ → ℝ) (tk t : ℝ) :
    meanMomentSol lamA lamB tk t = ∫ τ in tk..t, (lamA τ + lamB τ) := (rfl)

/-- Pointwise evaluation of `meanMomentSol`. -/
@[simp, grind =]
theorem meanMomentSol_apply (lamA lamB : ℝ → ℝ) (tk t : ℝ) :
    meanMomentSol lamA lamB tk t = ∫ τ in tk..t, (lamA τ + lamB τ) := (rfl)

/-- Initial condition `meanMomentSol lamA lamB tk tk = 0`. -/
theorem meanMomentSol_self (lamA lamB : ℝ → ℝ) (tk : ℝ) :
    meanMomentSol lamA lamB tk tk = 0 := intervalIntegral.integral_same

/-- Explicit closed-form solution `s(t) = m(t)^2 + m(t)` of the second-moment ODE. -/
def secondMomentSol (lamA lamB : ℝ → ℝ) (tk t : ℝ) : ℝ :=
  (meanMomentSol lamA lamB tk t) ^ 2 + meanMomentSol lamA lamB tk t

/-- Definitional unfolding of `secondMomentSol`. -/
theorem secondMomentSol_def (lamA lamB : ℝ → ℝ) (tk t : ℝ) :
    secondMomentSol lamA lamB tk t =
      (meanMomentSol lamA lamB tk t) ^ 2 + meanMomentSol lamA lamB tk t := (rfl)

/-- Pointwise evaluation of `secondMomentSol`. -/
@[simp, grind =]
theorem secondMomentSol_apply (lamA lamB : ℝ → ℝ) (tk t : ℝ) :
    secondMomentSol lamA lamB tk t =
      (meanMomentSol lamA lamB tk t) ^ 2 + meanMomentSol lamA lamB tk t := (rfl)

/-- Initial condition `secondMomentSol lamA lamB tk tk = 0`. -/
theorem secondMomentSol_self (lamA lamB : ℝ → ℝ) (tk : ℝ) :
    secondMomentSol lamA lamB tk tk = 0 := by simp

/-- `meanMomentSol lamA lamB tk` solves `IsMeanMomentSolOn` for continuous `lamA`, `lamB`. -/
theorem isMeanMomentSolOn_meanMomentSol {lamA lamB : ℝ → ℝ} {tk Hp : ℝ} (hHp : 0 ≤ Hp)
    (hA : ContinuousOn lamA (Set.Icc tk (tk + Hp)))
    (hB : ContinuousOn lamB (Set.Icc tk (tk + Hp))) :
    IsMeanMomentSolOn lamA lamB tk Hp (meanMomentSol lamA lamB tk) :=
  (isMeanMomentSolOn_iff_eq_integral hHp hA hB).mpr fun _ _ ↦ rfl

/-- Existence of a first-moment ODE solution on `[tk, tk + Hp]` for continuous `lamA`, `lamB`. -/
theorem exists_isMeanMomentSolOn_of_continuousOn {lamA lamB : ℝ → ℝ} {tk Hp : ℝ}
    (hHp : 0 ≤ Hp) (hA : ContinuousOn lamA (Set.Icc tk (tk + Hp)))
    (hB : ContinuousOn lamB (Set.Icc tk (tk + Hp))) :
    ∃ m : ℝ → ℝ, IsMeanMomentSolOn lamA lamB tk Hp m :=
  ⟨meanMomentSol lamA lamB tk, isMeanMomentSolOn_meanMomentSol hHp hA hB⟩

/-- Existence and pointwise uniqueness of the first-moment ODE solution on `[tk, tk + Hp]`. -/
theorem existsUnique_isMeanMomentSolOn_of_continuousOn {lamA lamB : ℝ → ℝ} {tk Hp : ℝ}
    (hHp : 0 ≤ Hp) (hA : ContinuousOn lamA (Set.Icc tk (tk + Hp)))
    (hB : ContinuousOn lamB (Set.Icc tk (tk + Hp))) :
    ∃ m : ℝ → ℝ,
      IsMeanMomentSolOn lamA lamB tk Hp m ∧
      (∀ m' : ℝ → ℝ, IsMeanMomentSolOn lamA lamB tk Hp m' →
        ∀ t ∈ Set.Icc tk (tk + Hp), m' t = m t) :=
  ⟨meanMomentSol lamA lamB tk, isMeanMomentSolOn_meanMomentSol hHp hA hB,
    fun _ hm' _ ht ↦ eq_integral_of_isMeanMomentSolOn hHp hA hB hm' ht⟩

/-- `secondMomentSol lamA lamB tk` solves `IsSecondMomentSolOn` relative to `meanMomentSol`. -/
theorem isSecondMomentSolOn_secondMomentSol {lamA lamB : ℝ → ℝ} {tk Hp : ℝ} (hHp : 0 ≤ Hp)
    (hA : ContinuousOn lamA (Set.Icc tk (tk + Hp)))
    (hB : ContinuousOn lamB (Set.Icc tk (tk + Hp))) :
    IsSecondMomentSolOn lamA lamB (meanMomentSol lamA lamB tk) tk Hp
      (secondMomentSol lamA lamB tk) :=
  ((isMeanAndSecondMomentSolOn_iff hHp hA hB).mpr fun _ _ ↦ ⟨rfl, rfl⟩).2

/-- Existence of a second-moment ODE solution on `[tk, tk + Hp]` for continuous `lamA`, `lamB`. -/
theorem exists_isSecondMomentSolOn_of_continuousOn {lamA lamB : ℝ → ℝ} {tk Hp : ℝ}
    (hHp : 0 ≤ Hp) (hA : ContinuousOn lamA (Set.Icc tk (tk + Hp)))
    (hB : ContinuousOn lamB (Set.Icc tk (tk + Hp))) :
    ∃ s : ℝ → ℝ, IsSecondMomentSolOn lamA lamB (meanMomentSol lamA lamB tk) tk Hp s :=
  ⟨secondMomentSol lamA lamB tk, isSecondMomentSolOn_secondMomentSol hHp hA hB⟩

/-- Existence and pointwise uniqueness of the second-moment ODE solution given any mean
solution `m` on `[tk, tk + Hp]`. -/
theorem existsUnique_isSecondMomentSolOn_of_isMeanMomentSolOn {lamA lamB m : ℝ → ℝ} {tk Hp : ℝ}
    (hHp : 0 ≤ Hp) (hm : IsMeanMomentSolOn lamA lamB tk Hp m) :
    ∃ s : ℝ → ℝ,
      IsSecondMomentSolOn lamA lamB m tk Hp s ∧
      (∀ s' : ℝ → ℝ, IsSecondMomentSolOn lamA lamB m tk Hp s' →
        ∀ t ∈ Set.Icc tk (tk + Hp), s' t = s t) := by
  refine ⟨fun t ↦ (m t) ^ 2 + m t, ⟨by simp [hm.1], fun t ht ↦ ?_⟩,
    fun _ hs' _ ht ↦ eq_sq_add_of_isSecondMomentSolOn hHp hm hs' ht⟩
  convert ((hm.2 t ht).fun_pow 2).fun_add (hm.2 t ht) using 1; ring

/-- Existence and pointwise uniqueness of the coupled moment ODE solution `(m, s)` on
`[tk, tk + Hp]` for continuous intensities `lamA`, `lamB`. -/
theorem existsUnique_isMeanAndSecondMomentSolOn_of_continuousOn {lamA lamB : ℝ → ℝ} {tk Hp : ℝ}
    (hHp : 0 ≤ Hp) (hA : ContinuousOn lamA (Set.Icc tk (tk + Hp)))
    (hB : ContinuousOn lamB (Set.Icc tk (tk + Hp))) :
    ∃ m s : ℝ → ℝ,
      (IsMeanMomentSolOn lamA lamB tk Hp m ∧
        IsSecondMomentSolOn lamA lamB m tk Hp s) ∧
      (∀ m' s' : ℝ → ℝ,
        IsMeanMomentSolOn lamA lamB tk Hp m' →
        IsSecondMomentSolOn lamA lamB m' tk Hp s' →
        ∀ t ∈ Set.Icc tk (tk + Hp), m' t = m t ∧ s' t = s t) :=
  ⟨meanMomentSol lamA lamB tk, secondMomentSol lamA lamB tk,
    ⟨isMeanMomentSolOn_meanMomentSol hHp hA hB, isSecondMomentSolOn_secondMomentSol hHp hA hB⟩,
    fun _ _ hm' hs' _ ht ↦ ⟨eq_integral_of_isMeanMomentSolOn hHp hA hB hm' ht, by
      simp [eq_sq_add_of_isSecondMomentSolOn hHp hm' hs' ht,
        eq_integral_of_isMeanMomentSolOn hHp hA hB hm' ht]⟩⟩

/-- Simplification of `deterministicMPCCost` along the moment ODE solutions. -/
theorem deterministicMPCCost_eq_poisson_form {cT cS θ tk Hp : ℝ} (hHp : 0 ≤ Hp)
    {NA NB lamA lamB : ℝ → ℝ}
    (hA : ContinuousOn lamA (Set.Icc tk (tk + Hp)))
    (hB : ContinuousOn lamB (Set.Icc tk (tk + Hp))) :
    deterministicMPCCost cT cS θ tk Hp NA NB
      (meanMomentSol lamA lamB tk) (secondMomentSol lamA lamB tk) =
      (∫ t in tk..(tk + Hp), cT * (NA t + NB t)) +
        (cS + θ) * meanMomentSol lamA lamB tk (tk + Hp) := by
  rw [deterministicMPCCost_apply, secondMoment_sub_mean_sq_eq_mean hHp
    (isMeanMomentSolOn_meanMomentSol hHp hA hB) (isSecondMomentSolOn_secondMomentSol hHp hA hB)
    (Set.right_mem_Icc.mpr (le_add_of_nonneg_right hHp))]; ring

/-- Equivalence between the stochastic inhomogeneous-Poisson MPC objective and the deterministic
moment-ODE MPC objective, up to the control-independent baseline offset `cS * Nacc_tk`. -/
theorem stochasticMPCCost_eq_deterministicMPCCost_add {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {cT cS θ tk Hp Nacc_tk : ℝ} (hHp : 0 ≤ Hp)
    {NA NB : Ω → ℝ → ℝ} {NA_det NB_det lamA lamB : ℝ → ℝ}
    (hNA_ae : ∀ᵐ ω ∂P, ∀ t, NA ω t = NA_det t)
    (hNB_ae : ∀ᵐ ω ∂P, ∀ t, NB ω t = NB_det t)
    {Nacc_inc : Ω → ℕ}
    (hA : ContinuousOn lamA (Set.Icc tk (tk + Hp)))
    (hB : ContinuousOn lamB (Set.Icc tk (tk + Hp)))
    (hm_nn : 0 ≤ meanMomentSol lamA lamB tk (tk + Hp))
    (hNacc : HasLaw Nacc_inc (poissonMeasure ⟨meanMomentSol lamA lamB tk (tk + Hp), hm_nn⟩) P) :
    stochasticMPCCost P cT cS θ tk Hp NA NB (fun ω ↦ Nacc_tk + (Nacc_inc ω : ℝ)) =
      deterministicMPCCost cT cS θ tk Hp NA_det NB_det
        (meanMomentSol lamA lamB tk) (secondMomentSol lamA lamB tk) + cS * Nacc_tk := by
  have hint_inc : Integrable (fun ω ↦ (Nacc_inc ω : ℝ)) P := by
    rw [show (fun ω ↦ (Nacc_inc ω : ℝ)) = (Nat.cast : ℕ → ℝ) ∘ Nacc_inc from rfl,
      ← integrable_map_measure .of_discrete hNacc.aemeasurable, hNacc.map_eq]
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure
      ⟨meanMomentSol lamA lamB tk (tk + Hp), hm_nn⟩ (p := 1) zero_le_one
  have hae : (fun ω ↦ ∫ t in tk..(tk + Hp), cT * runningDelayProxy (NA ω t) (NB ω t)) =ᵐ[P]
      fun _ ↦ ∫ t in tk..(tk + Hp), cT * runningDelayProxy (NA_det t) (NB_det t) := by
    filter_upwards [hNA_ae, hNB_ae] with ω hAω hBω; simp [hAω, hBω]
  rw [stochasticMPCCost_shift_const P cT cS θ tk Hp NA NB _ hint_inc Nacc_tk,
    stochasticMPCCost_def, integral_congr_ae hae, integral_const, probReal_univ, one_smul,
    integral_natCast_of_hasLaw_poissonMeasure hNacc,
    variance_natCast_of_hasLaw_poissonMeasure hNacc, deterministicMPCCost_def,
    secondMoment_sub_mean_sq_eq_mean hHp (isMeanMomentSolOn_meanMomentSol hHp hA hB)
      (isSecondMomentSolOn_secondMomentSol hHp hA hB)
      (Set.right_mem_Icc.mpr (le_add_of_nonneg_right hHp))]; rfl

/-- Exact equality `stochasticMPCCost = deterministicMPCCost` when the baseline accident count at
`t_k` is zero. -/
theorem stochasticMPCCost_eq_deterministicMPCCost_of_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {cT cS θ tk Hp : ℝ} (hHp : 0 ≤ Hp)
    {NA NB : Ω → ℝ → ℝ} {NA_det NB_det lamA lamB : ℝ → ℝ}
    (hNA_ae : ∀ᵐ ω ∂P, ∀ t, NA ω t = NA_det t)
    (hNB_ae : ∀ᵐ ω ∂P, ∀ t, NB ω t = NB_det t)
    {Nacc_inc : Ω → ℕ}
    (hA : ContinuousOn lamA (Set.Icc tk (tk + Hp)))
    (hB : ContinuousOn lamB (Set.Icc tk (tk + Hp)))
    (hm_nn : 0 ≤ meanMomentSol lamA lamB tk (tk + Hp))
    (hNacc : HasLaw Nacc_inc (poissonMeasure ⟨meanMomentSol lamA lamB tk (tk + Hp), hm_nn⟩) P) :
    stochasticMPCCost P cT cS θ tk Hp NA NB (fun ω ↦ (Nacc_inc ω : ℝ)) =
      deterministicMPCCost cT cS θ tk Hp NA_det NB_det
        (meanMomentSol lamA lamB tk) (secondMomentSol lamA lamB tk) := by
  simpa using stochasticMPCCost_eq_deterministicMPCCost_add P hHp (Nacc_tk := 0)
    hNA_ae hNB_ae hA hB hm_nn hNacc

/-- Exact expectation-covariance identity for the counting-process second-moment derivative:
`E[(2X + 1) Y] = (2 E[X] + 1) E[Y] + 2 Cov(X, Y)`. -/
theorem integral_two_mul_add_one_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    ∫ ω, (2 * X ω + 1) * Y ω ∂P =
      (2 * (∫ ω, X ω ∂P) + 1) * (∫ ω, Y ω ∂P) + 2 * cov[X, Y; P] := by
  have hXY : Integrable (fun ω ↦ X ω * Y ω) P := hX.integrable_mul hY
  rw [show (fun ω ↦ (2 * X ω + 1) * Y ω) = fun ω ↦ 2 * (X ω * Y ω) + Y ω from by ext ω; ring,
    integral_add (hXY.const_mul 2) (hY.integrable one_le_two), integral_const_mul,
    covariance_eq_sub hX hY, show ∫ ω, (X * Y) ω ∂P = ∫ ω, X ω * Y ω ∂P from rfl]; ring

/-- The product factorization `E[(2X + 1) Y] = (2 E[X] + 1) E[Y]` holds iff `Cov(X, Y) = 0`. -/
theorem integral_two_mul_add_one_mul_eq_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    ∫ ω, (2 * X ω + 1) * Y ω ∂P = (2 * (∫ ω, X ω ∂P) + 1) * (∫ ω, Y ω ∂P) ↔
      cov[X, Y; P] = 0 := by
  rw [integral_two_mul_add_one_mul hX hY]
  exact ⟨fun h ↦ by linarith, fun h ↦ by rw [h]; ring⟩

/-- Explicit finite-probability self-exciting Hawkes witness (`β > 0`) where past accident count
`X` and conditional intensity `Y = lam0 + β * X` have strictly positive covariance `β / 4`, so the
factorization `E[(2X + 1) Y] = (2 E[X] + 1) E[Y]` fails. -/
theorem exists_positive_selfExcitation_covariance_ne {lam0 β : ℝ} (hβ : 0 < β) :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (X Y : Bool → ℝ),
      MemLp X 2 P ∧ MemLp Y 2 P ∧
      (∀ b, Y b = lam0 + β * X b) ∧
      0 < cov[X, Y; P] ∧
      ∫ b, (2 * X b + 1) * Y b ∂P ≠ (2 * (∫ b, X b ∂P) + 1) * (∫ b, Y b ∂P) := by
  let P : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hP : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩
  let X : Bool → ℝ := fun b ↦ if b then 1 else 0
  let Y : Bool → ℝ := fun b ↦ lam0 + β * X b
  have hX : MemLp X 2 P :=
    MemLp.of_bound .of_discrete 1 (ae_of_all P fun b ↦ by cases b <;> simp [X])
  have hY : MemLp Y 2 P := MemLp.of_bound .of_discrete (|lam0| + |β|)
    (ae_of_all P fun b ↦ by cases b <;> simp [Y, X, abs_add_le])
  have hEX : ∫ b, X b ∂P = 1 / 2 := by
    rw [integral_fintype (hX.integrable one_le_two), Fintype.sum_bool]
    simp [P, X, measureReal_def, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  have hEY : ∫ b, Y b ∂P = lam0 + β * (1 / 2) := by
    rw [show Y = fun b ↦ lam0 + β * X b from rfl,
      integral_add (integrable_const lam0) ((hX.integrable one_le_two).const_mul β),
      integral_const, probReal_univ, one_smul, integral_const_mul, hEX]
  have hEXY : ∫ b, X b * Y b ∂P = (lam0 + β) * (1 / 2) := by
    rw [show (fun b ↦ X b * Y b) = fun b ↦ (lam0 + β) * X b from by
      ext b; cases b <;> simp [Y, X], integral_const_mul, hEX]
  have hcov : cov[X, Y; P] = β / 4 := by
    rw [covariance_eq_sub hX hY, show ∫ b, (X * Y) b ∂P = ∫ b, X b * Y b ∂P from rfl,
      hEXY, hEY, hEX]; ring
  have hcov_pos : 0 < cov[X, Y; P] := by rw [hcov]; positivity
  exact ⟨P, hP, X, Y, hX, hY, fun _ ↦ rfl, hcov_pos,
    fun h ↦ hcov_pos.ne' ((integral_two_mul_add_one_mul_eq_iff hX hY).mp h)⟩

end Papers.arxiv_2508_06790
