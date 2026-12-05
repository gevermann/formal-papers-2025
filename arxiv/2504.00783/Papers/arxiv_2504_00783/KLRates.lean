module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, Lucian Toma, and Ion Necoara,
"Modified projected Gauss-Newton method for constrained nonlinear least-squares: application to
power flow analysis", arXiv:2504.00783 (v1), https://arxiv.org/abs/2504.00783 (DOI:
10.23919/ECC57647.2023.10178179). Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import PaperLib.Optimization.FirstOrder.DiscreteKLRate
public import Papers.arxiv_2504_00783.PowerFlow

import PaperLib.Optimization.FirstOrder.DescentRecurrence
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Kurdyka–Łojasiewicz Convergence Rates for Modified Projected Gauss–Newton Methods

Subsequential limit-point geometry $\Omega(x_0)$, discrete Kurdyka–Łojasiewicz (`KL`) functional-gap
recurrences, linear ($q \ge 2$) and $O(k^{-q/(2 - q)})$ sublinear ($q < 2$) objective convergence
rates for the Modified Projected Gauss–Newton (`MPG-N`) method without Jacobian nondegeneracy,
specialization to $N$-bus alternating-current (`AC`) power flow analysis, an unbounded-trajectory
counterexample when $\Omega(x_0) = \emptyset$, and $2$-dimensional compact-box witnesses with
everywhere-singular Jacobians for both rate regimes in `arXiv:2504.00783v1`.

## Main declarations

- **Limit-point geometry $\Omega(x_0)$**: `Papers.arxiv_2504_00783.mpgnLimitSet`,
  `Papers.arxiv_2504_00783.mem_mpgnLimitSet_iff_mapClusterPt`,
  `Papers.arxiv_2504_00783.isClosed_mpgnLimitSet`,
  `Papers.arxiv_2504_00783.nonempty_mpgnLimitSet_of_isCompact`,
  `Papers.arxiv_2504_00783.nonempty_mpgnLimitSet_of_isBounded`,
  `Papers.arxiv_2504_00783.isCompact_mpgnLimitSet_of_isBounded`,
  `Papers.arxiv_2504_00783.tendsto_infDist_mpgnLimitSet_of_isBounded`,
  `Papers.arxiv_2504_00783.isBounded_range_iff_nonempty_isCompact_mpgnLimitSet`,
  `Papers.arxiv_2504_00783.mpgnLimitSet_subset_C`,
  `Papers.arxiv_2504_00783.zero_mem_hilbertLimitingSubdiff_of_mem_mpgnLimitSet`,
  `Papers.arxiv_2504_00783.constrainedLSObjective_eq_of_mem_mpgnLimitSet`,
  `Papers.arxiv_2504_00783.eventually_exists_mem_mpgnLimitSet_norm_proxMu_sub_le`,
  `Papers.arxiv_2504_00783.eventually_exists_mem_mpgnLimitSet_norm_proxMu_sub_le_of_isCompact`.
- **Scalar KL gap recurrences**: `Papers.arxiv_2504_00783.tendsto_zero_of_kl_gap_recurrence`,
  `Papers.arxiv_2504_00783.convergesQLinearlyTo_of_kl_gap_recurrence_ge_two`,
  `Papers.arxiv_2504_00783.sublinear_bound_of_kl_gap_recurrence_lt_two`,
  `Papers.arxiv_2504_00783.isBigO_of_kl_gap_recurrence_lt_two`.
- **MPG-N KL convergence rates and AC power flow specialization**:
  `Papers.arxiv_2504_00783.tendsto_toReal_constrainedLSObjective_of_hasKLPropertyOn`,
  `Papers.arxiv_2504_00783.mpgn_kl_gap_recurrence_of_isBounded`,
  `Papers.arxiv_2504_00783.mpgn_kl_gap_recurrence_of_isCompact`,
  `Papers.arxiv_2504_00783.mpgn_kl_convergence_rates_of_isBounded`,
  `Papers.arxiv_2504_00783.mpgn_kl_convergence_rates_of_nonempty_limitSet`,
  `Papers.arxiv_2504_00783.mpgn_kl_convergence_rates_of_isCompact`,
  `Papers.arxiv_2504_00783.powerFlow_mpgn_kl_convergence_rates`.
- **Counterexample and singular-Jacobian witnesses**:
  `Papers.arxiv_2504_00783.erratum_thm2_unbounded_counterexample`,
  `Papers.arxiv_2504_00783.exists_two_dim_singular_kl_linear_convergence`,
  `Papers.arxiv_2504_00783.exists_two_dim_singular_kl_sublinear_convergence`.

## Source correspondence

Anchored to `arXiv:2504.00783v1` (`main.tex`): Section II (`\label{def:kl}`, `\label{eq:kl}`,
lines 175–186), Section III-A (`\label{eq:desc_fct}`, `\label{th:2}`, lines 292–386), Section III-B
(`\label{Thm:kl}`, lines 395–430), and Section IV (`\label{sec:PFA_SIM}`, `\label{eq:opt_pr_f}`,
lines 432–478).
-/

@[expose] public section
open Filter Set Topology VariationalAnalysis Optimization
open scoped ENNReal NNReal InnerProductSpace Asymptotics
namespace Papers.arxiv_2504_00783

/-! ### 1. Subsequential Limit-Point Set $\Omega(x_0)$ (`mpgnLimitSet`) -/

section LimitSetTopology
/-- Subsequential limit-point set $\Omega(x_0)$ of `x : ℕ → E` along strictly increasing `φ`. -/
def mpgnLimitSet {E : Type*} [TopologicalSpace E] (x : ℕ → E) : Set E :=
  {xBar : E | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun t ↦ x (φ t)) atTop (𝓝 xBar)}
theorem mpgnLimitSet_def {E : Type*} [TopologicalSpace E] (x : ℕ → E) : mpgnLimitSet x =
    {xBar : E | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun t ↦ x (φ t)) atTop (𝓝 xBar)} := rfl
@[simp, grind =] theorem mem_mpgnLimitSet_iff {E : Type*} [TopologicalSpace E] {x : ℕ → E}
    {xBar : E} : xBar ∈ mpgnLimitSet x ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun t ↦ x (φ t)) atTop (𝓝 xBar) := Iff.rfl
/-- In a first-countable topological space, `xBar ∈ mpgnLimitSet x ↔ MapClusterPt xBar atTop x`. -/
theorem mem_mpgnLimitSet_iff_mapClusterPt {E : Type*} [TopologicalSpace E]
    [FirstCountableTopology E] {x : ℕ → E} {xBar : E} :
    xBar ∈ mpgnLimitSet x ↔ MapClusterPt xBar atTop x :=
  ⟨fun ⟨_, hφ, hlim⟩ ↦ hlim.mapClusterPt.of_comp hφ.tendsto_atTop, fun hcl ↦ hcl.tendsto_subseq⟩
/-- In a metric space, `mpgnLimitSet x` is closed. -/
theorem isClosed_mpgnLimitSet {E : Type*} [MetricSpace E] (x : ℕ → E) :
    IsClosed (mpgnLimitSet x) := by
  rw [← closure_subset_iff_isClosed]; intro y hy; rw [Metric.mem_closure_iff] at hy
  refine mem_mpgnLimitSet_iff_mapClusterPt.2 (mapClusterPt_iff_frequently.2 fun U hU ↦ ?_)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU; obtain ⟨z, hz, hyz⟩ := hy (ε / 2) (half_pos hε)
  refine ((mem_mpgnLimitSet_iff_mapClusterPt.1 hz).frequently
    (Metric.ball_mem_nhds z (half_pos hε))).mono fun k hk ↦ hball (Metric.mem_ball.2 ?_)
  have htri := dist_triangle (x k) z y; rw [dist_comm y z] at hyz; linarith [Metric.mem_ball.1 hk]
/-- **Compact-container cluster geometry**: if `∀ k, x k ∈ K` with `IsCompact K`, then
`mpgnLimitSet x` is nonempty, contained in `K`, and compact, and `infDist (x k) (mpgnLimitSet x)`
tends to `0`. -/
theorem nonempty_mpgnLimitSet_of_isCompact {E : Type*} [MetricSpace E] {K : Set E} {x : ℕ → E}
    (hK : IsCompact K) (hx : ∀ k, x k ∈ K) :
    (mpgnLimitSet x).Nonempty ∧ mpgnLimitSet x ⊆ K ∧ IsCompact (mpgnLimitSet x) ∧
      Tendsto (fun k ↦ Metric.infDist (x k) (mpgnLimitSet x)) atTop (𝓝 0) := by
  obtain ⟨xBar, _, φ, hφ, hlim⟩ := hK.tendsto_subseq hx
  have hsub : mpgnLimitSet x ⊆ K := fun z ⟨ψ, _, hψ_lim⟩ ↦
    hK.isClosed.mem_of_tendsto hψ_lim (Eventually.of_forall fun t ↦ hx (ψ t))
  refine ⟨⟨xBar, φ, hφ, hlim⟩, hsub, hK.of_isClosed_subset (isClosed_mpgnLimitSet x) hsub,
    Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  by_contra hnot; rw [not_exists] at hnot
  have hfreq : ∃ᶠ k in atTop, x k ∈ K ∩ {y | ε ≤ Metric.infDist y (mpgnLimitSet x)} :=
    Filter.frequently_atTop.2 fun N ↦ by
      have hN := hnot N; push Not at hN; obtain ⟨k, hkN, hk_ge⟩ := hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hk_ge
      exact ⟨k, hkN, hx k, hk_ge⟩
  have hclosed_bad : IsClosed {y : E | ε ≤ Metric.infDist y (mpgnLimitSet x)} :=
    isClosed_le continuous_const (Metric.continuous_infDist_pt (mpgnLimitSet x))
  obtain ⟨z, ⟨_, hz_ge⟩, hz_cl⟩ :=
    (hK.inter_right hclosed_bad).exists_mapClusterPt_of_frequently hfreq
  change ε ≤ Metric.infDist z (mpgnLimitSet x) at hz_ge
  linarith [(Metric.infDist_le_dist_of_mem (mem_mpgnLimitSet_iff_mapClusterPt.2 hz_cl)).trans_eq
    (dist_self z)]
end LimitSetTopology

section LimitSetProperSpace
variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E] {x : ℕ → E}
/-- On a proper normed space, every bounded sequence has a nonempty subsequential limit set. -/
theorem nonempty_mpgnLimitSet_of_isBounded (hbdd : Bornology.IsBounded (Set.range x)) :
    (mpgnLimitSet x).Nonempty :=
  (nonempty_mpgnLimitSet_of_isCompact hbdd.isCompact_closure fun k ↦
    subset_closure (mem_range_self k)).1
/-- On a proper normed space, the subsequential limit set of a bounded sequence is compact. -/
theorem isCompact_mpgnLimitSet_of_isBounded (hbdd : Bornology.IsBounded (Set.range x)) :
    IsCompact (mpgnLimitSet x) :=
  (nonempty_mpgnLimitSet_of_isCompact hbdd.isCompact_closure fun k ↦
    subset_closure (mem_range_self k)).2.2.1
/-- On a proper normed space, a bounded sequence satisfies `infDist (x k) (mpgnLimitSet x) → 0`. -/
theorem tendsto_infDist_mpgnLimitSet_of_isBounded (hbdd : Bornology.IsBounded (Set.range x)) :
    Tendsto (fun k ↦ Metric.infDist (x k) (mpgnLimitSet x)) atTop (𝓝 0) :=
  (nonempty_mpgnLimitSet_of_isCompact hbdd.isCompact_closure fun k ↦
    subset_closure (mem_range_self k)).2.2.2
/-- **Ostrowski boundedness equivalence on proper normed spaces**: under `‖x (k + 1) - x k‖ → 0`,
`Bornology.IsBounded (Set.range x) ↔ (mpgnLimitSet x).Nonempty ∧ IsCompact (mpgnLimitSet x)`. -/
theorem isBounded_range_iff_nonempty_isCompact_mpgnLimitSet
    (hstep : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0)) :
    Bornology.IsBounded (Set.range x) ↔ (mpgnLimitSet x).Nonempty ∧ IsCompact (mpgnLimitSet x) := by
  refine ⟨fun hbdd ↦ ⟨nonempty_mpgnLimitSet_of_isBounded hbdd,
    isCompact_mpgnLimitSet_of_isBounded hbdd⟩, fun ⟨hne, hcomp⟩ ↦ ?_⟩
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).1 hcomp.isBounded
  set R : ℝ := max R₀ 0
  have hΩ_sub := hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  let K : Set E := Metric.closedBall (0 : E) (R + 2) \ Metric.ball (0 : E) (R + 1)
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : E) (R + 2)).inter_right Metric.isOpen_ball.isClosed_compl
  have hnotK : ∀ᶠ k in atTop, x k ∉ K := by
    by_contra hnot
    obtain ⟨z, hzK, hz_cl⟩ := hK_comp.exists_mapClusterPt_of_frequently
      ((Filter.not_eventually.1 hnot).mono fun _ hk ↦ not_not.1 hk)
    have hzR := Metric.mem_closedBall.1 (hΩ_sub (mem_mpgnLimitSet_iff_mapClusterPt.2 hz_cl))
    exact hzK.2 (Metric.mem_ball.2 (hzR.trans_lt (by linarith)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hnotK.and (hstep (Iio_mem_nhds zero_lt_one)))
  obtain ⟨xBar, φ, hφ, hlim⟩ := hne
  have hxBar_lt : dist xBar (0 : E) < R + 1 :=
    (Metric.mem_closedBall.1 (hΩ_sub ⟨φ, hφ, hlim⟩)).trans_lt (by linarith)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hlim (Metric.ball_mem_nhds xBar (sub_pos.2 hxBar_lt)))
  set k₀ : ℕ := φ (max N N₁); have hk₀N : N ≤ k₀ := (le_max_left N N₁).trans (hφ.id_le (max N N₁))
  have hk₀_ball : ‖x k₀‖ < R + 1 := by
    have hd : dist (x k₀) xBar < R + 1 - dist xBar 0 := hN₁ (max N N₁) (le_max_right N N₁)
    have htri := dist_triangle (x k₀) xBar 0; rw [dist_zero_right] at htri; linarith
  have htrap (m : ℕ) : ‖x (k₀ + m)‖ < R + 1 := by
    induction m with
    | zero => simpa using hk₀_ball
    | succ m ih =>
      have hstep_m : ‖x (k₀ + m + 1) - x (k₀ + m)‖ < 1 := (hN (k₀ + m) (by omega)).2
      have hnotK_m : x (k₀ + m + 1) ∉ K := (hN (k₀ + m + 1) (by omega)).1
      have htri := norm_add_le (x (k₀ + m + 1) - x (k₀ + m)) (x (k₀ + m))
      rw [sub_add_cancel] at htri
      have hcb : x (k₀ + m + 1) ∈ Metric.closedBall (0 : E) (R + 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      simpa [Metric.mem_ball, dist_zero_right, Nat.add_assoc] using
        (by_contra fun hnb ↦ hnotK_m ⟨hcb, hnb⟩ : x (k₀ + m + 1) ∈ Metric.ball (0 : E) (R + 1))
  have hsub_range : Set.range x ⊆ (x '' (Finset.range k₀ : Set ℕ)) ∪ Metric.ball (0 : E) (R + 1) :=
    by
      rintro _ ⟨k, rfl⟩; rcases lt_or_ge k k₀ with hlt | hge
      · exact Or.inl ⟨k, Finset.mem_coe.2 (Finset.mem_range.2 hlt), rfl⟩
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge
        exact Or.inr (by simpa [Metric.mem_ball, dist_zero_right] using htrap m)
  exact (((Finset.finite_toSet (Finset.range k₀)).image x).isBounded.union
    Metric.isBounded_ball).subset hsub_range
end LimitSetProperSpace

section MPGNLimitSetHilbert
variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : E → W} {C : Set E} {L_F L₀ δ : ℝ} {x : ℕ → E} {M : ℕ → ℝ}
/-- Every `z ∈ mpgnLimitSet x` along an `MPG-N` trajectory lies in `C` and satisfies
`0 ∈ hilbertLimitingSubdiff (constrainedLSObjective F C) z`. -/
theorem zero_mem_hilbertLimitingSubdiff_of_mem_mpgnLimitSet
    (hass : SatisfiesMPGNAssumption L_F F C) (hseq : IsMPGNSequence F C L_F L₀ δ x M) :
    ∀ z ∈ mpgnLimitSet x, z ∈ C ∧ (0 : E) ∈ hilbertLimitingSubdiff (constrainedLSObjective F C) z :=
  fun _ ⟨_, hφ, hlim⟩ ↦ zero_mem_hilbertLimitingSubdiff_of_tendsto_subseq hass hseq hφ hlim
/-- Every subsequential limit point of an `MPG-N` trajectory belongs to `C`. -/
theorem mpgnLimitSet_subset_C (hass : SatisfiesMPGNAssumption L_F F C)
    (hseq : IsMPGNSequence F C L_F L₀ δ x M) : mpgnLimitSet x ⊆ C :=
  fun z hz ↦ (zero_mem_hilbertLimitingSubdiff_of_mem_mpgnLimitSet hass hseq z hz).1
/-- **Constant objective value across `mpgnLimitSet x`**: at every `z ∈ mpgnLimitSet x`, both
`‖F z‖` and `constrainedLSObjective F C z` equal `⨅ k, ‖F (x k)‖`. -/
theorem constrainedLSObjective_eq_of_mem_mpgnLimitSet (hass : SatisfiesMPGNAssumption L_F F C)
    (hseq : IsMPGNSequence F C L_F L₀ δ x M) : ∀ z ∈ mpgnLimitSet x, ‖F z‖ = (⨅ k, ‖F (x k)‖) ∧
      constrainedLSObjective F C z = (((⨅ k, ‖F (x k)‖) : ℝ) : EReal) := by
  have hlim_all := tendsto_atTop_ciInf (antitone_norm_mpgn hass hseq)
    ⟨0, forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
  have hcont : Continuous (fun y : E ↦ ‖F y‖) :=
    continuous_norm.comp hass.lipschitzJacobian.differentiable.continuous
  intro z hz; obtain ⟨φ, hφ, hφ_lim⟩ := mem_mpgnLimitSet_iff.1 hz
  have heq : ‖F z‖ = ⨅ k, ‖F (x k)‖ :=
    tendsto_nhds_unique ((hcont.tendsto z).comp hφ_lim) (hlim_all.comp hφ.tendsto_atTop)
  exact ⟨heq, by rw [constrainedLSObjective_of_mem (mpgnLimitSet_subset_C hass hseq hz), heq]⟩
private lemma eventually_exists_mem_mpgnLimitSet_norm_proxMu_sub_le_aux {μ δ_kl : ℝ}
    (hass : SatisfiesMPGNAssumption L_F F C) (hseq : IsMPGNSequence F C L_F L₀ δ x M)
    (hne : (mpgnLimitSet x).Nonempty) (hcomp : IsCompact (mpgnLimitSet x))
    (hinf : Tendsto (fun k ↦ Metric.infDist (x k) (mpgnLimitSet x)) atTop (𝓝 0))
    (hμ : 3 * L_F < μ) (hδ_kl : 0 < δ_kl) : ∀ᶠ k in atTop,
      ∃ z ∈ mpgnLimitSet x, ‖proxMu μ (constrainedLSObjective F C) (x k) - z‖ ≤ δ_kl := by
  set y : ℕ → E := fun k ↦ proxMu μ (constrainedLSObjective F C) (x k)
  have hprox_sq : Tendsto (fun k ↦ ‖y k - x k‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (norm_proxMu_sub_mpgn_sq_le hass hseq hμ)
      (by simpa using (tendsto_norm_sub_sq_mpgn hass hseq).const_mul (μ / (μ - 3 * L_F)))
  have hprox_norm : Tendsto (fun k ↦ ‖y k - x k‖) atTop (𝓝 0) :=
    (Real.sqrt_zero ▸ ((Real.continuous_sqrt.tendsto 0).comp hprox_sq)).congr
      fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  have hsum_lim : Tendsto (fun k ↦ Metric.infDist (x k) (mpgnLimitSet x) + ‖y k - x k‖)
      atTop (𝓝 0) := by simpa using hinf.add hprox_norm
  filter_upwards [hsum_lim (Iic_mem_nhds hδ_kl)] with k hk
  exact (exists_mem_norm_sub_le_iff_infDist_le hcomp hne (y k)).2
    (Metric.infDist_le_infDist_add_dist.trans (by rw [dist_eq_norm]; exact hk))
/-- On compact `C` (in any complete real Hilbert space `E`), for `3 * L_F < μ` and `0 < δ_kl`,
`proxMu μ (constrainedLSObjective F C) (x k)` eventually lies within `δ_kl` of `mpgnLimitSet x`. -/
theorem eventually_exists_mem_mpgnLimitSet_norm_proxMu_sub_le_of_isCompact {μ δ_kl : ℝ}
    (hass : SatisfiesMPGNAssumption L_F F C) (hseq : IsMPGNSequence F C L_F L₀ δ x M)
    (hK : IsCompact C) (hμ : 3 * L_F < μ) (hδ_kl : 0 < δ_kl) : ∀ᶠ k in atTop,
      ∃ z ∈ mpgnLimitSet x, ‖proxMu μ (constrainedLSObjective F C) (x k) - z‖ ≤ δ_kl := by
  obtain ⟨hne, _, hcomp, hinf⟩ :=
    nonempty_mpgnLimitSet_of_isCompact hK (hseq.mem_C hass.isClosed hass.convex)
  exact eventually_exists_mem_mpgnLimitSet_norm_proxMu_sub_le_aux hass hseq hne hcomp hinf hμ hδ_kl
end MPGNLimitSetHilbert

section MPGNLimitSetProper
variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
/-- On a proper real Hilbert space, if an `MPG-N` trajectory `x` is bounded, `3 * L_F < μ`, and
`0 < δ_kl`, then `proxMu μ (constrainedLSObjective F C) (x k)` eventually lies within `δ_kl` of
`mpgnLimitSet x`. -/
theorem eventually_exists_mem_mpgnLimitSet_norm_proxMu_sub_le
    {F : E → W} {C : Set E} {L_F L₀ δ μ δ_kl : ℝ} {x : ℕ → E} {M : ℕ → ℝ}
    (hass : SatisfiesMPGNAssumption L_F F C) (hseq : IsMPGNSequence F C L_F L₀ δ x M)
    (hbdd : Bornology.IsBounded (Set.range x)) (hμ : 3 * L_F < μ) (hδ_kl : 0 < δ_kl) :
    ∀ᶠ k in atTop,
      ∃ z ∈ mpgnLimitSet x, ‖proxMu μ (constrainedLSObjective F C) (x k) - z‖ ≤ δ_kl :=
  eventually_exists_mem_mpgnLimitSet_norm_proxMu_sub_le_aux hass hseq
    (nonempty_mpgnLimitSet_of_isBounded hbdd) (isCompact_mpgnLimitSet_of_isBounded hbdd)
    (tendsto_infDist_mpgnLimitSet_of_isBounded hbdd) hμ hδ_kl
end MPGNLimitSetProper

/-! ### 2. Scalar KL Gap Recurrence -/

section ScalarKLGapRecurrence
private lemma tendsto_sub_succ_zero_of_antitone_tail {Δ : ℕ → ℝ} {k₀ : ℕ}
    (hΔ_nn : ∀ k ≥ k₀, 0 ≤ Δ k) (hΔ_anti : ∀ k ≥ k₀, Δ (k + 1) ≤ Δ k) :
    Tendsto (fun k ↦ Δ k - Δ (k + 1)) atTop (𝓝 0) := by
  have htel (N : ℕ) : ∑ j ∈ Finset.range N, (Δ (j + k₀) - Δ (j + k₀ + 1)) = Δ k₀ - Δ (N + k₀) := by
    induction N with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, show m + 1 + k₀ = m + k₀ + 1 by omega]; ring
  exact (tendsto_add_atTop_iff_nat k₀).1 (summable_of_sum_range_le
    (fun j ↦ sub_nonneg.2 (hΔ_anti (j + k₀) (Nat.le_add_left k₀ j)))
    (fun N ↦ by rw [htel N]; linarith [hΔ_nn (N + k₀) (Nat.le_add_left k₀ N)])).tendsto_atTop_zero
private lemma antitone_tail {Δ : ℕ → ℝ} {k₀ : ℕ} (hΔ_anti : ∀ k ≥ k₀, Δ (k + 1) ≤ Δ k)
    {j k : ℕ} (hj : k₀ ≤ j) (hjk : j ≤ k) : Δ k ≤ Δ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk; induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc]
    exact (hΔ_anti (j + m) (hj.trans (Nat.le_add_right j m))).trans (ih (Nat.le_add_right j m))
/-- Any nonnegative tail-nonincreasing sequence `Δ : ℕ → ℝ` satisfying the `KL` gap recurrence
`Δ (k + 1) ≤ C₁ * (Δ k - Δ (k + 1)) ^ (q / 2) + C₂ * (Δ k - Δ (k + 1))` (`0 < q`) tends to `0`. -/
theorem tendsto_zero_of_kl_gap_recurrence {Δ : ℕ → ℝ} {k₀ : ℕ} {q C₁ C₂ : ℝ}
    (hΔ_nn : ∀ k ≥ k₀, 0 ≤ Δ k) (hΔ_anti : ∀ k ≥ k₀, Δ (k + 1) ≤ Δ k) (hq : 0 < q)
    (hrec : ∀ k ≥ k₀, Δ (k + 1) ≤ C₁ * (Δ k - Δ (k + 1)) ^ (q / 2) + C₂ * (Δ k - Δ (k + 1))) :
    Tendsto Δ atTop (𝓝 0) := by
  have hdiff := tendsto_sub_succ_zero_of_antitone_tail hΔ_nn hΔ_anti
  have hrpow : Tendsto (fun k ↦ (Δ k - Δ (k + 1)) ^ (q / 2)) atTop (𝓝 0) := by
    have h1 := (Real.continuous_rpow_const (half_pos hq).le).continuousAt.tendsto.comp hdiff
    rwa [Real.zero_rpow (half_pos hq).ne'] at h1
  exact (tendsto_add_atTop_iff_nat 1).1 <| squeeze_zero'
    ((eventually_ge_atTop k₀).mono fun k hk ↦ hΔ_nn (k + 1) (hk.trans k.le_succ))
    ((eventually_ge_atTop k₀).mono hrec)
    (by simpa using (hrpow.const_mul C₁).add (hdiff.const_mul C₂))
/-- **Linear rate for the scalar `KL` gap recurrence (`2 ≤ q`)**: if `Δ` is nonnegative and
nonincreasing from `k₀` and satisfies `hrec` with `2 ≤ q`, `0 < C₁`, and `0 ≤ C₂`, then `Δ`
converges Q-linearly to `0` with factor `(C₁ + C₂) / (1 + C₁ + C₂)` and R-linearly to `0`. -/
theorem convergesQLinearlyTo_of_kl_gap_recurrence_ge_two {Δ : ℕ → ℝ} {k₀ : ℕ} {q C₁ C₂ : ℝ}
    (hΔ_nn : ∀ k ≥ k₀, 0 ≤ Δ k) (hΔ_anti : ∀ k ≥ k₀, Δ (k + 1) ≤ Δ k) (hq : 2 ≤ q)
    (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂)
    (hrec : ∀ k ≥ k₀, Δ (k + 1) ≤ C₁ * (Δ k - Δ (k + 1)) ^ (q / 2) + C₂ * (Δ k - Δ (k + 1))) :
    ConvergesQLinearlyTo Δ 0 ((C₁ + C₂) / (1 + C₁ + C₂)) ∧ ConvergesRLinearlyTo Δ 0 := by
  have hdiff := tendsto_sub_succ_zero_of_antitone_tail hΔ_nn hΔ_anti
  set r : ℝ := (C₁ + C₂) / (1 + C₁ + C₂); have hden_pos : 0 < 1 + C₁ + C₂ := by linarith
  have hq_lin : ConvergesQLinearlyTo Δ 0 r := by
    refine convergesQLinearlyTo_iff.2
      ⟨div_pos (by linarith) hden_pos, (div_lt_one hden_pos).2 (by linarith), ?_⟩
    filter_upwards [eventually_ge_atTop k₀, hdiff.eventually (Iic_mem_nhds zero_lt_one)]
      with k hk hle1
    have hu_nn : 0 ≤ Δ k - Δ (k + 1) := sub_nonneg.2 (hΔ_anti k hk)
    have hrpow_le : (Δ k - Δ (k + 1)) ^ (q / 2) ≤ Δ k - Δ (k + 1) := by
      rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
      · rw [← hu0, Real.zero_rpow (by linarith : q / 2 ≠ 0)]
      · simpa using Real.rpow_le_rpow_of_exponent_ge hu_pos hle1 (by linarith : (1 : ℝ) ≤ q / 2)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hΔ_nn (k + 1) (hk.trans k.le_succ)), Real.dist_eq,
      sub_zero, abs_of_nonneg (hΔ_nn k hk)]
    dsimp [r]; rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    nlinarith [hrec k hk, mul_le_mul_of_nonneg_left hrpow_le hC₁.le]
  exact ⟨hq_lin, hq_lin.convergesRLinearlyTo⟩
/-- **Sublinear $O(k^{-q/(2 - q)})$ bound for the scalar `KL` gap recurrence (`0 < q < 2`)**. -/
theorem sublinear_bound_of_kl_gap_recurrence_lt_two {Δ : ℕ → ℝ} {k₀ : ℕ} {q C₁ C₂ : ℝ}
    (hΔ_nn : ∀ k ≥ k₀, 0 ≤ Δ k) (hΔ_anti : ∀ k ≥ k₀, Δ (k + 1) ≤ Δ k)
    (hq0 : 0 < q) (hq2 : q < 2) (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂)
    (hrec : ∀ k ≥ k₀, Δ (k + 1) ≤ C₁ * (Δ k - Δ (k + 1)) ^ (q / 2) + C₂ * (Δ k - Δ (k + 1))) :
    ∃ C_rate > 0, ∃ K : ℕ, ∀ k ≥ max K 1, Δ k ≤ C_rate / (k : ℝ) ^ (q / (2 - q)) := by
  have hdiff1 := (tendsto_sub_succ_zero_of_antitone_tail hΔ_nn hΔ_anti).eventually
    (Iic_mem_nhds zero_lt_one)
  have hle1 := (tendsto_zero_of_kl_gap_recurrence hΔ_nn hΔ_anti hq0 hrec).eventually
    (Iic_mem_nhds zero_lt_one)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_ge_atTop k₀).and (hdiff1.and hle1))
  set α : ℝ := 2 / q; have hα_gt1 : 1 < α := (one_lt_div hq0).2 hq2
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt1; set ζ : ℝ := α - 1
  have hζ_pos : 0 < ζ := sub_pos.2 hα_gt1; set C : ℝ := (C₁ + C₂) ^ α
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (by linarith) α
  have hpow_step (j : ℕ) (hj : N ≤ j) : Δ (j + 1) ^ α ≤ C * (Δ j - Δ (j + 1)) := by
    have hj_k₀ : k₀ ≤ j := (hN j hj).1; have hu_nn := sub_nonneg.2 (hΔ_anti j hj_k₀)
    have hu_le : Δ j - Δ (j + 1) ≤ (Δ j - Δ (j + 1)) ^ (q / 2) := by
      rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
      · rw [← hu0, Real.zero_rpow (half_pos hq0).ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge hu_pos (hN j hj).2.1 (by linarith : q / 2 ≤ 1)
    have h1 : Δ (j + 1) ≤ (C₁ + C₂) * (Δ j - Δ (j + 1)) ^ (q / 2) := by
      nlinarith [hrec j hj_k₀, mul_le_mul_of_nonneg_left hu_le hC₂]
    exact (Real.rpow_le_rpow (hΔ_nn (j + 1) (hj_k₀.trans j.le_succ)) h1 hα_pos.le).trans_eq
      (by rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg hu_nn _), ← Real.rpow_mul hu_nn,
        show (q / 2) * α = 1 by simp only [α]; field_simp [hq0.ne'], Real.rpow_one])
  set c : ℝ := min (ζ / (2 * C)) ((2 : ℝ) ^ (ζ / α) - 1)
  have hc_pos : 0 < c := lt_min (div_pos hζ_pos (mul_pos two_pos hC_pos))
    (sub_pos.2 (Real.one_lt_rpow one_lt_two (div_pos hζ_pos hα_pos)))
  set p : ℝ := q / (2 - q); have hp_pos : 0 < p := div_pos hq0 (sub_pos.2 hq2)
  have hp_eq : 1 / ζ = p := by
    simp only [ζ, α, p]; have h2q : 2 - q ≠ 0 := (sub_pos.2 hq2).ne'; field_simp [hq0.ne', h2q]
  set C_rate : ℝ := (c / 2) ^ (-p)
  refine ⟨C_rate, Real.rpow_pos_of_pos (half_pos hc_pos) (-p), 2 * N, fun k hk ↦ ?_⟩
  have hkN : N ≤ k := by omega
  have hk_k₀ : k₀ ≤ k := (hN N le_rfl).1.trans hkN
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  rcases eq_or_lt_of_le (hΔ_nn k hk_k₀) with hΔk0 | hΔk_pos
  · rw [← hΔk0]; exact div_nonneg (Real.rpow_nonneg (half_pos hc_pos).le _)
      (Real.rpow_nonneg hk_pos.le _)
  · have hjump : ∀ j ∈ Finset.Ico N k, c ≤ Δ (j + 1) ^ (-ζ) - Δ j ^ (-ζ) := by
      intro j hj; rw [Finset.mem_Ico] at hj; have hj_k₀ : k₀ ≤ j := (hN j hj.1).1
      have hj1_pos := hΔk_pos.trans_le (antitone_tail hΔ_anti (hj_k₀.trans j.le_succ) hj.2)
      have hj_pos := hj1_pos.trans_le (hΔ_anti j hj_k₀)
      by_cases hcase : Δ (j + 1) ^ (-α) ≤ 2 * Δ j ^ (-α)
      · have hbase := inv_rpow_add_mul_le_inv_rpow hζ_pos hj_pos hj1_pos
        rw [show -(1 + ζ) = -α by simp only [ζ]; ring] at hbase
        have hdiv : 1 / C ≤ (Δ j - Δ (j + 1)) * Δ (j + 1) ^ (-α) := by
          rw [Real.rpow_neg hj1_pos.le, ← div_eq_mul_inv,
            div_le_div_iff₀ hC_pos (Real.rpow_pos_of_pos hj1_pos α), one_mul, mul_comm]
          exact hpow_step j hj.1
        have hlow1 : ζ / (2 * C) ≤ ζ * (Δ j - Δ (j + 1)) * Δ j ^ (-α) :=
          (show ζ / (2 * C) = (ζ / 2) * (1 / C) by ring).trans_le
            (((mul_le_mul_of_nonneg_left hdiv (half_pos hζ_pos).le).trans_eq (by ring)).trans
              (mul_le_mul_of_nonneg_left (show (1 / 2) * Δ (j + 1) ^ (-α) ≤ Δ j ^ (-α) by linarith)
                (mul_nonneg hζ_pos.le (sub_nonneg.2 (hΔ_anti j hj_k₀)))))
        exact (min_le_left _ _).trans (by linarith)
      · push Not at hcase
        have hpow_le := Real.rpow_le_rpow
          (mul_pos two_pos (Real.rpow_pos_of_pos hj_pos (-α))).le hcase.le
          (div_pos hζ_pos hα_pos).le
        rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hj_pos.le _), ← Real.rpow_mul hj_pos.le,
          ← Real.rpow_mul hj1_pos.le,
          show (-α) * (ζ / α) = -ζ by field_simp [hα_pos.ne']] at hpow_le
        have hj_inv_ge1 : 1 ≤ Δ j ^ (-ζ) := (Real.rpow_neg hj_pos.le ζ).symm ▸
          (one_le_inv₀ (Real.rpow_pos_of_pos hj_pos ζ)).2
            (Real.rpow_le_one hj_pos.le (hN j hj.1).2.2 hζ_pos.le)
        exact (min_le_right _ _).trans
          (by nlinarith [Real.one_lt_rpow one_lt_two (div_pos hζ_pos hα_pos)])
    have htel : ((k - N : ℕ) : ℝ) * c ≤ Δ k ^ (-ζ) - Δ N ^ (-ζ) := by
      have hsum := Finset.sum_le_sum hjump
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
      have htel_eq (m : ℕ) : ∑ j ∈ Finset.Ico N (N + m), (Δ (j + 1) ^ (-ζ) - Δ j ^ (-ζ)) =
          Δ (N + m) ^ (-ζ) - Δ N ^ (-ζ) := by
        induction m with | zero => simp | succ m ih =>
          rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right N m), ih]; ring
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkN; rwa [htel_eq m] at hsum
    have hΔN_nn : 0 ≤ Δ N ^ (-ζ) := Real.rpow_nonneg (hΔ_nn N (hN N le_rfl).1) (-ζ)
    have hk_half : (k : ℝ) / 2 ≤ ((k - N : ℕ) : ℝ) := by
      rw [Nat.cast_sub hkN]
      linarith [show 2 * (N : ℝ) ≤ (k : ℝ) by exact_mod_cast (le_max_left (2 * N) 1).trans hk]
    have hlow : (c / 2) * (k : ℝ) ≤ Δ k ^ (-ζ) :=
      (show (c / 2) * (k : ℝ) = ((k : ℝ) / 2) * c by ring).trans_le
        ((mul_le_mul_of_nonneg_right hk_half hc_pos.le).trans (by linarith))
    have hinv : Δ k ^ ζ ≤ ((c / 2) * (k : ℝ))⁻¹ := (le_inv_comm₀
      (Real.rpow_pos_of_pos hΔk_pos ζ) (mul_pos (half_pos hc_pos) hk_pos)).2
        (Real.rpow_neg hΔk_pos.le ζ ▸ hlow)
    have hrpow_le := Real.rpow_le_rpow (Real.rpow_nonneg hΔk_pos.le ζ) hinv hp_pos.le
    rw [← hp_eq, ← Real.rpow_mul hΔk_pos.le, mul_one_div_cancel hζ_pos.ne', Real.rpow_one, hp_eq,
      ← Real.rpow_neg_one, ← Real.rpow_mul (mul_pos (half_pos hc_pos) hk_pos).le, neg_one_mul,
      Real.mul_rpow (half_pos hc_pos).le hk_pos.le, Real.rpow_neg hk_pos.le, ← div_eq_mul_inv]
      at hrpow_le
    exact hrpow_le
/-- **Asymptotic `=O[atTop]` sublinear rate for the scalar `KL` gap recurrence (`0 < q < 2`)**. -/
theorem isBigO_of_kl_gap_recurrence_lt_two {Δ : ℕ → ℝ} {k₀ : ℕ} {q C₁ C₂ : ℝ}
    (hΔ_nn : ∀ k ≥ k₀, 0 ≤ Δ k) (hΔ_anti : ∀ k ≥ k₀, Δ (k + 1) ≤ Δ k)
    (hq0 : 0 < q) (hq2 : q < 2) (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂)
    (hrec : ∀ k ≥ k₀, Δ (k + 1) ≤ C₁ * (Δ k - Δ (k + 1)) ^ (q / 2) + C₂ * (Δ k - Δ (k + 1))) :
    Δ =O[atTop] (fun k : ℕ ↦ 1 / (k : ℝ) ^ (q / (2 - q))) := by
  obtain ⟨C_rate, _, K, hK⟩ :=
    sublinear_bound_of_kl_gap_recurrence_lt_two hΔ_nn hΔ_anti hq0 hq2 hC₁ hC₂ hrec
  refine Asymptotics.IsBigO.of_bound C_rate ?_
  filter_upwards [eventually_ge_atTop (max (max K 1) k₀)] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  rw [Real.norm_of_nonneg (hΔ_nn k ((le_max_right _ k₀).trans hk)),
    Real.norm_of_nonneg (one_div_nonneg.2 (Real.rpow_nonneg hk_pos.le _)), mul_one_div]
  exact hK k ((le_max_left _ k₀).trans hk)
end ScalarKLGapRecurrence

/-! ### 3. MPG-N KL Convergence Rates and AC Power Flow Specialization -/

section MPGNKLConvergence
section HilbertSpaceRates
variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : E → W} {C : Set E} {L_F L₀ δ fStar δ_kl ε_kl q σ_q : ℝ} {x : ℕ → E} {M : ℕ → ℝ}
/-- Under `(mpgnLimitSet x).Nonempty` and `HasKLPropertyOn` at level `fStar`, every iterate obeys
`fStar ≤ (constrainedLSObjective F C (x k)).toReal` and `(f (x k)).toReal → fStar`. -/
theorem tendsto_toReal_constrainedLSObjective_of_hasKLPropertyOn
    (hass : SatisfiesMPGNAssumption L_F F C) (hseq : IsMPGNSequence F C L_F L₀ δ x M)
    (hne : (mpgnLimitSet x).Nonempty)
    (hkl : HasKLPropertyOn (constrainedLSObjective F C) (mpgnLimitSet x) fStar δ_kl ε_kl q σ_q) :
    (∀ k, fStar ≤ (constrainedLSObjective F C (x k)).toReal) ∧
      Tendsto (fun k ↦ (constrainedLSObjective F C (x k)).toReal) atTop (𝓝 fStar) := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hz₀_val := (constrainedLSObjective_eq_of_mem_mpgnLimitSet hass hseq z₀ hz₀).2
  have hfStar_eq : fStar = ⨅ k, ‖F (x k)‖ :=
    EReal.coe_eq_coe_iff.1 (((hasKLPropertyOn_iff.1 hkl).2.2.2.1 z₀ hz₀).symm.trans hz₀_val)
  have hmem (k : ℕ) : x k ∈ C := hseq.mem_C hass.isClosed hass.convex k
  have hbdd_below : BddBelow (Set.range fun k ↦ ‖F (x k)‖) :=
    ⟨0, forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [toReal_constrainedLSObjective_of_mem (hmem k), hfStar_eq]; exact ciInf_le hbdd_below k
  · rw [hfStar_eq]; exact (tendsto_atTop_ciInf (antitone_norm_mpgn hass hseq) hbdd_below).congr
      fun k ↦ (toReal_constrainedLSObjective_of_mem (hmem k)).symm
private lemma mpgn_kl_gap_recurrence_aux {μ : ℝ}
    (hass : SatisfiesMPGNAssumption L_F F C) (hseq : IsMPGNSequence F C L_F L₀ δ x M)
    (hμ : 3 * L_F < μ) (hne : (mpgnLimitSet x).Nonempty)
    (hprox_dist : ∀ᶠ k in atTop,
      ∃ z ∈ mpgnLimitSet x, ‖proxMu μ (constrainedLSObjective F C) (x k) - z‖ ≤ δ_kl)
    (hkl : HasKLPropertyOn (constrainedLSObjective F C) (mpgnLimitSet x) fStar δ_kl ε_kl q σ_q) :
    ∀ᶠ k in atTop, (constrainedLSObjective F C (x (k + 1))).toReal - fStar ≤
      (σ_q * μ ^ q * (2 * μ / (δ * (μ - 3 * L_F))) ^ (q / 2)) *
        ((constrainedLSObjective F C (x k)).toReal -
          (constrainedLSObjective F C (x (k + 1))).toReal) ^ (q / 2) +
      (3 * L_F * μ / (δ * (μ - 3 * L_F))) * ((constrainedLSObjective F C (x k)).toReal -
        (constrainedLSObjective F C (x (k + 1))).toReal) := by
  rcases hasKLPropertyOn_iff.1 hkl with ⟨_, _, _, _, _, hε_kl, hq, hσ_q, hkl_pt⟩
  have hLF_nn : 0 ≤ L_F := hass.lipschitzJacobian.nonneg; have hLF_μ : L_F < μ := by linarith
  have hμ_pos : 0 < μ := by linarith
  have hsub_pos : 0 < μ - 3 * L_F := sub_pos.2 hμ; have hδ_pos : 0 < δ := hseq.δ_pos
  set f := constrainedLSObjective F C; set y : ℕ → E := fun k ↦ proxMu μ f (x k)
  obtain ⟨_, hlim_f⟩ := tendsto_toReal_constrainedLSObjective_of_hasKLPropertyOn hass hseq hne hkl
  filter_upwards [hprox_dist, hlim_f (Iio_mem_nhds (lt_add_of_pos_right fStar hε_kl))]
    with k hk_dist hk_lt
  have hxk_C := hseq.mem_C hass.isClosed hass.convex k
  have hxk1_C := hseq.mem_C hass.isClosed hass.convex (k + 1)
  have hyk_C := proxMu_constrainedLSObjective_mem hass hLF_μ (x k)
  have hyk_le_xk : ‖F (y k)‖ ≤ ‖F (x k)‖ := by
    have hp := norm_proxMu_constrainedLSObjective_add_le hass hLF_μ (x k) hxk_C
    rw [sub_self, norm_zero] at hp; nlinarith [sq_nonneg ‖y k - x k‖]
  have hyk_kl : ‖F (y k)‖ - fStar ≤ σ_q * μ ^ q * ‖y k - x k‖ ^ q := by
    rcases le_or_gt ‖F (y k)‖ fStar with hle | hgt
    · exact (sub_nonpos.2 hle).trans (mul_nonneg (mul_nonneg hσ_q.le (Real.rpow_nonneg hμ_pos.le q))
        (Real.rpow_nonneg (norm_nonneg _) q))
    · have hfy_eq : f (y k) = (‖F (y k)‖ : EReal) := constrainedLSObjective_of_mem hyk_C
      have hfx_toReal : (f (x k)).toReal = ‖F (x k)‖ := toReal_constrainedLSObjective_of_mem hxk_C
      have hne_sub := nonempty_hilbertLimitingSubdiff_proxMu hass hLF_μ (x k)
      have hbound := hkl_pt (y k) hk_dist (hfy_eq ▸ EReal.coe_lt_coe_iff.2 hgt)
        (hfy_eq ▸ EReal.coe_lt_coe_iff.2 (hyk_le_xk.trans_lt (hfx_toReal ▸ hk_lt))) hne_sub
      rw [toReal_constrainedLSObjective_of_mem hyk_C] at hbound
      exact hbound.trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (subdiffDistZero_nonneg_of_nonempty hne_sub)
          (subdiffDistZero_proxMu_le hass hLF_μ (x k)) hq.le) hσ_q.le).trans_eq
        (by rw [Real.mul_rpow hμ_pos.le (norm_nonneg _), ← mul_assoc]))
  set d_k : ℝ := (f (x k)).toReal - (f (x (k + 1))).toReal
  have hdesc : (δ / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤ d_k := mpgn_descent_step_toReal hass hseq k
  have hd_nn : 0 ≤ d_k := (mul_nonneg (half_pos hδ_pos).le (sq_nonneg _)).trans hdesc
  have hstep_sq : ‖x (k + 1) - x k‖ ^ 2 ≤ (2 / δ) * d_k := by
    have hm := mul_le_mul_of_nonneg_left hdesc (by positivity : (0 : ℝ) ≤ 2 / δ)
    rwa [← mul_assoc, show (2 / δ) * (δ / 2) = 1 by field_simp [hδ_pos.ne'], one_mul] at hm
  have hyk_sq : ‖y k - x k‖ ^ 2 ≤ (2 * μ / (δ * (μ - 3 * L_F))) * d_k :=
    (norm_proxMu_sub_mpgn_sq_le hass hseq hμ k).trans
      ((mul_le_mul_of_nonneg_left hstep_sq (by positivity)).trans_eq
        (by field_simp [hδ_pos.ne', hsub_pos.ne']))
  have hq_term : ‖y k - x k‖ ^ q ≤ (2 * μ / (δ * (μ - 3 * L_F))) ^ (q / 2) * d_k ^ (q / 2) := by
    rw [show ‖y k - x k‖ ^ q = (‖y k - x k‖ ^ 2) ^ (q / 2) by
      rw [← Real.rpow_natCast ‖y k - x k‖ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring]
    exact (Real.rpow_le_rpow (sq_nonneg _) hyk_sq (half_pos hq).le).trans_eq
      (Real.mul_rpow (by positivity) hd_nn)
  have hquad_term : (3 * L_F / 2) * ‖y k - x k‖ ^ 2 ≤ (3 * L_F * μ / (δ * (μ - 3 * L_F))) * d_k :=
    (mul_le_mul_of_nonneg_left hyk_sq (by positivity)).trans_eq
      (by field_simp [hδ_pos.ne', hsub_pos.ne'])
  have hmaj := norm_mpgn_succ_le_proxMu_add hass hseq hμ k
  rw [toReal_constrainedLSObjective_of_mem hxk1_C]
  linarith [mul_le_mul_of_nonneg_left hq_term (mul_nonneg hσ_q.le (Real.rpow_nonneg hμ_pos.le q))]
/-- **Eventual `KL` functional-gap recurrence on compact `C`**: for `3 * L_F < μ`, `HasKLPropertyOn`
on `mpgnLimitSet x` yields the one-step gap inequality with exact constants
`C₁ = σ_q * μ ^ q * (2 * μ / (δ * (μ - 3 * L_F))) ^ (q / 2)` and
`C₂ = 3 * L_F * μ / (δ * (μ - 3 * L_F))` (noting that the source proof display inverts `3 * L_F / 2`
in `C₂`, whereas `3 * L_F * μ / (δ * (μ - 3 * L_F))` is exact and remains valid at `L_F = 0`). -/
theorem mpgn_kl_gap_recurrence_of_isCompact {μ : ℝ}
    (hass : SatisfiesMPGNAssumption L_F F C) (hseq : IsMPGNSequence F C L_F L₀ δ x M)
    (hK : IsCompact C) (hμ : 3 * L_F < μ)
    (hkl : HasKLPropertyOn (constrainedLSObjective F C) (mpgnLimitSet x) fStar δ_kl ε_kl q σ_q) :
    ∀ᶠ k in atTop, (constrainedLSObjective F C (x (k + 1))).toReal - fStar ≤
      (σ_q * μ ^ q * (2 * μ / (δ * (μ - 3 * L_F))) ^ (q / 2)) *
        ((constrainedLSObjective F C (x k)).toReal -
          (constrainedLSObjective F C (x (k + 1))).toReal) ^ (q / 2) +
      (3 * L_F * μ / (δ * (μ - 3 * L_F))) * ((constrainedLSObjective F C (x k)).toReal -
        (constrainedLSObjective F C (x (k + 1))).toReal) :=
  mpgn_kl_gap_recurrence_aux hass hseq hμ
    (nonempty_mpgnLimitSet_of_isCompact hK (hseq.mem_C hass.isClosed hass.convex)).1
    (eventually_exists_mem_mpgnLimitSet_norm_proxMu_sub_le_of_isCompact hass hseq hK hμ
      (hasKLPropertyOn_iff.1 hkl).2.2.2.2.1) hkl
private lemma mpgn_kl_convergence_rates_aux
    (hass : SatisfiesMPGNAssumption L_F F C) (hseq : IsMPGNSequence F C L_F L₀ δ x M)
    (hne : (mpgnLimitSet x).Nonempty)
    (hprox_dist : ∀ᶠ k in atTop, ∃ z ∈ mpgnLimitSet x,
      ‖proxMu (3 * L_F + 1) (constrainedLSObjective F C) (x k) - z‖ ≤ δ_kl)
    (hkl : HasKLPropertyOn (constrainedLSObjective F C) (mpgnLimitSet x) fStar δ_kl ε_kl q σ_q) :
    Tendsto (fun k ↦ (constrainedLSObjective F C (x k)).toReal) atTop (𝓝 fStar) ∧
      (2 ≤ q → ∃ r ∈ Set.Ioo (0 : ℝ) 1,
        ConvergesQLinearlyTo (fun k ↦ (constrainedLSObjective F C (x k)).toReal) fStar r ∧
        ConvergesRLinearlyTo (fun k ↦ (constrainedLSObjective F C (x k)).toReal) fStar) ∧
      (q < 2 → (∃ C_rate > 0, ∃ K : ℕ, ∀ k ≥ max K 1,
          (constrainedLSObjective F C (x k)).toReal - fStar ≤ C_rate / (k : ℝ) ^ (q / (2 - q))) ∧
        ((fun k : ℕ ↦ (constrainedLSObjective F C (x k)).toReal - fStar) =O[atTop]
          (fun k : ℕ ↦ 1 / (k : ℝ) ^ (q / (2 - q))))) := by
  rcases hasKLPropertyOn_iff.1 hkl with ⟨_, _, _, _, _, _, hq_pos, hσ_q, _⟩
  set μ : ℝ := 3 * L_F + 1; have hLF_nn : 0 ≤ L_F := hass.lipschitzJacobian.nonneg
  have hμ : 3 * L_F < μ := by dsimp [μ]; linarith
  have hμ_pos : 0 < μ := by linarith
  have hsub_pos : 0 < μ - 3 * L_F := sub_pos.2 hμ; have hδ_pos : 0 < δ := hseq.δ_pos
  obtain ⟨hge, hlim⟩ := tendsto_toReal_constrainedLSObjective_of_hasKLPropertyOn hass hseq hne hkl
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1
    (mpgn_kl_gap_recurrence_aux hass hseq hμ hne hprox_dist hkl)
  set fSeq : ℕ → ℝ := fun k ↦ (constrainedLSObjective F C (x k)).toReal
  set Δ : ℕ → ℝ := fun k ↦ fSeq k - fStar
  set C₁ : ℝ := σ_q * μ ^ q * (2 * μ / (δ * (μ - 3 * L_F))) ^ (q / 2)
  set C₂ : ℝ := 3 * L_F * μ / (δ * (μ - 3 * L_F))
  have hC₁_pos : 0 < C₁ := mul_pos (mul_pos hσ_q (Real.rpow_pos_of_pos hμ_pos q))
    (Real.rpow_pos_of_pos (by positivity) _)
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hΔ_nn : ∀ k ≥ k₀, 0 ≤ Δ k := fun k _ ↦ sub_nonneg.2 (hge k)
  have hΔ_anti : ∀ k ≥ k₀, Δ (k + 1) ≤ Δ k := fun k _ ↦ by
    have hd := mpgn_descent_step_toReal hass hseq k
    dsimp [Δ, fSeq]; linarith [show 0 ≤ (δ / 2) * ‖x (k + 1) - x k‖ ^ 2 by positivity]
  have hΔ_rec : ∀ k ≥ k₀, Δ (k + 1) ≤ C₁ * (Δ k - Δ (k + 1)) ^ (q / 2) + C₂ * (Δ k - Δ (k + 1)) :=
    fun k hk ↦ by simpa [Δ, fSeq, C₁, C₂, sub_sub_sub_cancel_right] using hk₀ k hk
  refine ⟨hlim, fun hq2 ↦ ?_, fun hq2 ↦ ?_⟩
  · obtain ⟨hq_lin, _⟩ := convergesQLinearlyTo_of_kl_gap_recurrence_ge_two hΔ_nn hΔ_anti
      hq2 hC₁_pos hC₂_nn hΔ_rec
    rcases convergesQLinearlyTo_iff.1 hq_lin with ⟨hr0, hr1, hstep⟩
    have hf_q : ConvergesQLinearlyTo fSeq fStar ((C₁ + C₂) / (1 + C₁ + C₂)) :=
      convergesQLinearlyTo_iff.2 ⟨hr0, hr1, hstep.mono fun k hk ↦ by
        simpa [Δ, Real.dist_eq] using hk⟩
    exact ⟨_, ⟨hr0, hr1⟩, hf_q, hf_q.convergesRLinearlyTo⟩
  · exact ⟨sublinear_bound_of_kl_gap_recurrence_lt_two hΔ_nn hΔ_anti hq_pos hq2 hC₁_pos hC₂_nn
      hΔ_rec, isBigO_of_kl_gap_recurrence_lt_two hΔ_nn hΔ_anti hq_pos hq2 hC₁_pos hC₂_nn hΔ_rec⟩
/-- **`MPG-N` `KL` convergence rates on compact `C`**: in any complete real Hilbert space `E` with
compact `C`, `HasKLPropertyOn` on `mpgnLimitSet x` implies Q/R-linear convergence when `2 ≤ q` and
polynomial rate $O(k^{-q/(2 - q)})$ when `q < 2`. -/
theorem mpgn_kl_convergence_rates_of_isCompact
    (hass : SatisfiesMPGNAssumption L_F F C) (hseq : IsMPGNSequence F C L_F L₀ δ x M)
    (hK : IsCompact C)
    (hkl : HasKLPropertyOn (constrainedLSObjective F C) (mpgnLimitSet x) fStar δ_kl ε_kl q σ_q) :
    Tendsto (fun k ↦ (constrainedLSObjective F C (x k)).toReal) atTop (𝓝 fStar) ∧
      (2 ≤ q → ∃ r ∈ Set.Ioo (0 : ℝ) 1,
        ConvergesQLinearlyTo (fun k ↦ (constrainedLSObjective F C (x k)).toReal) fStar r ∧
        ConvergesRLinearlyTo (fun k ↦ (constrainedLSObjective F C (x k)).toReal) fStar) ∧
      (q < 2 → (∃ C_rate > 0, ∃ K : ℕ, ∀ k ≥ max K 1,
          (constrainedLSObjective F C (x k)).toReal - fStar ≤ C_rate / (k : ℝ) ^ (q / (2 - q))) ∧
        ((fun k : ℕ ↦ (constrainedLSObjective F C (x k)).toReal - fStar) =O[atTop]
          (fun k : ℕ ↦ 1 / (k : ℝ) ^ (q / (2 - q))))) :=
  mpgn_kl_convergence_rates_aux hass hseq
    (nonempty_mpgnLimitSet_of_isCompact hK (hseq.mem_C hass.isClosed hass.convex)).1
    (eventually_exists_mem_mpgnLimitSet_norm_proxMu_sub_le_of_isCompact hass hseq hK
      (by linarith [hass.lipschitzJacobian.nonneg]) (hasKLPropertyOn_iff.1 hkl).2.2.2.2.1) hkl
end HilbertSpaceRates

section ProperSpaceRates
variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : E → W} {C : Set E} {L_F L₀ δ fStar δ_kl ε_kl q σ_q : ℝ} {x : ℕ → E} {M : ℕ → ℝ}
/-- **Eventual `KL` functional-gap recurrence for bounded `MPG-N` trajectories**: on a proper real
Hilbert space with bounded `x` and `3 * L_F < μ`, `HasKLPropertyOn` yields the one-step gap bound
with exact constants `C₁ = σ_q * μ ^ q * (2 * μ / (δ * (μ - 3 * L_F))) ^ (q / 2)` and
`C₂ = 3 * L_F * μ / (δ * (μ - 3 * L_F))` (where the source display inverts `3 * L_F / 2` in `C₂`).
-/
theorem mpgn_kl_gap_recurrence_of_isBounded {μ : ℝ}
    (hass : SatisfiesMPGNAssumption L_F F C) (hseq : IsMPGNSequence F C L_F L₀ δ x M)
    (hbdd : Bornology.IsBounded (Set.range x)) (hμ : 3 * L_F < μ)
    (hkl : HasKLPropertyOn (constrainedLSObjective F C) (mpgnLimitSet x) fStar δ_kl ε_kl q σ_q) :
    ∀ᶠ k in atTop, (constrainedLSObjective F C (x (k + 1))).toReal - fStar ≤
      (σ_q * μ ^ q * (2 * μ / (δ * (μ - 3 * L_F))) ^ (q / 2)) *
        ((constrainedLSObjective F C (x k)).toReal -
          (constrainedLSObjective F C (x (k + 1))).toReal) ^ (q / 2) +
      (3 * L_F * μ / (δ * (μ - 3 * L_F))) * ((constrainedLSObjective F C (x k)).toReal -
        (constrainedLSObjective F C (x (k + 1))).toReal) :=
  mpgn_kl_gap_recurrence_aux hass hseq hμ (nonempty_mpgnLimitSet_of_isBounded hbdd)
    (eventually_exists_mem_mpgnLimitSet_norm_proxMu_sub_le hass hseq hbdd hμ
      (hasKLPropertyOn_iff.1 hkl).2.2.2.2.1) hkl
/-- **`MPG-N` `KL` convergence rates for bounded trajectories**: on a proper real Hilbert space `E`,
if `Set.range x` is bounded and `constrainedLSObjective F C` satisfies `HasKLPropertyOn` on
`mpgnLimitSet x` at level `fStar`, then `(constrainedLSObjective F C (x k)).toReal` converges to
`fStar`, Q/R-linearly when `2 ≤ q` and at polynomial rate $O(k^{-q/(2 - q)})$ when `q < 2`. -/
theorem mpgn_kl_convergence_rates_of_isBounded
    (hass : SatisfiesMPGNAssumption L_F F C) (hseq : IsMPGNSequence F C L_F L₀ δ x M)
    (hbdd : Bornology.IsBounded (Set.range x))
    (hkl : HasKLPropertyOn (constrainedLSObjective F C) (mpgnLimitSet x) fStar δ_kl ε_kl q σ_q) :
    Tendsto (fun k ↦ (constrainedLSObjective F C (x k)).toReal) atTop (𝓝 fStar) ∧
      (2 ≤ q → ∃ r ∈ Set.Ioo (0 : ℝ) 1,
        ConvergesQLinearlyTo (fun k ↦ (constrainedLSObjective F C (x k)).toReal) fStar r ∧
        ConvergesRLinearlyTo (fun k ↦ (constrainedLSObjective F C (x k)).toReal) fStar) ∧
      (q < 2 → (∃ C_rate > 0, ∃ K : ℕ, ∀ k ≥ max K 1,
          (constrainedLSObjective F C (x k)).toReal - fStar ≤ C_rate / (k : ℝ) ^ (q / (2 - q))) ∧
        ((fun k : ℕ ↦ (constrainedLSObjective F C (x k)).toReal - fStar) =O[atTop]
          (fun k : ℕ ↦ 1 / (k : ℝ) ^ (q / (2 - q))))) :=
  mpgn_kl_convergence_rates_aux hass hseq (nonempty_mpgnLimitSet_of_isBounded hbdd)
    (eventually_exists_mem_mpgnLimitSet_norm_proxMu_sub_le hass hseq hbdd
      (by linarith [hass.lipschitzJacobian.nonneg]) (hasKLPropertyOn_iff.1 hkl).2.2.2.2.1) hkl
/-- **`MPG-N` `KL` convergence rates under nonempty limit set**: on a proper real Hilbert space `E`,
`(mpgnLimitSet x).Nonempty` and `HasKLPropertyOn` on `mpgnLimitSet x` imply boundedness of `x` and
hence both the linear (`2 ≤ q`) and sublinear (`q < 2`) `KL` objective rates. -/
theorem mpgn_kl_convergence_rates_of_nonempty_limitSet
    (hass : SatisfiesMPGNAssumption L_F F C) (hseq : IsMPGNSequence F C L_F L₀ δ x M)
    (hne : (mpgnLimitSet x).Nonempty)
    (hkl : HasKLPropertyOn (constrainedLSObjective F C) (mpgnLimitSet x) fStar δ_kl ε_kl q σ_q) :
    Tendsto (fun k ↦ (constrainedLSObjective F C (x k)).toReal) atTop (𝓝 fStar) ∧
      (2 ≤ q → ∃ r ∈ Set.Ioo (0 : ℝ) 1,
        ConvergesQLinearlyTo (fun k ↦ (constrainedLSObjective F C (x k)).toReal) fStar r ∧
        ConvergesRLinearlyTo (fun k ↦ (constrainedLSObjective F C (x k)).toReal) fStar) ∧
      (q < 2 → (∃ C_rate > 0, ∃ K : ℕ, ∀ k ≥ max K 1,
          (constrainedLSObjective F C (x k)).toReal - fStar ≤ C_rate / (k : ℝ) ^ (q / (2 - q))) ∧
        ((fun k : ℕ ↦ (constrainedLSObjective F C (x k)).toReal - fStar) =O[atTop]
          (fun k : ℕ ↦ 1 / (k : ℝ) ^ (q / (2 - q))))) :=
  mpgn_kl_convergence_rates_of_isBounded hass hseq
    ((isBounded_range_iff_nonempty_isCompact_mpgnLimitSet (tendsto_norm_sub_mpgn hass hseq)).2
      ⟨hne, (hasKLPropertyOn_iff.1 hkl).2.2.1⟩) hkl
end ProperSpaceRates

/-- **`MPG-N` `KL` convergence rates for $N$-bus AC power flow**: along any `IsMPGNSequence` on
`powerFlowBox N uMin uMax` satisfying `SatisfiesMPGNAssumption` and `HasKLPropertyOn`,
`mpgnLimitSet x` is nonempty and compact, and both `(powerFlowObjective ... (x k)).toReal` and the
complex nodal power mismatch converge to `fStar` Q/R-linearly when `2 ≤ q` and at rate
$O(k^{-q/(2 - q)})$ when `q < 2`. -/
theorem powerFlow_mpgn_kl_convergence_rates {N : ℕ} {G B : Matrix (Fin N) (Fin N) ℝ}
    {sR sI : Fin N → ℝ} {uMin uMax L_PF L₀ δ fStar δ_kl ε_kl q σ_q : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin (2 * N))} {M : ℕ → ℝ}
    (hass : SatisfiesMPGNAssumption L_PF (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax))
    (hseq : IsMPGNSequence (powerFlowResidual G B sR sI) (powerFlowBox N uMin uMax) L_PF L₀ δ x M)
    (hkl : HasKLPropertyOn (powerFlowObjective G B sR sI uMin uMax) (mpgnLimitSet x)
      fStar δ_kl ε_kl q σ_q) :
    ((mpgnLimitSet x).Nonempty ∧ IsCompact (mpgnLimitSet x)) ∧
      (Tendsto (fun k ↦ (powerFlowObjective G B sR sI uMin uMax (x k)).toReal) atTop (𝓝 fStar) ∧
        (2 ≤ q → ∃ r ∈ Set.Ioo (0 : ℝ) 1,
          ConvergesQLinearlyTo (fun k ↦ (powerFlowObjective G B sR sI uMin uMax (x k)).toReal)
            fStar r ∧
          ConvergesRLinearlyTo (fun k ↦ (powerFlowObjective G B sR sI uMin uMax (x k)).toReal)
            fStar) ∧
        (q < 2 → (∃ C_rate > 0, ∃ K : ℕ, ∀ k ≥ max K 1,
            (powerFlowObjective G B sR sI uMin uMax (x k)).toReal - fStar ≤
              C_rate / (k : ℝ) ^ (q / (2 - q))) ∧
          ((fun k : ℕ ↦ (powerFlowObjective G B sR sI uMin uMax (x k)).toReal - fStar) =O[atTop]
            (fun k : ℕ ↦ 1 / (k : ℝ) ^ (q / (2 - q)))))) ∧
      (Tendsto (fun k ↦ ‖complexPowerInjection (admittanceMatrix G B)
          (polarVoltage (voltageCoord (x k)) (angleCoord (x k))) - complexLoad sR sI‖)
          atTop (𝓝 fStar) ∧
        (2 ≤ q → ∃ r ∈ Set.Ioo (0 : ℝ) 1,
          ConvergesQLinearlyTo (fun k ↦ ‖complexPowerInjection (admittanceMatrix G B)
            (polarVoltage (voltageCoord (x k)) (angleCoord (x k))) - complexLoad sR sI‖) fStar r ∧
          ConvergesRLinearlyTo (fun k ↦ ‖complexPowerInjection (admittanceMatrix G B)
            (polarVoltage (voltageCoord (x k)) (angleCoord (x k))) - complexLoad sR sI‖) fStar) ∧
        (q < 2 → (∃ C_rate > 0, ∃ K : ℕ, ∀ k ≥ max K 1,
            ‖complexPowerInjection (admittanceMatrix G B)
                (polarVoltage (voltageCoord (x k)) (angleCoord (x k))) - complexLoad sR sI‖ -
              fStar ≤ C_rate / (k : ℝ) ^ (q / (2 - q))) ∧
          ((fun k : ℕ ↦ ‖complexPowerInjection (admittanceMatrix G B)
              (polarVoltage (voltageCoord (x k)) (angleCoord (x k))) - complexLoad sR sI‖ -
            fStar) =O[atTop] (fun k : ℕ ↦ 1 / (k : ℝ) ^ (q / (2 - q)))))) := by
  have hbox_comp := isCompact_powerFlowBox N uMin uMax
  obtain ⟨hne, _, hcomp, _⟩ :=
    nonempty_mpgnLimitSet_of_isCompact hbox_comp fun k ↦ powerFlow_mpgn_mem_box hseq k
  have hkl' : HasKLPropertyOn (constrainedLSObjective (powerFlowResidual G B sR sI)
      (powerFlowBox N uMin uMax)) (mpgnLimitSet x) fStar δ_kl ε_kl q σ_q := by
    rwa [← powerFlowObjective_def]
  have hrates := mpgn_kl_convergence_rates_of_isCompact hass hseq hbox_comp hkl'
  simp_rw [← powerFlowObjective_def] at hrates
  have hmis_pt (k : ℕ) : ‖complexPowerInjection (admittanceMatrix G B)
      (polarVoltage (voltageCoord (x k)) (angleCoord (x k))) - complexLoad sR sI‖ =
      (powerFlowObjective G B sR sI uMin uMax (x k)).toReal := by
    rw [norm_complexPowerInjection_sub_eq_norm_powerFlowResidual,
      packPowerFlowState_voltageCoord_angleCoord,
      toReal_powerFlowObjective_of_mem (powerFlow_mpgn_mem_box hseq k)]
  refine ⟨⟨hne, hcomp⟩, hrates, ?_⟩; simp_rw [hmis_pt]; exact hrates
end MPGNKLConvergence

/-! ### 4. Unbounded-Trajectory Counterexample and 2D Singular-Jacobian KL Witnesses -/

section CounterexampleAndWitnesses
private lemma euclid_single_coord {n : ℕ} (i j : Fin n) (a : ℝ) :
    (EuclideanSpace.single i a) j = if j = i then a else 0 := by
  change (PiLp.single (β := fun _ : Fin n ↦ ℝ) 2 i a).ofLp j = _
  rw [PiLp.ofLp_single, Pi.single_apply]
private lemma fin1_eq_smul_single (x : EuclideanSpace ℝ (Fin 1)) :
    x = (x 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
  PiLp.ext fun i ↦ by
    rcases Subsingleton.elim i 0 with rfl
    change x 0 = x 0 * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0; rw [euclid_single_coord]; simp
private lemma fin1_smul_single_coord (t : ℝ) :
    (t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = t := by
  change t * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = t; rw [euclid_single_coord]; simp
private lemma fin1_norm_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  conv_lhs => rw [fin1_eq_smul_single x]
  rw [norm_smul, (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0, mul_one, Real.norm_eq_abs]
private lemma ratMap_deriv_lipschitz :
    let φ : ℝ → ℝ := fun t ↦ t / (t ^ 2 + 1); let ψ : ℝ → ℝ := fun t ↦ (1 - t ^ 2) / (t ^ 2 + 1) ^ 2
    (∀ t, HasDerivAt φ (ψ t) t) ∧ ∀ s t, |ψ s - ψ t| ≤ 4 * |s - t| := by
  intro φ ψ; have hden_pos (t : ℝ) : 0 < t ^ 2 + 1 := by positivity
  have hsq_deriv (t : ℝ) : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t :=
    ((hasDerivAt_id' t).pow 2).congr_deriv (by ring)
  have hφ (t : ℝ) : HasDerivAt φ (ψ t) t :=
    ((hasDerivAt_id' t).div ((hsq_deriv t).add_const 1) (hden_pos t).ne').congr_deriv
      (by dsimp [ψ]; ring)
  have hψ (t : ℝ) : HasDerivAt ψ ((2 * t * (t ^ 2 - 3)) / (t ^ 2 + 1) ^ 3) t := by
    have hnum : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * t) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hsq_deriv t)).congr_deriv (by ring)
    have hden : HasDerivAt (fun u : ℝ ↦ (u ^ 2 + 1) ^ 2) (4 * t * (t ^ 2 + 1)) t :=
      (((hsq_deriv t).add_const 1).pow 2).congr_deriv (by ring)
    exact (hnum.div hden (pow_pos (hden_pos t) 2).ne').congr_deriv
      (by field_simp [(hden_pos t).ne']; ring)
  have hψ_bound (t : ℝ) : ‖(2 * t * (t ^ 2 - 3)) / (t ^ 2 + 1) ^ 3‖ ≤ 4 := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (hden_pos t) 3),
      div_le_iff₀ (pow_pos (hden_pos t) 3)]
    have h1 : |2 * t| ≤ t ^ 2 + 1 :=
      abs_le.2 ⟨by nlinarith [sq_nonneg (t + 1)], by nlinarith [sq_nonneg (t - 1)]⟩
    have h2 : |t ^ 2 - 3| ≤ 3 * (t ^ 2 + 1) :=
      abs_le.2 ⟨by nlinarith [sq_nonneg t], by nlinarith [sq_nonneg t]⟩
    have h3 : |2 * t * (t ^ 2 - 3)| ≤ 3 * (t ^ 2 + 1) ^ 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg (2 * t), abs_nonneg (t ^ 2 - 3)]
    nlinarith [sq_nonneg t, pow_pos (hden_pos t) 3]
  exact ⟨hφ, fun s t ↦ by
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ ↦ (hψ u).hasDerivWithinAt) (fun u _ ↦ hψ_bound u) (mem_univ t) (mem_univ s)⟩
private lemma ratMap_mpgn_trajectory :
    let E := EuclideanSpace ℝ (Fin 1); let e₀ : E := EuclideanSpace.single (0 : Fin 1) 1
    let F : E → E := fun z ↦ (z 0 / (z 0 ^ 2 + 1)) • e₀
    let x₀ : E := (2 : ℝ) • e₀; let x : ℕ → E := mpgnConstSeq F Set.univ 5 x₀
    SatisfiesMPGNAssumption 4 F Set.univ ∧ IsMPGNSequence F Set.univ 4 5 1 x (fun _ ↦ 5) ∧
      ∀ k, 2 ≤ x k 0 ∧ (x k 0) ^ 3 ≤ (k : ℝ) + 8 ∧
        x (k + 1) 0 = x k 0 + ((x k 0) ^ 2 - 1) / (5 * ((x k 0) ^ 2 + 1) ^ 2) := by
  intro E e₀ F x₀ x; let ψ : ℝ → ℝ := fun t ↦ (1 - t ^ 2) / (t ^ 2 + 1) ^ 2
  obtain ⟨hφ_deriv, hψ_lip⟩ := ratMap_deriv_lipschitz
  let p₀ : E →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hfderiv (z : E) : HasFDerivAt F ((ψ (z 0)) • ContinuousLinearMap.id ℝ E) z := by
    refine (((hφ_deriv (p₀ z)).comp_hasFDerivAt z p₀.hasFDerivAt).smul_const e₀).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, p₀]
    conv_rhs => rw [fin1_eq_smul_single v]
    rw [smul_smul]; rfl
  have hass : SatisfiesMPGNAssumption 4 F Set.univ := by
    refine satisfiesMPGNAssumption_iff_nonempty.2 ⟨isClosed_univ, convex_univ,
      ⟨by norm_num, fun z ↦ (hfderiv z).differentiableAt, fun z₁ _ z₂ _ ↦ ?_⟩, ⟨0, mem_univ 0⟩⟩
    rw [(hfderiv z₁).fderiv, (hfderiv z₂).fderiv, ← sub_smul]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    change ‖(ψ (z₁ 0) - ψ (z₂ 0)) • v‖ ≤ 4 * ‖z₁ - z₂‖ * ‖v‖; rw [norm_smul, Real.norm_eq_abs]
    have hlip := hψ_lip (z₁ 0) (z₂ 0)
    rw [show |z₁ 0 - z₂ 0| = ‖z₁ - z₂‖ by
      rw [fin1_norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply]] at hlip
    exact mul_le_mul_of_nonneg_right hlip (norm_nonneg v)
  have hseq : IsMPGNSequence F Set.univ 4 5 1 x (fun _ ↦ 5) := by
    simpa [x, show (4 : ℝ) + 1 = 5 by norm_num] using isMPGNSequence_const hass (mem_univ x₀)
      (L₀ := 5) (δ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hstep_formula {t : ℝ} (ht : 2 ≤ t) :
      mpgnStep F Set.univ 5 (t • e₀) = (t + (t ^ 2 - 1) / (5 * (t ^ 2 + 1) ^ 2)) • e₀ := by
    set a : ℝ := t / (t ^ 2 + 1); set b : ℝ := (t ^ 2 - 1) / (t ^ 2 + 1) ^ 2
    rw [← (show b / 5 = (t ^ 2 - 1) / (5 * (t ^ 2 + 1) ^ 2) by
      dsimp [b]; field_simp [(by positivity : (t ^ 2 + 1) ^ 2 ≠ 0)])]; symm
    rw [eq_mpgnStep_iff_isMinOn ⟨0, mem_univ 0⟩ isClosed_univ convex_univ (by norm_num)]
    refine ⟨mem_univ _, isMinOn_iff.2 fun y _ ↦ ?_⟩
    have ht0 : (t • e₀) 0 = t := fin1_smul_single_coord t
    have hFt : F (t • e₀) = a • e₀ := by simp [F, ht0, a]
    have hJt : fderiv ℝ F (t • e₀) = (-b) • ContinuousLinearMap.id ℝ E := by
      rw [(hfderiv (t • e₀)).fderiv, ht0]; congr 1; dsimp [ψ, b]; ring
    have heval (w : E) : mpgnModel F 5 (t • e₀) w =
        |a - b * (w 0 - t)| + (5 / 2) * (w 0 - t) ^ 2 := by
      rw [mpgnModel_def, hFt, hJt]
      have hw : w - t • e₀ = (w 0 - t) • e₀ := by
        conv_lhs => rw [fin1_eq_smul_single w]
        change (w 0) • e₀ - t • e₀ = (w 0 - t) • e₀; rw [sub_smul]
      have hlin : a • e₀ + ((-b) • ContinuousLinearMap.id ℝ E) (w - t • e₀) =
          (a - b * (w 0 - t)) • e₀ := by
        rw [hw]; change a • e₀ + (-b) • ((w 0 - t) • e₀) = _; module
      rw [hlin, hw, fin1_norm_eq_abs, fin1_norm_eq_abs, fin1_smul_single_coord,
        fin1_smul_single_coord, sq_abs]
    have hab_pos : 0 < a - b ^ 2 / 5 := by
      rw [show a - b ^ 2 / 5 = (5 * t * (t ^ 2 + 1) ^ 3 - (t ^ 2 - 1) ^ 2) /
        (5 * (t ^ 2 + 1) ^ 4) by dsimp [a, b]; field_simp [(by positivity : t ^ 2 + 1 ≠ 0)]]
      exact div_pos (by nlinarith [sq_nonneg (t - 2), sq_nonneg t]) (by positivity)
    rw [heval ((t + b / 5) • e₀), heval y, fin1_smul_single_coord, add_sub_cancel_left,
      show a - b * (b / 5) = a - b ^ 2 / 5 by ring, abs_of_pos hab_pos]
    nlinarith [le_abs_self (a - b * (y 0 - t)), sq_nonneg ((y 0 - t) - b / 5)]
  have hsucc_eq {m : ℕ} (htm : 2 ≤ x m 0) :
      x (m + 1) 0 = x m 0 + ((x m 0) ^ 2 - 1) / (5 * ((x m 0) ^ 2 + 1) ^ 2) := by
    have hx_eq : x (m + 1) = (x m 0 + ((x m 0) ^ 2 - 1) / (5 * ((x m 0) ^ 2 + 1) ^ 2)) • e₀ := by
      change mpgnStep F Set.univ 5 (x m) = _; conv_lhs => rw [fin1_eq_smul_single (x m)]
      exact hstep_formula htm
    rw [hx_eq]; exact fin1_smul_single_coord _
  have hinv (m : ℕ) : 2 ≤ x m 0 ∧ (x m 0) ^ 3 ≤ (m : ℝ) + 8 := by
    induction m with
    | zero =>
      dsimp only [x]; rw [mpgnConstSeq_zero, show x₀ 0 = 2 from fin1_smul_single_coord 2]; norm_num
    | succ m ih =>
      rcases ih with ⟨htm, hcub⟩; set t : ℝ := x m 0
      set h : ℝ := (t ^ 2 - 1) / (5 * (t ^ 2 + 1) ^ 2)
      have hh_pos : 0 < h := div_pos (by nlinarith) (by positivity)
      have hh_t2 : 5 * t ^ 2 * h ≤ 1 := by
        dsimp [h]; rw [mul_div_assoc', div_le_one (by positivity)]; nlinarith [sq_nonneg t]
      have hh_le1 : h ≤ 1 := by nlinarith
      have hstep_cub : (t + h) ^ 3 ≤ t ^ 3 + 1 := by
        have hfac : (t + h) ^ 3 - t ^ 3 = h * (3 * t ^ 2 + 3 * t * h + h ^ 2) := by ring
        have hquad : 3 * t ^ 2 + 3 * t * h + h ^ 2 ≤ 5 * t ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hquad hh_pos.le]
      rw [hsucc_eq htm]; exact ⟨by linarith, by push_cast; linarith⟩
  exact ⟨hass, hseq, fun k ↦ ⟨(hinv k).1, (hinv k).2, hsucc_eq (hinv k).1⟩⟩

/-- **Counterexample to linear `KL` convergence without iterate boundedness**: on
`E = EuclideanSpace ℝ (Fin 1)` with `C = Set.univ`, `F x = (x 0 / (x 0 ^ 2 + 1)) • e₀`, `L_F = 4`,
`L₀ = 5`, `δ = 1`, `M = fun _ ↦ 5`, and `x₀ = 2 • e₀`, `SatisfiesMPGNAssumption 4 F Set.univ` holds,
`0` is a global minimizer with `F 0 = 0`, `x = mpgnConstSeq F Set.univ 5 x₀` is a valid
`IsMPGNSequence`, `mpgnLimitSet x = ∅`, and `HasKLPropertyOn` holds on `mpgnLimitSet x` with
exponent `q = 2 ≥ 2`, yet `(constrainedLSObjective F Set.univ (x k)).toReal → 0` strictly
sublinearly (neither R-linearly nor Q-linearly for any `r`). -/
theorem erratum_thm2_unbounded_counterexample :
    let E := EuclideanSpace ℝ (Fin 1); let e₀ : E := EuclideanSpace.single (0 : Fin 1) 1
    let F : E → E := fun z ↦ (z 0 / (z 0 ^ 2 + 1)) • e₀
    let x₀ : E := (2 : ℝ) • e₀; let x : ℕ → E := mpgnConstSeq F Set.univ 5 x₀
    SatisfiesMPGNAssumption 4 F Set.univ ∧
      IsMinOn (constrainedLSObjective F Set.univ) Set.univ 0 ∧
      IsMPGNSequence F Set.univ 4 5 1 x (fun _ ↦ 5) ∧ mpgnLimitSet x = ∅ ∧
      HasKLPropertyOn (constrainedLSObjective F Set.univ) (mpgnLimitSet x) 0 1 1 2 1 ∧
      Tendsto (fun k ↦ (constrainedLSObjective F Set.univ (x k)).toReal) atTop (𝓝 0) ∧
      ¬ ConvergesRLinearlyTo (fun k ↦ (constrainedLSObjective F Set.univ (x k)).toReal) 0 ∧
      ∀ r, ¬ ConvergesQLinearlyTo (fun k ↦ (constrainedLSObjective F Set.univ (x k)).toReal)
        0 r := by
  intro E e₀ F x₀ x; obtain ⟨hass, hseq, hrec_coord⟩ := ratMap_mpgn_trajectory
  have hmin0 : IsMinOn (constrainedLSObjective F Set.univ) Set.univ 0 := isMinOn_univ_iff.2
    fun y ↦ by
      rw [show constrainedLSObjective F Set.univ 0 = 0 by
        rw [constrainedLSObjective_of_mem (mem_univ 0)]; simp [F]]
      exact constrainedLSObjective_nonneg F Set.univ y
  have ht_atTop : Tendsto (fun k ↦ x k 0) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b; set B : ℝ := max b 2
    set η : ℝ := 3 / (5 * (B ^ 2 + 1) ^ 2)
    have hη_pos : 0 < η := div_pos (by norm_num) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_norm_sub_mpgn hass hseq) (Iio_mem_nhds hη_pos))
    refine ⟨N, fun k hk ↦ ?_⟩
    have hlt : ‖x (k + 1) - x k‖ < η := hN k hk; rcases hrec_coord k with ⟨htk, _, hsucc⟩
    change 2 ≤ x k 0 at htk
    change x (k + 1) 0 = x k 0 + ((x k 0) ^ 2 - 1) / (5 * ((x k 0) ^ 2 + 1) ^ 2) at hsucc
    rw [fin1_norm_eq_abs, WithLp.ofLp_sub, Pi.sub_apply, hsucc, add_sub_cancel_left,
      abs_of_pos (div_pos (by nlinarith) (by positivity))] at hlt
    by_contra hnb; push Not at hnb; have htB : x k 0 ≤ B := hnb.le.trans (le_max_left b 2)
    have hge : η ≤ ((x k 0) ^ 2 - 1) / (5 * ((x k 0) ^ 2 + 1) ^ 2) := by
      dsimp [η]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : (x k 0) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by linarith) htB 2
      have hpow : 5 * ((x k 0) ^ 2 + 1) ^ 2 ≤ 5 * (B ^ 2 + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by norm_num)
      exact mul_le_mul (by nlinarith) hpow (by positivity) (by nlinarith)
    linarith
  have hempty : mpgnLimitSet x = ∅ := by
    ext z; simp only [mem_mpgnLimitSet_iff, mem_empty_iff_false, iff_false]
    rintro ⟨φ, hφ, hlim⟩
    have hlim0 := ((EuclideanSpace.proj (0 : Fin 1)).continuous.tendsto z).comp hlim
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hlim0.eventually (Iio_mem_nhds (lt_add_one (z 0))))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
      ((ht_atTop.comp hφ.tendsto_atTop).eventually (Ici_mem_atTop (z 0 + 1)))
    linarith [show x (φ (max N₁ N₂)) 0 < z 0 + 1 from hN₁ _ (le_max_left _ _),
      show z 0 + 1 ≤ x (φ (max N₁ N₂)) 0 from hN₂ _ (le_max_right _ _)]
  have hkl : HasKLPropertyOn (constrainedLSObjective F Set.univ) (mpgnLimitSet x) 0 1 1 2 1 := by
    rw [hempty, hasKLPropertyOn_iff]
    refine ⟨isProper_constrainedLSObjective ⟨0, mem_univ 0⟩,
      lowerSemicontinuous_constrainedLSObjective isClosed_univ
        hass.lipschitzJacobian.differentiable.continuous.continuousOn,
      isCompact_empty, fun _ hz ↦ hz.elim, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    rintro _ ⟨_, ⟨⟩, _⟩
  set fSeq : ℕ → ℝ := fun k ↦ (constrainedLSObjective F Set.univ (x k)).toReal
  have hf_eval (k : ℕ) : fSeq k = x k 0 / ((x k 0) ^ 2 + 1) := by
    dsimp [fSeq]; rw [toReal_constrainedLSObjective_of_mem (mem_univ _), fin1_norm_eq_abs]
    change |((x k 0 / ((x k 0) ^ 2 + 1)) • e₀) 0| = _
    rw [fin1_smul_single_coord]; have htk := (hrec_coord k).1
    exact abs_of_pos (div_pos (by linarith) (by positivity))
  have hf_nn (k : ℕ) : 0 ≤ fSeq k := by
    rw [hf_eval k]; have htk := (hrec_coord k).1; exact div_nonneg (by linarith) (by positivity)
  have hf_lim : Tendsto fSeq atTop (𝓝 0) := by
    refine squeeze_zero hf_nn (fun k ↦ ?_)
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop ht_atTop)
    rw [hf_eval k]; have htk := (hrec_coord k).1
    rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
  have hnot_rlin : ¬ ConvergesRLinearlyTo fSeq 0 := by
    rw [convergesRLinearlyTo_iff]; rintro ⟨μ, ⟨hμ0, hμ1⟩, C, hC, k₀, hk₀⟩
    have hlow_all (k : ℕ) : 1 ≤ 8 * ((k : ℝ) + 8) * (fSeq k) ^ 3 := by
      rcases hrec_coord k with ⟨htk, hcub, _⟩
      have hf_ge : 1 / (2 * x k 0) ≤ fSeq k := by
        rw [hf_eval k, div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith
      have h1 : 1 ≤ 8 * (x k 0) ^ 3 * (fSeq k) ^ 3 := by
        have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hf_ge 3)
          (by positivity : 0 ≤ 8 * (x k 0) ^ 3)
        rwa [show 8 * (x k 0) ^ 3 * (1 / (2 * x k 0)) ^ 3 = 1 by
          field_simp [(by linarith : x k 0 ≠ 0)]; ring] at hm
      nlinarith [mul_le_mul_of_nonneg_right hcub (pow_nonneg (hf_nn k) 3)]
    set q : ℝ := μ ^ 3; have hq0 : 0 < q := pow_pos hμ0 3
    have hq1 : q < 1 := by simpa [q] using pow_lt_pow_left₀ hμ1 hμ0.le (by decide : 3 ≠ 0)
    have hlim_poly : Tendsto (fun k : ℕ ↦ 8 * C ^ 3 * (((k : ℝ) ^ 1 * q ^ k) + 8 * q ^ k))
        atTop (𝓝 0) := by
      simpa using ((tendsto_pow_const_mul_const_pow_of_lt_one 1 hq0.le hq1).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul 8)).const_mul (8 * C ^ 3)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim_poly.eventually (Iio_mem_nhds zero_lt_one))
    set m : ℕ := max k₀ N
    have hfk_le : fSeq m ≤ C * μ ^ m := by
      have hd := hk₀ m (le_max_left _ _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nn m)] at hd
    have hpow_le : (fSeq m) ^ 3 ≤ C ^ 3 * q ^ m :=
      (pow_le_pow_left₀ (hf_nn m) hfk_le 3).trans_eq (by dsimp [q]; ring)
    have hub : 1 ≤ 8 * C ^ 3 * (((m : ℝ) ^ 1 * q ^ m) + 8 * q ^ m) :=
      (hlow_all m).trans ((mul_le_mul_of_nonneg_left hpow_le
        (by positivity : 0 ≤ 8 * ((m : ℝ) + 8))).trans_eq (by ring))
    linarith [show 8 * C ^ 3 * (((m : ℝ) ^ 1 * q ^ m) + 8 * q ^ m) < 1 from
      hN m (le_max_right _ _)]
  exact ⟨hass, hmin0, hseq, hempty, hkl, hf_lim, hnot_rlin,
    fun r hq ↦ hnot_rlin hq.convergesRLinearlyTo⟩

section TwoDimSingularBox
private def unitBox2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 0 ∈ Set.Icc (-1) 1 ∧ z 1 ∈ Set.Icc (-1) 1}
private lemma unitBox2D_props :
    IsClosed unitBox2D ∧ Convex ℝ unitBox2D ∧ IsCompact unitBox2D := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have heq : unitBox2D = (p₀ ⁻¹' Set.Icc (-1) 1) ∩ (p₁ ⁻¹' Set.Icc (-1) 1) := rfl
  have hclosed : IsClosed unitBox2D := heq ▸
    (isClosed_Icc.preimage p₀.continuous).inter (isClosed_Icc.preimage p₁.continuous)
  have hconv : Convex ℝ unitBox2D := heq ▸
    ((convex_Icc (-1) 1).linear_preimage p₀.toLinearMap).inter
      ((convex_Icc (-1) 1).linear_preimage p₁.toLinearMap)
  refine ⟨hclosed, hconv, Metric.isCompact_iff_isClosed_bounded.2 ⟨hclosed,
    (Metric.isBounded_iff_subset_closedBall 0).2 ⟨2, fun z hz ↦ ?_⟩⟩⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖z‖ ^ 2 ≤ 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
private lemma coord0_abs_le_norm_2D (v : EuclideanSpace ℝ (Fin 2)) : |v 0| ≤ ‖v‖ := by
  have hsq : (v 0) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (v 1)]
  exact (abs_le_of_sq_le_sq' (by rwa [sq_abs]) (norm_nonneg v)).2
private lemma powerCoordMap_subdiff_lower_bound {m : ℕ} (hm : m = 2 ∨ m = 3) :
    let E := EuclideanSpace ℝ (Fin 2); let e₀ : E := EuclideanSpace.single (0 : Fin 2) 1
    let F : E → E := fun z ↦ ((z 0) ^ m) • e₀; let f := constrainedLSObjective F unitBox2D
    ∀ z g, g ∈ hilbertLimitingSubdiff f z → (m : ℝ) * |z 0| ^ (m - 1) ≤ ‖g‖ := by
  intro E e₀ F f; have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0
  have hf_val {w : E} (hw : w ∈ unitBox2D) : (f w).toReal = |w 0| ^ m := by
    dsimp [f]; rw [toReal_constrainedLSObjective_of_mem hw]
    simp only [F, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_pow]
  have hfrechet {u g : E} (hg : g ∈ hilbertFrechetSubdiff f u) :
      (m : ℝ) * |u 0| ^ (m - 1) ≤ ‖g‖ := by
    rcases mem_hilbertFrechetSubdiff_iff_eventually.1 hg with ⟨_, htop, hev⟩
    have huC : u ∈ unitBox2D := not_not.1 (constrainedLSObjective_eq_top_iff.not.1 htop)
    by_cases hu0 : u 0 = 0
    · rcases hm with rfl | rfl <;> simp [hu0, norm_nonneg g]
    · have habs_pos : 0 < |u 0| := abs_pos.2 hu0; have habs_le1 : |u 0| ≤ 1 := abs_le.2 huC.1
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨r, hr_pos, hr_ball⟩ :=
        Metric.eventually_nhds_iff_ball.1 (hev (ε / 4) (by positivity))
      set s : ℝ := min (1 / 2) (min (r / (2 * |u 0|)) (ε / 12))
      have hs_pos : 0 < s := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
      have hs_lt1 : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have hs_eps : s ≤ ε / 12 := (min_le_right _ _).trans (min_le_right _ _)
      let y : E := u - (s * u 0) • e₀
      have hy0 : y 0 = (1 - s) * u 0 := by
        change u 0 - (s * u 0) * e₀ 0 = _; rw [euclid_single_coord]; simp; ring
      have hy1 : y 1 = u 1 := by
        change u 1 - (s * u 0) * e₀ 1 = _; rw [euclid_single_coord]; simp
      have hyC : y ∈ unitBox2D := ⟨by
        rw [hy0]; exact ⟨by nlinarith [huC.1.1, huC.1.2], by nlinarith [huC.1.1, huC.1.2]⟩,
        by rw [hy1]; exact huC.2⟩
      have hyu_eq : y - u = (-(s * u 0)) • e₀ := by simp [y, neg_smul]
      have hyu_norm : ‖y - u‖ = s * |u 0| := by
        rw [hyu_eq, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_neg, abs_mul,
          abs_of_pos hs_pos]
      have hy_ball : y ∈ Metric.ball u r := by
        rw [Metric.mem_ball, dist_eq_norm, hyu_norm]
        have hs_r : s ≤ r / (2 * |u 0|) := (min_le_right _ _).trans (min_le_left _ _)
        have hm1 := mul_le_mul_of_nonneg_right hs_r habs_pos.le
        rw [show r / (2 * |u 0|) * |u 0| = r / 2 by field_simp [habs_pos.ne']] at hm1; linarith
      have hineq := hr_ball y hy_ball
      rw [show f y = (‖F y‖ : EReal) from constrainedLSObjective_of_mem hyC,
        EReal.coe_le_coe_iff, ← toReal_constrainedLSObjective_of_mem hyC, hf_val huC, hf_val hyC,
        hy0, abs_mul, abs_of_pos (sub_pos.2 hs_lt1), mul_pow, hyu_norm] at hineq
      have hinner : -⟪g, y - u⟫_ℝ ≤ s * |u 0| * ‖g‖ := by
        rw [hyu_eq, real_inner_smul_right, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
          show -(-(s * u 0) * g 0) = s * (u 0 * g 0) by ring]
        exact (le_abs_self _).trans ((by rw [abs_mul, abs_of_pos hs_pos, abs_mul, mul_assoc] :
          |s * (u 0 * g 0)| = s * |u 0| * |g 0|).trans_le
          (mul_le_mul_of_nonneg_left (coord0_abs_le_norm_2D g) (by positivity)))
      rcases hm with rfl | rfl
      · have h1 : (2 - s) * |u 0| ≤ ‖g‖ + ε / 4 := le_of_mul_le_mul_left
          (show s * |u 0| * ((2 - s) * |u 0|) ≤ s * |u 0| * (‖g‖ + ε / 4) by linarith)
          (mul_pos hs_pos habs_pos)
        change (2 : ℝ) * |u 0| ^ 1 ≤ ‖g‖ + ε; rw [pow_one]
        nlinarith [mul_le_mul_of_nonneg_left habs_le1 hs_pos.le]
      · have h1 : (3 - 3 * s + s ^ 2) * |u 0| ^ 2 ≤ ‖g‖ + ε / 4 := le_of_mul_le_mul_left
          (show s * |u 0| * ((3 - 3 * s + s ^ 2) * |u 0| ^ 2) ≤ s * |u 0| * (‖g‖ + ε / 4) by
            linarith) (mul_pos hs_pos habs_pos)
        change (3 : ℝ) * |u 0| ^ 2 ≤ ‖g‖ + ε; have hu2_le1 : |u 0| ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg s, mul_le_mul_of_nonneg_left hu2_le1 hs_pos.le]
  intro z g hg; rcases mem_hilbertLimitingSubdiff_iff.1 hg with ⟨_, _, u, gSeq, hmem, hu_lim, _, hg⟩
  have hu0_lim : Tendsto (fun k ↦ (m : ℝ) * |u k 0| ^ (m - 1)) atTop
      (𝓝 ((m : ℝ) * |z 0| ^ (m - 1))) :=
    (((continuous_abs.tendsto (z 0)).comp
      (((EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto z).comp hu_lim)).pow (m - 1)).const_mul
      (m : ℝ)
  exact le_of_tendsto_of_tendsto hu0_lim hg.norm (Eventually.of_forall fun k ↦ hfrechet (hmem k))

private lemma powerCoordMap_mpgn_setup {m : ℕ} {L_F q σ_q : ℝ}
    (hm : (m = 2 ∧ L_F = 2 ∧ q = 2 ∧ σ_q = 1 / 4) ∨ (m = 3 ∧ L_F = 6 ∧ q = 3 / 2 ∧ σ_q = 1)) :
    let E := EuclideanSpace ℝ (Fin 2); let e₀ : E := EuclideanSpace.single (0 : Fin 2) 1
    let e₁ : E := EuclideanSpace.single (1 : Fin 2) 1; let F : E → E := fun z ↦ ((z 0) ^ m) • e₀
    let x₀ : E := (1 / 2 : ℝ) • e₀ + (1 / 3 : ℝ) • e₁
    let x : ℕ → E := mpgnConstSeq F unitBox2D (L_F + L_F / 2) x₀
    0 < L_F ∧ x₀ 0 = 1 / 2 ∧ x₀ 1 = 1 / 3 ∧
      SatisfiesMPGNAssumption L_F F unitBox2D ∧ IsCompact unitBox2D ∧
      (∀ z : E, ¬ Function.Injective (fderiv ℝ F z)) ∧
      IsMPGNSequence F unitBox2D L_F L_F (L_F / 2) x (fun _ ↦ L_F + L_F / 2) ∧
      x 0 = x₀ ∧ x 1 ≠ x₀ ∧ 0 < ‖F x₀‖ ∧ ‖F (x 1)‖ < ‖F x₀‖ ∧
      HasKLPropertyOn (constrainedLSObjective F unitBox2D) (mpgnLimitSet x) 0 1 1 q σ_q := by
  intro E e₀ e₁ F x₀ x; obtain ⟨hC_closed, hC_conv, hC_comp⟩ := unitBox2D_props
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0
  let p₀ : E →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hx₀0 : x₀ 0 = 1 / 2 := by
    change (1 / 2 : ℝ) * e₀ 0 + (1 / 3 : ℝ) * e₁ 0 = 1 / 2
    rw [euclid_single_coord, euclid_single_coord]; norm_num
  have hx₀1 : x₀ 1 = 1 / 3 := by
    change (1 / 2 : ℝ) * e₀ 1 + (1 / 3 : ℝ) * e₁ 1 = 1 / 3
    rw [euclid_single_coord, euclid_single_coord]; norm_num
  have hx₀C : x₀ ∈ unitBox2D := ⟨by rw [hx₀0]; constructor <;> norm_num,
    by rw [hx₀1]; constructor <;> norm_num⟩
  have hfderiv (z : E) : HasFDerivAt F (((m : ℝ) * (z 0) ^ (m - 1)) • p₀.smulRight e₀) z := by
    refine (((hasDerivAt_pow m (p₀ z)).comp_hasFDerivAt z p₀.hasFDerivAt).smul_const
      e₀).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, p₀, smul_smul]; rfl
  have hsing (z : E) : ¬ Function.Injective (fderiv ℝ F z) := fun hinj ↦ by
    have happ : fderiv ℝ F z e₁ = fderiv ℝ F z 0 := by
      rw [(hfderiv z).fderiv, map_zero]
      simp only [smul_apply, ContinuousLinearMap.smulRight_apply, p₀]
      have he10 : (EuclideanSpace.proj (0 : Fin 2)) e₁ = 0 := by
        change e₁ 0 = 0; rw [euclid_single_coord]; simp
      rw [he10, zero_smul, smul_zero]
    have h1 : e₁ 1 = 0 := by rw [hinj happ]; rfl
    rw [euclid_single_coord] at h1; norm_num at h1
  have hLF_pos : 0 < L_F := by rcases hm with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> norm_num
  have hass : SatisfiesMPGNAssumption L_F F unitBox2D := by
    refine satisfiesMPGNAssumption_iff_nonempty.2 ⟨hC_closed, hC_conv,
      ⟨hLF_pos.le, fun z ↦ (hfderiv z).differentiableAt, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩, ⟨x₀, hx₀C⟩⟩
    rw [(hfderiv z₁).fderiv, (hfderiv z₂).fderiv, ← sub_smul]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    change ‖((m : ℝ) * (z₁ 0) ^ (m - 1) - (m : ℝ) * (z₂ 0) ^ (m - 1)) • (v 0 • e₀)‖ ≤
      L_F * ‖z₁ - z₂‖ * ‖v‖
    rw [smul_smul, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_mul]
    have hdiff_le : |(m : ℝ) * (z₁ 0) ^ (m - 1) - (m : ℝ) * (z₂ 0) ^ (m - 1)| ≤
        L_F * ‖z₁ - z₂‖ := by
      have hd : |z₁ 0 - z₂ 0| ≤ ‖z₁ - z₂‖ := coord0_abs_le_norm_2D (z₁ - z₂)
      rcases hm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · change |(2 : ℝ) * (z₁ 0) ^ 1 - (2 : ℝ) * (z₂ 0) ^ 1| ≤ 2 * ‖z₁ - z₂‖
        rw [pow_one, pow_one, show 2 * z₁ 0 - 2 * z₂ 0 = 2 * (z₁ 0 - z₂ 0) by ring,
          abs_mul, abs_of_pos two_pos]
        exact mul_le_mul_of_nonneg_left hd zero_le_two
      · change |(3 : ℝ) * (z₁ 0) ^ 2 - (3 : ℝ) * (z₂ 0) ^ 2| ≤ 6 * ‖z₁ - z₂‖
        have hsum : |z₁ 0 + z₂ 0| ≤ 2 := abs_le.2 ⟨by linarith [hz₁.1.1, hz₂.1.1],
          by linarith [hz₁.1.2, hz₂.1.2]⟩
        rw [show 3 * (z₁ 0) ^ 2 - 3 * (z₂ 0) ^ 2 = 3 * (z₁ 0 + z₂ 0) * (z₁ 0 - z₂ 0) by ring,
          abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        nlinarith [abs_nonneg (z₁ 0 - z₂ 0), abs_nonneg (z₁ 0 + z₂ 0)]
    exact mul_le_mul hdiff_le (coord0_abs_le_norm_2D v) (abs_nonneg _) (by positivity)
  have hseq : IsMPGNSequence F unitBox2D L_F L_F (L_F / 2) x (fun _ ↦ L_F + L_F / 2) :=
    isMPGNSequence_const hass hx₀C hLF_pos (by linarith) (half_pos hLF_pos) (by linarith)
  have hm_or : m = 2 ∨ m = 3 := hm.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hsub_lb := powerCoordMap_subdiff_lower_bound hm_or
  have hx1_ne : x 1 ≠ x₀ := fun hx1 ↦ by
    have hconst (k : ℕ) : x k = x₀ := by
      induction k with
      | zero => rfl
      | succ k ih => change mpgnStep F unitBox2D (L_F + L_F / 2) (x k) = x₀; rw [ih]; exact hx1
    have hlb := hsub_lb x₀ 0 (zero_mem_hilbertLimitingSubdiff_of_tendsto_subseq hass hseq
      strictMono_id (tendsto_const_nhds.congr fun k ↦ (hconst k).symm)).2
    rcases hm_or with rfl | rfl <;> (rw [hx₀0, norm_zero] at hlb; norm_num at hlb)
  have hFx0_pos : 0 < ‖F x₀‖ := by
    rcases hm_or with rfl | rfl <;> simp [F, hx₀0, norm_smul, he₀_norm]
  have hdesc1 : ‖F (x 1)‖ < ‖F x₀‖ := by
    have hd := mpgn_descent_step hass hseq 0
    have hpos : 0 < (L_F / 2 / 2) * ‖x 1 - x₀‖ ^ 2 :=
      mul_pos (by positivity) (sq_pos_of_pos (norm_sub_pos_iff.2 hx1_ne))
    change (L_F / 2 / 2) * ‖x 1 - x₀‖ ^ 2 ≤ ‖F x₀‖ - ‖F (x 1)‖ at hd; linarith
  have hkl : HasKLPropertyOn (constrainedLSObjective F unitBox2D) (mpgnLimitSet x) 0 1 1 q σ_q := by
    rw [hasKLPropertyOn_iff_forall_mem_subdiff]
    refine ⟨isProper_constrainedLSObjective ⟨x₀, hx₀C⟩,
      lowerSemicontinuous_constrainedLSObjective hC_closed
        hass.lipschitzJacobian.differentiable.continuous.continuousOn,
      (nonempty_mpgnLimitSet_of_isCompact hC_comp (hseq.mem_C hass.isClosed hass.convex)).2.2.1,
      fun z hz ↦ ?_, by norm_num, by norm_num,
      by rcases hm with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> norm_num,
      by rcases hm with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> norm_num, fun z _ _ hhigh g hg ↦ ?_⟩
    · obtain ⟨hzC, hz0_sub⟩ := zero_mem_hilbertLimitingSubdiff_of_mem_mpgnLimitSet hass hseq z hz
      have hlb := hsub_lb z 0 hz0_sub; rw [norm_zero] at hlb
      have hz0 : z 0 = 0 := by
        rcases hm_or with rfl | rfl
        · change (2 : ℝ) * |z 0| ^ 1 ≤ 0 at hlb; rw [pow_one] at hlb
          exact abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
        · change (3 : ℝ) * |z 0| ^ 2 ≤ 0 at hlb
          exact abs_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _)))
      rw [constrainedLSObjective_of_mem hzC]; rcases hm_or with rfl | rfl <;> simp [F, hz0]
    · have hzC := not_not.1 (constrainedLSObjective_eq_top_iff.not.1 (ne_top_of_lt hhigh))
      have hlb := hsub_lb z g hg; rw [toReal_constrainedLSObjective_of_mem hzC]
      simp only [F, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_pow, sub_zero]
      rcases hm with ⟨rfl, _, rfl, rfl⟩ | ⟨rfl, _, rfl, rfl⟩
      · change (2 : ℝ) * |z 0| ^ 1 ≤ ‖g‖ at hlb; rw [pow_one] at hlb
        have hsq4 : 4 * |z 0| ^ 2 ≤ ‖g‖ ^ (2 : ℝ) := by
          rw [Real.rpow_two, show 4 * |z 0| ^ 2 = (2 * |z 0|) ^ 2 by ring]
          exact pow_le_pow_left₀ (by positivity) hlb 2
        linarith
      · change (3 : ℝ) * |z 0| ^ 2 ≤ ‖g‖ at hlb; rw [one_mul]
        have hrpow := Real.rpow_le_rpow (sq_nonneg _) (show |z 0| ^ 2 ≤ ‖g‖ by
          nlinarith [sq_nonneg |z 0|]) (by norm_num : (0 : ℝ) ≤ 3 / 2)
        rwa [← Real.rpow_natCast |z 0| 2, ← Real.rpow_mul (abs_nonneg _),
          show ((2 : ℕ) : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hrpow
  exact ⟨hLF_pos, hx₀0, hx₀1, hass, hC_comp, hsing, hseq, rfl, hx1_ne, hFx0_pos, hdesc1, hkl⟩

/-- **Two-dimensional compact-box `MPG-N` witness with everywhere-singular Jacobian and Q-linear
`KL` convergence (`q = 2`)**: on `E = EuclideanSpace ℝ (Fin 2)` with `C = [-1, 1] × [-1, 1]` and
`F z = ((z 0) ^ 2) • e₀` (`L_F = 2 > 0`), `fderiv ℝ F z` is non-injective at every `z : E`, the
`MPG-N` trajectory from `x₀ = (1/2, 1/3)` makes a nontrivial strictly decreasing first step,
`constrainedLSObjective F C` satisfies `HasKLPropertyOn` on `mpgnLimitSet x` at level `0` with
sharp exponent `q = 2`, and the objective values converge Q-linearly to `0`. -/
theorem exists_two_dim_singular_kl_linear_convergence :
    let E := EuclideanSpace ℝ (Fin 2)
    let C : Set E := {z : E | z 0 ∈ Set.Icc (-1) 1 ∧ z 1 ∈ Set.Icc (-1) 1}
    ∃ (F : E → E) (x₀ : E) (L_F L₀ δ : ℝ) (x : ℕ → E) (M : ℕ → ℝ),
      0 < L_F ∧ x₀ 0 = 1 / 2 ∧ x₀ 1 = 1 / 3 ∧ SatisfiesMPGNAssumption L_F F C ∧ IsCompact C ∧
      (∀ z : E, ¬ Function.Injective (fderiv ℝ F z)) ∧ IsMPGNSequence F C L_F L₀ δ x M ∧
      x 0 = x₀ ∧ x 1 ≠ x₀ ∧ 0 < ‖F x₀‖ ∧ ‖F (x 1)‖ < ‖F x₀‖ ∧
      HasKLPropertyOn (constrainedLSObjective F C) (mpgnLimitSet x) 0 1 1 2 (1 / 4) ∧
      ∃ r ∈ Set.Ioo (0 : ℝ) 1,
        ConvergesQLinearlyTo (fun k ↦ (constrainedLSObjective F C (x k)).toReal) 0 r := by
  intro E C; have hC_eq : unitBox2D = C := rfl
  obtain ⟨hLF, hx₀0, hx₀1, hass, hC_comp, hsing, hseq, hx0, hx1_ne, hFx0, hdesc1, hkl⟩ :=
    powerCoordMap_mpgn_setup (m := 2) (L_F := 2) (q := 2) (σ_q := 1 / 4)
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  obtain ⟨r, hr, hq_lin, _⟩ := (mpgn_kl_convergence_rates_of_isCompact hass hseq hC_comp hkl).2.1
    le_rfl
  rw [hC_eq] at hass hC_comp hseq hx0 hx1_ne hdesc1 hkl hq_lin
  exact ⟨_, _, 2, 2, (2 : ℝ) / 2, _, fun _ ↦ 2 + (2 : ℝ) / 2, hLF, hx₀0, hx₀1, hass, hC_comp,
    hsing, hseq, hx0, hx1_ne, hFx0, hdesc1, hkl, r, hr, hq_lin⟩

/-- **Two-dimensional compact-box `MPG-N` witness with everywhere-singular Jacobian and cubic
sublinear `KL` convergence (`q = 3 / 2 < 2`, rate $O(k^{-3})$)**: on `E = EuclideanSpace ℝ (Fin 2)`
with `C = [-1, 1] × [-1, 1]` and `F z = ((z 0) ^ 3) • e₀` (`L_F = 6 > 0`), `fderiv ℝ F z` is
everywhere non-injective, the `MPG-N` trajectory from `x₀ = (1/2, 1/3)` makes a nontrivial strictly
decreasing first step, `constrainedLSObjective F C` satisfies `HasKLPropertyOn` on `mpgnLimitSet x`
at level `0` with sharp exponent `q = 3 / 2`, and `(constrainedLSObjective F C (x k)).toReal`
decays at polynomial rate `=O[atTop] (fun k ↦ 1 / (k : ℝ) ^ (3 : ℝ))`. -/
theorem exists_two_dim_singular_kl_sublinear_convergence :
    let E := EuclideanSpace ℝ (Fin 2)
    let C : Set E := {z : E | z 0 ∈ Set.Icc (-1) 1 ∧ z 1 ∈ Set.Icc (-1) 1}
    ∃ (F : E → E) (x₀ : E) (L_F L₀ δ : ℝ) (x : ℕ → E) (M : ℕ → ℝ),
      0 < L_F ∧ x₀ 0 = 1 / 2 ∧ x₀ 1 = 1 / 3 ∧ SatisfiesMPGNAssumption L_F F C ∧ IsCompact C ∧
      (∀ z : E, ¬ Function.Injective (fderiv ℝ F z)) ∧ IsMPGNSequence F C L_F L₀ δ x M ∧
      x 0 = x₀ ∧ x 1 ≠ x₀ ∧ 0 < ‖F x₀‖ ∧ ‖F (x 1)‖ < ‖F x₀‖ ∧
      HasKLPropertyOn (constrainedLSObjective F C) (mpgnLimitSet x) 0 1 1 (3 / 2) 1 ∧
      ((fun k : ℕ ↦ (constrainedLSObjective F C (x k)).toReal) =O[atTop]
        (fun k : ℕ ↦ 1 / (k : ℝ) ^ (3 : ℝ))) := by
  intro E C; have hC_eq : unitBox2D = C := rfl
  obtain ⟨hLF, hx₀0, hx₀1, hass, hC_comp, hsing, hseq, hx0, hx1_ne, hFx0, hdesc1, hkl⟩ :=
    powerCoordMap_mpgn_setup (m := 3) (L_F := 6) (q := 3 / 2) (σ_q := 1)
      (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
  let e₀ : E := EuclideanSpace.single (0 : Fin 2) 1
  let e₁ : E := EuclideanSpace.single (1 : Fin 2) 1
  let F : E → E := fun z ↦ ((z 0) ^ 3) • e₀; let x₀ : E := (1 / 2 : ℝ) • e₀ + (1 / 3 : ℝ) • e₁
  let x : ℕ → E := mpgnConstSeq F unitBox2D (6 + (6 : ℝ) / 2) x₀
  have hbigO := ((mpgn_kl_convergence_rates_of_isCompact hass hseq hC_comp hkl).2.2
    (by norm_num)).2
  rw [show (3 / 2 : ℝ) / (2 - 3 / 2) = 3 by norm_num] at hbigO
  have hbigO' : (fun k : ℕ ↦ (constrainedLSObjective F unitBox2D (x k)).toReal) =O[atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ (3 : ℝ)) := by simpa only [sub_zero] using hbigO
  dsimp only [F, x₀, x, e₀, e₁] at hbigO'
  rw [hC_eq] at hass hC_comp hseq hx0 hx1_ne hdesc1 hkl hbigO'
  exact ⟨F, x₀, 6, 6, (6 : ℝ) / 2, mpgnConstSeq F C (6 + (6 : ℝ) / 2) x₀, fun _ ↦ 6 + (6 : ℝ) / 2,
    hLF, hx₀0, hx₀1, hass, hC_comp, hsing, hseq, hx0, hx1_ne, hFx0, hdesc1, hkl, hbigO'⟩
end TwoDimSingularBox
end CounterexampleAndWitnesses
end Papers.arxiv_2504_00783
end
