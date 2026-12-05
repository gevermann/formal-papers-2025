module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bernard Bonnéry, Julien Jamme,
   "Differential Privacy and Survey Sampling", arXiv:2506.14620,
   https://arxiv.org/abs/2506.14620v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14620.Defs
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Card
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Unperturbed Survey Observations and Horvitz–Thompson Estimators

Formalization of the unperturbed (`b = 0`) differential privacy bounds and tightness results for
survey observations and Horvitz–Thompson estimators from Bonnéry and Jamme
(*Differential Privacy and Survey Sampling*, `arXiv:2506.14620`):

* Upper bound `δ_{obs_X(S), X}(0) ≤ max_{i ∈ U} p_i` via non-inclusion of the differing unit,
  with post-processing extension to any measurable statistic `T(obs_X(S))` and to the unperturbed
  Horvitz–Thompson estimator `t̂(X, S)`.
* Sharpness `δ_{obs_X(S), X}(0) = max_{i ∈ U} p_i` whenever an adjacent pair exists at a
  maximizing unit, in particular on hyperrectangles with compact, connected, infinite coordinate
  set `X₁` constrained by `[m_t, M_t]`, together with a disconnected compact counterexample when
  adjacent pairs fail to exist.
* Pure differential privacy breakdown `ε_{t̂(X, S), X}(0) = +∞` when a fiber with fixed `x_{-i}`
  exceeds the support cardinality of the unperturbed Horvitz–Thompson law (and hence when it
  exceeds `2^N` or is infinite, e.g. on a non-degenerate closed interval `[m_x, M_x]`), together
  with counterexamples showing that comparing against the sample count `#{s : p(s) > 0 ∧ i ∈ s}`
  or cardinality `#X₁ > 2^N` without connectedness is insufficient.

## Main declarations

* `Papers.arxiv_2506_14620.approxDP_surveyObsLaw_zero`,
  `Papers.arxiv_2506_14620.approxDP_surveyObsLaw_zero_of_isEmpty`,
  `Papers.arxiv_2506_14620.result1_delta_obs_le_max_inclProb`,
  `Papers.arxiv_2506_14620.result1_delta_obs_le_zero_of_isEmpty`,
  `Papers.arxiv_2506_14620.result1_statistic_approxDP_zero`,
  `Papers.arxiv_2506_14620.result1_statistic_delta_le_max_inclProb`,
  `Papers.arxiv_2506_14620.perturbedHTMeasure_zero_eq_map_surveyObsLaw`,
  `Papers.arxiv_2506_14620.result1_ht_delta_le_max_inclProb`,
  `Papers.arxiv_2506_14620.result1_ht_approxDP_zero`,
  `Papers.arxiv_2506_14620.result1_minNoiseScale_eq_zero_of_delta_ge`.
* `Papers.arxiv_2506_14620.result2_delta_obs_eq_of_exists_adjacent`,
  `Papers.arxiv_2506_14620.exists_adjacent_of_characteristicDomain_Icc`,
  `Papers.arxiv_2506_14620.result2_delta_obs_eq_of_Icc`,
  `Papers.arxiv_2506_14620.result2_delta_obs_eq_of_isCompact_isConnected`,
  `Papers.arxiv_2506_14620.counterexample_result2_disconnected_compact`.
* `Papers.arxiv_2506_14620.result3_eps_ht_eq_top_of_gt_supp_encard`,
  `Papers.arxiv_2506_14620.result3_eps_ht_eq_top_of_gt_supp`,
  `Papers.arxiv_2506_14620.result3_eps_ht_eq_top_of_gt_two_pow`,
  `Papers.arxiv_2506_14620.result3_eps_ht_eq_top_of_infinite`,
  `Papers.arxiv_2506_14620.result3_not_approxDP_zero_of_Icc`,
  `Papers.arxiv_2506_14620.result3_not_approxDP_zero_of_unconstrained_gt_two_pow`,
  `Papers.arxiv_2506_14620.counterexample_result3_sample_count`,
  `Papers.arxiv_2506_14620.counterexample_result3_uncountable_disconnected`.
-/

public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2506_14620

/-! ### 1. Upper bound on `δ_{obs_X(S), X}(0)` -/

private theorem hammingDist_update_self_le_one {U : Type*} [Fintype U] [DecidableEq U]
    (x : U → ℝ) (i : U) (v : ℝ) : hammingDist (Function.update x i v) x ≤ 1 := by
  have hsub : (Finset.univ.filter fun j : U ↦ Function.update x i v j ≠ x j) ⊆ {i} := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hj ⊢
    by_contra hne; exact hj (Function.update_of_ne hne v x)
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton i)

private theorem approxDPAt_surveyObsLaw_zero_of_update {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (x : U → ℝ) (i : U) (v : ℝ) :
    ApproxDPAt (surveyObsLaw p) 0 (inclProb₁ p i) x (Function.update x i v) := by
  classical
  intro A hA
  rw [surveyObsLaw_real_apply hp x hA, surveyObsLaw_real_apply hp (Function.update x i v) hA,
    Real.exp_zero, one_mul]
  let Fx : Finset (Finset U) :=
    @Finset.filter (Finset U) (fun s ↦ surveyObs x s ∈ A) (Classical.decPred _) Finset.univ
  have hsplit : ∑ s ∈ Fx, p s = (∑ s ∈ Fx with i ∈ s, p s) + (∑ s ∈ Fx with i ∉ s, p s) :=
    (Finset.sum_filter_add_sum_filter_not Fx (fun s ↦ i ∈ s) p).symm
  have h_in : (∑ s ∈ Fx with i ∈ s, p s) ≤ inclProb₁ p i := by
    rw [inclProb₁_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun s _ _ ↦ hp.1 s)
    intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact hs.2
  have h_out : (∑ s ∈ Fx with i ∉ s, p s) ≤
      ∑ s ∈ @Finset.filter (Finset U) (fun s ↦ surveyObs (Function.update x i v) s ∈ A)
        (Classical.decPred _) Finset.univ, p s := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun s _ _ ↦ hp.1 s)
    intro s hs; simp only [Fx, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rw [surveyObs_eq_of_notMem_update x v hs.2]; exact hs.1
  linarith

private theorem exists_eq_update_of_hammingDist_le_one {U : Type*} [Fintype U] [DecidableEq U]
    {x x' : U → ℝ} (h : hammingDist x x' ≤ 1) :
    x = x' ∨ ∃ i : U, x' = Function.update x i (x' i) := by
  by_cases heq : x = x'
  · exact Or.inl heq
  · right
    have hpos : 0 < hammingDist x x' := hammingDist_pos.mpr heq
    have hcard : (Finset.univ.filter fun j : U ↦ x j ≠ x' j).card = 1 := by
      have h1 : (Finset.univ.filter fun j : U ↦ x j ≠ x' j).card ≤ 1 := h
      have h0 : 0 < (Finset.univ.filter fun j : U ↦ x j ≠ x' j).card := hpos
      omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    refine ⟨i, funext fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simp
    · rw [Function.update_of_ne hji]; by_contra hne
      have hjmem : j ∈ Finset.univ.filter (fun k : U ↦ x k ≠ x' k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hne⟩
      rw [hi, Finset.mem_singleton] at hjmem; exact hji hjmem

/-- On a nonempty finite population `U`, the unperturbed survey observation mechanism
`s ↦ (s, (x_i)_{i ∈ s})` satisfies `(0, max_{i ∈ U} p_i)`-differential privacy over any
domain `X : Set (U → ℝ)`. -/
theorem approxDP_surveyObsLaw_zero {U : Type*} [Fintype U] [Nonempty U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (X : Set (U → ℝ)) :
    ApproxDP X (surveyObsLaw p) 0 (Finset.univ.sup' Finset.univ_nonempty (inclProb₁ p)) := by
  classical
  intro x _ x' _ hdist
  obtain ⟨i₀⟩ := ‹Nonempty U›
  have hsup_nonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (inclProb₁ p) :=
    le_trans (inclProb₁_nonneg hp i₀) (Finset.le_sup' (inclProb₁ p) (Finset.mem_univ i₀))
  rcases exists_eq_update_of_hammingDist_le_one hdist with rfl | ⟨i, hupd⟩
  · intro A _; rw [Real.exp_zero, one_mul]; linarith
  · intro A hA
    have hstep := approxDPAt_surveyObsLaw_zero_of_update hp x i (x' i) A hA
    rw [← hupd] at hstep; linarith [Finset.le_sup' (inclProb₁ p) (Finset.mem_univ i)]

/-- On an empty population `U`, the unperturbed survey observation mechanism satisfies
`(0, 0)`-differential privacy over any domain `X : Set (U → ℝ)`. -/
theorem approxDP_surveyObsLaw_zero_of_isEmpty {U : Type*} [Fintype U] [IsEmpty U]
    (p : Finset U → ℝ) (X : Set (U → ℝ)) :
    ApproxDP X (surveyObsLaw p) 0 0 := by
  intro x _ x' _ _ A _; rw [Subsingleton.elim x x', Real.exp_zero, one_mul, add_zero]

private theorem minDelta_le_of_approxDP {U Ω : Type*} [Fintype U]
    [MeasurableSpace Ω] {X : Set (U → ℝ)} {law : (U → ℝ) → Measure Ω} {ε δ : ℝ}
    (hδ0 : 0 ≤ δ) (hdp : ApproxDP X law ε δ) : minDelta X law ε ≤ δ := by
  let S : Set ℝ :=
    {d : ℝ | ∃ x ∈ X, ∃ x' ∈ X, hammingDist x x' ≤ 1 ∧ d = minDeltaPair law ε x x'}
  by_cases hS : S.Nonempty
  · exact csSup_le hS fun d ⟨x, hx, x', hx', hdist, hd⟩ ↦
      hd ▸ csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hδ0, hdp x hx x' hx' hdist⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hS; change sSup S ≤ δ; rw [hS, Real.sSup_empty]; exact hδ0

/-- For any sampling plan `p` on a nonempty finite population `U` and any domain `X`,
`δ_{obs_X(S), X}(0) ≤ max_{i ∈ U} p_i`. -/
theorem result1_delta_obs_le_max_inclProb {U : Type*} [Fintype U] [Nonempty U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (X : Set (U → ℝ)) :
    minDelta X (surveyObsLaw p) 0 ≤ Finset.univ.sup' Finset.univ_nonempty (inclProb₁ p) := by
  obtain ⟨i₀⟩ := ‹Nonempty U›
  exact minDelta_le_of_approxDP
    (le_trans (inclProb₁_nonneg hp i₀) (Finset.le_sup' (inclProb₁ p) (Finset.mem_univ i₀)))
    (approxDP_surveyObsLaw_zero hp X)

/-- On an empty population `U`, `δ_{obs_X(S), X}(0) ≤ 0`. -/
theorem result1_delta_obs_le_zero_of_isEmpty {U : Type*} [Fintype U] [IsEmpty U]
    (p : Finset U → ℝ) (X : Set (U → ℝ)) :
    minDelta X (surveyObsLaw p) 0 ≤ 0 :=
  minDelta_le_of_approxDP le_rfl (approxDP_surveyObsLaw_zero_of_isEmpty p X)

/-- Post-processing bound: any measurable statistic `T(obs_X(S))` on a nonempty finite
population `U` satisfies `(0, max_{i ∈ U} p_i)`-differential privacy over `X`. -/
theorem result1_statistic_approxDP_zero {U Ω : Type*} [Fintype U] [Nonempty U]
    [MeasurableSpace Ω] {p : Finset U → ℝ} (hp : IsSamplingPlan p)
    (X : Set (U → ℝ)) {T : SurveyObs U → Ω} (hT : Measurable T) :
    ApproxDP X (fun x ↦ (surveyObsLaw p x).map T) 0
      (Finset.univ.sup' Finset.univ_nonempty (inclProb₁ p)) := by
  intro x hx x' hx' hdist A hA
  dsimp only
  simp_rw [Measure.real, Measure.map_apply hT hA]
  exact approxDP_surveyObsLaw_zero hp X x hx x' hx' hdist (T ⁻¹' A) (hT hA)

/-- For any sampling plan `p` on a nonempty finite population `U`, any domain `X`, and any
measurable statistic `T : SurveyObs U → Ω`, `δ_{T(obs_X(S)), X}(0) ≤ max_{i ∈ U} p_i`. -/
theorem result1_statistic_delta_le_max_inclProb {U Ω : Type*} [Fintype U] [Nonempty U]
    [MeasurableSpace Ω] {p : Finset U → ℝ} (hp : IsSamplingPlan p)
    (X : Set (U → ℝ)) {T : SurveyObs U → Ω} (hT : Measurable T) :
    minDelta X (fun x ↦ (surveyObsLaw p x).map T) 0 ≤
      Finset.univ.sup' Finset.univ_nonempty (inclProb₁ p) := by
  obtain ⟨i₀⟩ := ‹Nonempty U›
  exact minDelta_le_of_approxDP
    (le_trans (inclProb₁_nonneg hp i₀) (Finset.le_sup' (inclProb₁ p) (Finset.mem_univ i₀)))
    (result1_statistic_approxDP_zero hp X hT)

private theorem measurable_htSurveyObs {U : Type*} [Fintype U] (p : Finset U → ℝ) :
    Measurable (fun obs : SurveyObs U ↦ ∑ i : obs.1, obs.2 i / inclProb₁ p i.1) := by
  intro A hA
  refine MeasurableSpace.measurableSet_iInf.mpr fun s ↦ ?_
  change MeasurableSet ((fun y : s → ℝ ↦ ∑ i : s, y i / inclProb₁ p i.1) ⁻¹' A)
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_pi_apply i).div_const _) hA

/-- The unperturbed (`b = 0`) Horvitz–Thompson law is the pushforward of `surveyObsLaw p x`
under the measurable statistic `(s, (x_i)_{i ∈ s}) ↦ ∑_{i ∈ s} x_i / p_i`. -/
theorem perturbedHTMeasure_zero_eq_map_surveyObsLaw {U : Type*} [Fintype U]
    (p : Finset U → ℝ) (x : U → ℝ) :
    perturbedHTMeasure p 0 x =
      (surveyObsLaw p x).map (fun obs : SurveyObs U ↦ ∑ i : obs.1, obs.2 i / inclProb₁ p i.1) := by
  have hcomp :
      (fun obs : SurveyObs U ↦ ∑ i : obs.1, obs.2 i / inclProb₁ p i.1) ∘ surveyObs x =
        htEstimator p x := by
    ext s
    simp only [Function.comp_apply, surveyObs_def, htEstimator_def]
    exact Finset.sum_attach s (fun i ↦ x i / inclProb₁ p i)
  rw [surveyObsLaw_def, Measure.map_map (measurable_htSurveyObs p) Measurable.of_discrete, hcomp]
  refine Measure.ext fun A hA ↦ ?_
  have hmeas : (perturbedHTMeasure p 0 x) A =
      ∑ s : Finset U, ENNReal.ofReal (p s) * A.indicator 1 (htEstimator p x s) := by
    simp [perturbedHTMeasure_def]
  rw [hmeas, Measure.map_apply Measurable.of_discrete hA, planMeasure_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : htEstimator p x s ∈ A <;> simp [hs]

/-- For any sampling plan `p` on a nonempty finite population `U` and any domain `X`, the
unperturbed Horvitz–Thompson estimator satisfies `δ_{t̂(X, S), X}(0) ≤ max_{i ∈ U} p_i`. -/
theorem result1_ht_delta_le_max_inclProb {U : Type*} [Fintype U] [Nonempty U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (X : Set (U → ℝ)) :
    minDelta X (perturbedHTMeasure p 0) 0 ≤
      Finset.univ.sup' Finset.univ_nonempty (inclProb₁ p) := by
  have hlaw : perturbedHTMeasure p 0 =
      fun x ↦ (surveyObsLaw p x).map
        (fun obs : SurveyObs U ↦ ∑ i : obs.1, obs.2 i / inclProb₁ p i.1) :=
    funext (perturbedHTMeasure_zero_eq_map_surveyObsLaw p)
  rw [hlaw]
  exact result1_statistic_delta_le_max_inclProb hp X (measurable_htSurveyObs p)

/-- Post-processing bound: on a nonempty finite population `U` and any domain `X`, the
unperturbed Horvitz–Thompson estimator satisfies `(0, max_{i ∈ U} p_i)`-differential privacy. -/
theorem result1_ht_approxDP_zero {U : Type*} [Fintype U] [Nonempty U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (X : Set (U → ℝ)) :
    ApproxDP X (perturbedHTMeasure p 0) 0
      (Finset.univ.sup' Finset.univ_nonempty (inclProb₁ p)) := by
  have hlaw : perturbedHTMeasure p 0 =
      fun x ↦ (surveyObsLaw p x).map
        (fun obs : SurveyObs U ↦ ∑ i : obs.1, obs.2 i / inclProb₁ p i.1) :=
    funext (perturbedHTMeasure_zero_eq_map_surveyObsLaw p)
  rw [hlaw]
  exact result1_statistic_approxDP_zero hp X (measurable_htSurveyObs p)

/-- Whenever `0 ≤ ε` and `max_{i ∈ U} p_i ≤ δ`, no Laplace noise is needed for the
Horvitz–Thompson estimator: `b_X(δ, ε) = 0`. -/
theorem result1_minNoiseScale_eq_zero_of_delta_ge {U : Type*} [Fintype U] [Nonempty U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (X : Set (U → ℝ)) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : Finset.univ.sup' Finset.univ_nonempty (inclProb₁ p) ≤ δ) :
    minNoiseScale X (perturbedHTMeasure p) δ ε = 0 := by
  refine minNoiseScale_eq_zero_of_approxDP_zero fun x hx x' hx' hdist A hA ↦ ?_
  have h0 := result1_ht_approxDP_zero hp X x hx x' hx' hdist A hA
  have hexp : Real.exp 0 * (perturbedHTMeasure p 0 x').real A ≤
      Real.exp ε * (perturbedHTMeasure p 0 x').real A :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hε) measureReal_nonneg
  linarith

/-! ### 2. Sharpness of the `b = 0` bound and disconnected compact counterexample -/

/-- If `i : U` maximizes `inclProb₁ p` and `X` contains two vectors `x` and
`x' = Function.update x i v` with `v ≠ x i`, then `δ_{obs_X(S), X}(0) = p_i`. -/
theorem result2_delta_obs_eq_of_exists_adjacent {U : Type*} [Fintype U] [DecidableEq U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) {X : Set (U → ℝ)} {i : U}
    (hmax : ∀ j : U, inclProb₁ p j ≤ inclProb₁ p i)
    {x x' : U → ℝ} (hx : x ∈ X) (hx' : x' ∈ X) {v : ℝ}
    (hupd : x' = Function.update x i v) (hne : v ≠ x i) :
    minDelta X (surveyObsLaw p) 0 = inclProb₁ p i := by
  have : Nonempty U := ⟨i⟩
  have hsup_eq : Finset.univ.sup' Finset.univ_nonempty (inclProb₁ p) = inclProb₁ p i :=
    le_antisymm (Finset.sup'_le Finset.univ_nonempty (inclProb₁ p) fun j _ ↦ hmax j)
      (Finset.le_sup' (inclProb₁ p) (Finset.mem_univ i))
  have h_le : minDelta X (surveyObsLaw p) 0 ≤ inclProb₁ p i :=
    hsup_eq ▸ result1_delta_obs_le_max_inclProb hp X
  have hdist : hammingDist x x' ≤ 1 :=
    hupd ▸ hammingDist_comm x (Function.update x i v) ▸ hammingDist_update_self_le_one x i v
  let A : Set (SurveyObs U) := {obs : SurveyObs U | ∃ hi : i ∈ obs.1, obs.2 ⟨i, hi⟩ = x i}
  have hA : MeasurableSet A := by
    refine MeasurableSpace.measurableSet_iInf.mpr fun s ↦ ?_
    change MeasurableSet (Sigma.mk s ⁻¹' A)
    by_cases hi : i ∈ s
    · rw [show Sigma.mk s ⁻¹' A = {f : s → ℝ | f ⟨i, hi⟩ = x i} by ext f; simp [A, hi]]
      exact (measurable_pi_apply (⟨i, hi⟩ : ↥s) : Measurable fun f : s → ℝ ↦ f ⟨i, hi⟩)
        (measurableSet_singleton (x i))
    · rw [show Sigma.mk s ⁻¹' A = ∅ by ext f; simp [A, hi]]; exact MeasurableSet.empty
  have hmeas_x : (surveyObsLaw p x).real A = inclProb₁ p i := by
    rw [surveyObsLaw_real_apply hp x hA, inclProb₁_def]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl); ext s; simp [A, surveyObs_def]
  have hmeas_x' : (surveyObsLaw p x').real A = 0 := by
    rw [surveyObsLaw_real_apply hp x' hA]
    have hemp : @Finset.filter (Finset U) (fun s ↦ surveyObs x' s ∈ A)
        (Classical.decPred _) Finset.univ = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun s hs ↦ ?_
      rcases ((@Finset.mem_filter (Finset U) (fun t ↦ surveyObs x' t ∈ A)
        (Classical.decPred _) Finset.univ s).mp hs).2 with ⟨hi, hval⟩
      have hval' : x' i = x i := by simpa [surveyObs_def] using hval
      rw [hupd, Function.update_self] at hval'; exact hne hval'
    rw [hemp, Finset.sum_empty]
  have hpair_ge : inclProb₁ p i ≤ minDeltaPair (surveyObsLaw p) 0 x x' := by
    have hnonempty : {δ : ℝ | 0 ≤ δ ∧ ApproxDPAt (surveyObsLaw p) 0 δ x x'}.Nonempty :=
      ⟨inclProb₁ p i, inclProb₁_nonneg hp i,
        by have hstep := approxDPAt_surveyObsLaw_zero_of_update hp x i v; rwa [← hupd] at hstep⟩
    refine le_csInf hnonempty fun δ ⟨_, hδ⟩ ↦ ?_
    have h1 := hδ A hA; rw [hmeas_x, hmeas_x', Real.exp_zero, one_mul, zero_add] at h1; exact h1
  have h_ge : inclProb₁ p i ≤ minDelta X (surveyObsLaw p) 0 := by
    refine le_trans hpair_ge (le_csSup ?_ ⟨x, hx, x', hx', hdist, rfl⟩)
    refine ⟨inclProb₁ p i, ?_⟩
    rintro d ⟨y, hy, y', hy', hd, rfl⟩
    refine csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨inclProb₁_nonneg hp i, ?_⟩
    have hdp := approxDP_surveyObsLaw_zero hp X y hy y' hy' hd; rwa [hsup_eq] at hdp
  exact le_antisymm h_le h_ge

/-- When `X₁ = [m_x, M_x]` with `m_x < M_x` and `N * m_x ≤ m_t < M_t ≤ N * M_x`, every unit
`i : U` admits `x ∈ characteristicDomain X₁ m_t M_t` and `v ∈ X₁` with `v ≠ x i` such that
`Function.update x i v ∈ characteristicDomain X₁ m_t M_t`. -/
theorem exists_adjacent_of_characteristicDomain_Icc {U : Type*} [Fintype U] [DecidableEq U]
    {X₁ : Set ℝ} {m_x M_x m_t M_t : ℝ} (hmM : m_x < M_x) (hX₁ : X₁ = Set.Icc m_x M_x)
    (hmt_lb : (Fintype.card U : ℝ) * m_x ≤ m_t) (hmt_lt : m_t < M_t)
    (hMt_ub : M_t ≤ (Fintype.card U : ℝ) * M_x) (i : U) :
    ∃ x ∈ characteristicDomain X₁ m_t M_t,
      ∃ v ∈ X₁, v ≠ x i ∧ Function.update x i v ∈ characteristicDomain X₁ m_t M_t := by
  let N : ℝ := (Fintype.card U : ℝ)
  have hN1 : (Finset.univ.erase i).card = Fintype.card U - 1 := by simp
  have hN_ge1 : 1 ≤ Fintype.card U := Fintype.card_pos_iff.mpr ⟨i⟩
  have hN1_real : ((Fintype.card U - 1 : ℕ) : ℝ) = N - 1 := by
    rw [Nat.cast_sub hN_ge1, Nat.cast_one]
  have hN1_nonneg : 0 ≤ N - 1 := by rw [← hN1_real]; exact Nat.cast_nonneg _
  let a : ℝ := max ((N - 1) * m_x) (m_t - M_x)
  let b : ℝ := min ((N - 1) * M_x) (M_t - m_x)
  have hab : a ≤ b := by
    dsimp [a, b]
    refine max_le (le_min (mul_le_mul_of_nonneg_left hmM.le hN1_nonneg) ?_)
      (le_min ?_ (by linarith))
    · dsimp [N] at hmt_lb ⊢; linarith
    · dsimp [N] at hMt_ub ⊢; linarith
  let s_rest : ℝ := (a + b) / 2
  have hs_lo : (N - 1) * m_x ≤ s_rest := by
    have := le_max_left ((N - 1) * m_x) (m_t - M_x); dsimp [s_rest]; linarith
  have hs_hi : s_rest ≤ (N - 1) * M_x := by
    have := min_le_left ((N - 1) * M_x) (M_t - m_x); dsimp [s_rest]; linarith
  have hs_gt : m_t - M_x < s_rest := by
    have ha : m_t - M_x ≤ a := le_max_right _ _
    have hb : m_t - M_x < b := by
      dsimp [b]; refine lt_min ?_ (by linarith); dsimp [N] at hMt_ub ⊢; linarith
    dsimp [s_rest]; linarith
  have hs_lt : s_rest < M_t - m_x := by
    have hb : b ≤ M_t - m_x := min_le_right _ _
    have ha : a < M_t - m_x := by
      dsimp [a]; refine max_lt ?_ (by linarith); dsimp [N] at hmt_lb ⊢; linarith
    dsimp [s_rest]; linarith
  let c : ℝ := if Fintype.card U = 1 then m_x else s_rest / (N - 1)
  have hc_mem : c ∈ X₁ := by
    rw [hX₁]; dsimp [c]; split_ifs with h1
    · exact ⟨le_rfl, hmM.le⟩
    · have hN1_pos : 0 < N - 1 := by
        have hgtR : (1 : ℝ) < (Fintype.card U : ℝ) := by
          exact_mod_cast (by omega : 1 < Fintype.card U)
        dsimp [N]; linarith
      rw [Set.mem_Icc, le_div_iff₀ hN1_pos, div_le_iff₀ hN1_pos]
      exact ⟨by linarith, by linarith⟩
  have hsum_c : ∑ j ∈ Finset.univ.erase i, c = s_rest := by
    rw [Finset.sum_const, hN1, nsmul_eq_mul, hN1_real]; dsimp [c]; split_ifs with h1
    · have hN0 : N - 1 = 0 := by
        have h1R : (Fintype.card U : ℝ) = 1 := by exact_mod_cast h1
        dsimp [N]; linarith
      rw [hN0, zero_mul] at hs_lo hs_hi ⊢; linarith
    · have hN1_ne : N - 1 ≠ 0 := by
        have hgtR : (1 : ℝ) < (Fintype.card U : ℝ) := by
          exact_mod_cast (by omega : 1 < Fintype.card U)
        dsimp [N]; linarith
      exact mul_div_cancel₀ s_rest hN1_ne
  let u : ℝ := max m_x (m_t - s_rest)
  let v : ℝ := min M_x (M_t - s_rest)
  have huv : u < v := by
    dsimp [u, v]; exact max_lt (lt_min hmM (by linarith)) (lt_min (by linarith) (by linarith))
  have hu_mem : u ∈ X₁ := by rw [hX₁]; exact ⟨le_max_left _ _, huv.le.trans (min_le_left _ _)⟩
  have hv_mem : v ∈ X₁ := by rw [hX₁]; exact ⟨(le_max_left _ _).trans huv.le, min_le_left _ _⟩
  let x : U → ℝ := fun j ↦ if j = i then u else c
  have hxi : x i = u := ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))
  have htot_x : totalChar x = s_rest + u := by
    rw [totalChar_def, ← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i), hxi, add_comm,
      ← hsum_c]
    exact congrArg (· + u)
      (Finset.sum_congr rfl fun j hj ↦ by simp [x, Finset.ne_of_mem_erase hj])
  have htot_upd : totalChar (Function.update x i v) = s_rest + v := by
    rw [totalChar_def,
      ← Finset.add_sum_erase Finset.univ (Function.update x i v) (Finset.mem_univ i),
      Function.update_self, add_comm, ← hsum_c]
    exact congrArg (· + v)
      (Finset.sum_congr rfl fun j hj ↦ by simp [x, Finset.ne_of_mem_erase hj])
  refine ⟨x, ⟨fun j ↦ ?_, ?_⟩, v, hv_mem, ?_, ⟨fun j ↦ ?_, ?_⟩⟩
  · dsimp [x]; split_ifs; exacts [hu_mem, hc_mem]
  · rw [htot_x]
    exact ⟨by have := le_max_right m_x (m_t - s_rest); linarith,
      by have := huv.le.trans (min_le_right M_x (M_t - s_rest)); linarith⟩
  · rw [hxi]; exact huv.ne'
  · by_cases hji : j = i
    · subst hji; simpa using hv_mem
    · rw [Function.update_of_ne hji]; simp [x, hji, hc_mem]
  · rw [htot_upd]
    exact ⟨by have := (le_max_right m_x (m_t - s_rest)).trans huv.le; linarith,
      by have := min_le_right M_x (M_t - s_rest); linarith⟩

/-- On a closed interval `X₁ = [m_x, M_x]` with `m_x < M_x` and `N * m_x ≤ m_t < M_t ≤ N * M_x`,
the unperturbed survey observation bound is tight:
`δ_{obs_X(S), X}(0) = max_{i ∈ U} p_i`. -/
theorem result2_delta_obs_eq_of_Icc {U : Type*} [Fintype U] [Nonempty U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) {X₁ : Set ℝ} {X : Set (U → ℝ)}
    {m_x M_x m_t M_t : ℝ} (hmM : m_x < M_x) (hX₁ : X₁ = Set.Icc m_x M_x)
    (hX : X = characteristicDomain X₁ m_t M_t)
    (hmt_lb : (Fintype.card U : ℝ) * m_x ≤ m_t) (hmt_lt : m_t < M_t)
    (hMt_ub : M_t ≤ (Fintype.card U : ℝ) * M_x) :
    minDelta X (surveyObsLaw p) 0 = Finset.univ.sup' Finset.univ_nonempty (inclProb₁ p) := by
  classical
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ (inclProb₁ p) Finset.univ_nonempty
  have hsup_eq : Finset.univ.sup' Finset.univ_nonempty (inclProb₁ p) = inclProb₁ p i :=
    le_antisymm
      (Finset.sup'_le Finset.univ_nonempty (inclProb₁ p) fun j _ ↦ hmax j (Finset.mem_univ j))
      (Finset.le_sup' (inclProb₁ p) (Finset.mem_univ i))
  obtain ⟨x, hx, v, _, hne, hx'⟩ :=
    exists_adjacent_of_characteristicDomain_Icc hmM hX₁ hmt_lb hmt_lt hMt_ub i
  rw [hX, hsup_eq]
  exact result2_delta_obs_eq_of_exists_adjacent hp (fun j ↦ hmax j (Finset.mem_univ j))
    hx hx' rfl hne

/-- On any compact, connected, infinite coordinate set `X₁ ⊆ ℝ` with
`N * inf X₁ ≤ m_t < M_t ≤ N * sup X₁`, the unperturbed survey observation bound is tight:
`δ_{obs_X(S), X}(0) = max_{i ∈ U} p_i`. -/
theorem result2_delta_obs_eq_of_isCompact_isConnected {U : Type*} [Fintype U] [Nonempty U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) {X₁ : Set ℝ} {X : Set (U → ℝ)}
    {m_t M_t : ℝ} (hcomp : IsCompact X₁) (hconn : IsConnected X₁) (hinf : X₁.Infinite)
    (hX : X = characteristicDomain X₁ m_t M_t)
    (hmt_lb : (Fintype.card U : ℝ) * sInf X₁ ≤ m_t) (hmt_lt : m_t < M_t)
    (hMt_ub : M_t ≤ (Fintype.card U : ℝ) * sSup X₁) :
    minDelta X (surveyObsLaw p) 0 = Finset.univ.sup' Finset.univ_nonempty (inclProb₁ p) := by
  have hX₁ : X₁ = Set.Icc (sInf X₁) (sSup X₁) :=
    Set.Subset.antisymm
      (fun y hy ↦ ⟨csInf_le hcomp.bddBelow hy, le_csSup hcomp.bddAbove hy⟩)
      (hconn.isPreconnected.Icc_subset
        (hcomp.sInf_mem hconn.nonempty) (hcomp.sSup_mem hconn.nonempty))
  have hle : sInf X₁ ≤ sSup X₁ := le_csSup hcomp.bddAbove (hcomp.sInf_mem hconn.nonempty)
  have hmM : sInf X₁ < sSup X₁ := by
    refine lt_of_le_of_ne hle fun heq ↦ hinf ?_
    rw [hX₁, heq, Set.Icc_self]
    exact Set.finite_singleton _
  exact result2_delta_obs_eq_of_Icc hp hmM hX₁ hX hmt_lb hmt_lt hMt_ub

/-- Counterexample showing that infiniteness and compactness of `X₁ ⊆ ℝ` alone (without
connectedness) do not suffice for `δ_{obs_X(S), X}(0) = max_{i ∈ U} p_i` when the total
constraint `[m_t, M_t]` isolates vectors at Hamming distance `2`. -/
theorem counterexample_result2_disconnected_compact :
    ∃ (X₁ : Set ℝ) (p : Finset (Fin 2) → ℝ),
      IsCompact X₁ ∧ X₁.Infinite ∧ (0 : ℝ) ∈ X₁ ∧ (1 : ℝ) ∈ X₁ ∧
      X₁ ⊆ Set.Icc (0 : ℝ) 1 ∧
      (Fintype.card (Fin 2) : ℝ) * 0 ≤ (1 : ℝ) ∧ (1 : ℝ) < 9 / 8 ∧
      (9 / 8 : ℝ) ≤ (Fintype.card (Fin 2) : ℝ) * 1 ∧
      IsSamplingPlan p ∧
      minDelta (characteristicDomain X₁ 1 (9 / 8)) (surveyObsLaw p) 0 = 0 ∧
      Finset.univ.sup' Finset.univ_nonempty (inclProb₁ p) = 1 / 2 := by
  let seq : ℕ → ℝ := fun k ↦ 1 / 4 + 1 / ((k : ℝ) + 5)
  let X₁ : Set ℝ := ({0} : Set ℝ) ∪ insert (1 / 4) (Set.range seq) ∪ {1}
  let p : Finset (Fin 2) → ℝ := fun s ↦ if s.card = 1 then 1 / 2 else 0
  have htendsto : Tendsto seq atTop (𝓝 (1 / 4)) := by
    have hshift : Tendsto (fun k : ℕ ↦ 1 / (((k + 4 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 4)
    have hseq : seq = fun k : ℕ ↦ 1 / 4 + 1 / (((k + 4 : ℕ) : ℝ) + 1) := by
      ext k; simp only [seq, Nat.cast_add, Nat.cast_ofNat]; ring
    rw [hseq]; simpa using tendsto_const_nhds.add hshift
  have hcompact : IsCompact X₁ :=
    (isCompact_singleton.union htendsto.isCompact_insert_range).union isCompact_singleton
  have hinj : Function.Injective seq := by
    intro a b hab; dsimp [seq] at hab
    have ha : (0 : ℝ) < (a : ℝ) + 5 := by positivity
    have hb : (0 : ℝ) < (b : ℝ) + 5 := by positivity
    have h1 : 1 / ((a : ℝ) + 5) = 1 / ((b : ℝ) + 5) := by linarith
    rw [div_eq_div_iff ha.ne' hb.ne', one_mul, one_mul] at h1
    exact Nat.cast_injective (by linarith : (a : ℝ) = (b : ℝ))
  have hinf : X₁.Infinite :=
    (Set.infinite_range_of_injective hinj).mono (fun y hy ↦ Or.inl (Or.inr (Or.inr hy)))
  have hsub : X₁ ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro y ((rfl | rfl | ⟨k, rfl⟩) | rfl) <;> norm_num
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hle := one_div_le_one_div_of_le
      (by norm_num : (0 : ℝ) < 5) (by linarith : (5 : ℝ) ≤ k + 5)
    exact ⟨by positivity, by dsimp [seq]; linarith⟩
  have hp : IsSamplingPlan p := by
    refine ⟨fun s ↦ by dsimp [p]; split_ifs <;> norm_num, ?_⟩
    have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [p]; norm_num
  have hincl : ∀ j : Fin 2, inclProb₁ p j = 1 / 2 := by
    intro j; rw [inclProb₁_def]
    fin_cases j
    · have hj : (⟨0, by decide⟩ : Fin 2) = 0 := rfl; rw [hj]
      have hf : @Finset.filter (Finset (Fin 2)) (fun s ↦ (0 : Fin 2) ∈ s)
          (Classical.decPred _) Finset.univ = {{0}, {0, 1}} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]; fin_cases s <;> decide
      rw [hf, Finset.sum_pair (by decide : ({0} : Finset (Fin 2)) ≠ {0, 1})]; simp [p]
    · have hj : (⟨1, by decide⟩ : Fin 2) = 1 := rfl; rw [hj]
      have hf : @Finset.filter (Finset (Fin 2)) (fun s ↦ (1 : Fin 2) ∈ s)
          (Classical.decPred _) Finset.univ = {{1}, {0, 1}} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]; fin_cases s <;> decide
      rw [hf, Finset.sum_pair (by decide : ({1} : Finset (Fin 2)) ≠ {0, 1})]; simp [p]
  have hsup : Finset.univ.sup' (Finset.univ_nonempty (α := Fin 2)) (inclProb₁ p) = 1 / 2 :=
    le_antisymm (Finset.sup'_le _ _ fun j _ ↦ (hincl j).le)
      ((hincl 0).symm.trans_le (Finset.le_sup' (inclProb₁ p)
        (Finset.mem_univ (0 : Fin 2) : (0 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)))))
  have hX_elem : ∀ x ∈ (characteristicDomain X₁ 1 (9 / 8) : Set (Fin 2 → ℝ)),
      (x 0 = 0 ∧ x 1 = 1) ∨ (x 0 = 1 ∧ x 1 = 0) := by
    intro x ⟨hxX₁, htot⟩
    have hsum : x 0 + x 1 ∈ Set.Icc (1 : ℝ) (9 / 8) := by
      simpa [totalChar_def, Fin.sum_univ_two] using htot
    have hle_of_ne1 : ∀ y ∈ X₁, y ≠ 1 → y ≤ 9 / 20 := by
      rintro y ((rfl | rfl | ⟨k, rfl⟩) | rfl) hne
      · norm_num
      · norm_num
      · have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5) (by linarith : (5 : ℝ) ≤ k + 5)
        dsimp [seq]; linarith
      · exact False.elim (hne rfl)
    have hle_of_le_eighth : ∀ y ∈ X₁, y ≤ 1 / 8 → y = 0 := by
      rintro y ((rfl | rfl | ⟨k, rfl⟩) | rfl) hle
      · rfl
      · norm_num at hle
      · have : (0 : ℝ) < 1 / ((k : ℝ) + 5) := by positivity
        dsimp [seq] at hle; linarith
      · norm_num at hle
    by_cases h0 : x 0 = 1
    · right; exact ⟨h0, hle_of_le_eighth (x 1) (hxX₁ 1) (by linarith [hsum.2])⟩
    · by_cases h1 : x 1 = 1
      · left; exact ⟨hle_of_le_eighth (x 0) (hxX₁ 0) (by linarith [hsum.2]), h1⟩
      · exfalso; have := hle_of_ne1 (x 0) (hxX₁ 0) h0
        have := hle_of_ne1 (x 1) (hxX₁ 1) h1; linarith [hsum.1]
  have hmindelta : minDelta (characteristicDomain X₁ 1 (9 / 8)) (surveyObsLaw p) 0 = 0 := by
    let X : Set (Fin 2 → ℝ) := characteristicDomain X₁ 1 (9 / 8)
    let S : Set ℝ :=
      {d : ℝ | ∃ x ∈ X, ∃ x' ∈ X, hammingDist x x' ≤ 1 ∧ d = minDeltaPair (surveyObsLaw p) 0 x x'}
    have hpair0 : ∀ x : Fin 2 → ℝ, minDeltaPair (surveyObsLaw p) 0 x x = 0 := fun x ↦
      le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩
        ⟨le_rfl, fun A _ ↦ by rw [Real.exp_zero, one_mul, add_zero]⟩)
        (Real.sInf_nonneg fun _ h ↦ h.1)
    have hS_sub : S ⊆ {0} := by
      rintro d ⟨x, hx, x', hx', hdist, rfl⟩
      have hxx' : x = x' := by
        have hneq2 : ∀ a b : Fin 2 → ℝ, a 0 ≠ b 0 → a 1 ≠ b 1 → hammingDist a b = 2 := by
          intro a b h0 h1
          have hf : (Finset.univ.filter fun j : Fin 2 ↦ a j ≠ b j) = Finset.univ := by
            ext j; fin_cases j <;> simp [h0, h1]
          change (Finset.univ.filter fun j : Fin 2 ↦ a j ≠ b j).card = 2; rw [hf]; simp
        rcases hX_elem x hx with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ <;>
          rcases hX_elem x' hx' with ⟨hx'0, hx'1⟩ | ⟨hx'0, hx'1⟩
        · ext j; fin_cases j <;> simp [hx0, hx1, hx'0, hx'1]
        · exfalso; have := hneq2 x x' (by linarith) (by linarith); omega
        · exfalso; have := hneq2 x x' (by linarith) (by linarith); omega
        · ext j; fin_cases j <;> simp [hx0, hx1, hx'0, hx'1]
      subst hxx'; simp [hpair0]
    by_cases hS : S.Nonempty
    · refine le_antisymm (csSup_le hS fun d hd ↦ ?_) ?_
      · rw [Set.mem_singleton_iff.mp (hS_sub hd)]
      · obtain ⟨d₀, hd⟩ := hS
        have hd0 : d₀ = 0 := Set.mem_singleton_iff.mp (hS_sub hd)
        change (0 : ℝ) ≤ sSup S; rw [← hd0]
        exact le_csSup (s := S) ⟨0, fun y hy ↦ le_of_eq (Set.mem_singleton_iff.mp (hS_sub hy))⟩ hd
    · rw [Set.not_nonempty_iff_eq_empty] at hS; change sSup S = 0; rw [hS, Real.sSup_empty]
  exact ⟨X₁, p, hcompact, hinf, Or.inl (Or.inl rfl), Or.inr rfl, hsub,
    by norm_num, by norm_num, by norm_num, hp, hmindelta, hsup⟩

/-! ### 3. Pure differential privacy breakdown for the unperturbed Horvitz–Thompson estimator -/

private theorem perturbedHTSupport_zero_subset_range {U : Type*} [Fintype U]
    (p : Finset U → ℝ) (x : U → ℝ) :
    perturbedHTSupport p 0 x ⊆ Set.range (htEstimator p x) := by
  intro z hz
  rw [mem_perturbedHTSupport_iff, perturbedHTDensity_def] at hz
  by_contra hnot
  have h0 : ∑ s : Finset U, p s * laplaceKernelDensity 0 (z - htEstimator p x s) = 0 := by
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hne : z - htEstimator p x s ≠ 0 := fun hsub ↦ hnot ⟨s, (sub_eq_zero.mp hsub).symm⟩
    rw [laplaceKernelDensity_of_nonpos le_rfl, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)),
      mul_zero]
  linarith

private theorem perturbedHTMeasure_zero_real_singleton {U : Type*} [Fintype U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (x : U → ℝ) (z : ℝ) :
    (perturbedHTMeasure p 0 x).real {z} = perturbedHTDensity p 0 x z := by
  classical
  have hmeas : (perturbedHTMeasure p 0 x) {z} =
      ∑ s : Finset U, ENNReal.ofReal (p s) * ({z} : Set ℝ).indicator 1 (htEstimator p x s) := by
    simp [perturbedHTMeasure_def]
  rw [Measure.real, hmeas, ENNReal.toReal_sum]
  · rw [perturbedHTDensity_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp.1 s), laplaceKernelDensity_of_nonpos le_rfl]
    by_cases hs : htEstimator p x s = z
    · simp [hs]
    · have hne : z - htEstimator p x s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs); simp [hs, hne]
  · intro s _; by_cases hs : htEstimator p x s = z <;> simp [hs]

/-- If unit `i : U` has positive inclusion probability `p_i > 0` and for some `x ∈ X` the fiber
`{x' ∈ X | x'_{-i} = x_{-i}}` has strictly larger `ℕ∞`-cardinality than the support of the
unperturbed Horvitz–Thompson law at `x`, then `ε_{t̂(X, S), X}(0) = +∞`. -/
theorem result3_eps_ht_eq_top_of_gt_supp_encard {U : Type*} [Fintype U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) {X : Set (U → ℝ)} {i : U}
    (hi : 0 < inclProb₁ p i) {x : U → ℝ} (hx : x ∈ X)
    (hcard : (perturbedHTSupport p 0 x).encard < {x' ∈ X | ∀ j ≠ i, x' j = x j}.encard) :
    minEps X (perturbedHTMeasure p 0) 0 = ⊤ := by
  classical
  have hex_s : ∃ s₀ : Finset U, i ∈ s₀ ∧ 0 < p s₀ := by
    by_contra hall; push Not at hall; rw [inclProb₁_def] at hi
    have h0 : ∑ s ∈ @Finset.filter (Finset U) (fun s ↦ i ∈ s)
        (Classical.decPred _) Finset.univ, p s = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact le_antisymm (hall s hs) (hp.1 s)
    linarith
  obtain ⟨s₀, his₀, hps₀⟩ := hex_s
  let F : Set (U → ℝ) := {x' ∈ X | ∀ j ≠ i, x' j = x j}
  let g : (U → ℝ) → ℝ := fun x' ↦ htEstimator p x' s₀
  have hinj : Set.InjOn g F := by
    rintro x₁ hx₁ x₂ hx₂ heq; dsimp [g] at heq
    rw [htEstimator_eq_add_of_mem p x₁ his₀, htEstimator_eq_add_of_mem p x₂ his₀] at heq
    have hleave : htEstimatorLeaveOne p x₁ i s₀ = htEstimatorLeaveOne p x₂ i s₀ := by
      rw [htEstimatorLeaveOne_def, htEstimatorLeaveOne_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj; rw [hx₁.2 j hne, hx₂.2 j hne]
    rw [hleave, add_right_inj, div_left_inj₀ hi.ne'] at heq
    ext j; by_cases hji : j = i
    · subst hji; exact heq
    · rw [hx₁.2 j hji, hx₂.2 j hji]
  have hex_x' : ∃ x' ∈ F, g x' ∉ perturbedHTSupport p 0 x := by
    by_contra hall; push Not at hall
    have hsub : g '' F ⊆ perturbedHTSupport p 0 x := by rintro _ ⟨x', hx', rfl⟩; exact hall x' hx'
    have hle := Set.encard_le_encard hsub
    rw [hinj.encard_image] at hle
    exact not_lt_of_ge hle hcard
  obtain ⟨x', hx'F, hnot_supp⟩ := hex_x'
  let z₀ : ℝ := g x'
  have hz₀_x' : p s₀ ≤ (perturbedHTMeasure p 0 x').real {z₀} := by
    rw [perturbedHTMeasure_zero_real_singleton hp x' z₀, perturbedHTDensity_def]
    refine le_trans ?_ (Finset.single_le_sum
      (fun s _ ↦ mul_nonneg (hp.1 s) (laplaceKernelDensity_nonneg 0 _)) (Finset.mem_univ s₀))
    rw [laplaceKernelDensity_of_nonpos le_rfl]
    have hsub0 : z₀ - htEstimator p x' s₀ = 0 := sub_self z₀; simp [hsub0]
  have hz₀_x : (perturbedHTMeasure p 0 x).real {z₀} = 0 := by
    rw [perturbedHTMeasure_zero_real_singleton hp x z₀]
    rw [mem_perturbedHTSupport_iff, not_lt] at hnot_supp
    exact le_antisymm hnot_supp (perturbedHTDensity_nonneg hp 0 x z₀)
  have hpair_top : minEpsPair (perturbedHTMeasure p 0) 0 x' x = ⊤ := by
    have hemp : {(ε : EReal) | ∃ ε₀ : ℝ, (ε : EReal) = (ε₀ : EReal) ∧
        ApproxDPAt (perturbedHTMeasure p 0) ε₀ 0 x' x} = ∅ := by
      ext ε; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨ε₀, _, hdp⟩
      have h1 := hdp {z₀} (MeasurableSet.singleton z₀)
      rw [hz₀_x, mul_zero, add_zero] at h1; linarith
    change sInf _ = ⊤; rw [hemp, (sInf_empty : sInf (∅ : Set EReal) = ⊤)]
  have hdist : hammingDist x' x ≤ 1 := by
    have hupd : x' = Function.update x i (x' i) := by
      ext j; by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji, hx'F.2 j hji]
    rw [hupd]; exact hammingDist_update_self_le_one x i (x' i)
  exact eq_top_iff.mpr (le_csSup (OrderTop.bddAbove _) ⟨x', hx'F.1, x, hx, hdist, hpair_top.symm⟩)

/-- Finite-fiber cardinality formulation of the pure differential privacy breakdown: if
`0 < inclProb₁ p i` and `(perturbedHTSupport p 0 x).ncard < {x' ∈ X | x'_{-i} = x_{-i}}.ncard`
with `{x' ∈ X | x'_{-i} = x_{-i}}` finite, then `ε_{t̂(X, S), X}(0) = +∞`. -/
theorem result3_eps_ht_eq_top_of_gt_supp {U : Type*} [Fintype U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) {X : Set (U → ℝ)} {i : U}
    (hi : 0 < inclProb₁ p i) {x : U → ℝ} (hx : x ∈ X)
    (hfin : ({x' ∈ X | ∀ j ≠ i, x' j = x j}).Finite)
    (hcard : (perturbedHTSupport p 0 x).ncard < {x' ∈ X | ∀ j ≠ i, x' j = x j}.ncard) :
    minEps X (perturbedHTMeasure p 0) 0 = ⊤ := by
  have hsupp_fin : (perturbedHTSupport p 0 x).Finite :=
    (Set.finite_range (htEstimator p x)).subset (perturbedHTSupport_zero_subset_range p x)
  exact result3_eps_ht_eq_top_of_gt_supp_encard hp hi hx
    (by rw [← hsupp_fin.cast_ncard_eq, ← hfin.cast_ncard_eq]; exact Nat.cast_lt.mpr hcard)

/-- If unit `i : U` has positive inclusion probability `p_i > 0` and some `x ∈ X` has strictly
more than `2 ^ Fintype.card U` admissible neighbors agreeing with `x` outside `i`, then
`ε_{t̂(X, S), X}(0) = +∞`. -/
theorem result3_eps_ht_eq_top_of_gt_two_pow {U : Type*} [Fintype U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) {X : Set (U → ℝ)} {i : U}
    (hi : 0 < inclProb₁ p i) {x : U → ℝ} (hx : x ∈ X)
    (hfin : ({x' ∈ X | ∀ j ≠ i, x' j = x j}).Finite)
    (hcard : 2 ^ Fintype.card U < {x' ∈ X | ∀ j ≠ i, x' j = x j}.ncard) :
    minEps X (perturbedHTMeasure p 0) 0 = ⊤ := by
  have hsupp_le : (perturbedHTSupport p 0 x).ncard ≤ 2 ^ Fintype.card U := by
    refine le_trans (Set.ncard_le_ncard (perturbedHTSupport_zero_subset_range p x)
      (Set.finite_range _)) ?_
    rw [← Set.image_univ]; exact le_trans (Set.ncard_image_le Set.finite_univ) (by simp)
  exact result3_eps_ht_eq_top_of_gt_supp hp hi hx hfin (lt_of_le_of_lt hsupp_le hcard)

/-- If unit `i : U` has positive inclusion probability `p_i > 0` and some `x ∈ X` has infinitely
many admissible neighbors agreeing with `x` outside `i`, then `ε_{t̂(X, S), X}(0) = +∞`. -/
theorem result3_eps_ht_eq_top_of_infinite {U : Type*} [Fintype U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) {X : Set (U → ℝ)} {i : U}
    (hi : 0 < inclProb₁ p i) {x : U → ℝ} (hx : x ∈ X)
    (hinf : ({x' ∈ X | ∀ j ≠ i, x' j = x j}).Infinite) :
    minEps X (perturbedHTMeasure p 0) 0 = ⊤ := by
  have hsupp_fin : (perturbedHTSupport p 0 x).Finite :=
    (Set.finite_range (htEstimator p x)).subset (perturbedHTSupport_zero_subset_range p x)
  exact result3_eps_ht_eq_top_of_gt_supp_encard hp hi hx
    (lt_of_lt_of_eq hsupp_fin.encard_lt_top hinf.encard_eq.symm)

/-- On a closed interval `X₁ = [m_x, M_x]` with `m_x < M_x`, `N * m_x ≤ m_t < M_t ≤ N * M_x`,
and any non-degenerate sampling plan (`p(∅) < 1`), pure differential privacy fails for the
unperturbed Horvitz–Thompson estimator: `ε_{t̂(X, S), X}(0) = +∞` and `DP_{t̂(X, S), X}(ε, 0)`
fails for every `ε : ℝ`. -/
theorem result3_not_approxDP_zero_of_Icc {U : Type*} [Fintype U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (hp_empty : p ∅ < 1)
    {X₁ : Set ℝ} {m_x M_x m_t M_t : ℝ} (hmM : m_x < M_x) (hX₁ : X₁ = Set.Icc m_x M_x)
    (hmt_lb : (Fintype.card U : ℝ) * m_x ≤ m_t) (hmt_lt : m_t < M_t)
    (hMt_ub : M_t ≤ (Fintype.card U : ℝ) * M_x) :
    minEps (characteristicDomain X₁ m_t M_t) (perturbedHTMeasure p 0) 0 = ⊤ ∧
      ∀ ε : ℝ, ¬ ApproxDP (characteristicDomain X₁ m_t M_t) (perturbedHTMeasure p 0) ε 0 := by
  classical
  have hex_s : ∃ s : Finset U, s ≠ ∅ ∧ 0 < p s := by
    by_contra hall; push Not at hall
    have hsum : ∑ s : Finset U, p s = p ∅ := by
      refine Finset.sum_eq_single ∅
        (fun s _ hne ↦ le_antisymm (hall s (Finset.nonempty_iff_ne_empty.mpr hne)) (hp.1 s)) ?_
      intro hmem; exact False.elim (hmem (Finset.mem_univ ∅))
    linarith [hp.2]
  obtain ⟨s, hs_ne, hps⟩ := hex_s
  obtain ⟨i, his⟩ := Finset.nonempty_iff_ne_empty.mpr hs_ne
  have hi : 0 < inclProb₁ p i := by
    rw [inclProb₁_def]
    refine lt_of_lt_of_le hps (Finset.single_le_sum (fun t _ ↦ hp.1 t) ?_)
    exact (@Finset.mem_filter (Finset U) (fun t ↦ i ∈ t)
      (Classical.decPred _) Finset.univ s).mpr ⟨Finset.mem_univ s, his⟩
  obtain ⟨x, hx, v, hv, hne, hx'⟩ :=
    exists_adjacent_of_characteristicDomain_Icc hmM hX₁ hmt_lb hmt_lt hMt_ub i
  let X : Set (U → ℝ) := characteristicDomain X₁ m_t M_t
  let a : ℝ := min (x i) v
  let b : ℝ := max (x i) v
  have hab : a < b := min_lt_max.mpr hne.symm
  have hsub : Function.update x i '' Set.Icc a b ⊆ {y ∈ X | ∀ j ≠ i, y j = x j} := by
    rintro _ ⟨w, ⟨haw, hwb⟩, rfl⟩
    have hxi_mem : x i ∈ Set.Icc m_x M_x := hX₁ ▸ hx.1 i
    have hv_mem : v ∈ Set.Icc m_x M_x := hX₁ ▸ hv
    have hw_mem : w ∈ X₁ := by
      rw [hX₁]
      exact ⟨le_trans (le_min hxi_mem.1 hv_mem.1) haw, le_trans hwb (max_le hxi_mem.2 hv_mem.2)⟩
    have htot_eq : ∀ u : ℝ,
        totalChar (Function.update x i u) = (∑ j ∈ Finset.univ.erase i, x j) + u := by
      intro u
      rw [totalChar_def,
        ← Finset.add_sum_erase Finset.univ (Function.update x i u) (Finset.mem_univ i),
        Function.update_self, add_comm]
      exact congrArg (· + u)
        (Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) u x)
    have htot_x : (∑ j ∈ Finset.univ.erase i, x j) + x i ∈ Set.Icc m_t M_t := by
      have h1 := htot_eq (x i)
      rw [Function.update_eq_self] at h1
      rw [← h1]; exact hx.2
    have htot_v : (∑ j ∈ Finset.univ.erase i, x j) + v ∈ Set.Icc m_t M_t := by
      rw [← htot_eq v]; exact hx'.2
    have htot_w : totalChar (Function.update x i w) ∈ Set.Icc m_t M_t := by
      rw [htot_eq w]
      refine ⟨?_, ?_⟩
      · rcases le_total (x i) v with hle | hle
        · have ha_eq : a = x i := min_eq_left hle; linarith [htot_x.1]
        · have ha_eq : a = v := min_eq_right hle; linarith [htot_v.1]
      · rcases le_total (x i) v with hle | hle
        · have hb_eq : b = v := max_eq_right hle; linarith [htot_v.2]
        · have hb_eq : b = x i := max_eq_left hle; linarith [htot_x.2]
    refine ⟨⟨fun j ↦ ?_, htot_w⟩, fun j hj ↦ Function.update_of_ne hj w x⟩
    by_cases hji : j = i
    · subst hji; simpa using hw_mem
    · rw [Function.update_of_ne hji]; exact hx.1 j
  have hinj : Set.InjOn (Function.update x i) (Set.Icc a b) :=
    fun w₁ _ w₂ _ h ↦ by simpa using congr_fun h i
  have hinf : ({y ∈ X | ∀ j ≠ i, y j = x j}).Infinite :=
    ((Set.Icc_infinite hab).image hinj).mono hsub
  have htop : minEps X (perturbedHTMeasure p 0) 0 = ⊤ :=
    result3_eps_ht_eq_top_of_infinite hp hi hx hinf
  refine ⟨htop, fun ε hdp ↦ ?_⟩
  have hle : minEps X (perturbedHTMeasure p 0) 0 ≤ (ε : EReal) := by
    rw [minEps_eq_sInf_approxDP]
    exact sInf_le ⟨ε, rfl, hdp⟩
  rw [htop] at hle
  exact not_le_of_gt (EReal.coe_lt_top ε) hle

/-- Unconstrained domain version of the pure differential privacy breakdown: if `p(∅) < 1` and
the coordinate domain `X₁ ⊆ ℝ` has cardinality strictly exceeding `2 ^ N`, then on `X = X₁^U`
pure differential privacy fails for the unperturbed Horvitz–Thompson estimator:
`ε_{t̂(X, S), X}(0) = +∞` and `DP_{t̂(X, S), X}(ε, 0)` fails for every `ε : ℝ`. -/
theorem result3_not_approxDP_zero_of_unconstrained_gt_two_pow {U : Type*} [Fintype U]
    {p : Finset U → ℝ} (hp : IsSamplingPlan p) (hp_empty : p ∅ < 1) {X₁ : Set ℝ}
    (hcard : (2 ^ Fintype.card U : ℕ∞) < X₁.encard) :
    let X : Set (U → ℝ) := {x | ∀ j : U, x j ∈ X₁}
    minEps X (perturbedHTMeasure p 0) 0 = ⊤ ∧
      ∀ ε : ℝ, ¬ ApproxDP X (perturbedHTMeasure p 0) ε 0 := by
  classical
  dsimp only
  have hex_s : ∃ s : Finset U, s ≠ ∅ ∧ 0 < p s := by
    by_contra hall
    have hsum : ∑ s : Finset U, p s = p ∅ := by
      refine Finset.sum_eq_single ∅
        (fun s _ hne ↦ le_antisymm (le_of_not_gt fun hpos ↦ hall ⟨s, hne, hpos⟩) (hp.1 s)) ?_
      intro hmem; exact False.elim (hmem (Finset.mem_univ ∅))
    linarith [hp.2]
  obtain ⟨s, hs_ne, hps⟩ := hex_s
  obtain ⟨i, his⟩ := Finset.nonempty_iff_ne_empty.mpr hs_ne
  have hi : 0 < inclProb₁ p i := by
    rw [inclProb₁_def]
    refine lt_of_lt_of_le hps (Finset.single_le_sum (fun t _ ↦ hp.1 t) ?_)
    exact (@Finset.mem_filter (Finset U) (fun t ↦ i ∈ t)
      (Classical.decPred _) Finset.univ s).mpr ⟨Finset.mem_univ s, his⟩
  have hX₁_ne : X₁.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Set.encard_empty] at hcard
    exact not_lt_of_ge zero_le hcard
  obtain ⟨v₀, hv₀⟩ := hX₁_ne
  let X : Set (U → ℝ) := {x | ∀ j : U, x j ∈ X₁}
  let x₀ : U → ℝ := fun _ ↦ v₀
  have hx₀ : x₀ ∈ X := fun _ ↦ hv₀
  have hsub : Function.update x₀ i '' X₁ ⊆ {x' ∈ X | ∀ j ≠ i, x' j = x₀ j} := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨fun j ↦ ?_, fun j hj ↦ Function.update_of_ne hj v x₀⟩
    by_cases hji : j = i
    · subst hji; rw [Function.update_self]; exact hv
    · rw [Function.update_of_ne hji]; exact hv₀
  have hinj : Set.InjOn (Function.update x₀ i) X₁ :=
    fun v₁ _ v₂ _ h ↦ by simpa using congr_fun h i
  have hfiber_ge : X₁.encard ≤ {x' ∈ X | ∀ j ≠ i, x' j = x₀ j}.encard := by
    rw [← hinj.encard_image]
    exact Set.encard_le_encard hsub
  have hsupp_fin : (perturbedHTSupport p 0 x₀).Finite :=
    (Set.finite_range (htEstimator p x₀)).subset (perturbedHTSupport_zero_subset_range p x₀)
  have hsupp_ncard : (perturbedHTSupport p 0 x₀).ncard ≤ 2 ^ Fintype.card U := by
    refine le_trans (Set.ncard_le_ncard (perturbedHTSupport_zero_subset_range p x₀)
      (Set.finite_range _)) ?_
    rw [← Set.image_univ]; exact le_trans (Set.ncard_image_le Set.finite_univ) (by simp)
  have hsupp_encard : (perturbedHTSupport p 0 x₀).encard ≤ (2 ^ Fintype.card U : ℕ∞) := by
    rw [← hsupp_fin.cast_ncard_eq]
    exact_mod_cast hsupp_ncard
  have hlt : (perturbedHTSupport p 0 x₀).encard < {x' ∈ X | ∀ j ≠ i, x' j = x₀ j}.encard :=
    lt_of_le_of_lt hsupp_encard (lt_of_lt_of_le hcard hfiber_ge)
  have htop : minEps X (perturbedHTMeasure p 0) 0 = ⊤ :=
    result3_eps_ht_eq_top_of_gt_supp_encard hp hi hx₀ hlt
  refine ⟨htop, fun ε hdp ↦ ?_⟩
  have hle : minEps X (perturbedHTMeasure p 0) 0 ≤ (ε : EReal) := by
    rw [minEps_eq_sInf_approxDP]
    exact sInf_le ⟨ε, rfl, hdp⟩
  rw [htop] at hle
  exact not_le_of_gt (EReal.coe_lt_top ε) hle

/-- Counterexample showing that comparing the fiber size `{x' ∈ X | x'_{-i} = x_{-i}}` solely
against the count of positive-probability samples containing `i`,
`#{s ⊆ U : p(s) > 0 ∧ i ∈ s}`, does not imply `ε_{t̂(X, S), X}(0) = +∞`: under uniform size-1
sampling on `Fin 3` with `X = {x ∈ {0, 1}^3 : t(x) ∈ [1, 2]}`, the fiber at `x₀ = ![0, 0, 1]` and
`i₀ = 0` has size `2 > 1 = #{s : p(s) > 0 ∧ 0 ∈ s}`, every `x ∈ X` shares support `{0, 3}`, and
`ε_{t̂(X, S), X}(0) ≤ log 2 < +∞`. -/
theorem counterexample_result3_sample_count :
    ∃ (p : Finset (Fin 3) → ℝ) (x₀ : Fin 3 → ℝ) (i₀ : Fin 3),
      let X := characteristicDomain ({0, 1} : Set ℝ) 1 2
      IsSamplingPlan p ∧ 0 < inclProb₁ p i₀ ∧ x₀ ∈ X ∧
      {s : Finset (Fin 3) | 0 < p s ∧ i₀ ∈ s}.ncard <
        {x' ∈ X | ∀ j ≠ i₀, x' j = x₀ j}.ncard ∧
      (∀ x ∈ X, perturbedHTSupport p 0 x = {0, 3}) ∧
      ApproxDP X (perturbedHTMeasure p 0) (Real.log 2) 0 ∧
      minEps X (perturbedHTMeasure p 0) 0 ≤ (Real.log 2 : EReal) ∧
      minEps X (perturbedHTMeasure p 0) 0 < ⊤ := by
  let p : Finset (Fin 3) → ℝ := fun s ↦ if s.card = 1 then 1 / 3 else 0
  let X : Set (Fin 3 → ℝ) := characteristicDomain ({0, 1} : Set ℝ) 1 2
  let x₀ : Fin 3 → ℝ := ![0, 0, 1]
  let i₀ : Fin 3 := 0
  have hp_single : ∀ j : Fin 3, p {j} = 1 / 3 := fun j ↦ by simp [p]
  have hp_of_ne : ∀ s : Finset (Fin 3), s ∉ ({{0}, {1}, {2}} : Finset (Finset (Fin 3))) →
      p s = 0 := by
    intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    dsimp [p]; split_ifs with hc
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc; fin_cases a <;> simp at hs
    · rfl
  have hsum123 : ∀ f : Finset (Fin 3) → ℝ,
      (∀ s ∉ ({{0}, {1}, {2}} : Finset (Finset (Fin 3))), f s = 0) →
      ∑ s : Finset (Fin 3), f s = f {0} + f {1} + f {2} := by
    intro f hf
    rw [← Finset.sum_subset (Finset.subset_univ {{0}, {1}, {2}}) (fun s _ hs ↦ hf s hs)]
    simp only [Finset.sum_insert, Finset.sum_singleton, not_false_eq_true,
      (by decide : ({0} : Finset (Fin 3)) ∉ ({{1}, {2}} : Finset (Finset (Fin 3)))),
      (by decide : ({1} : Finset (Fin 3)) ∉ ({{2}} : Finset (Finset (Fin 3))))]
    ring
  have hp : IsSamplingPlan p := ⟨fun s ↦ by dsimp [p]; split_ifs <;> norm_num, by
    rw [hsum123 p hp_of_ne, hp_single 0, hp_single 1, hp_single 2]; norm_num⟩
  have hincl : ∀ j : Fin 3, inclProb₁ p j = 1 / 3 := by
    intro j; rw [inclProb₁_def]
    have hsub : ({{j}} : Finset (Finset (Fin 3))) ⊆
        @Finset.filter (Finset (Fin 3)) (fun s ↦ j ∈ s) (Classical.decPred _) Finset.univ := by
      intro s hs; rw [Finset.mem_singleton] at hs; subst hs
      exact (@Finset.mem_filter (Finset (Fin 3)) (fun t ↦ j ∈ t)
        (Classical.decPred _) Finset.univ {j}).mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self j⟩
    rw [← Finset.sum_subset hsub]
    · simp [hp_single j]
    · intro s hs hnot; rw [Finset.mem_singleton] at hnot
      have hjmem : j ∈ s := ((@Finset.mem_filter (Finset (Fin 3)) (fun t ↦ j ∈ t)
        (Classical.decPred _) Finset.univ s).mp hs).2
      refine hp_of_ne s ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      fin_cases j <;> refine ⟨?_, ?_, ?_⟩ <;> intro h <;> subst h <;> simp_all
  have hx₀ : x₀ ∈ X :=
    ⟨fun j ↦ by fin_cases j <;> simp [x₀], by simp [totalChar_def, Fin.sum_univ_three, x₀]⟩
  have hsample_set : {s : Finset (Fin 3) | 0 < p s ∧ i₀ ∈ s} = {{0}} := by
    ext s; simp only [Set.mem_singleton_iff, p, i₀]; constructor
    · rintro ⟨hpos, h0⟩
      have hc : s.card = 1 := by by_contra hne; simp [hne] at hpos
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc; rw [Finset.mem_singleton] at h0; subst h0; rfl
    · rintro rfl; norm_num
  have hfiber_set : {x' ∈ X | ∀ j ≠ i₀, x' j = x₀ j} = {![0, 0, 1], ![1, 0, 1]} := by
    ext x'; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, i₀, x₀]; constructor
    · rintro ⟨⟨hx'01, _⟩, hrest⟩
      have h1 : x' 1 = 0 := by simpa using hrest 1 (by decide)
      have h2 : x' 2 = 1 := by simpa using hrest 2 (by decide)
      rcases hx'01 0 with h0 | h0
      · left; ext j; fin_cases j <;> simp [h0, h1, h2]
      · right; rw [Set.mem_singleton_iff] at h0; ext j; fin_cases j <;> simp [h0, h1, h2]
    · rintro (rfl | rfl)
      · exact ⟨⟨fun j ↦ by fin_cases j <;> simp, by simp [totalChar_def, Fin.sum_univ_three]⟩,
          fun j hj ↦ by fin_cases j <;> simp_all⟩
      · exact ⟨⟨fun j ↦ by fin_cases j <;> simp,
          by simp [totalChar_def, Fin.sum_univ_three]; norm_num⟩,
          fun j hj ↦ by fin_cases j <;> simp_all⟩
  have hcard_lt : {s : Finset (Fin 3) | 0 < p s ∧ i₀ ∈ s}.ncard <
      {x' ∈ X | ∀ j ≠ i₀, x' j = x₀ j}.ncard := by
    rw [hsample_set, hfiber_set, @Set.ncard_singleton (Finset (Fin 3)) {0},
      Set.ncard_pair (by intro h; have := congr_fun h 0; norm_num at this)]; norm_num
  have hmeas_formula : ∀ y : Fin 3 → ℝ, (∀ j : Fin 3, y j ∈ ({0, 1} : Set ℝ)) →
      ∀ A : Set ℝ, MeasurableSet A →
        (perturbedHTMeasure p 0 y).real A =
          ((3 - totalChar y) / 3) * A.indicator 1 0 + (totalChar y / 3) * A.indicator 1 3 := by
    intro y hy A hA
    have hmeas : (perturbedHTMeasure p 0 y) A =
        ∑ s : Finset (Fin 3), ENNReal.ofReal (p s) * A.indicator 1 (htEstimator p y s) := by
      simp [perturbedHTMeasure_def]
    rw [Measure.real, hmeas, ENNReal.toReal_sum
      (fun s _ ↦ by by_cases hs : htEstimator p y s ∈ A <;> simp [hs]),
      hsum123 _ (fun s hs ↦ by simp [hp_of_ne s hs])]
    simp only [ENNReal.toReal_mul, hp_single,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    have hht : ∀ j : Fin 3, htEstimator p y {j} = 3 * y j := fun j ↦ by
      simp [htEstimator_def, hincl j]; ring
    rw [hht 0, hht 1, hht 2]
    have hterm : ∀ j : Fin 3,
        (1 / 3 : ℝ) * (A.indicator (1 : ℝ → ℝ≥0∞) (3 * y j)).toReal =
          ((1 - y j) / 3) * A.indicator 1 0 + (y j / 3) * A.indicator 1 3 := by
      intro j; rcases hy j with hj0 | hj1
      · rw [hj0]; by_cases h0A : (0 : ℝ) ∈ A <;> simp [h0A]
      · rw [Set.mem_singleton_iff] at hj1; rw [hj1]; by_cases h3A : (3 : ℝ) ∈ A <;> simp [h3A]
    rw [hterm 0, hterm 1, hterm 2, totalChar_def, Fin.sum_univ_three]; ring
  have hsupp_eq : ∀ x ∈ X, perturbedHTSupport p 0 x = {0, 3} := by
    intro x ⟨hx01, htot⟩; have htx : 1 ≤ totalChar x ∧ totalChar x ≤ 2 := htot
    ext z; rw [mem_perturbedHTSupport_iff, ← perturbedHTMeasure_zero_real_singleton hp x z,
      hmeas_formula x hx01 {z} (MeasurableSet.singleton z)]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
    · intro hpos; by_contra hne; push Not at hne
      rw [Set.indicator_of_notMem (by simp [Ne.symm hne.1]),
        Set.indicator_of_notMem (by simp [Ne.symm hne.2])] at hpos; linarith
    · rintro (rfl | rfl) <;> (norm_num; linarith)
  have hdp : ApproxDP X (perturbedHTMeasure p 0) (Real.log 2) 0 := by
    intro x hx x' hx' _ A hA
    rw [hmeas_formula x hx.1 A hA, hmeas_formula x' hx'.1 A hA,
      Real.exp_log (by norm_num), add_zero]
    have htx : 1 ≤ totalChar x ∧ totalChar x ≤ 2 := hx.2
    have htx' : 1 ≤ totalChar x' ∧ totalChar x' ≤ 2 := hx'.2
    have hind0 : 0 ≤ A.indicator (1 : ℝ → ℝ) 0 := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) 0
    have hind3 : 0 ≤ A.indicator (1 : ℝ → ℝ) 3 := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) 3
    nlinarith
  have hminEps_le : minEps X (perturbedHTMeasure p 0) 0 ≤ (Real.log 2 : EReal) :=
    sSup_le fun e ⟨x, hx, x', hx', hdist, he⟩ ↦
      he ▸ sInf_le ⟨Real.log 2, rfl, hdp x hx x' hx' hdist⟩
  exact ⟨p, x₀, i₀, hp, by rw [hincl i₀]; norm_num, hx₀, hcard_lt, hsupp_eq, hdp, hminEps_le,
    lt_of_le_of_lt hminEps_le (EReal.coe_lt_top _)⟩

/-- Counterexample showing that uncountability and compactness of `X₁ ⊆ ℝ` alone (without
connectedness) do not imply `ε_{t̂(X, S), X}(0) = +∞`: for `X₁ = {0} ∪ [1 / 4, 1 / 2] ∪ {1}`
and `X = {x ∈ X₁^2 : t(x) ∈ [1, 9 / 8]}`, `X₁` is compact and uncountable, uniform size-1
sampling has `p(∅) = 0 < 1`, yet `X = {![0, 1], ![1, 0], ![1 / 2, 1 / 2]}` has no distinct
Hamming-adjacent pairs, so `DP_{t̂(X, S), X}(0, 0)` holds and `ε_{t̂(X, S), X}(0) ≤ 0`. -/
theorem counterexample_result3_uncountable_disconnected :
    ∃ (X₁ : Set ℝ) (p : Finset (Fin 2) → ℝ),
      IsCompact X₁ ∧ ¬ X₁.Countable ∧ (0 : ℝ) ∈ X₁ ∧ (1 : ℝ) ∈ X₁ ∧
      X₁ ⊆ Set.Icc (0 : ℝ) 1 ∧
      (Fintype.card (Fin 2) : ℝ) * 0 ≤ (1 : ℝ) ∧ (1 : ℝ) < 9 / 8 ∧
      (9 / 8 : ℝ) ≤ (Fintype.card (Fin 2) : ℝ) * 1 ∧
      IsSamplingPlan p ∧ p ∅ < 1 ∧
      ApproxDP (characteristicDomain X₁ 1 (9 / 8)) (perturbedHTMeasure p 0) 0 0 ∧
      minEps (characteristicDomain X₁ 1 (9 / 8)) (perturbedHTMeasure p 0) 0 ≤ 0 := by
  let X₁ : Set ℝ := ({0} : Set ℝ) ∪ Set.Icc (1 / 4) (1 / 2) ∪ {1}
  let p : Finset (Fin 2) → ℝ := fun s ↦ if s.card = 1 then 1 / 2 else 0
  have hcompact : IsCompact X₁ :=
    (isCompact_singleton.union isCompact_Icc).union isCompact_singleton
  have huncountable : ¬ X₁.Countable := by
    intro hc
    have hle : Cardinal.mk ↑(Set.Icc (1 / 4 : ℝ) (1 / 2)) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr (hc.mono fun y hy ↦ Or.inl (Or.inr hy))
    rw [Cardinal.mk_Icc_real (by norm_num)] at hle
    exact not_le_of_gt Cardinal.aleph0_lt_continuum hle
  have hsub : X₁ ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro y ((rfl | ⟨h1, h2⟩) | rfl) <;> constructor <;> linarith
  have hp : IsSamplingPlan p := by
    refine ⟨fun s ↦ by dsimp [p]; split_ifs <;> norm_num, ?_⟩
    have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [p]; norm_num
  have hp_empty : p ∅ < 1 := by simp [p]
  have hX_elem : ∀ x ∈ (characteristicDomain X₁ 1 (9 / 8) : Set (Fin 2 → ℝ)),
      (x 0 = 0 ∧ x 1 = 1) ∨ (x 0 = 1 ∧ x 1 = 0) ∨ (x 0 = 1 / 2 ∧ x 1 = 1 / 2) := by
    intro x ⟨hxX₁, htot⟩
    have hsum : x 0 + x 1 ∈ Set.Icc (1 : ℝ) (9 / 8) := by
      simpa [totalChar_def, Fin.sum_univ_two] using htot
    have hle_of_ne1 : ∀ y ∈ X₁, y ≠ 1 → y ≤ 1 / 2 := by
      rintro y ((rfl | ⟨_, h2⟩) | rfl) hne
      · norm_num
      · exact h2
      · exact False.elim (hne rfl)
    have hle_of_le_eighth : ∀ y ∈ X₁, y ≤ 1 / 8 → y = 0 := by
      rintro y ((rfl | ⟨h1, _⟩) | rfl) hle <;> linarith
    by_cases h0 : x 0 = 1
    · exact Or.inr (Or.inl ⟨h0, hle_of_le_eighth (x 1) (hxX₁ 1) (by linarith [hsum.2])⟩)
    · by_cases h1 : x 1 = 1
      · exact Or.inl ⟨hle_of_le_eighth (x 0) (hxX₁ 0) (by linarith [hsum.2]), h1⟩
      · have hx0_le : x 0 ≤ 1 / 2 := hle_of_ne1 (x 0) (hxX₁ 0) h0
        have hx1_le : x 1 ≤ 1 / 2 := hle_of_ne1 (x 1) (hxX₁ 1) h1
        exact Or.inr (Or.inr ⟨by linarith [hsum.1], by linarith [hsum.1]⟩)
  have hdp : ApproxDP (characteristicDomain X₁ 1 (9 / 8)) (perturbedHTMeasure p 0) 0 0 := by
    intro x hx x' hx' hdist A _
    have hneq2 : ∀ a b : Fin 2 → ℝ, a 0 ≠ b 0 → a 1 ≠ b 1 → hammingDist a b = 2 := by
      intro a b ha hb
      have hf : (Finset.univ.filter fun j : Fin 2 ↦ a j ≠ b j) = Finset.univ := by
        ext j; fin_cases j <;> simp [ha, hb]
      change (Finset.univ.filter fun j : Fin 2 ↦ a j ≠ b j).card = 2; rw [hf]; simp
    have hxx' : x = x' := by
      rcases hX_elem x hx with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ <;>
        rcases hX_elem x' hx' with ⟨hx'0, hx'1⟩ | ⟨hx'0, hx'1⟩ | ⟨hx'0, hx'1⟩
      · ext j; fin_cases j <;> simp [hx0, hx1, hx'0, hx'1]
      · exfalso; have := hneq2 x x' (by linarith) (by linarith); omega
      · exfalso; have := hneq2 x x' (by linarith) (by linarith); omega
      · exfalso; have := hneq2 x x' (by linarith) (by linarith); omega
      · ext j; fin_cases j <;> simp [hx0, hx1, hx'0, hx'1]
      · exfalso; have := hneq2 x x' (by linarith) (by linarith); omega
      · exfalso; have := hneq2 x x' (by linarith) (by linarith); omega
      · exfalso; have := hneq2 x x' (by linarith) (by linarith); omega
      · ext j; fin_cases j <;> simp [hx0, hx1, hx'0, hx'1]
    subst hxx'
    rw [Real.exp_zero, one_mul, add_zero]
  have hminEps : minEps (characteristicDomain X₁ 1 (9 / 8)) (perturbedHTMeasure p 0) 0 ≤ 0 := by
    rw [minEps_eq_sInf_approxDP]
    exact sInf_le ⟨0, rfl, hdp⟩
  exact ⟨X₁, p, hcompact, huncountable, Or.inl (Or.inl rfl), Or.inr rfl, hsub,
    by norm_num, by norm_num, by norm_num, hp, hp_empty, hdp, hminEps⟩

end Papers.arxiv_2506_14620
