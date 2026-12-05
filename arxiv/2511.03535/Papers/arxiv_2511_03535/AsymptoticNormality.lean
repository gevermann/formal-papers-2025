module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "Asymptotics of the maximum
   likelihood estimator of the location parameter of Pearson Type VII distribution",
   arXiv:2511.03535, https://arxiv.org/abs/2511.03535v2, DOI:
   https://doi.org/10.1007/s13171-026-00438-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03535.LossTailBounds
public import Papers.arxiv_2511_03535.ScoreConcentration
public import Papers.arxiv_2511_03535.StrongConsistency

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Set.Card
import Mathlib.Probability.CDF
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf

/-!
# Eventual Uniqueness, Localization Events, Exponential Tail Bounds, and Asymptotic Normality

Formalizes eventual uniqueness of the empirical Fréchet mean on `[-r_{m,2}, r_{m,2}]`, the
localization events `A_{n,1}, A_{n,2}, A_{n,3}, A_n`, the deterministic equivalence between
location MLE inequalities and empirical score sign inequalities on `A_n`, exponential decay of
`P(A_n^c)` together with the exponential comparison bound between `P(θhat_n > ε)` and
`P(D_n(ε) > 0)`, and asymptotic normality of the Pearson Type VII location maximum likelihood
estimator.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2511_03535

/-! ### 1. Strict Monotonicity of the Empirical Score and Eventual Uniqueness -/

section EventualUniqueness

private lemma strictAntiOn_empScore_of_deriv_neg {Ω : Type*} {X : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    {r : ℝ} (hderiv : ∀ t ∈ Icc (-r) r, empScoreDeriv X n t ω < 0) :
    StrictAntiOn (fun t ↦ empScore X n t ω) (Icc (-r) r) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (-r) r) ?_ ?_
  · exact (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_empScore X n t ω).continuousAt).continuousOn
  · intro t ht
    rw [(hasDerivAt_empScore X n t ω).deriv]
    exact hderiv t (interior_subset ht)

private lemma frechetMeanSet_inter_subsingleton_of_deriv_neg {Ω : Type*} {X : ℕ → Ω → ℝ}
    {n : ℕ} {ω : Ω} {r : ℝ} (hderiv : ∀ t ∈ Icc (-r) r, empScoreDeriv X n t ω < 0) :
    (frechetMeanSet (fun s ↦ empNegLogLik X n s ω) ∩ Icc (-r) r).Subsingleton := by
  have hanti := strictAntiOn_empScore_of_deriv_neg hderiv
  intro t₁ ht₁ t₂ ht₂
  refine hanti.injOn ht₁.2 ht₂.2 ?_
  rw [frechetMeanSet_empNegLogLik_subset_score_zero ht₁.1,
    frechetMeanSet_empNegLogLik_subset_score_zero ht₂.1]

/-- Almost surely, the empirical Fréchet mean set intersected with `[-r_{m,2}, r_{m,2}]` is
eventually a subsingleton. -/
theorem frechetMeanSet_inter_rM2_subsingleton_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n > N,
      (frechetMeanSet (fun s ↦ empNegLogLik X n s ω) ∩ Icc (-rM2 m) (rM2 m)).Subsingleton := by
  have hc2 : 0 < cM2 m := cM2_pos hm
  have hr_lt : rM2 m < 1 := rM2_lt_one hm
  have hsub : Icc (-rM2 m) (rM2 m) ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (by linarith) hr_lt.le
  filter_upwards [empScoreDeriv_uniform_eventually_le_ae hm hX hInd hlaw] with ω hω
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hω (cM2 m) hc2)
  refine ⟨N, fun n hn ↦ frechetMeanSet_inter_subsingleton_of_deriv_neg fun t ht ↦ ?_⟩
  have habs := (abs_sub_le_iff.mp (hN n hn.le t (hsub ht))).1
  have hle := expectedScoreDeriv_le_neg_two_cM2 hm ht
  linarith

/-- Almost surely, for all sufficiently large `n`, there is a unique empirical Fréchet mean in
`[-r_{m,2}, r_{m,2}]`. -/
theorem frechetMeanSet_inter_rM2_unique_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n > N,
      ∃! t, t ∈ Icc (-rM2 m) (rM2 m) ∧ t ∈ frechetMeanSet (fun s ↦ empNegLogLik X n s ω) := by
  have hr_pos : 0 < rM2 m := rM2_pos hm
  filter_upwards [frechetMeanSet_subset_Icc_eps_ae hm hX hInd hlaw,
    frechetMeanSet_inter_rM2_subsingleton_ae hm hX hInd hlaw] with ω hconf ⟨N₂, hN₂⟩
  obtain ⟨N₁, hN₁⟩ := hconf (rM2 m) hr_pos
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn1 : N₁ < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn2 : N₂ < n := lt_of_le_of_lt (le_max_right _ _) hn
  obtain ⟨t₀, ht₀⟩ := frechetMeanSet_empNegLogLik_nonempty (n := n) (by omega) X ω
  refine ⟨t₀, ⟨hN₁ n hn1 ht₀, ht₀⟩, fun t ht ↦ hN₂ n hn2 ⟨ht.2, ht.1⟩ ⟨ht₀, hN₁ n hn1 ht₀⟩⟩

/-- Almost surely, the cardinality of `C_{Q_n(ω)} ∩ [-r_{m,2}, r_{m,2}]` is eventually `1`. -/
theorem frechetMeanSet_inter_rM2_ncard_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n > N,
      (frechetMeanSet (fun s ↦ empNegLogLik X n s ω) ∩ Icc (-rM2 m) (rM2 m)).ncard = 1 := by
  filter_upwards [frechetMeanSet_inter_rM2_unique_ae hm hX hInd hlaw] with ω ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨t₀, ⟨ht₀_Icc, ht₀_mem⟩, ht₀_uniq⟩ := hN n hn
  rw [Set.ncard_eq_one]
  refine ⟨t₀, Set.ext fun t ↦ ?_⟩
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  exact ⟨fun ht ↦ ht₀_uniq t ⟨ht.2, ht.1⟩, fun h ↦ h ▸ ⟨ht₀_mem, ht₀_Icc⟩⟩

/-- Almost surely, the global empirical Fréchet mean set `C_{Q_n(ω)}` is eventually a singleton. -/
theorem frechetMeanSet_unique_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n > N,
      ∃! t : ℝ, t ∈ frechetMeanSet (fun s ↦ empNegLogLik X n s ω) := by
  have hr_pos : 0 < rM2 m := rM2_pos hm
  filter_upwards [frechetMeanSet_subset_Icc_eps_ae hm hX hInd hlaw,
    frechetMeanSet_inter_rM2_unique_ae hm hX hInd hlaw] with ω hconf ⟨N₂, hN₂⟩
  obtain ⟨N₁, hN₁⟩ := hconf (rM2 m) hr_pos
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn1 : N₁ < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn2 : N₂ < n := lt_of_le_of_lt (le_max_right _ _) hn
  obtain ⟨t₀, ⟨_, ht₀_mem⟩, ht₀_uniq⟩ := hN₂ n hn2
  exact ⟨t₀, ht₀_mem, fun t ht ↦ ht₀_uniq t ⟨hN₁ n hn1 ht, ht⟩⟩

end EventualUniqueness

/-! ### 2. Localization Events and Deterministic Score Equivalences -/

section LocalizationEvents

variable {Ω : Type*}

/-- Boundary sign event `A_{n,1}`: `D_n(-r_{m,2}) > 0 > D_n(r_{m,2})`. -/
def goodEvent1 (m : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) : Set Ω :=
  {ω | 0 < empScore X n (-rM2 m) ω ∧ empScore X n (rM2 m) ω < 0}

theorem goodEvent1_def (m : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) :
    goodEvent1 m X n = {ω | 0 < empScore X n (-rM2 m) ω ∧ empScore X n (rM2 m) ω < 0} := by
  rfl

@[simp]
theorem mem_goodEvent1_iff {m : ℝ} {X : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} :
    ω ∈ goodEvent1 m X n ↔ 0 < empScore X n (-rM2 m) ω ∧ empScore X n (rM2 m) ω < 0 := by
  rfl

/-- Local negative slope event `A_{n,2}`: `D_n'(t) ≤ -c_{m,2} / 2` on `[-r_{m,2}, r_{m,2}]`. -/
def goodEvent2 (m : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) : Set Ω :=
  {ω | ∀ t ∈ Icc (-rM2 m) (rM2 m), empScoreDeriv X n t ω ≤ -(cM2 m / 2)}

theorem goodEvent2_def (m : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) :
    goodEvent2 m X n =
      {ω | ∀ t ∈ Icc (-rM2 m) (rM2 m), empScoreDeriv X n t ω ≤ -(cM2 m / 2)} := by
  rfl

@[simp]
theorem mem_goodEvent2_iff {m : ℝ} {X : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} :
    ω ∈ goodEvent2 m X n ↔
      ∀ t ∈ Icc (-rM2 m) (rM2 m), empScoreDeriv X n t ω ≤ -(cM2 m / 2) := by
  rfl

/-- Uniqueness and localization event `A_{n,3}`: the empirical Fréchet mean set is a subsingleton
and `θhat_n ∈ [-r_{m,2} / 2, r_{m,2} / 2]`. -/
def goodEvent3 (m : ℝ) (θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) : Set Ω :=
  {ω | Set.Subsingleton (frechetMeanSet (fun t ↦ empNegLogLik X n t ω)) ∧
    mleEval θhat X n ω ∈ Icc (-(rM2 m / 2)) (rM2 m / 2)}

theorem goodEvent3_def (m : ℝ) (θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) :
    goodEvent3 m θhat X n =
      {ω | Set.Subsingleton (frechetMeanSet (fun t ↦ empNegLogLik X n t ω)) ∧
        mleEval θhat X n ω ∈ Icc (-(rM2 m / 2)) (rM2 m / 2)} := by
  rfl

@[simp]
theorem mem_goodEvent3_iff {m : ℝ} {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ} {X : ℕ → Ω → ℝ}
    {n : ℕ} {ω : Ω} :
    ω ∈ goodEvent3 m θhat X n ↔
      Set.Subsingleton (frechetMeanSet (fun t ↦ empNegLogLik X n t ω)) ∧
        mleEval θhat X n ω ∈ Icc (-(rM2 m / 2)) (rM2 m / 2) := by
  rfl

/-- Combined localization event `A_n = A_{n,1} ∩ A_{n,2} ∩ A_{n,3}`. -/
def goodEvent (m : ℝ) (θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) : Set Ω :=
  goodEvent1 m X n ∩ goodEvent2 m X n ∩ goodEvent3 m θhat X n

theorem goodEvent_def (m : ℝ) (θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) :
    goodEvent m θhat X n = goodEvent1 m X n ∩ goodEvent2 m X n ∩ goodEvent3 m θhat X n := by
  rfl

@[simp]
theorem mem_goodEvent_iff {m : ℝ} {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ} {X : ℕ → Ω → ℝ}
    {n : ℕ} {ω : Ω} :
    ω ∈ goodEvent m θhat X n ↔
      ω ∈ goodEvent1 m X n ∧ ω ∈ goodEvent2 m X n ∧ ω ∈ goodEvent3 m θhat X n := by
  simp only [goodEvent, Set.mem_inter_iff, and_assoc]

private lemma strictAntiOn_empScore_of_mem_goodEvent {m : ℝ} (hm : 1 / 2 < m)
    {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ} {X : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hω : ω ∈ goodEvent m θhat X n) :
    StrictAntiOn (fun t ↦ empScore X n t ω) (Icc (-rM2 m) (rM2 m)) := by
  have hc2 : 0 < cM2 m := cM2_pos hm
  have h2 := (mem_goodEvent2_iff.mp (mem_goodEvent_iff.mp hω).2.1)
  exact strictAntiOn_empScore_of_deriv_neg fun t ht ↦ lt_of_le_of_lt (h2 t ht) (by linarith)

private lemma mleEval_mem_rM2_of_mem_goodEvent {m : ℝ} (hm : 1 / 2 < m)
    {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ} {X : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hω : ω ∈ goodEvent m θhat X n) :
    mleEval θhat X n ω ∈ Icc (-rM2 m) (rM2 m) := by
  have hr : 0 < rM2 m := rM2_pos hm
  have h3 := (mem_goodEvent3_iff.mp (mem_goodEvent_iff.mp hω).2.2).2
  exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

/-- On `goodEvent`, for every `t ∈ [-r_{m,2}, r_{m,2}]`, `θhat_n < t ↔ D_n(t) < 0`. -/
theorem mleEval_lt_iff_empScore_lt_of_mem_goodEvent {m : ℝ} (hm : 1 / 2 < m) {n : ℕ} (hn : 1 ≤ n)
    {θhat : ∀ k : ℕ, (Fin k → ℝ) → ℝ} (hMLE : IsLocationMLE m n (θhat n))
    {X : ℕ → Ω → ℝ} {ω : Ω} (hω : ω ∈ goodEvent m θhat X n)
    {t : ℝ} (ht : t ∈ Icc (-rM2 m) (rM2 m)) :
    mleEval θhat X n ω < t ↔ empScore X n t ω < 0 := by
  have hanti := strictAntiOn_empScore_of_mem_goodEvent hm hω
  have hθ_mem := mleEval_mem_rM2_of_mem_goodEvent hm hω
  have hθ_zero : empScore X n (mleEval θhat X n ω) ω = 0 :=
    frechetMeanSet_empNegLogLik_subset_score_zero (mleEval_mem_frechetMeanSet hm hn hMLE X ω)
  constructor
  · intro hlt
    rw [← hθ_zero]
    exact hanti hθ_mem ht hlt
  · intro hlt
    by_contra hnot
    have hle : t ≤ mleEval θhat X n ω := not_lt.mp hnot
    have hge : empScore X n (mleEval θhat X n ω) ω ≤ empScore X n t ω :=
      hanti.antitoneOn ht hθ_mem hle
    linarith

/-- On `goodEvent`, for every `t ∈ [-r_{m,2}, r_{m,2}]`, `t < θhat_n ↔ 0 < D_n(t)`. -/
theorem mleEval_gt_iff_empScore_gt_of_mem_goodEvent {m : ℝ} (hm : 1 / 2 < m) {n : ℕ} (hn : 1 ≤ n)
    {θhat : ∀ k : ℕ, (Fin k → ℝ) → ℝ} (hMLE : IsLocationMLE m n (θhat n))
    {X : ℕ → Ω → ℝ} {ω : Ω} (hω : ω ∈ goodEvent m θhat X n)
    {t : ℝ} (ht : t ∈ Icc (-rM2 m) (rM2 m)) :
    t < mleEval θhat X n ω ↔ 0 < empScore X n t ω := by
  have hanti := strictAntiOn_empScore_of_mem_goodEvent hm hω
  have hθ_mem := mleEval_mem_rM2_of_mem_goodEvent hm hω
  have hθ_zero : empScore X n (mleEval θhat X n ω) ω = 0 :=
    frechetMeanSet_empNegLogLik_subset_score_zero (mleEval_mem_frechetMeanSet hm hn hMLE X ω)
  constructor
  · intro hlt
    rw [← hθ_zero]
    exact hanti ht hθ_mem hlt
  · intro hlt
    by_contra hnot
    have hle : mleEval θhat X n ω ≤ t := not_lt.mp hnot
    have hge : empScore X n t ω ≤ empScore X n (mleEval θhat X n ω) ω :=
      hanti.antitoneOn hθ_mem ht hle
    linarith

/-- On `goodEvent`, for every `t ∈ [-r_{m,2}, r_{m,2}]`, `θhat_n ≤ t ↔ D_n(t) ≤ 0`. -/
theorem mleEval_le_iff_empScore_le_of_mem_goodEvent {m : ℝ} (hm : 1 / 2 < m) {n : ℕ} (hn : 1 ≤ n)
    {θhat : ∀ k : ℕ, (Fin k → ℝ) → ℝ} (hMLE : IsLocationMLE m n (θhat n))
    {X : ℕ → Ω → ℝ} {ω : Ω} (hω : ω ∈ goodEvent m θhat X n)
    {t : ℝ} (ht : t ∈ Icc (-rM2 m) (rM2 m)) :
    mleEval θhat X n ω ≤ t ↔ empScore X n t ω ≤ 0 := by
  rw [← not_lt, ← not_lt]
  exact not_congr (mleEval_gt_iff_empScore_gt_of_mem_goodEvent hm hn hMLE hω ht)

/-- Almost surely, `ω` belongs to `goodEvent m θhat X n` for all sufficiently large `n`. -/
theorem ae_eventually_goodEvent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ} {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (hMLE : IsLocationMLEFamily m θhat) (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∈ goodEvent m θhat X n := by
  have hr_pos : 0 < rM2 m := rM2_pos hm
  have hr_lt : rM2 m < 1 := rM2_lt_one hm
  have hc2 : 0 < cM2 m := cM2_pos hm
  have hG_neg : expectedScore m (rM2 m) < 0 := expectedScore_neg_of_pos hm hr_pos
  have hG_pos : 0 < expectedScore m (-rM2 m) := expectedScore_pos_of_neg hm (neg_lt_zero.mpr hr_pos)
  set η : ℝ := (-expectedScore m (rM2 m)) / 2 with hη_def
  have hη : 0 < η := by linarith
  have hsub : Icc (-rM2 m) (rM2 m) ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (by linarith) hr_lt.le
  filter_upwards [empScore_uniform_eventually_le_ae hm hX hInd hlaw,
    empScoreDeriv_uniform_eventually_le_ae hm hX hInd hlaw,
    frechetMeanSet_subset_Icc_eps_ae hm hX hInd hlaw] with ω hD hD' hconf
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hD η hη)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hD' (cM2 m) hc2)
  obtain ⟨N₃, hN₃⟩ := hconf (rM2 m / 2) (by positivity)
  rw [Filter.eventually_atTop]
  refine ⟨max (max N₁ N₂) (N₃ + 1), fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : N₃ < n := lt_of_lt_of_le (Nat.lt_succ_self N₃) (le_trans (le_max_right _ _) hn)
  have h1 : ω ∈ goodEvent1 m X n := by
    rw [mem_goodEvent1_iff]
    have hneg := (abs_sub_le_iff.mp (hN₁ n hn1 (-rM2 m) ⟨by linarith, by linarith⟩)).2
    have hpos := (abs_sub_le_iff.mp (hN₁ n hn1 (rM2 m) ⟨by linarith, by linarith⟩)).1
    have hodd : expectedScore m (-rM2 m) = -expectedScore m (rM2 m) := expectedScore_neg m (rM2 m)
    constructor <;> linarith [hη_def]
  have h2 : ω ∈ goodEvent2 m X n := by
    rw [mem_goodEvent2_iff]
    intro t ht
    have habs := (abs_sub_le_iff.mp (hN₂ n hn2 t (hsub ht))).1
    have hle := expectedScoreDeriv_le_neg_two_cM2 hm ht
    linarith
  have h3 : ω ∈ goodEvent3 m θhat X n := by
    rw [mem_goodEvent3_iff]
    have hsub_half := hN₃ n hn3
    have hsub_full : frechetMeanSet (fun t ↦ empNegLogLik X n t ω) ⊆ Icc (-rM2 m) (rM2 m) :=
      hsub_half.trans (Icc_subset_Icc (by linarith) (by linarith))
    have hsubsing : Set.Subsingleton (frechetMeanSet (fun t ↦ empNegLogLik X n t ω)) := by
      have hss := frechetMeanSet_inter_subsingleton_of_deriv_neg
        (fun t ht ↦ lt_of_le_of_lt (mem_goodEvent2_iff.mp h2 t ht) (by linarith))
      intro t₁ ht₁ t₂ ht₂
      exact hss ⟨ht₁, hsub_full ht₁⟩ ⟨ht₂, hsub_full ht₂⟩
    have hmle_mem : mleEval θhat X n ω ∈ frechetMeanSet (fun t ↦ empNegLogLik X n t ω) :=
      mleEval_mem_frechetMeanSet hm (by omega) ((isLocationMLEFamily_iff.mp hMLE) n (by omega)) X ω
    exact ⟨hsubsing, hsub_half hmle_mem⟩
  exact mem_goodEvent_iff.mpr ⟨h1, h2, h3⟩

end LocalizationEvents

/-! ### 3. Exponential Decay of `P(A_n^c)` and Score-Comparison Bounds -/

section ExponentialLocalization

private lemma lambdaMOfR_pos {m r : ℝ} (hm : 1 / 2 < m) (hr : 0 < r) : 0 < lambdaMOfR m r := by
  rw [lambdaMOfR_apply]
  have hlam : 0 < lambdaM m := by rw [lambdaM_apply]; linarith
  have hdel : 0 < deltaM m r := by
    rw [deltaM_apply]
    have hlt := expectedLoss_strictMonoOn_Ici hm le_rfl hr.le hr
    linarith
  exact div_pos (lt_min hlam hdel) two_pos

private lemma abs_measureReal_sub_le_of_inter_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {E F A : Set Ω} (hEF : E ∩ A = F ∩ A) :
    |P.real E - P.real F| ≤ P.real Aᶜ := by
  have hE : E ⊆ F ∪ Aᶜ := fun ω hω ↦ by
    by_cases hA : ω ∈ A
    · have hmem : ω ∈ F ∩ A := hEF ▸ ⟨hω, hA⟩
      exact Or.inl hmem.1
    · exact Or.inr hA
  have hF : F ⊆ E ∪ Aᶜ := fun ω hω ↦ by
    by_cases hA : ω ∈ A
    · have hmem : ω ∈ E ∩ A := hEF.symm ▸ ⟨hω, hA⟩
      exact Or.inl hmem.1
    · exact Or.inr hA
  have h1 : P.real E ≤ P.real F + P.real Aᶜ :=
    (measureReal_mono hE).trans (measureReal_union_le F Aᶜ)
  have h2 : P.real F ≤ P.real E + P.real Aᶜ :=
    (measureReal_mono hF).trans (measureReal_union_le E Aᶜ)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Exponential upper bound on `P(A_n^c)` with positive constants depending only on `m`. -/
theorem measureReal_goodEvent_compl_le {m : ℝ} (hm : 1 / 2 < m) :
    ∃ c₉ > 0, ∃ c₁₀ > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℝ} {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ},
        IsLocationMLEFamily m θhat → (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) →
        ∀ n : ℕ, 1 ≤ n →
          P.real (goodEvent m θhat X n)ᶜ ≤ c₉ * Real.exp (-c₁₀ * (n : ℝ)) := by
  have hr_pos : 0 < rM2 m := rM2_pos hm
  have hr_lt : rM2 m < 1 := rM2_lt_one hm
  have hc2 : 0 < cM2 m := cM2_pos hm
  have hlam : 0 < lambdaM m := by rw [lambdaM_apply]; linarith
  have hc7 : 0 < cM7 m := cM7_pos hm
  have hc3 : 0 < cM3 m := cM3_pos m
  have hlamR : 0 < lambdaMOfR m (rM2 m / 3) := lambdaMOfR_pos hm (by positivity)
  set η : ℝ := (-expectedScore m (rM2 m)) / 2 with hη_def
  have hG_neg : expectedScore m (rM2 m) < 0 := expectedScore_neg_of_pos hm hr_pos
  have hη : 0 < η := by linarith
  obtain ⟨c₁, hc₁, htail1⟩ := empScore_uniform_exp_tail hη
  obtain ⟨c₂, hc₂, htail2⟩ := empScoreDeriv_uniform_exp_tail hc2
  set c₈ : ℝ := (1 / 2) * min (lambdaMOfR m (rM2 m / 3)) (cM7 m * lambdaM m)
  have hc₈_pos : 0 < c₈ := mul_pos (by norm_num) (lt_min hlamR (mul_pos hc7 hlam))
  have hc₈_lt1 : c₈ < lambdaMOfR m (rM2 m / 3) := by
    have hle : c₈ ≤ (1 / 2) * lambdaMOfR m (rM2 m / 3) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    linarith
  have hc₈_lt2 : c₈ < cM7 m * lambdaM m := by
    have hle : c₈ ≤ (1 / 2) * (cM7 m * lambdaM m) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    linarith
  obtain ⟨N, htail3⟩ := empNegLogLik_inf_exp_tail hm (by positivity : 0 < rM2 m / 3) hc₈_pos hc₈_lt1
  set d₁ : ℝ := η ^ 2 / 2
  set d₂ : ℝ := (cM2 m) ^ 2 / 12
  set d₃ : ℝ := c₈ ^ 2 / (8 * cM3 m)
  set d₄ : ℝ := c₈ ^ 2 / (2 * cM7 m)
  have hd₁ : 0 < d₁ := by positivity
  have hd₂ : 0 < d₂ := by positivity
  have hd₃ : 0 < d₃ := by positivity
  have hd₄ : 0 < d₄ := by positivity
  set c₁₀ : ℝ := min (min d₁ d₂) (min d₃ d₄)
  have hc₁₀ : 0 < c₁₀ := lt_min (lt_min hd₁ hd₂) (lt_min hd₃ hd₄)
  set c₉ : ℝ := max (c₁ + c₂ + 3) (Real.exp (c₁₀ * (N : ℝ)))
  have hc₉ : 0 < c₉ := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  refine ⟨c₉, hc₉, c₁₀, hc₁₀, fun {Ω} _ {P} _ {X} {θhat} hMLE hX hInd hlaw n hn ↦ ?_⟩
  by_cases hnN : N ≤ n
  · let B₁ : Set Ω := {ω | ∃ t : ℝ, rM2 m / 3 ≤ |t| ∧
      empNegLogLik X n t ω < expectedLoss m 0 + c₈}
    let B₂ : Set Ω := {ω | expectedLoss m 0 + c₈ ≤ empNegLogLik X n 0 ω}
    have hsub_compl : (goodEvent m θhat X n)ᶜ ⊆
        (goodEvent1 m X n)ᶜ ∪ (goodEvent2 m X n)ᶜ ∪ B₁ ∪ B₂ := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
      obtain ⟨⟨⟨h1, h2⟩, hB₁⟩, hB₂⟩ := hnot
      have h0_lt : empNegLogLik X n 0 ω < expectedLoss m 0 + c₈ := by
        simpa [B₂] using hB₂
      have hconf : ∀ t ∈ frechetMeanSet (fun s ↦ empNegLogLik X n s ω), |t| < rM2 m / 3 := by
        intro t ht
        by_contra hge
        exact hB₁ ⟨t, not_lt.mp hge, lt_of_le_of_lt (mem_frechetMeanSet_iff.mp ht 0) h0_lt⟩
      have hsub_full : frechetMeanSet (fun s ↦ empNegLogLik X n s ω) ⊆ Icc (-rM2 m) (rM2 m) := by
        intro t ht
        have habs := abs_lt.mp (hconf t ht)
        exact ⟨by linarith, by linarith⟩
      have hsubsing : Set.Subsingleton (frechetMeanSet (fun s ↦ empNegLogLik X n s ω)) := by
        have hss := frechetMeanSet_inter_subsingleton_of_deriv_neg
          (fun t ht ↦ lt_of_le_of_lt (mem_goodEvent2_iff.mp h2 t ht) (by linarith))
        intro t₁ ht₁ t₂ ht₂
        exact hss ⟨ht₁, hsub_full ht₁⟩ ⟨ht₂, hsub_full ht₂⟩
      have hmle_mem : mleEval θhat X n ω ∈ frechetMeanSet (fun s ↦ empNegLogLik X n s ω) :=
        mleEval_mem_frechetMeanSet hm hn ((isLocationMLEFamily_iff.mp hMLE) n hn) X ω
      have hmle_abs := abs_lt.mp (hconf _ hmle_mem)
      have h3 : ω ∈ goodEvent3 m θhat X n :=
        ⟨hsubsing, ⟨by linarith, by linarith⟩⟩
      exact hω (mem_goodEvent_iff.mpr ⟨h1, h2, h3⟩)
    have hsub1 : (goodEvent1 m X n)ᶜ ⊆
        {ω | ∃ t ∈ Icc (-1 : ℝ) 1, η < |empScore X n t ω - expectedScore m t|} := by
      intro ω hω
      rw [Set.mem_compl_iff, mem_goodEvent1_iff, not_and_or, not_lt, not_lt] at hω
      rcases hω with hlo | hhi
      · refine ⟨-rM2 m, ⟨by linarith, by linarith⟩, ?_⟩
        have hodd : expectedScore m (-rM2 m) = -expectedScore m (rM2 m) :=
          expectedScore_neg m (rM2 m)
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith [hη_def]
      · refine ⟨rM2 m, ⟨by linarith, by linarith⟩, ?_⟩
        rw [abs_of_nonneg (by linarith)]
        linarith [hη_def]
    have hsub2 : (goodEvent2 m X n)ᶜ ⊆
        {ω | ∃ t ∈ Icc (-1 : ℝ) 1, cM2 m < |empScoreDeriv X n t ω - expectedScoreDeriv m t|} := by
      intro ω hω
      rw [Set.mem_compl_iff, mem_goodEvent2_iff] at hω
      push Not at hω
      obtain ⟨t, ht, hgt⟩ := hω
      refine ⟨t, Icc_subset_Icc (by linarith) hr_lt.le ht, ?_⟩
      have hle := expectedScoreDeriv_le_neg_two_cM2 hm ht
      rw [abs_of_pos (by linarith)]
      linarith
    have hP1 : P.real (goodEvent1 m X n)ᶜ ≤ c₁ * Real.exp (-d₁ * (n : ℝ)) :=
      (measureReal_mono hsub1).trans (htail1 hm hX hInd hlaw n hn)
    have hP2 : P.real (goodEvent2 m X n)ᶜ ≤ c₂ * Real.exp (-d₂ * (n : ℝ)) :=
      (measureReal_mono hsub2).trans (htail2 hm hX hInd hlaw n hn)
    have hP3 : P.real B₁ ≤ 2 * Real.exp (-d₃ * (n : ℝ)) :=
      htail3 hX hInd hlaw n hnN
    have hP4 : P.real B₂ ≤ Real.exp (-d₄ * (n : ℝ)) := by
      have h := empNegLogLik_zero_exp_tail hm hX hInd hlaw hc₈_pos hc₈_lt2 hn
      have hexp : -(n : ℝ) * c₈ ^ 2 / (2 * cM7 m) = -d₄ * (n : ℝ) := by dsimp [d₄]; ring
      rwa [hexp] at h
    have hexp_le : ∀ {d : ℝ}, c₁₀ ≤ d → Real.exp (-d * (n : ℝ)) ≤ Real.exp (-c₁₀ * (n : ℝ)) :=
      fun hd ↦ Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have he1 : Real.exp (-d₁ * (n : ℝ)) ≤ Real.exp (-c₁₀ * (n : ℝ)) :=
      hexp_le ((min_le_left _ _).trans (min_le_left _ _))
    have he2 : Real.exp (-d₂ * (n : ℝ)) ≤ Real.exp (-c₁₀ * (n : ℝ)) :=
      hexp_le ((min_le_left _ _).trans (min_le_right _ _))
    have he3 : Real.exp (-d₃ * (n : ℝ)) ≤ Real.exp (-c₁₀ * (n : ℝ)) :=
      hexp_le ((min_le_right _ _).trans (min_le_left _ _))
    have he4 : Real.exp (-d₄ * (n : ℝ)) ≤ Real.exp (-c₁₀ * (n : ℝ)) :=
      hexp_le ((min_le_right _ _).trans (min_le_right _ _))
    have hunion : P.real (goodEvent m θhat X n)ᶜ ≤
        P.real (goodEvent1 m X n)ᶜ + P.real (goodEvent2 m X n)ᶜ + P.real B₁ + P.real B₂ := by
      have u1 := (measureReal_mono (μ := P) hsub_compl).trans (measureReal_union_le (μ := P) _ B₂)
      have u2 := measureReal_union_le (μ := P) ((goodEvent1 m X n)ᶜ ∪ (goodEvent2 m X n)ᶜ) B₁
      have u3 := measureReal_union_le (μ := P) (goodEvent1 m X n)ᶜ (goodEvent2 m X n)ᶜ
      linarith
    have hc123 : c₁ + c₂ + 3 ≤ c₉ := le_max_left _ _
    have hsum : P.real (goodEvent m θhat X n)ᶜ ≤ (c₁ + c₂ + 3) * Real.exp (-c₁₀ * (n : ℝ)) := by
      nlinarith [hc₁.le, hc₂.le]
    exact hsum.trans (mul_le_mul_of_nonneg_right hc123 (Real.exp_pos _).le)
  · have hn_lt : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_of_not_ge hnN)
    have hprob : P.real (goodEvent m θhat X n)ᶜ ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    have hmul : (1 : ℝ) ≤ Real.exp (c₁₀ * (N : ℝ)) * Real.exp (-c₁₀ * (n : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    exact hprob.trans (hmul.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.exp_pos _).le))

/-- The complement probability `P(A_n^c)` tends to `0` as `n → ∞`. -/
theorem tendsto_measureReal_goodEvent_compl
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ} {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (hMLE : IsLocationMLEFamily m θhat) (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    Tendsto (fun n ↦ P.real (goodEvent m θhat X n)ᶜ) atTop (𝓝 0) := by
  obtain ⟨c₉, _, c₁₀, hc₁₀, hbd⟩ := measureReal_goodEvent_compl_le hm
  have hlim : Tendsto (fun n : ℕ ↦ c₉ * Real.exp (-c₁₀ * (n : ℝ))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun n : ℕ ↦ -c₁₀ * (n : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc₁₀) tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul c₉
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim
  exact Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ hbd hMLE hX hInd hlaw n hn⟩

/-- The localization event probability `P(A_n)` tends to `1` as `n → ∞`. -/
theorem tendsto_measureReal_goodEvent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ} {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (hMLE : IsLocationMLEFamily m θhat) (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    Tendsto (fun n ↦ P.real (goodEvent m θhat X n)) atTop (𝓝 1) := by
  have hlo : Tendsto (fun n ↦ 1 - P.real (goodEvent m θhat X n)ᶜ) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_measureReal_goodEvent_compl hm hMLE hX hInd hlaw)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun n ↦ ?_)
    (fun n ↦ (measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  have huniv : (1 : ℝ) ≤ P.real (goodEvent m θhat X n) + P.real (goodEvent m θhat X n)ᶜ := by
    have h := measureReal_union_le (μ := P) (goodEvent m θhat X n) (goodEvent m θhat X n)ᶜ
    rwa [Set.union_compl_self, probReal_univ] at h
  linarith

/-- Comparison bound `|P(θhat_n > ε) - P(D_n(ε) > 0)| ≤ 2 P(A_n^c)` for `ε ∈ [-r_{m,2}, r_{m,2}]`.
-/
theorem abs_prob_mle_gt_sub_score_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℝ} (hm : 1 / 2 < m) {n : ℕ} (hn : 1 ≤ n)
    {θhat : ∀ k : ℕ, (Fin k → ℝ) → ℝ} (hMLE : IsLocationMLE m n (θhat n))
    {X : ℕ → Ω → ℝ} {ε : ℝ} (hε : ε ∈ Icc (-rM2 m) (rM2 m)) :
    |P.real {ω | ε < mleEval θhat X n ω} - P.real {ω | 0 < empScore X n ε ω}| ≤
      2 * P.real (goodEvent m θhat X n)ᶜ := by
  have hinter : {ω | ε < mleEval θhat X n ω} ∩ goodEvent m θhat X n =
      {ω | 0 < empScore X n ε ω} ∩ goodEvent m θhat X n := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h, hA⟩ ↦ ⟨(mleEval_gt_iff_empScore_gt_of_mem_goodEvent hm hn hMLE hA hε).mp h, hA⟩,
      fun ⟨h, hA⟩ ↦ ⟨(mleEval_gt_iff_empScore_gt_of_mem_goodEvent hm hn hMLE hA hε).mpr h, hA⟩⟩
  have h1 := abs_measureReal_sub_le_of_inter_eq (P := P) hinter
  linarith [measureReal_nonneg (μ := P) (s := (goodEvent m θhat X n)ᶜ)]

/-- Comparison bound `|P(θhat_n < t) - P(D_n(t) < 0)| ≤ 2 P(A_n^c)` for `t ∈ [-r_{m,2}, r_{m,2}]`.
-/
theorem abs_prob_mle_lt_sub_score_lt_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℝ} (hm : 1 / 2 < m) {n : ℕ} (hn : 1 ≤ n)
    {θhat : ∀ k : ℕ, (Fin k → ℝ) → ℝ} (hMLE : IsLocationMLE m n (θhat n))
    {X : ℕ → Ω → ℝ} {t : ℝ} (ht : t ∈ Icc (-rM2 m) (rM2 m)) :
    |P.real {ω | mleEval θhat X n ω < t} - P.real {ω | empScore X n t ω < 0}| ≤
      2 * P.real (goodEvent m θhat X n)ᶜ := by
  have hinter : {ω | mleEval θhat X n ω < t} ∩ goodEvent m θhat X n =
      {ω | empScore X n t ω < 0} ∩ goodEvent m θhat X n := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h, hA⟩ ↦ ⟨(mleEval_lt_iff_empScore_lt_of_mem_goodEvent hm hn hMLE hA ht).mp h, hA⟩,
      fun ⟨h, hA⟩ ↦ ⟨(mleEval_lt_iff_empScore_lt_of_mem_goodEvent hm hn hMLE hA ht).mpr h, hA⟩⟩
  have h1 := abs_measureReal_sub_le_of_inter_eq (P := P) hinter
  linarith [measureReal_nonneg (μ := P) (s := (goodEvent m θhat X n)ᶜ)]

/-- Comparison bound `|P(θhat_n ≤ t) - P(D_n(t) ≤ 0)| ≤ 2 P(A_n^c)` for `t ∈ [-r_{m,2}, r_{m,2}]`.
-/
theorem abs_prob_mle_le_sub_score_le_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℝ} (hm : 1 / 2 < m) {n : ℕ} (hn : 1 ≤ n)
    {θhat : ∀ k : ℕ, (Fin k → ℝ) → ℝ} (hMLE : IsLocationMLE m n (θhat n))
    {X : ℕ → Ω → ℝ} {t : ℝ} (ht : t ∈ Icc (-rM2 m) (rM2 m)) :
    |P.real {ω | mleEval θhat X n ω ≤ t} - P.real {ω | empScore X n t ω ≤ 0}| ≤
      2 * P.real (goodEvent m θhat X n)ᶜ := by
  have hinter : {ω | mleEval θhat X n ω ≤ t} ∩ goodEvent m θhat X n =
      {ω | empScore X n t ω ≤ 0} ∩ goodEvent m θhat X n := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h, hA⟩ ↦ ⟨(mleEval_le_iff_empScore_le_of_mem_goodEvent hm hn hMLE hA ht).mp h, hA⟩,
      fun ⟨h, hA⟩ ↦ ⟨(mleEval_le_iff_empScore_le_of_mem_goodEvent hm hn hMLE hA ht).mpr h, hA⟩⟩
  have h1 := abs_measureReal_sub_le_of_inter_eq (P := P) hinter
  linarith [measureReal_nonneg (μ := P) (s := (goodEvent m θhat X n)ᶜ)]

/-- Exponential upper-tail comparison bound between `P(θhat_n > ε)` and `P(D_n(ε) > 0)`. -/
theorem abs_prob_mle_gt_sub_score_gt_exp_le {m : ℝ} (hm : 1 / 2 < m) :
    ∃ c₉ > 0, ∃ c₁₀ > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℝ} {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ},
        IsLocationMLEFamily m θhat → (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) →
        ∀ ε ∈ Icc (-rM2 m) (rM2 m), ∀ n : ℕ, 1 ≤ n →
          |P.real {ω | ε < mleEval θhat X n ω} - P.real {ω | 0 < empScore X n ε ω}| ≤
            2 * c₉ * Real.exp (-c₁₀ * (n : ℝ)) := by
  obtain ⟨c₉, hc₉, c₁₀, hc₁₀, hbd⟩ := measureReal_goodEvent_compl_le hm
  refine ⟨c₉, hc₉, c₁₀, hc₁₀, fun {Ω} _ {P} _ {X} {θhat} hMLE hX hInd hlaw ε hε n hn ↦ ?_⟩
  have h1 := abs_prob_mle_gt_sub_score_gt_le (P := P) (X := X) hm hn
    ((isLocationMLEFamily_iff.mp hMLE) n hn) hε
  have h2 := hbd hMLE hX hInd hlaw n hn
  linarith

/-- Exponential lower-tail comparison bound between `P(θhat_n < -ε)` and `P(D_n(-ε) < 0)`. -/
theorem abs_prob_mle_lt_neg_sub_score_lt_exp_le {m : ℝ} (hm : 1 / 2 < m) :
    ∃ c₉ > 0, ∃ c₁₀ > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℝ} {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ},
        IsLocationMLEFamily m θhat → (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) →
        ∀ ε ∈ Icc (-rM2 m) (rM2 m), ∀ n : ℕ, 1 ≤ n →
          |P.real {ω | mleEval θhat X n ω < -ε} - P.real {ω | empScore X n (-ε) ω < 0}| ≤
            2 * c₉ * Real.exp (-c₁₀ * (n : ℝ)) := by
  obtain ⟨c₉, hc₉, c₁₀, hc₁₀, hbd⟩ := measureReal_goodEvent_compl_le hm
  refine ⟨c₉, hc₉, c₁₀, hc₁₀, fun {Ω} _ {P} _ {X} {θhat} hMLE hX hInd hlaw ε hε n hn ↦ ?_⟩
  have hneg : -ε ∈ Icc (-rM2 m) (rM2 m) := ⟨by linarith [hε.2], by linarith [hε.1]⟩
  have h1 := abs_prob_mle_lt_sub_score_lt_le (P := P) (X := X) hm hn
    ((isLocationMLEFamily_iff.mp hMLE) n hn) hneg
  have h2 := hbd hMLE hX hInd hlaw n hn
  linarith

end ExponentialLocalization

/-! ### 4. Asymptotic Normality of the Location MLE -/

section AsymptoticNormality

private lemma tendsto_prob_scaled_mle_lt_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hMLE : IsLocationMLEFamily m θhat)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) (y : ℝ) :
    Tendsto (fun (n : ℕ) ↦ P.real {ω | Real.sqrt (n : ℝ) * mleEval θhat X n ω < y}) atTop
      (𝓝 ((gaussianReal 0 (NNReal.mk (asympVar m) (asympVar_pos hm).le)).real (Iic y))) := by
  have hscore := tendsto_prob_empScore_scaled_lt hm hX hInd hlaw y
  have hgood := tendsto_measureReal_goodEvent_compl hm hMLE hX hInd hlaw
  have hdiv : Tendsto (fun n : ℕ ↦ y / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hmem_ev : ∀ᶠ n : ℕ in atTop, y / Real.sqrt (n : ℝ) ∈ Icc (-rM2 m) (rM2 m) := by
    have hr : 0 < rM2 m := rM2_pos hm
    filter_upwards [hdiv.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hr) hr)] with n hn
    exact ⟨hn.1.le, hn.2.le⟩
  have hdiff : Tendsto (fun (n : ℕ) ↦
      P.real {ω | Real.sqrt (n : ℝ) * mleEval θhat X n ω < y} -
        P.real {ω | empScore X n (y / Real.sqrt (n : ℝ)) ω < 0}) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto (fun n ↦ 2 * P.real (goodEvent m θhat X n)ᶜ) atTop (𝓝 0) := by
      simpa only [mul_zero] using hgood.const_mul 2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
    filter_upwards [Filter.eventually_ge_atTop 1, hmem_ev] with n hn hmem
    rw [Real.norm_eq_abs]
    have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hset : {ω | Real.sqrt (n : ℝ) * mleEval θhat X n ω < y} =
        {ω | mleEval θhat X n ω < y / Real.sqrt (n : ℝ)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, lt_div_iff₀' hsq]
    rw [hset]
    exact abs_prob_mle_lt_sub_score_lt_le hm hn ((isLocationMLEFamily_iff.mp hMLE) n hn) hmem
  simpa only [sub_add_cancel, zero_add] using hdiff.add hscore

private lemma tendsto_prob_scaled_mle_le_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hMLE : IsLocationMLEFamily m θhat)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) (y : ℝ) :
    Tendsto (fun (n : ℕ) ↦ P.real {ω | Real.sqrt (n : ℝ) * mleEval θhat X n ω ≤ y}) atTop
      (𝓝 ((gaussianReal 0 (NNReal.mk (asympVar m) (asympVar_pos hm).le)).real (Iic y))) := by
  let w : ℝ≥0 := NNReal.mk (asympVar m) (asympVar_pos hm).le
  have hw_ne : w ≠ 0 := by
    intro h
    exact (asympVar_pos hm).ne' (congrArg NNReal.toReal h)
  have : NullSingletonClass (gaussianReal 0 w) := nullSingletonClass_gaussianReal hw_ne
  have hcont : Continuous (cdf (gaussianReal 0 w)) :=
    Measure.continuous_cdf_of_noAtoms (gaussianReal 0 w)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont_at := Metric.continuousAt_iff.mp (hcont.continuousAt (x := y)) (ε / 2) (by positivity)
  obtain ⟨δ, hδ, hδ_lt⟩ := hcont_at
  have hcdf_shift :
      (gaussianReal 0 w).real (Iic (y + δ / 2)) < (gaussianReal 0 w).real (Iic y) + ε / 2 := by
    have hdist : dist (y + δ / 2) y < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith
    have h := hδ_lt hdist
    rw [Real.dist_eq, cdf_eq_real, cdf_eq_real] at h
    linarith [(abs_lt.mp h).2]
  have hlt1 := Metric.tendsto_atTop.mp (tendsto_prob_scaled_mle_lt_zero hm hMLE hX hInd hlaw y)
    ε hε
  have hlt2 := Metric.tendsto_atTop.mp
    (tendsto_prob_scaled_mle_lt_zero hm hMLE hX hInd hlaw (y + δ / 2)) (ε / 2) (by positivity)
  obtain ⟨N₁, hN₁⟩ := hlt1
  obtain ⟨N₂, hN₂⟩ := hlt2
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq] at h1 h2 ⊢
  have hmono1 : P.real {ω | Real.sqrt (n : ℝ) * mleEval θhat X n ω < y} ≤
      P.real {ω | Real.sqrt (n : ℝ) * mleEval θhat X n ω ≤ y} :=
    measureReal_mono fun _ hω ↦ le_of_lt (Set.mem_ofPred_eq.mp hω)
  have hmono2 : P.real {ω | Real.sqrt (n : ℝ) * mleEval θhat X n ω ≤ y} ≤
      P.real {ω | Real.sqrt (n : ℝ) * mleEval θhat X n ω < y + δ / 2} :=
    measureReal_mono fun _ hω ↦ lt_of_le_of_lt (Set.mem_ofPred_eq.mp hω) (by linarith)
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith

private lemma mle_asymptotic_normality_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hMLE : IsLocationMLEFamily m θhat)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * mleEval θhat X n ω) atTop
      (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk (asympVar m) (asympVar_pos hm).le)) := by
  have hmeas : ∀ n : ℕ, Measurable (fun ω ↦ Real.sqrt (n : ℝ) * mleEval θhat X n ω) := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul]
      exact measurable_const
    · exact measurable_const.mul
        (measurable_mleEval ((isLocationMLEFamily_iff.mp hMLE) n hn).measurable hX)
  refine TendstoInDistribution.of_tendsto_cdf (fun n ↦ (hmeas n).aemeasurable) aemeasurable_id
    fun y ↦ ?_
  have hlim := tendsto_prob_scaled_mle_le_zero hm hMLE hX hInd hlaw y
  refine hlim.congr' (Eventually.of_forall fun (n : ℕ) ↦ ?_) |>.trans_eq ?_
  · have : IsProbabilityMeasure (P.map (fun ω ↦ Real.sqrt (n : ℝ) * mleEval θhat X n ω)) :=
      (Measure.isProbabilityMeasure_map_iff (hmeas n).aemeasurable).mpr inferInstance
    simp only [cdf_eq_real, Measure.real_def, Measure.map_apply (hmeas n) measurableSet_Iic]
    rfl
  · rw [Measure.map_id, cdf_eq_real]

/-- Asymptotic normality of the Pearson Type VII location maximum likelihood estimator:
`√n (θhat_n - θ)` converges in distribution to `N(0, (m + 1) / (m (2m - 1)))`. -/
theorem mle_asymptotic_normality {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m θ : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hMLE : IsLocationMLEFamily m θhat)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m θ 1) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * (mleEval θhat X n ω - θ)) atTop
      (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk (asympVar m) (asympVar_pos hm).le)) := by
  let Y : ℕ → Ω → ℝ := fun i ω ↦ X i ω - θ
  have hY : ∀ i, Measurable (Y i) := fun i ↦ (hX i).sub_const θ
  have hIndY : iIndepFun Y P := iIndepFun_sub_const hInd θ
  have hlawY : ∀ i, P.map (Y i) = pearsonVIIMeasure m 0 1 :=
    hasLaw_sub_of_pearsonVIIMeasure hX hlaw
  have hMLE' : IsLocationMLEFamily m (shiftEstimator θ θhat) :=
    isLocationMLEFamily_shift hMLE
  have hzero := mle_asymptotic_normality_zero hm hMLE' hY hIndY hlawY
  have hfun : (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * mleEval (shiftEstimator θ θhat) Y n ω) =
      (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * (mleEval θhat X n ω - θ)) := by
    ext n ω
    rw [mleEval_shiftEstimator]
  rwa [hfun] at hzero

end AsymptoticNormality

end Papers.arxiv_2511_03535

end
