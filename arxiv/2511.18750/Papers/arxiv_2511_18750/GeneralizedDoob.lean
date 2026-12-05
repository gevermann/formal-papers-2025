module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samya Praharaj, Koulik Khamaru, "On
   Instability of Minimax Optimal Optimism-Based Bandit Algorithms", arXiv:2511.18750 (v1),
   https://arxiv.org/abs/2511.18750. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Process.Stopping

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.HasLaw
import PaperLib.Probability.Distributions.RectifiedGaussian.Univariate
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Generalized Doob Maximal Inequality and Folded Normal Expectation

This module formalizes the first-passage stopping time, optional stopping decomposition with
drift remainder, generalized Doob maximal inequality (`thm-maximal`, `lemma-M-alpha`, `thm-ost`),
and the folded normal expectation identities (`eqn-norm-mean`, `eqn-norm-mean-gam`) from
Appendix D of `arXiv:2511.18750v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.18750».firstPassageStop`,
  `Papers.«arxiv-2511.18750».isStoppingTime_firstPassageStop`,
  `Papers.«arxiv-2511.18750».lemma_M_alpha`, `Papers.«arxiv-2511.18750».thm_ost`,
  `Papers.«arxiv-2511.18750».thm_maximal`, `Papers.«arxiv-2511.18750».thm_maximal_ratio`:
  first-passage stopping time, optional stopping decomposition with drift remainder, and
  generalized Doob maximal inequality.
* `Papers.«arxiv-2511.18750».eqn_norm_mean`, `Papers.«arxiv-2511.18750».eqn_norm_mean_gam`:
  folded-normal expectation identity and strict positivity of
  `√(2 / π) exp (-γ² / 2) + γ (1 - 2 Φ(-γ))`.

## Source correspondence

* `defn-tau` (`main.tex:1410-1412`), `lemma-M-alpha` (`main.tex:1415-1421, 2109-2124`),
  `thm-ost` (`main.tex:1431-1437`), `thm-maximal` (`main.tex:1398-1405`):
  `firstPassageStop`, `isStoppingTime_firstPassageStop`, `lemma_M_alpha`, `thm_ost`,
  `thm_maximal`, `thm_maximal_ratio`.
* `eqn-norm-mean` (`main.tex:1526-1531`), `eqn-norm-mean-gam` (`main.tex:1373-1375`):
  `eqn_norm_mean`, `eqn_norm_mean_gam`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators NNReal

namespace Papers.arxiv_2511_18750

section GeneralizedDoobMaximal

variable {Ω : Type*}

private lemma untopA_coe_nat (n : ℕ) : ((n : WithTop ℕ).untopA : ℕ) = n := by
  have h : (n : WithTop ℕ) = WithTop.some n := rfl
  rw [h, WithTop.untopA_eq_untop (WithTop.coe_ne_top), WithTop.untop_coe]

private lemma coe_nat_eq_some (n : ℕ) : (n : WithTop ℕ) = WithTop.some n := rfl

/-- First-passage stopping time `τ` on `[a, b]` for `(Q_t)` exceeding threshold `λ`, capped at
`b` (`defn-tau`, `main.tex:1410-1412`). -/
noncomputable def firstPassageStop (Q : ℕ → Ω → ℝ) (a b : ℕ) (lam : ℝ) (ω : Ω) : ℕ :=
  @dite ℕ
    ((@Finset.filter ℕ (fun k ↦ lam ≤ Q k ω) (fun _ ↦ Classical.propDecidable _)
      (Finset.Icc a b)).Nonempty)
    (Classical.propDecidable _)
    (fun h ↦
      (@Finset.filter ℕ (fun k ↦ lam ≤ Q k ω) (fun _ ↦ Classical.propDecidable _)
        (Finset.Icc a b)).min' h)
    (fun _ ↦ b)

theorem firstPassageStop_def (Q : ℕ → Ω → ℝ) (a b : ℕ) (lam : ℝ) (ω : Ω) :
    firstPassageStop Q a b lam ω =
      @dite ℕ
        ((@Finset.filter ℕ (fun k ↦ lam ≤ Q k ω) (fun _ ↦ Classical.propDecidable _)
          (Finset.Icc a b)).Nonempty)
        (Classical.propDecidable _)
        (fun h ↦
          (@Finset.filter ℕ (fun k ↦ lam ≤ Q k ω) (fun _ ↦ Classical.propDecidable _)
            (Finset.Icc a b)).min' h)
        (fun _ ↦ b) := by
  rfl

theorem firstPassageStop_le_of_le (Q : ℕ → Ω → ℝ) {a b : ℕ} (_hab : a ≤ b) (lam : ℝ)
    (ω : Ω) :
    firstPassageStop Q a b lam ω ≤ b := by
  rw [firstPassageStop_def]; split_ifs with h
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).2
  · exact le_rfl

theorem le_firstPassageStop_of_le (Q : ℕ → Ω → ℝ) {a b : ℕ} (hab : a ≤ b) (lam : ℝ)
    (ω : Ω) :
    a ≤ firstPassageStop Q a b lam ω := by
  rw [firstPassageStop_def]; split_ifs with h
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).1
  · exact hab

theorem firstPassageStop_le_iff {Q : ℕ → Ω → ℝ} {a b : ℕ} (_hab : a ≤ b) {lam : ℝ}
    {k : ℕ} (hk : k < b) (ω : Ω) :
    firstPassageStop Q a b lam ω ≤ k ↔ ∃ t ∈ Finset.Icc a k, lam ≤ Q t ω := by
  rw [firstPassageStop_def]; split_ifs with h
  · refine ⟨fun hmin ↦ ⟨_, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp
        (Finset.min'_mem _ h)).1).1, hmin⟩, (Finset.mem_filter.mp (Finset.min'_mem _ h)).2⟩,
      ?_⟩
    rintro ⟨t, ht_icc, ht_lam⟩
    exact (Finset.min'_le _ t (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp ht_icc).1, (Finset.mem_Icc.mp ht_icc).2.trans hk.le⟩, ht_lam⟩)).trans
      (Finset.mem_Icc.mp ht_icc).2
  · refine ⟨fun hbk ↦ absurd hbk (not_le_of_gt hk),
      fun ⟨t, ht_icc, ht_lam⟩ ↦ absurd ⟨t, ?_⟩ h⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht_icc).1,
      (Finset.mem_Icc.mp ht_icc).2.trans hk.le⟩, ht_lam⟩

/-- `firstPassageStop Q a b lam` is a stopping time with respect to `ℱ` when `a ≤ b` and `Q` is
adapted (`defn-tau`). -/
theorem isStoppingTime_firstPassageStop [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ}
    {Q : ℕ → Ω → ℝ} {a b : ℕ} (hab : a ≤ b) (hQ : Adapted ℱ Q) (lam : ℝ) :
    IsStoppingTime ℱ (fun ω ↦ (firstPassageStop Q a b lam ω : WithTop ℕ)) := by
  intro k
  change MeasurableSet[ℱ k] {ω | (firstPassageStop Q a b lam ω : WithTop ℕ) ≤ WithTop.some k}
  by_cases hkb : b ≤ k
  · rw [show {ω | (firstPassageStop Q a b lam ω : WithTop ℕ) ≤ WithTop.some k} = Set.univ by
      ext ω
      simp only [Set.mem_ofPred_eq, ← coe_nat_eq_some, Nat.cast_le, Set.mem_univ, iff_true]
      exact (firstPassageStop_le_of_le Q hab lam ω).trans hkb]
    exact @MeasurableSet.univ _ (ℱ k)
  · rw [show {ω | (firstPassageStop Q a b lam ω : WithTop ℕ) ≤ WithTop.some k} =
        ⋃ t ∈ Finset.Icc a k, {ω | lam ≤ Q t ω} by
      ext ω
      simp only [Set.mem_ofPred_eq, ← coe_nat_eq_some, Nat.cast_le, Set.mem_iUnion,
        exists_prop]
      exact firstPassageStop_le_iff hab (lt_of_not_ge hkb) ω]
    exact @Finset.measurableSet_biUnion Ω ℕ (ℱ k) _ (Finset.Icc a k) fun t ht ↦
      measurableSet_le measurable_const (hQ.measurable_le (Finset.mem_Icc.mp ht).2)

/-- **Hitting event measurability and stopped-value equivalence (`lemma-M-alpha`,
`main.tex:1415-1421, 2109-2124`)**: the event `{∃ t ∈ [a, b], λ ≤ Q_t}` belongs to the stopped
σ-field `ℱ_τ` and coincides with `{λ ≤ Q_τ}`. -/
theorem lemma_M_alpha [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {Q : ℕ → Ω → ℝ}
    {a b : ℕ} (hab : a ≤ b) (hQ : Adapted ℱ Q) (lam : ℝ) :
    MeasurableSet[(isStoppingTime_firstPassageStop hab hQ lam).measurableSpace]
        {ω | ∃ t ∈ Finset.Icc a b, lam ≤ Q t ω} ∧
      {ω | ∃ t ∈ Finset.Icc a b, lam ≤ Q t ω} =
        {ω | lam ≤ stoppedValue Q (fun ω ↦ (firstPassageStop Q a b lam ω : WithTop ℕ)) ω} := by
  classical
  let E : Set Ω := {ω | ∃ t ∈ Finset.Icc a b, lam ≤ Q t ω}
  refine ⟨⟨by
      rw [show {ω | ∃ t ∈ Finset.Icc a b, lam ≤ Q t ω} =
          ⋃ t ∈ Finset.Icc a b, {ω | lam ≤ Q t ω} by ext ω; simp]
      exact @Finset.measurableSet_biUnion Ω ℕ (⨆ s, ℱ s) _ (Finset.Icc a b) fun t _ ↦
        measurableSet_le measurable_const
          ((hQ t).mono (le_iSup (fun s ↦ ℱ s) t) le_rfl),
    fun k ↦ ?_⟩, ?_⟩
  · change MeasurableSet[ℱ k] (E ∩ {ω | (firstPassageStop Q a b lam ω : WithTop ℕ) ≤
      WithTop.some k})
    by_cases hka : k < a
    · rw [show E ∩ {ω | (firstPassageStop Q a b lam ω : WithTop ℕ) ≤ WithTop.some k} = ∅ by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ← coe_nat_eq_some, Nat.cast_le,
          Set.mem_empty_iff_false, iff_false, not_and]
        exact fun _ hle ↦ not_le_of_gt hka ((le_firstPassageStop_of_le Q hab lam ω).trans hle)]
      exact @MeasurableSet.empty _ (ℱ k)
    · by_cases hkb : b ≤ k
      · rw [show E ∩ {ω | (firstPassageStop Q a b lam ω : WithTop ℕ) ≤ WithTop.some k} =
            ⋃ t ∈ Finset.Icc a b, {ω | lam ≤ Q t ω} by
          ext ω
          simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, ← coe_nat_eq_some,
            Nat.cast_le, Set.mem_iUnion, exists_prop, and_iff_left_iff_imp]
          exact fun _ ↦ (firstPassageStop_le_of_le Q hab lam ω).trans hkb]
        exact @Finset.measurableSet_biUnion Ω ℕ (ℱ k) _ (Finset.Icc a b) fun t ht ↦
          measurableSet_le measurable_const
            (hQ.measurable_le ((Finset.mem_Icc.mp ht).2.trans hkb))
      · rw [show E ∩ {ω | (firstPassageStop Q a b lam ω : WithTop ℕ) ≤ WithTop.some k} =
            ⋃ t ∈ Finset.Icc a k, {ω | lam ≤ Q t ω} by
          ext ω
          simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, ← coe_nat_eq_some,
            Nat.cast_le, Set.mem_iUnion, exists_prop,
            firstPassageStop_le_iff hab (lt_of_not_ge hkb) ω]
          refine ⟨fun h ↦ h.2, fun ⟨t, ht, hlam⟩ ↦
            ⟨⟨t, Finset.mem_Icc.mpr ?_, hlam⟩, ⟨t, ht, hlam⟩⟩⟩
          exact ⟨(Finset.mem_Icc.mp ht).1,
            (Finset.mem_Icc.mp ht).2.trans (lt_of_not_ge hkb).le⟩]
        exact @Finset.measurableSet_biUnion Ω ℕ (ℱ k) _ (Finset.Icc a k) fun t ht ↦
          measurableSet_le measurable_const (hQ.measurable_le (Finset.mem_Icc.mp ht).2)
  · ext ω; simp only [Set.mem_ofPred_eq, stoppedValue, untopA_coe_nat, firstPassageStop_def]
    split_ifs with h
    · exact ⟨fun _ ↦ (Finset.mem_filter.mp (Finset.min'_mem _ h)).2, fun _ ↦
        let ⟨t, ht⟩ := h; ⟨t, (Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2⟩⟩
    · exact ⟨fun ⟨t, ht1, ht2⟩ ↦ absurd ⟨t, Finset.mem_filter.mpr ⟨ht1, ht2⟩⟩ h,
        fun hQb ↦ ⟨b, Finset.mem_Icc.mpr ⟨hab, le_rfl⟩, hQb⟩⟩

private lemma integrable_stoppedValue_of_le [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {Q : ℕ → Ω → ℝ} {n : ℕ} (hQ_int : ∀ k ≤ n, Integrable (Q k) P)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (hτ_le : ∀ᵐ ω ∂P, τ ω ≤ (n : WithTop ℕ)) :
    Integrable (stoppedValue Q τ) P := by
  have hsum : stoppedValue Q τ =ᵐ[P] fun ω ↦
      ∑ k ∈ Finset.range (n + 1), {ω' | τ ω' = (k : WithTop ℕ)}.indicator (Q k) ω := by
    filter_upwards [hτ_le] with ω hle
    have hne : τ ω ≠ ⊤ := fun htop ↦ by simp [htop] at hle
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
    have hτt : τ ω = (t : WithTop ℕ) := ht.symm
    simp only [stoppedValue, hτt, untopA_coe_nat]
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr
        (Nat.cast_le.mp (hτt ▸ hle))))
      (fun k _ hkt ↦ Set.indicator_of_notMem
        (by rw [Set.mem_ofPred_eq, hτt]; exact fun heq ↦ hkt (Nat.cast_inj.mp heq).symm) (Q k)),
      Set.indicator_of_mem (by rw [Set.mem_ofPred_eq, hτt])]
  exact (integrable_finsetSum (Finset.range (n + 1)) fun k hk ↦
    (hQ_int k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).indicator
      (ℱ.le k _ (hτ.measurableSet_eq k))).congr hsum.symm

/-- **Generalized Optional Stopping Theorem with drift remainder (`thm-ost`,
`main.tex:1431-1437`)**: if `P[Q_{k+1} | ℱ_k] =ᵐ[P] Q_k + R_k` for `k < n`, then for bounded
stopping times `τ₁ ≤ τ₂ ≤ n` a.s. and any `A ∈ ℱ_{τ₁}`,
`E[Q_{τ₁} 1_A] = E[(Q_{τ₂} - 1_{τ₁ < τ₂} ∑_{k=τ₁}^{τ₂-1} R_k) 1_A]`. -/
theorem thm_ost [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {Q R : ℕ → Ω → ℝ} {n : ℕ}
    (hQ_int : ∀ k ≤ n, Integrable (Q k) P) (hR_int : ∀ k < n, Integrable (R k) P)
    (_hQ_ad : ∀ k < n, Measurable[ℱ k] (Q k))
    (h_decom : ∀ k < n, P[Q (k + 1) | ℱ k] =ᵐ[P] fun ω ↦ Q k ω + R k ω)
    {τ₁ τ₂ : Ω → WithTop ℕ} (hτ₁ : IsStoppingTime ℱ τ₁) (hτ₂ : IsStoppingTime ℱ τ₂)
    (hτ_le : ∀ᵐ ω ∂P, τ₁ ω ≤ τ₂ ω ∧ τ₂ ω ≤ (n : WithTop ℕ))
    {A : Set Ω} (hA : MeasurableSet[hτ₁.measurableSpace] A) :
    ∫ ω in A, stoppedValue Q τ₁ ω ∂P =
      ∫ ω in A, (stoppedValue Q τ₂ ω -
        if τ₁ ω < τ₂ ω then ∑ k ∈ Finset.Ico (τ₁ ω).untopA (τ₂ ω).untopA, R k ω else 0) ∂P := by
  have hsub_ae : (fun ω ↦ stoppedValue Q τ₂ ω - stoppedValue Q τ₁ ω) =ᵐ[P] fun ω ↦
      ∑ k ∈ Finset.range n,
        {ω' | τ₁ ω' ≤ (k : WithTop ℕ) ∧ (k : WithTop ℕ) < τ₂ ω'}.indicator
          (fun ω' ↦ Q (k + 1) ω' - Q k ω') ω := by
    filter_upwards [hτ_le] with ω ⟨h12, h2n⟩
    have h2ne : τ₂ ω ≠ ⊤ := fun h ↦ by simp [h] at h2n
    have h1ne : τ₁ ω ≠ ⊤ := fun h ↦ h2ne (top_le_iff.mp (h ▸ h12))
    obtain ⟨t₁, ht₁⟩ := WithTop.ne_top_iff_exists.mp h1ne
    obtain ⟨t₂, ht₂⟩ := WithTop.ne_top_iff_exists.mp h2ne
    have h1w : τ₁ ω = (t₁ : WithTop ℕ) := ht₁.symm
    have h2w : τ₂ ω = (t₂ : WithTop ℕ) := ht₂.symm
    have ht12 : t₁ ≤ t₂ := Nat.cast_le.mp (h1w ▸ h2w ▸ h12)
    have ht2n : t₂ ≤ n := Nat.cast_le.mp (h2w ▸ h2n)
    rw [show stoppedValue Q τ₂ ω - stoppedValue Q τ₁ ω =
        ∑ k ∈ Finset.Ico t₁ t₂, (Q (k + 1) ω - Q k ω) by
      simp only [stoppedValue, h1w, h2w, untopA_coe_nat]
      rw [Finset.sum_Ico_eq_sub (fun k ↦ Q (k + 1) ω - Q k ω) ht12,
        Finset.sum_range_sub (fun k ↦ Q k ω), Finset.sum_range_sub (fun k ↦ Q k ω)]; ring,
      Finset.sum_indicator_eq_sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range, h1w, h2w,
      Set.mem_ofPred_eq, Nat.cast_le, Nat.cast_lt]; omega
  have hR_ae : (fun ω ↦ if τ₁ ω < τ₂ ω then
        ∑ k ∈ Finset.Ico (τ₁ ω).untopA (τ₂ ω).untopA, R k ω else 0) =ᵐ[P] fun ω ↦
      ∑ k ∈ Finset.range n,
        {ω' | τ₁ ω' ≤ (k : WithTop ℕ) ∧ (k : WithTop ℕ) < τ₂ ω'}.indicator (R k) ω := by
    filter_upwards [hτ_le] with ω ⟨_, h2n⟩
    have h2ne : τ₂ ω ≠ ⊤ := fun h ↦ by simp [h] at h2n
    by_cases h1ne : τ₁ ω = ⊤
    · simp only [show ¬τ₁ ω < τ₂ ω by simp [h1ne], ↓reduceIte, Finset.sum_indicator_eq_sum_filter,
        Set.mem_ofPred_eq]; symm
      exact Finset.sum_eq_zero fun k hk ↦ by
        have := (Finset.mem_filter.mp hk).2.1; simp [h1ne] at this
    obtain ⟨t₁, ht₁⟩ := WithTop.ne_top_iff_exists.mp h1ne
    obtain ⟨t₂, ht₂⟩ := WithTop.ne_top_iff_exists.mp h2ne
    have h1w : τ₁ ω = (t₁ : WithTop ℕ) := ht₁.symm
    have h2w : τ₂ ω = (t₂ : WithTop ℕ) := ht₂.symm
    have ht2n : t₂ ≤ n := Nat.cast_le.mp (h2w ▸ h2n)
    simp only [h1w, h2w, untopA_coe_nat, Nat.cast_lt, Finset.sum_indicator_eq_sum_filter,
      Set.mem_ofPred_eq, Nat.cast_le]
    rw [show (Finset.range n).filter (fun k ↦ t₁ ≤ k ∧ k < t₂) = Finset.Ico t₁ t₂ by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega]
    split_ifs with hlt <;> [rfl; simp [Finset.Ico_eq_empty_of_le (not_lt.mp hlt)]]
  have hA_top : MeasurableSet A := hτ₁.measurableSpace_le _ hA
  have hB_meas : ∀ k : ℕ, MeasurableSet[ℱ k]
      (A ∩ {ω | τ₁ ω ≤ (k : WithTop ℕ) ∧ (k : WithTop ℕ) < τ₂ ω}) := fun k ↦ by
    rw [show A ∩ {ω | τ₁ ω ≤ (k : WithTop ℕ) ∧ (k : WithTop ℕ) < τ₂ ω} =
        (A ∩ {ω | τ₁ ω ≤ WithTop.some k}) ∩ {ω | τ₂ ω ≤ WithTop.some k}ᶜ by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, not_le,
        ← coe_nat_eq_some, and_assoc]]
    exact (hA.2 k).inter (hτ₂ k).compl
  have hE_meas : ∀ k : ℕ, MeasurableSet
      {ω' | τ₁ ω' ≤ (k : WithTop ℕ) ∧ (k : WithTop ℕ) < τ₂ ω'} := fun k ↦ by
    rw [show {ω' | τ₁ ω' ≤ (k : WithTop ℕ) ∧ (k : WithTop ℕ) < τ₂ ω'} =
        {ω' | τ₁ ω' ≤ (k : WithTop ℕ)} ∩ {ω' | τ₂ ω' ≤ WithTop.some k}ᶜ by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, not_le,
        ← coe_nat_eq_some]]
    exact (ℱ.le k _ (hτ₁ k)).inter (ℱ.le k _ (hτ₂ k)).compl
  have hstep : ∀ k ∈ Finset.range n,
      ∫ ω in A, {ω' | τ₁ ω' ≤ (k : WithTop ℕ) ∧ (k : WithTop ℕ) < τ₂ ω'}.indicator
          (fun ω' ↦ Q (k + 1) ω' - Q k ω') ω ∂P =
      ∫ ω in A, {ω' | τ₁ ω' ≤ (k : WithTop ℕ) ∧ (k : WithTop ℕ) < τ₂ ω'}.indicator
        (R k) ω ∂P := fun k hk ↦ by
    have hkn : k < n := Finset.mem_range.mp hk
    let E_k := {ω' | τ₁ ω' ≤ (k : WithTop ℕ) ∧ (k : WithTop ℕ) < τ₂ ω'}
    let B_k := A ∩ E_k
    have hBk_top : MeasurableSet B_k := ℱ.le k _ (hB_meas k)
    have hL : ∫ ω in A, E_k.indicator (fun ω' ↦ Q (k + 1) ω' - Q k ω') ω ∂P =
        ∫ ω in B_k, (Q (k + 1) ω - Q k ω) ∂P := by
      rw [← integral_indicator hA_top, ← integral_indicator hBk_top]; congr 1; ext ω
      by_cases hAω : ω ∈ A <;> by_cases hEω : ω ∈ E_k <;> simp [B_k, hAω, hEω]
    have hR : ∫ ω in A, E_k.indicator (R k) ω ∂P = ∫ ω in B_k, R k ω ∂P := by
      rw [← integral_indicator hA_top, ← integral_indicator hBk_top]; congr 1; ext ω
      by_cases hAω : ω ∈ A <;> by_cases hEω : ω ∈ E_k <;> simp [B_k, hAω, hEω]
    have hQ1_eq : ∫ ω in B_k, Q (k + 1) ω ∂P = ∫ ω in B_k, (Q k ω + R k ω) ∂P :=
      (setIntegral_condExp (ℱ.le k) (hQ_int (k + 1) hkn) (hB_meas k)).symm.trans
        (setIntegral_congr_ae hBk_top ((h_decom k hkn).mono fun ω hω _ ↦ hω))
    rw [hL, hR,
      integral_sub (hQ_int (k + 1) hkn).integrableOn (hQ_int k hkn.le).integrableOn,
      hQ1_eq,
      integral_add (hQ_int k hkn.le).integrableOn (hR_int k hkn).integrableOn]
    ring
  have hint_Qdiff : ∀ k ∈ Finset.range n, Integrable
      ({ω' | τ₁ ω' ≤ (k : WithTop ℕ) ∧ (k : WithTop ℕ) < τ₂ ω'}.indicator
        (fun ω' ↦ Q (k + 1) ω' - Q k ω')) P := fun k hk ↦
    ((hQ_int (k + 1) (Finset.mem_range.mp hk)).sub
      (hQ_int k (Finset.mem_range.mp hk).le)).indicator (hE_meas k)
  have hint_Rind : ∀ k ∈ Finset.range n, Integrable
      ({ω' | τ₁ ω' ≤ (k : WithTop ℕ) ∧ (k : WithTop ℕ) < τ₂ ω'}.indicator (R k)) P :=
    fun k hk ↦ (hR_int k (Finset.mem_range.mp hk)).indicator (hE_meas k)
  have hRsum_int : Integrable (fun ω ↦ if τ₁ ω < τ₂ ω then
      ∑ k ∈ Finset.Ico (τ₁ ω).untopA (τ₂ ω).untopA, R k ω else 0) P :=
    (integrable_finsetSum (Finset.range n) hint_Rind).congr hR_ae.symm
  have heq_main : ∫ ω in A, (stoppedValue Q τ₂ ω - stoppedValue Q τ₁ ω) ∂P =
      ∫ ω in A, (if τ₁ ω < τ₂ ω then
        ∑ k ∈ Finset.Ico (τ₁ ω).untopA (τ₂ ω).untopA, R k ω else 0) ∂P := by
    rw [setIntegral_congr_ae hA_top (hsub_ae.mono fun ω hω _ ↦ hω),
      setIntegral_congr_ae hA_top (hR_ae.mono fun ω hω _ ↦ hω),
      integral_finsetSum (Finset.range n) fun k hk ↦ (hint_Qdiff k hk).integrableOn,
      integral_finsetSum (Finset.range n) fun k hk ↦ (hint_Rind k hk).integrableOn]
    exact Finset.sum_congr rfl fun k hk ↦ hstep k hk
  have hτ₁_int := integrable_stoppedValue_of_le hQ_int hτ₁
    (hτ_le.mono fun _ h ↦ h.1.trans h.2)
  have hτ₂_int := integrable_stoppedValue_of_le hQ_int hτ₂ (hτ_le.mono fun _ h ↦ h.2)
  rw [integral_sub hτ₂_int.integrableOn hτ₁_int.integrableOn] at heq_main
  rw [integral_sub hτ₂_int.integrableOn hRsum_int.integrableOn]; linarith

/-- **Generalized Doob Maximal Inequality (`thm-maximal`, `main.tex:1398-1405`)**: if
`P[Q_{k+1} | ℱ_k] =ᵐ[P] Q_k + R_k` for `k < b`, then for any `λ > 0` and `a ≤ b`,
`P(max_{a ≤ t ≤ b} Q_t ≥ λ) ≤ λ⁻¹ (E|Q_b| + ∑_{k=a}^{b-1} E|R_k|)`. -/
theorem thm_maximal [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {Q R : ℕ → Ω → ℝ} {a b : ℕ} (hab : a ≤ b) {lam : ℝ}
    (hlam : 0 < lam)
    (hQ_int : ∀ k ≤ b, Integrable (Q k) P) (hR_int : ∀ k < b, Integrable (R k) P)
    (hQ_ad : ∀ k ≤ b, Measurable[ℱ k] (Q k))
    (h_decom : ∀ k < b, P[Q (k + 1) | ℱ k] =ᵐ[P] fun ω ↦ Q k ω + R k ω) :
    P.real {ω | ∃ t ∈ Finset.Icc a b, lam ≤ Q t ω} ≤
      lam⁻¹ * (∫ ω, |Q b ω| ∂P + ∑ k ∈ Finset.Ico a b, ∫ ω, |R k ω| ∂P) := by
  classical
  let Q' : ℕ → Ω → ℝ := fun k ω ↦ if k ≤ b then Q k ω else 0
  let τfn : Ω → WithTop ℕ := fun ω ↦ (firstPassageStop Q a b lam ω : WithTop ℕ)
  have hQ_full : Adapted ℱ Q' := fun k ↦ by
    by_cases hk : k ≤ b <;> simp only [Q', hk, ↓reduceIte]
    exacts [hQ_ad k hk, measurable_const]
  have hτ_eq : firstPassageStop Q a b lam = firstPassageStop Q' a b lam := by
    ext ω; rw [firstPassageStop_def, firstPassageStop_def]; split_ifs with h1 h2 h2
    · obtain ⟨hm2, hm1⟩ := And.intro (Finset.mem_filter.mp (Finset.min'_mem _ h2))
        (Finset.mem_filter.mp (Finset.min'_mem _ h1))
      refine le_antisymm (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hm2.1, ?_⟩))
        (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hm1.1, ?_⟩))
      · have hle := hm2.2; simpa [Q', (Finset.mem_Icc.mp hm2.1).2] using hle
      · simpa [Q', (Finset.mem_Icc.mp hm1.1).2] using hm1.2
    · obtain ⟨k, hk⟩ := h1; have hk' := Finset.mem_filter.mp hk
      exact absurd ⟨k, Finset.mem_filter.mpr ⟨hk'.1,
        by simpa [Q', (Finset.mem_Icc.mp hk'.1).2] using hk'.2⟩⟩ h2
    · obtain ⟨k, hk⟩ := h2; have hk' := Finset.mem_filter.mp hk
      have hle := hk'.2; simp only [Q', (Finset.mem_Icc.mp hk'.1).2, ↓reduceIte] at hle
      exact absurd ⟨k, Finset.mem_filter.mpr ⟨hk'.1, hle⟩⟩ h1
    · rfl
  have hE_eq : {ω | ∃ t ∈ Finset.Icc a b, lam ≤ Q t ω} =
      {ω | ∃ t ∈ Finset.Icc a b, lam ≤ Q' t ω} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    exact exists_congr fun t ↦ and_congr_right fun ht ↦ by simp [Q', (Finset.mem_Icc.mp ht).2]
  have hτ_st : IsStoppingTime ℱ τfn := by
    simpa only [τfn, hτ_eq] using isStoppingTime_firstPassageStop hab hQ_full lam
  obtain ⟨hM1, hM2⟩ := lemma_M_alpha hab hQ_full lam
  let E : Set Ω := {ω | ∃ t ∈ Finset.Icc a b, lam ≤ Q t ω}
  have hE_meas_tau : MeasurableSet[hτ_st.measurableSpace] E := by
    rw [show E = {ω | ∃ t ∈ Finset.Icc a b, lam ≤ Q' t ω} from hE_eq]
    exact ⟨hM1.1, fun k ↦ by simpa only [τfn, hτ_eq] using hM1.2 k⟩
  have hE_stopped : E = {ω | lam ≤ stoppedValue Q τfn ω} := by
    rw [show E = {ω | ∃ t ∈ Finset.Icc a b, lam ≤ Q' t ω} from hE_eq, hM2]; ext ω
    simp only [Set.mem_ofPred_eq, stoppedValue, τfn, untopA_coe_nat, hτ_eq, Q',
      firstPassageStop_le_of_le Q' hab lam ω, ↓reduceIte]
  have hE_top : MeasurableSet E := hτ_st.measurableSpace_le _ hE_meas_tau
  have hτ_le_b : ∀ᵐ ω ∂P, τfn ω ≤ (b : WithTop ℕ) ∧ (b : WithTop ℕ) ≤ (b : WithTop ℕ) :=
    ae_of_all P fun ω ↦ ⟨Nat.cast_le.mpr (firstPassageStop_le_of_le Q hab lam ω), le_rfl⟩
  have host := thm_ost hQ_int hR_int (fun k hk ↦ hQ_ad k hk.le) h_decom hτ_st
    (isStoppingTime_const ℱ b) hτ_le_b hE_meas_tau
  rw [stoppedValue_const Q b] at host
  have hτ_int := integrable_stoppedValue_of_le hQ_int hτ_st (hτ_le_b.mono fun _ h ↦ h.1)
  have hRHS_bound : ∫ ω in E, (Q b ω - if τfn ω < (b : WithTop ℕ) then
      ∑ k ∈ Finset.Ico (τfn ω).untopA (b : WithTop ℕ).untopA, R k ω else 0) ∂P ≤
      ∫ ω, |Q b ω| ∂P + ∑ k ∈ Finset.Ico a b, ∫ ω, |R k ω| ∂P := by
    let G : Ω → ℝ := fun ω ↦ |Q b ω| + ∑ k ∈ Finset.Ico a b, |R k ω|
    have hG_int : Integrable G P := (hQ_int b le_rfl).abs.add
      (integrable_finsetSum (Finset.Ico a b) fun k hk ↦
        (hR_int k (Finset.mem_Ico.mp hk).2).abs)
    have hR_sum_int : Integrable (fun ω ↦ if τfn ω < (b : WithTop ℕ) then
        ∑ k ∈ Finset.Ico (τfn ω).untopA (b : WithTop ℕ).untopA, R k ω else 0) P := by
      rw [show (fun ω ↦ if τfn ω < (b : WithTop ℕ) then
          ∑ k ∈ Finset.Ico (τfn ω).untopA (b : WithTop ℕ).untopA, R k ω else 0) =
          fun ω ↦ ∑ k ∈ Finset.Ico a b, {ω' | τfn ω' ≤ (k : WithTop ℕ)}.indicator (R k) ω by
        ext ω; simp only [τfn, untopA_coe_nat, Nat.cast_lt, Finset.sum_indicator_eq_sum_filter,
          Set.mem_ofPred_eq, Nat.cast_le]
        rw [show (Finset.Ico a b).filter (fun k ↦ firstPassageStop Q a b lam ω ≤ k) =
            Finset.Ico (firstPassageStop Q a b lam ω) b by
          ext k; simp only [Finset.mem_filter, Finset.mem_Ico]
          have := le_firstPassageStop_of_le Q hab lam ω; omega]
        split_ifs with hlt <;> [rfl; simp [Finset.Ico_eq_empty_of_le (not_lt.mp hlt)]]]
      exact integrable_finsetSum (Finset.Ico a b) fun k hk ↦
        (hR_int k (Finset.mem_Ico.mp hk).2).indicator (ℱ.le k _ (hτ_st k))
    have hle_pt : ∀ ω, (Q b ω - if τfn ω < (b : WithTop ℕ) then
        ∑ k ∈ Finset.Ico (τfn ω).untopA (b : WithTop ℕ).untopA, R k ω else 0) ≤ G ω := fun ω ↦ by
      have h1 : Q b ω ≤ |Q b ω| := le_abs_self (Q b ω)
      have h2 : -(if τfn ω < (b : WithTop ℕ) then
          ∑ k ∈ Finset.Ico (τfn ω).untopA (b : WithTop ℕ).untopA, R k ω else 0) ≤
          ∑ k ∈ Finset.Ico a b, |R k ω| := by
        split_ifs with hlt
        · refine (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun _ _ _ ↦ abs_nonneg _))
          simp only [Finset.mem_Ico, τfn, untopA_coe_nat] at hk ⊢
          exact ⟨(le_firstPassageStop_of_le Q hab lam ω).trans hk.1, hk.2⟩
        · simpa using Finset.sum_nonneg fun k _ ↦ abs_nonneg (R k ω)
      dsimp only [G]; linarith
    refine ((setIntegral_mono_on ((hQ_int b le_rfl).sub hR_sum_int).integrableOn
      hG_int.integrableOn hE_top fun ω _ ↦ hle_pt ω).trans
      (setIntegral_le_integral hG_int (ae_of_all P fun ω ↦ add_nonneg (abs_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))).trans_eq ?_
    simp only [G]
    rw [integral_add (hQ_int b le_rfl).abs
        (integrable_finsetSum (Finset.Ico a b) fun k hk ↦
          (hR_int k (Finset.mem_Ico.mp hk).2).abs),
      integral_finsetSum (Finset.Ico a b) fun k hk ↦
        (hR_int k (Finset.mem_Ico.mp hk).2).abs]
  have hLHS_bound : lam * P.real E ≤ ∫ ω in E, stoppedValue Q τfn ω ∂P := by
    rw [show lam * P.real E = ∫ _ in E, lam ∂P by rw [setIntegral_const, smul_eq_mul, mul_comm]]
    exact setIntegral_mono_on (integrableOn_const (measure_ne_top P E)) hτ_int.integrableOn
      hE_top fun ω hω ↦ by rwa [hE_stopped] at hω
  have hcomb := hLHS_bound.trans (host.trans_le hRHS_bound)
  rwa [← le_div_iff₀' hlam, div_eq_inv_mul] at hcomb

/-- Ratio-endpoint specialization of `thm_maximal` (`main.tex:1398-1405`): `a = ⌈α * T⌉₊`,
`b = ⌊β * T⌋₊`. -/
theorem thm_maximal_ratio [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {Q R : ℕ → Ω → ℝ} {T : ℕ} {α β lam : ℝ} (hlam : 0 < lam)
    (hab : Nat.ceil (α * (T : ℝ)) ≤ Nat.floor (β * (T : ℝ)))
    (hQ_int : ∀ k ≤ Nat.floor (β * (T : ℝ)), Integrable (Q k) P)
    (hR_int : ∀ k < Nat.floor (β * (T : ℝ)), Integrable (R k) P)
    (hQ_ad : ∀ k ≤ Nat.floor (β * (T : ℝ)), Measurable[ℱ k] (Q k))
    (h_decom : ∀ k < Nat.floor (β * (T : ℝ)), P[Q (k + 1) | ℱ k] =ᵐ[P] fun ω ↦ Q k ω + R k ω) :
    P.real {ω | ∃ t ∈ Finset.Icc (Nat.ceil (α * (T : ℝ))) (Nat.floor (β * (T : ℝ))),
        lam ≤ Q t ω} ≤
      lam⁻¹ * (∫ ω, |Q (Nat.floor (β * (T : ℝ))) ω| ∂P +
        ∑ k ∈ Finset.Ico (Nat.ceil (α * (T : ℝ))) (Nat.floor (β * (T : ℝ))),
          ∫ ω, |R k ω| ∂P) :=
  thm_maximal hab hlam hQ_int hR_int hQ_ad h_decom

end GeneralizedDoobMaximal

section FoldedNormalExpectation

variable {Ω : Type*}

/-- **Folded normal expectation (`eqn-norm-mean`, `main.tex:1526-1531`)**: if `V ~ N(μ, σ²)` with
`σ > 0`, then `E|V| = σ √(2 / π) exp (-μ² / (2 σ²)) + μ (1 - 2 Φ(-μ / σ))`. -/
theorem eqn_norm_mean [MeasurableSpace Ω] {P : Measure Ω} {V : Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hV : HasLaw V (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∫ ω, |V ω| ∂P =
      σ * √(2 / Real.pi) * Real.exp (-μ ^ 2 / (2 * σ ^ 2)) +
        μ * (1 - 2 * cdf (gaussianReal 0 1) (-μ / σ)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  rw [show (∫ ω, |V ω| ∂P) = ∫ x : ℝ, |x| ∂gaussianReal μ v from
    hV.integral_comp (f := fun x : ℝ ↦ |x|) continuous_abs.aestronglyMeasurable]
  have habs_split : (fun x : ℝ ↦ |x|) = fun x : ℝ ↦ max x 0 + max (-x) 0 := by
    ext x; rcases le_total x 0 with hx | hx
    · rw [abs_of_nonpos hx, max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_add]
    · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero]
  have hmap : (gaussianReal μ v).map (fun x : ℝ ↦ -x) = gaussianReal (-μ) v :=
    gaussianReal_map_neg
  have hint2 : Integrable (fun x : ℝ ↦ max (-x) 0) (gaussianReal μ v) := by
    have h2 := integrable_max_zero_gaussianReal (-μ) v
    rwa [← hmap, integrable_map_measure (by fun_prop) (by fun_prop)] at h2
  rw [habs_split, integral_add (integrable_max_zero_gaussianReal μ v) hint2,
    show ∫ x : ℝ, max (-x) 0 ∂gaussianReal μ v = ∫ y : ℝ, max y 0 ∂gaussianReal (-μ) v by
      rw [← hmap, integral_map (by fun_prop) (by fun_prop)],
    integral_max_zero_gaussianReal μ hσ, integral_max_zero_gaussianReal (-μ) hσ]
  have hpdf : gaussianPDFReal 0 1 (-μ / σ) = gaussianPDFReal 0 1 (μ / σ) := by
    rw [neg_div, gaussianPDFReal_zero_neg 1 (μ / σ)]
  have hpdf_val : gaussianPDFReal 0 1 (μ / σ) =
      (√(2 * Real.pi))⁻¹ * Real.exp (-μ ^ 2 / (2 * σ ^ 2)) := by
    rw [gaussianPDFReal_zero_one]; congr 1; rw [div_pow, neg_div]
    congr 1; field_simp [hσ.ne']
  have hcdf_pos : cdf (gaussianReal 0 1) (μ / σ) = 1 - cdf (gaussianReal 0 1) (-μ / σ) := by
    have h := cdf_gaussianReal_zero_one_neg (μ / σ); rw [← neg_div] at h; linarith
  have hsqrt : 2 * σ * (√(2 * Real.pi))⁻¹ = σ * √(2 / Real.pi) := by
    rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
    have hpi : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have h2 : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
    field_simp [hpi.ne', h2.ne']; nlinarith [Real.mul_self_sqrt zero_le_two]
  rw [hpdf, hpdf_val, hcdf_pos]; linear_combination Real.exp (-μ ^ 2 / (2 * σ ^ 2)) * hsqrt

/-- **Strict positivity of standardized folded normal mean (`eqn-norm-mean-gam`,
`main.tex:1373-1375`)**: for every `γ : ℝ`, `0 < √(2 / π) exp (-γ² / 2) + γ (1 - 2 Φ(-γ))`. -/
theorem eqn_norm_mean_gam (γ : ℝ) :
    0 < √(2 / Real.pi) * Real.exp (-γ ^ 2 / 2) + γ * (1 - 2 * cdf (gaussianReal 0 1) (-γ)) := by
  have heq := eqn_norm_mean zero_lt_one
    (HasLaw.id : HasLaw (id : ℝ → ℝ) (gaussianReal γ ⟨1 ^ 2, sq_nonneg 1⟩)
      (gaussianReal γ ⟨1 ^ 2, sq_nonneg 1⟩))
  simp only [id_eq, one_mul, one_pow, mul_one, div_one] at heq; rw [← heq]
  let P : Measure ℝ := gaussianReal γ 1
  have hne : ∫ x : ℝ, |x| ∂P ≠ 0 := fun h0 ↦ by
    have hzero := ae_iff.mp ((integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all P fun x ↦ abs_nonneg x) (integrable_abs_gaussianReal γ 1)).mp h0)
    have : NullSingletonClass P := nullSingletonClass_gaussianReal (μ := γ) (v := 1) one_ne_zero
    have hcompl : P {x : ℝ | x ≠ 0} = 1 := by
      rw [show {x : ℝ | x ≠ 0} = ({0} : Set ℝ)ᶜ by ext x; simp,
        measure_compl (measurableSet_singleton 0) (measure_ne_top P _),
        measure_univ, measure_singleton (0 : ℝ), tsub_zero]
    rw [show {a : ℝ | ¬|a| = (0 : ℝ → ℝ) a} = {x : ℝ | x ≠ 0} by ext x; simp, hcompl] at hzero
    exact one_ne_zero hzero
  exact lt_of_le_of_ne (integral_nonneg fun x ↦ abs_nonneg x) hne.symm

end FoldedNormalExpectation

end Papers.arxiv_2511_18750
