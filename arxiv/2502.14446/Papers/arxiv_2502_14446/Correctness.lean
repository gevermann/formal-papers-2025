module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Ceccarello, Francesco Pio Monaco,
   Francesco Silvestri, "MOMENTI: Scalable Motif Mining in Multidimensional Time Series",
   arXiv:2502.14446, https://arxiv.org/abs/2502.14446, DOI:
   https://doi.org/10.14778/3748191.3748208. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14446.Algorithm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correctness of MOMENTI, Repairs, and Multidimensional Counterexample (`arXiv:2502.14446`)

This module formalizes Section 5.1 (`Correctness`, Lemmas `lemma:topk` and `lemma:topkdip`,
`main.tex:667-723`) of Ceccarello, Monaco, and Silvestri, *"MOMENTI: Scalable Motif Mining in
Multidimensional Time Series"* (`arXiv:2502.14446`).

## Main results

- `measurableSet_momentiRun_eq`, `measurableSet_mem_momentiRun`: measurability of the output
  events of Algorithm 1 (`momentiRun`).
- `momentiRun_mem_prob_ge`, `momentiRun_eq_trueTopK_prob_ge`: general deterministic-stopping-time
  correctness theorems (Lemmas `lemma:topk` and `lemma:topkdip`) under valid, score-antitone
  stopping probability bounds.
- `lemma_topk_literal_dim_one`, `lemma_topkdip_literal_dim_one`: unconditional correctness of
  literal Algorithm 1 + Algorithm 2 (`momentiRunLiteral`) when `d = 1` (for any `D ≥ 1`).
- `lemma_topk_literal_of_mono`, `lemma_topkdip_literal_of_mono`,
  `lemma_topk_distDMax_ranked`, `lemma_topkdip_distDMax_ranked`: correctness of literal
  Algorithm 1 + Algorithm 2 for arbitrary `1 ≤ d ≤ D` whenever `dist_d^max` respects the
  top-`k` distance ordering (or when motifs are ranked by `dist_d^max`).
- `lemma_topk_repaired`, `lemma_topkdip_repaired`: unconditional correctness for all `1 ≤ d ≤ D`
  and all time series under the sharp repair replacing `dist_d^max` by `dist_d` in `STOP`
  (`momentiRunRepaired`).
- `counterexample_literal_lemma_topk`: explicit `0`-sorry counterexample showing that the
  unguarded literal combination (`TOP` ranked by `dist_d`, `STOP` using `dist_d^max`) can violate
  the `1 - δ` guarantee for `d = 2` on a concrete integer 2D time series (`n = 8, w = 4, ε = 2,
  D = 2, d = 2, k = 1, K = 1, L = 25, r = 15`).
- `nonvacuity_momenti_correctness`: concrete non-degenerate intended-domain witness inhabiting
  the hypotheses of the correctness theorems.
-/

public section

namespace Papers.arxiv_2502_14446

open Cslib.Probability MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal RealInnerProductSpace

/-! ### Output Event Measurability -/

/-- Measurability of `{s | seenUpTo T hw r d ε s i j = A}` for any fixed `A`. -/
theorem measurableSet_seenUpTo_eq {n D w : ℕ} (K L : ℕ) (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (d : ℕ) (ε : ℝ) {i j : ℕ} (hi1 : 1 ≤ i) (hiK : i ≤ K) (A : Finset (SubseqPair n w)) :
    MeasurableSet {s : HashSeeds w D K L | seenUpTo T hw r d ε s i j = A} := by
  classical
  by_cases hsub : A ⊆ validPairs n w ε
  · have hset : {s : HashSeeds w D K L | seenUpTo T hw r d ε s i j = A} =
        (⋂ p ∈ A, {s | missedUpTo T hw r d s i j p.fst p.snd}ᶜ) ∩
        (⋂ p ∈ (validPairs n w ε \ A), {s | missedUpTo T hw r d s i j p.fst p.snd}) := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
        Finset.mem_sdiff]
      constructor
      · intro heq
        refine ⟨fun p hp => ?_, fun p ⟨hpv, hpA⟩ => ?_⟩
        · have hmem : p ∈ seenUpTo T hw r d ε s i j := heq.symm ▸ hp
          exact (mem_seenUpTo_iff.mp hmem).2
        · by_contra hnot
          have hmem : p ∈ seenUpTo T hw r d ε s i j := mem_seenUpTo_iff.mpr ⟨hpv, hnot⟩
          exact hpA (heq ▸ hmem)
      · rintro ⟨h1, h2⟩
        ext p
        rw [mem_seenUpTo_iff]
        constructor
        · rintro ⟨hpv, hnot⟩
          by_contra hpA
          exact hnot (h2 p ⟨hpv, hpA⟩)
        · intro hpA
          exact ⟨hsub hpA, h1 p hpA⟩
    rw [hset]
    refine MeasurableSet.inter ?_ ?_
    · exact Finset.measurableSet_biInter A fun p _ =>
        (measurableSet_missedUpTo T hw r d hi1 hiK p.fst p.snd).compl
    · exact Finset.measurableSet_biInter (validPairs n w ε \ A) fun p _ =>
        measurableSet_missedUpTo T hw r d hi1 hiK p.fst p.snd
  · have hemp : {s : HashSeeds w D K L | seenUpTo T hw r d ε s i j = A} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro heq
      exact hsub (heq ▸ seenUpTo_subset_validPairs T hw r d ε s i j)
    rw [hemp]
    exact MeasurableSet.empty

/-- Measurability of `{s | stopsAt T hw r d ε score stopProb k δ s i j}`. -/
theorem measurableSet_stopsAt {n D w : ℕ} (K L : ℕ) (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (d : ℕ) (ε : ℝ) (score stopProb : SubseqPair n w → ℝ) (k : ℕ) (δ : ℝ)
    {i j : ℕ} (hi1 : 1 ≤ i) (hiK : i ≤ K) :
    MeasurableSet {s : HashSeeds w D K L | stopsAt T hw r d ε score stopProb k δ s i j} := by
  classical
  set goodSets : Finset (Finset (SubseqPair n w)) :=
    (validPairs n w ε).powerset.filter fun A =>
      ∃ hne : (topKSet score A k).Nonempty,
        (topKSet score A k).card = k ∧
        stopCond (stopProb (topKMax score A k hne)) K L i j δ
  have hset : {s : HashSeeds w D K L | stopsAt T hw r d ε score stopProb k δ s i j} =
      ⋃ A ∈ goodSets, {s | seenUpTo T hw r d ε s i j = A} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, goodSets, Finset.mem_filter,
      Finset.mem_powerset]
    constructor
    · intro hst
      exact ⟨seenUpTo T hw r d ε s i j,
        ⟨seenUpTo_subset_validPairs T hw r d ε s i j, stopsAt_iff.mp hst⟩, rfl⟩
    · rintro ⟨A, ⟨_, hst⟩, heq⟩
      rw [stopsAt_iff]
      simpa [heq] using hst
  rw [hset]
  exact Finset.measurableSet_biUnion goodSets fun A _ =>
    measurableSet_seenUpTo_eq K L T hw r d ε hi1 hiK A

/-- Measurability of `{s | momentiRunAux ... s sched = B}` for any schedule of valid iterations. -/
theorem measurableSet_momentiRunAux_eq {n D w : ℕ} (K L : ℕ) (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (d : ℕ) (ε : ℝ) (score stopProb : SubseqPair n w → ℝ) (k : ℕ) (δ : ℝ)
    (sched : List (ℕ × ℕ)) (hsched : ∀ ij ∈ sched, 1 ≤ ij.1 ∧ ij.1 ≤ K)
    (B : Finset (SubseqPair n w)) :
    MeasurableSet {s : HashSeeds w D K L |
      momentiRunAux T hw r d ε score stopProb k δ s sched = B} := by
  classical
  induction sched with
  | nil =>
    simp only [momentiRunAux_nil]
    by_cases h : topKSet score (validPairs n w ε) k = B
    · simp [h]
    · simp [h]
  | cons ij rest ih =>
    rcases ij with ⟨i, j⟩
    have hij := hsched (i, j) (List.mem_cons_self ..)
    have hrest : ∀ p ∈ rest, 1 ≤ p.1 ∧ p.1 ≤ K :=
      fun p hp => hsched p (List.mem_cons_of_mem _ hp)
    have hset : {s : HashSeeds w D K L |
        momentiRunAux T hw r d ε score stopProb k δ s ((i, j) :: rest) = B} =
        ({s | stopsAt T hw r d ε score stopProb k δ s i j} ∩
          ⋃ A ∈ ((validPairs n w ε).powerset.filter fun A => topKSet score A k = B),
            {s | seenUpTo T hw r d ε s i j = A}) ∪
        ({s | stopsAt T hw r d ε score stopProb k δ s i j}ᶜ ∩
          {s | momentiRunAux T hw r d ε score stopProb k δ s rest = B}) := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion,
        Set.mem_compl_iff, Finset.mem_filter, Finset.mem_powerset]
      by_cases hst : stopsAt T hw r d ε score stopProb k δ s i j
      · rw [momentiRunAux_cons_of_stopsAt hst]
        simp only [hst, true_and, not_true_eq_false, false_and, or_false]
        constructor
        · intro heq
          exact ⟨seenUpTo T hw r d ε s i j,
            ⟨seenUpTo_subset_validPairs T hw r d ε s i j, heq⟩, rfl⟩
        · rintro ⟨A, ⟨_, hB⟩, heq⟩
          rw [heq, hB]
      · rw [momentiRunAux_cons_of_not_stopsAt hst]
        simp [hst]
    rw [hset]
    refine MeasurableSet.union ?_ ?_
    · refine MeasurableSet.inter (measurableSet_stopsAt K L T hw r d ε score stopProb k δ
        hij.1 hij.2) ?_
      exact Finset.measurableSet_biUnion _ fun A _ =>
        measurableSet_seenUpTo_eq K L T hw r d ε hij.1 hij.2 A
    · exact MeasurableSet.inter
        (measurableSet_stopsAt K L T hw r d ε score stopProb k δ hij.1 hij.2).compl (ih hrest)

/-- Measurability of `{s | momentiRun ... s = B}`. -/
theorem measurableSet_momentiRun_eq {n D w : ℕ} (K L : ℕ) (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (d : ℕ) (ε : ℝ) (score stopProb : SubseqPair n w → ℝ) (k : ℕ) (δ : ℝ)
    (B : Finset (SubseqPair n w)) :
    MeasurableSet {s : HashSeeds w D K L | momentiRun T hw r d ε score stopProb k δ s = B} := by
  have heq : {s : HashSeeds w D K L | momentiRun T hw r d ε score stopProb k δ s = B} =
      {s : HashSeeds w D K L |
        momentiRunAux T hw r d ε score stopProb k δ s (iterSchedule K L) = B} := by
    ext s; simp only [Set.mem_ofPred_eq, momentiRun_eq_aux]
  rw [heq]
  exact measurableSet_momentiRunAux_eq K L T hw r d ε score stopProb k δ (iterSchedule K L)
    (fun ij hij => (mem_iterSchedule_iff.mp hij).1) B

/-- Every output of `momentiRun` is a subset of `validPairs n w ε`. -/
theorem momentiRun_subset_validPairs {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (d : ℕ) (ε : ℝ) (score stopProb : SubseqPair n w → ℝ) (k : ℕ) (δ : ℝ)
    (s : HashSeeds w D K L) :
    momentiRun T hw r d ε score stopProb k δ s ⊆ validPairs n w ε := by
  rcases momentiRunAux_cases T hw r d ε score stopProb k δ s (iterSchedule K L) with
    ⟨i, j, _, _, heq⟩ | heq
  · rw [momentiRun_eq_aux, heq]
    exact (topKSet_subset score _ k).trans (seenUpTo_subset_validPairs T hw r d ε s i j)
  · rw [momentiRun_eq_aux, heq]
    exact topKSet_subset score _ k

/-- Measurability of `{s | m ∈ momentiRun ... s}`. -/
theorem measurableSet_mem_momentiRun {n D w : ℕ} (K L : ℕ) (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (d : ℕ) (ε : ℝ) (score stopProb : SubseqPair n w → ℝ) (k : ℕ) (δ : ℝ)
    (m : SubseqPair n w) :
    MeasurableSet {s : HashSeeds w D K L | m ∈ momentiRun T hw r d ε score stopProb k δ s} := by
  classical
  have hset : {s : HashSeeds w D K L | m ∈ momentiRun T hw r d ε score stopProb k δ s} =
      ⋃ B ∈ ((validPairs n w ε).powerset.filter fun B => m ∈ B),
        {s | momentiRun T hw r d ε score stopProb k δ s = B} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro hm
      exact ⟨momentiRun T hw r d ε score stopProb k δ s,
        ⟨momentiRun_subset_validPairs T hw r d ε score stopProb k δ s, hm⟩, rfl⟩
    · rintro ⟨B, ⟨_, hm⟩, heq⟩
      rwa [heq]
  rw [hset]
  exact Finset.measurableSet_biUnion _ fun B _ =>
    measurableSet_momentiRun_eq K L T hw r d ε score stopProb k δ B

/-! ### General Deterministic-Stopping-Time Correctness Theorems (Lemmas 5.3 & 5.4) -/

/-- **General per-motif correctness (Lemma 5.3 framework, `lemma:topk`, `main.tex:705-714`)**:
if `stopProb` lower-bounds the true collision probability `P(dist_d^max)^d` on true top-`k`
motifs and is antitone with respect to `score`, then every true top-`k` motif `m` is returned by
Algorithm 1 with probability at least `1 - δ`. -/
theorem momentiRun_mem_prob_ge {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ D) (ε : ℝ)
    (score stopProb : SubseqPair n w → ℝ) {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 ≤ δ)
    (hstop_nonneg : ∀ p ∈ validPairs n w ε, 0 ≤ stopProb p)
    (hstop_le_true : ∀ m ∈ topKSet score (validPairs n w ε) k,
      stopProb m ≤ drpCollisionProb r (distDMax T w hw d hd1 hd m.fst m.snd) ^ d)
    (hstop_anti : ∀ m ∈ topKSet score (validPairs n w ε) k, ∀ q ∈ validPairs n w ε,
      score m ≤ score q → stopProb q ≤ stopProb m)
    {m : SubseqPair n w} (hm : m ∈ topKSet score (validPairs n w ε) k) :
    1 - δ ≤ (momentiMeasure w r D K L).real
      {s | m ∈ momentiRun T hw r d ε score stopProb k δ s} := by
  classical
  have := isProbabilityMeasure_momentiMeasure w hr D K L
  have hm_valid : m ∈ validPairs n w ε := topKSet_subset score (validPairs n w ε) k hm
  set μ := momentiMeasure w r D K L
  set pTrue : ℝ := drpCollisionProb r (distDMax T w hw d hd1 hd m.fst m.snd) ^ d
  have hpTrue_le1 : pTrue ≤ 1 := pow_le_one₀ (p2StableProb_nonneg _ _)
    (p2StableProb_le_one hr (distDMax_nonneg T w hw d hd1 hd m.fst m.snd))
  have hstop_m_le1 : stopProb m ≤ 1 := (hstop_le_true m hm).trans hpTrue_le1
  have hcompl : μ.real {s | m ∈ momentiRun T hw r d ε score stopProb k δ s} =
      1 - μ.real {s | m ∉ momentiRun T hw r d ε score stopProb k δ s} := by
    have hmeas := measurableSet_mem_momentiRun K L T hw r d ε score stopProb k δ m
    have hc : {s : HashSeeds w D K L | m ∉ momentiRun T hw r d ε score stopProb k δ s} =
        {s | m ∈ momentiRun T hw r d ε score stopProb k δ s}ᶜ := rfl
    rw [hc, probReal_compl_eq_one_sub hmeas]
    ring
  rw [hcompl]
  suffices hfail : μ.real {s | m ∉ momentiRun T hw r d ε score stopProb k δ s} ≤ δ by linarith
  have hfail_witness : ∀ s : HashSeeds w D K L,
      m ∉ momentiRun T hw r d ε score stopProb k δ s →
      ∃ i j, (i, j) ∈ iterSchedule K L ∧
        missedUpTo T hw r d s i j m.fst m.snd ∧
        stopBound (stopProb m) K L i j ≤ δ := by
    intro s hs
    rcases momentiRunAux_cases T hw r d ε score stopProb k δ s (iterSchedule K L) with
      ⟨i, j, hij, hst, heq⟩ | heq
    · rw [momentiRun_eq_aux, heq] at hs
      have hm_unseen : m ∉ seenUpTo T hw r d ε s i j := fun hm_seen =>
        hs (mem_topKSet_of_mem_subset score (seenUpTo_subset_validPairs T hw r d ε s i j)
          k hm hm_seen)
      have hmiss : missedUpTo T hw r d s i j m.fst m.snd := by
        by_contra hnot
        exact hm_unseen (mem_seenUpTo_iff.mpr ⟨hm_valid, hnot⟩)
      obtain ⟨hne, hcard, hcond⟩ := stopsAt_iff.mp hst
      set q := topKMax score (seenUpTo T hw r d ε s i j) k hne
      have hq_valid : q ∈ validPairs n w ε :=
        seenUpTo_subset_validPairs T hw r d ε s i j (topKSet_subset score _ k (topKMax_mem ..))
      have hsc_le : score m ≤ score q :=
        score_le_topKMax_of_not_mem score (seenUpTo_subset_validPairs T hw r d ε s i j) hk
          hm hm_unseen hcard
      have hsp_le : stopProb q ≤ stopProb m := hstop_anti m hm q hq_valid hsc_le
      have hbound_le : stopBound (stopProb m) K L i j ≤ stopBound (stopProb q) K L i j :=
        stopBound_anti_prob (hstop_nonneg q hq_valid) hsp_le hstop_m_le1 K L i j
      exact ⟨i, j, hij, hmiss, hbound_le.trans (stopCond_iff.mp hcond)⟩
    · rw [momentiRun_eq_aux, heq] at hs
      exact absurd hm hs
  set goodSteps : List (ℕ × ℕ) :=
    (iterSchedule K L).filter fun ij => decide (stopBound (stopProb m) K L ij.1 ij.2 ≤ δ)
  cases hgood : goodSteps with
  | nil =>
    have hemp : {s : HashSeeds w D K L | m ∉ momentiRun T hw r d ε score stopProb k δ s} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      by_contra hnot
      obtain ⟨i, j, hij, _, hbd⟩ := hfail_witness s hnot
      have hmem : (i, j) ∈ goodSteps := by simp [goodSteps, hij, hbd]
      rw [hgood] at hmem
      simp at hmem
    rw [hemp, measureReal_empty]
    exact hδ
  | cons ij₀ rest =>
    rcases ij₀ with ⟨i₀, j₀⟩
    have hmem₀ : (i₀, j₀) ∈ goodSteps := by rw [hgood]; exact List.mem_cons_self ..
    have hsched₀ : (i₀, j₀) ∈ iterSchedule K L := (List.mem_filter.mp hmem₀).1
    have hbd₀ : stopBound (stopProb m) K L i₀ j₀ ≤ δ := by
      simpa using (List.mem_filter.mp hmem₀).2
    have hpair_good : goodSteps.Pairwise (fun p q => IterLE p.1 p.2 q.1 q.2) :=
      (pairwise_iterSchedule K L).filter _
    rw [hgood, List.pairwise_cons] at hpair_good
    have hsub : {s : HashSeeds w D K L | m ∉ momentiRun T hw r d ε score stopProb k δ s} ⊆
        {s | missedUpTo T hw r d s i₀ j₀ m.fst m.snd} := by
      intro s hs
      obtain ⟨i, j, hij, hmiss, hbd⟩ := hfail_witness s hs
      have hmem : (i, j) ∈ goodSteps := by simp [goodSteps, hij, hbd]
      rw [hgood, List.mem_cons] at hmem
      rcases hmem with heq | hrest
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact hmiss
      · exact missedUpTo_mono_iter (hpair_good.1 (i, j) hrest) hmiss
    obtain ⟨⟨hi₀1, hi₀K⟩, ⟨_, hj₀L⟩⟩ := mem_iterSchedule_iff.mp hsched₀
    calc μ.real {s | m ∉ momentiRun T hw r d ε score stopProb k δ s}
        ≤ μ.real {s | missedUpTo T hw r d s i₀ j₀ m.fst m.snd} := measureReal_mono hsub
      _ ≤ stopBound pTrue K L i₀ j₀ := lemma_stop T hw hr hd1 hd hi₀1 hi₀K hj₀L m.fst m.snd
      _ ≤ stopBound (stopProb m) K L i₀ j₀ :=
          stopBound_anti_prob (hstop_nonneg m hm_valid) (hstop_le_true m hm) hpTrue_le1 K L i₀ j₀
      _ ≤ δ := hbd₀

/-- **General joint top-`k` correctness (Lemma 5.4 framework, `lemma:topkdip`,
`main.tex:716-723`)**: calling Algorithm 1 with `δ' = δ / k` returns the exact top-`k` motif set
jointly with probability at least `1 - δ`. -/
theorem momentiRun_eq_trueTopK_prob_ge {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ D) (ε : ℝ)
    (score stopProb : SubseqPair n w → ℝ) {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 ≤ δ)
    (hstop_nonneg : ∀ p ∈ validPairs n w ε, 0 ≤ stopProb p)
    (hstop_le_true : ∀ m ∈ topKSet score (validPairs n w ε) k,
      stopProb m ≤ drpCollisionProb r (distDMax T w hw d hd1 hd m.fst m.snd) ^ d)
    (hstop_anti : ∀ m ∈ topKSet score (validPairs n w ε) k, ∀ q ∈ validPairs n w ε,
      score m ≤ score q → stopProb q ≤ stopProb m) :
    1 - δ ≤ (momentiMeasure w r D K L).real
      {s | momentiRun T hw r d ε score stopProb k (δ / k) s =
        topKSet score (validPairs n w ε) k} := by
  have := isProbabilityMeasure_momentiMeasure w hr D K L
  set μ := momentiMeasure w r D K L
  set trueK := topKSet score (validPairs n w ε) k
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hcompl : μ.real {s | momentiRun T hw r d ε score stopProb k (δ / k) s = trueK} =
      1 - μ.real {s | momentiRun T hw r d ε score stopProb k (δ / k) s ≠ trueK} := by
    have hmeas := measurableSet_momentiRun_eq K L T hw r d ε score stopProb k (δ / k) trueK
    have hc : {s : HashSeeds w D K L | momentiRun T hw r d ε score stopProb k (δ / k) s ≠ trueK} =
        {s | momentiRun T hw r d ε score stopProb k (δ / k) s = trueK}ᶜ := rfl
    rw [hc, probReal_compl_eq_one_sub hmeas]
    ring
  rw [hcompl]
  suffices hfail :
      μ.real {s | momentiRun T hw r d ε score stopProb k (δ / k) s ≠ trueK} ≤ δ by linarith
  have hsub : {s : HashSeeds w D K L | momentiRun T hw r d ε score stopProb k (δ / k) s ≠ trueK} ⊆
      ⋃ m ∈ trueK, {s | m ∉ momentiRun T hw r d ε score stopProb k (δ / k) s} := by
    intro s hs
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hs ⊢
    by_contra hnone
    push Not at hnone
    have hsub_out : trueK ⊆ momentiRun T hw r d ε score stopProb k (δ / k) s :=
      fun m hm => hnone m hm
    have hcard_out : (momentiRun T hw r d ε score stopProb k (δ / k) s).card ≤ trueK.card := by
      rcases momentiRunAux_cases T hw r d ε score stopProb k (δ / k) s (iterSchedule K L) with
        ⟨i, j, _, _, heq⟩ | heq
      · rw [momentiRun_eq_aux, heq, topKSet_card, topKSet_card]
        exact min_le_min_left k
          (Finset.card_le_card (seenUpTo_subset_validPairs T hw r d ε s i j))
      · rw [momentiRun_eq_aux, heq]
    exact hs (Finset.eq_of_subset_of_card_le hsub_out hcard_out).symm
  have hper : ∀ m ∈ trueK,
      μ.real {s | m ∉ momentiRun T hw r d ε score stopProb k (δ / k) s} ≤ δ / k := by
    intro m hm
    have hge := momentiRun_mem_prob_ge (K := K) (L := L) T hw hr hd1 hd ε score stopProb hk
      (div_nonneg hδ hk_pos.le) hstop_nonneg hstop_le_true hstop_anti hm
    have hmeas := measurableSet_mem_momentiRun K L T hw r d ε score stopProb k (δ / k) m
    have hc : {s : HashSeeds w D K L | m ∉ momentiRun T hw r d ε score stopProb k (δ / k) s} =
        {s | m ∈ momentiRun T hw r d ε score stopProb k (δ / k) s}ᶜ := rfl
    rw [hc, probReal_compl_eq_one_sub hmeas]
    linarith
  calc μ.real {s | momentiRun T hw r d ε score stopProb k (δ / k) s ≠ trueK}
      ≤ μ.real (⋃ m ∈ trueK, {s | m ∉ momentiRun T hw r d ε score stopProb k (δ / k) s}) :=
        measureReal_mono (μ := μ) hsub (measure_ne_top μ _)
    _ ≤ ∑ m ∈ trueK, μ.real {s | m ∉ momentiRun T hw r d ε score stopProb k (δ / k) s} :=
        measureReal_biUnion_finset_le trueK _
    _ ≤ ∑ _m ∈ trueK, (δ / k) := Finset.sum_le_sum hper
    _ = trueK.card * (δ / k) := by simp
    _ ≤ k * (δ / k) := by
        have hle : (trueK.card : ℝ) ≤ k := by
          exact_mod_cast (by rw [topKSet_card]; exact min_le_left _ _ : trueK.card ≤ k)
        exact mul_le_mul_of_nonneg_right hle (div_nonneg hδ hk_pos.le)
    _ = δ := mul_div_cancel₀ δ hk_pos.ne'

/-! ### Instantiations: Literal `d = 1`, Monotone `dist_d^max`, and Repaired All-`d` -/

/-- **Lemma 5.3 (`lemma:topk`, `main.tex:705-714`), literal Algorithm 1 + Algorithm 2 for `d = 1`**:
unconditionally true for any `D ≥ 1`, since `dist_1^max = dist_1`. -/
theorem lemma_topk_literal_dim_one {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) (hD : 1 ≤ D) (ε : ℝ) {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 ≤ δ)
    {m : SubseqPair n w}
    (hm : m ∈ topKSet (fun p => distD T w hw 1 hD p.fst p.snd) (validPairs n w ε) k) :
    1 - δ ≤ (momentiMeasure w r D K L).real
      {s | m ∈ momentiRunLiteral T hw r 1 le_rfl hD ε k δ s} := by
  simp_rw [momentiRunLiteral_eq]
  exact momentiRun_mem_prob_ge T hw hr le_rfl hD ε
    (fun p => distD T w hw 1 hD p.fst p.snd)
    (fun p => drpCollisionProb r (distDMax T w hw 1 le_rfl hD p.fst p.snd) ^ 1)
    hk hδ
    (fun _ _ => pow_nonneg (p2StableProb_nonneg _ _) 1)
    (fun _ _ => le_rfl)
    (fun m' _ q _ hsc => by
      simp only [pow_one, distDMax_eq_distD_of_one]
      exact p2StableProb_anti hr (distD_nonneg T w hw 1 hD m'.fst m'.snd) hsc)
    hm

/-- **Lemma 5.4 (`lemma:topkdip`, `main.tex:716-723`), literal Algorithm 1 + Algorithm 2 for
`d = 1`**: unconditionally true for any `D ≥ 1`. -/
theorem lemma_topkdip_literal_dim_one {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) (hD : 1 ≤ D) (ε : ℝ) {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - δ ≤ (momentiMeasure w r D K L).real
      {s | momentiRunLiteral T hw r 1 le_rfl hD ε k (δ / k) s =
        topKSet (fun p => distD T w hw 1 hD p.fst p.snd) (validPairs n w ε) k} := by
  simp_rw [momentiRunLiteral_eq]
  exact momentiRun_eq_trueTopK_prob_ge T hw hr le_rfl hD ε
    (fun p => distD T w hw 1 hD p.fst p.snd)
    (fun p => drpCollisionProb r (distDMax T w hw 1 le_rfl hD p.fst p.snd) ^ 1)
    hk hδ
    (fun _ _ => pow_nonneg (p2StableProb_nonneg _ _) 1)
    (fun _ _ => le_rfl)
    (fun m' _ q _ hsc => by
      simp only [pow_one, distDMax_eq_distD_of_one]
      exact p2StableProb_anti hr (distD_nonneg T w hw 1 hD m'.fst m'.snd) hsc)

/-- **Lemma 5.3 (`lemma:topk`), literal Algorithm 1 + Algorithm 2 for arbitrary `1 ≤ d ≤ D`
under `dist_d^max`-monotonicity**: holds whenever every pair `q` with `dist_d(m) ≤ dist_d(q)`
also satisfies `dist_d^max(m) ≤ dist_d^max(q)` (the monotonicity property implicitly invoked at
`main.tex:710`). -/
theorem lemma_topk_literal_of_mono {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ D) (ε : ℝ)
    {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmono : ∀ m ∈ topKSet (fun p => distD T w hw d hd p.fst p.snd) (validPairs n w ε) k,
      ∀ q ∈ validPairs n w ε,
        distD T w hw d hd m.fst m.snd ≤ distD T w hw d hd q.fst q.snd →
        distDMax T w hw d hd1 hd m.fst m.snd ≤ distDMax T w hw d hd1 hd q.fst q.snd)
    {m : SubseqPair n w}
    (hm : m ∈ topKSet (fun p => distD T w hw d hd p.fst p.snd) (validPairs n w ε) k) :
    1 - δ ≤ (momentiMeasure w r D K L).real
      {s | m ∈ momentiRunLiteral T hw r d hd1 hd ε k δ s} := by
  simp_rw [momentiRunLiteral_eq]
  exact momentiRun_mem_prob_ge T hw hr hd1 hd ε
    (fun p => distD T w hw d hd p.fst p.snd)
    (fun p => drpCollisionProb r (distDMax T w hw d hd1 hd p.fst p.snd) ^ d)
    hk hδ
    (fun _ _ => pow_nonneg (p2StableProb_nonneg _ _) d)
    (fun _ _ => le_rfl)
    (fun m' hm' q hq hsc => pow_le_pow_left₀ (p2StableProb_nonneg _ _)
      (p2StableProb_anti hr (distDMax_nonneg T w hw d hd1 hd m'.fst m'.snd)
        (hmono m' hm' q hq hsc)) d)
    hm

/-- **Lemma 5.4 (`lemma:topkdip`), literal Algorithm 1 + Algorithm 2 for arbitrary `1 ≤ d ≤ D`
under `dist_d^max`-monotonicity**. -/
theorem lemma_topkdip_literal_of_mono {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ D) (ε : ℝ)
    {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmono : ∀ m ∈ topKSet (fun p => distD T w hw d hd p.fst p.snd) (validPairs n w ε) k,
      ∀ q ∈ validPairs n w ε,
        distD T w hw d hd m.fst m.snd ≤ distD T w hw d hd q.fst q.snd →
        distDMax T w hw d hd1 hd m.fst m.snd ≤ distDMax T w hw d hd1 hd q.fst q.snd) :
    1 - δ ≤ (momentiMeasure w r D K L).real
      {s | momentiRunLiteral T hw r d hd1 hd ε k (δ / k) s =
        topKSet (fun p => distD T w hw d hd p.fst p.snd) (validPairs n w ε) k} := by
  simp_rw [momentiRunLiteral_eq]
  exact momentiRun_eq_trueTopK_prob_ge T hw hr hd1 hd ε
    (fun p => distD T w hw d hd p.fst p.snd)
    (fun p => drpCollisionProb r (distDMax T w hw d hd1 hd p.fst p.snd) ^ d)
    hk hδ
    (fun _ _ => pow_nonneg (p2StableProb_nonneg _ _) d)
    (fun _ _ => le_rfl)
    (fun m' hm' q hq hsc => pow_le_pow_left₀ (p2StableProb_nonneg _ _)
      (p2StableProb_anti hr (distDMax_nonneg T w hw d hd1 hd m'.fst m'.snd)
        (hmono m' hm' q hq hsc)) d)

/-- **Lemma 5.3 (`lemma:topk`), `dist_d^max`-ranked motifs**: unconditionally true for all
`1 ≤ d ≤ D` when `TOP` ranks pairs by `dist_d^max` (matching `STOP`). -/
theorem lemma_topk_distDMax_ranked {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ D) (ε : ℝ)
    {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 ≤ δ) {m : SubseqPair n w}
    (hm : m ∈ topKSet (fun p => distDMax T w hw d hd1 hd p.fst p.snd) (validPairs n w ε) k) :
    1 - δ ≤ (momentiMeasure w r D K L).real
      {s | m ∈ momentiRun T hw r d ε
        (fun p => distDMax T w hw d hd1 hd p.fst p.snd)
        (fun p => drpCollisionProb r (distDMax T w hw d hd1 hd p.fst p.snd) ^ d) k δ s} :=
  momentiRun_mem_prob_ge T hw hr hd1 hd ε
    (fun p => distDMax T w hw d hd1 hd p.fst p.snd)
    (fun p => drpCollisionProb r (distDMax T w hw d hd1 hd p.fst p.snd) ^ d)
    hk hδ
    (fun _ _ => pow_nonneg (p2StableProb_nonneg _ _) d)
    (fun _ _ => le_rfl)
    (fun m' _ _ _ hsc => pow_le_pow_left₀ (p2StableProb_nonneg _ _)
      (p2StableProb_anti hr (distDMax_nonneg T w hw d hd1 hd m'.fst m'.snd) hsc) d)
    hm

/-- **Lemma 5.4 (`lemma:topkdip`), `dist_d^max`-ranked motifs**: unconditionally true for all
`1 ≤ d ≤ D`. -/
theorem lemma_topkdip_distDMax_ranked {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ D) (ε : ℝ)
    {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - δ ≤ (momentiMeasure w r D K L).real
      {s | momentiRun T hw r d ε
        (fun p => distDMax T w hw d hd1 hd p.fst p.snd)
        (fun p => drpCollisionProb r (distDMax T w hw d hd1 hd p.fst p.snd) ^ d) k (δ / k) s =
        topKSet (fun p => distDMax T w hw d hd1 hd p.fst p.snd) (validPairs n w ε) k} :=
  momentiRun_eq_trueTopK_prob_ge T hw hr hd1 hd ε
    (fun p => distDMax T w hw d hd1 hd p.fst p.snd)
    (fun p => drpCollisionProb r (distDMax T w hw d hd1 hd p.fst p.snd) ^ d)
    hk hδ
    (fun _ _ => pow_nonneg (p2StableProb_nonneg _ _) d)
    (fun _ _ => le_rfl)
    (fun m' _ _ _ hsc => pow_le_pow_left₀ (p2StableProb_nonneg _ _)
      (p2StableProb_anti hr (distDMax_nonneg T w hw d hd1 hd m'.fst m'.snd) hsc) d)

/-- **Sharp unconditional repair of Lemma 5.3 (`lemma:topk`, `main.tex:705-714`) for all
`1 ≤ d ≤ D`**: replacing `dist_d^max` with `dist_d` in `STOP` (`momentiRunRepaired`, valid since
`dist_d^max ≤ dist_d`) makes Algorithm 1 find each true `dist_d`-top-`k` motif with probability
at least `1 - δ` on every multidimensional time series without extra assumptions. -/
theorem lemma_topk_repaired {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ D) (ε : ℝ)
    {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 ≤ δ) {m : SubseqPair n w}
    (hm : m ∈ topKSet (fun p => distD T w hw d hd p.fst p.snd) (validPairs n w ε) k) :
    1 - δ ≤ (momentiMeasure w r D K L).real
      {s | m ∈ momentiRunRepaired T hw r d hd ε k δ s} := by
  simp_rw [momentiRunRepaired_eq]
  exact momentiRun_mem_prob_ge T hw hr hd1 hd ε
    (fun p => distD T w hw d hd p.fst p.snd)
    (fun p => drpCollisionProb r (distD T w hw d hd p.fst p.snd) ^ d)
    hk hδ
    (fun _ _ => pow_nonneg (p2StableProb_nonneg _ _) d)
    (fun m' _ => pow_le_pow_left₀ (p2StableProb_nonneg _ _)
      (p2StableProb_anti hr (distDMax_nonneg T w hw d hd1 hd m'.fst m'.snd)
        (distDMax_le_distD T w hw d hd1 hd m'.fst m'.snd)) d)
    (fun m' _ _ _ hsc => pow_le_pow_left₀ (p2StableProb_nonneg _ _)
      (p2StableProb_anti hr (distD_nonneg T w hw d hd m'.fst m'.snd) hsc) d)
    hm

/-- **Sharp unconditional repair of Lemma 5.4 (`lemma:topkdip`, `main.tex:716-723`) for all
`1 ≤ d ≤ D`**: calling `momentiRunRepaired` with `δ' = δ / k` finds all `k` true
`dist_d`-top-`k` motifs jointly with probability at least `1 - δ`. -/
theorem lemma_topkdip_repaired {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ D) (ε : ℝ)
    {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - δ ≤ (momentiMeasure w r D K L).real
      {s | momentiRunRepaired T hw r d hd ε k (δ / k) s =
        topKSet (fun p => distD T w hw d hd p.fst p.snd) (validPairs n w ε) k} := by
  simp_rw [momentiRunRepaired_eq]
  exact momentiRun_eq_trueTopK_prob_ge T hw hr hd1 hd ε
    (fun p => distD T w hw d hd p.fst p.snd)
    (fun p => drpCollisionProb r (distD T w hw d hd p.fst p.snd) ^ d)
    hk hδ
    (fun _ _ => pow_nonneg (p2StableProb_nonneg _ _) d)
    (fun m' _ => pow_le_pow_left₀ (p2StableProb_nonneg _ _)
      (p2StableProb_anti hr (distDMax_nonneg T w hw d hd1 hd m'.fst m'.snd)
        (distDMax_le_distD T w hw d hd1 hd m'.fst m'.snd)) d)
    (fun m' _ _ _ hsc => pow_le_pow_left₀ (p2StableProb_nonneg _ _)
      (p2StableProb_anti hr (distD_nonneg T w hw d hd m'.fst m'.snd) hsc) d)

/-! ### Concrete Counterexample to Unguarded Literal Lemma 5.3 / 5.4 for `d = 2` -/

/-- Concrete 2-dimensional integer time series of length `8` demonstrating the `dist_d` vs.
`dist_d^max` discrepancy in literal Algorithm 1 + Algorithm 2 (`d = 2, w = 4, ε = 2`):
- Dimension 0: `[0, 1, 2, 3, 4, 5, 6, 5]`
- Dimension 1: `[1, 0, -1, 0, 1, 3, -3, 2]` -/
def ceTimeSeries : MultiTimeSeries 8 2
  | ⟨0, _⟩ => ![0, 1, 2, 3, 4, 5, 6, 5]
  | ⟨1, _⟩ => ![1, 0, -1, 0, 1, 3, -3, 2]

/-- Canonical non-trivial pair `(0, 3)` in `ceTimeSeries` (`w = 4, ε = 2`). -/
def cePair03 : SubseqPair 8 4 := ⟨⟨0, by decide⟩, ⟨3, by decide⟩, by decide⟩

/-- Canonical non-trivial pair `(0, 4)` in `ceTimeSeries` (`w = 4, ε = 2`). -/
def cePair04 : SubseqPair 8 4 := ⟨⟨0, by decide⟩, ⟨4, by decide⟩, by decide⟩

/-- Canonical non-trivial pair `(1, 4)` in `ceTimeSeries` (`w = 4, ε = 2`). -/
def cePair14 : SubseqPair 8 4 := ⟨⟨1, by decide⟩, ⟨4, by decide⟩, by decide⟩

private theorem cePair03_ne_cePair04 : cePair03 ≠ cePair04 := by
  intro h; have := congrArg (fun p => p.snd.1) h; simp [cePair03, cePair04] at this

private theorem cePair03_ne_cePair14 : cePair03 ≠ cePair14 := by
  intro h; have := congrArg (fun p => p.fst.1) h; simp [cePair03, cePair14] at this

private theorem cePair04_ne_cePair14 : cePair04 ≠ cePair14 := by
  intro h; have := congrArg (fun p => p.fst.1) h; simp [cePair04, cePair14] at this

private theorem ce_validPairs_eq :
    validPairs 8 4 2 = {cePair03, cePair04, cePair14} := by
  ext p
  rw [mem_validPairs_iff, isNonTrivialMatch_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, SubseqPair.ext_iff, cePair03, cePair04,
    cePair14, Fin.ext_iff]
  have h1 := p.fst.2
  have h2 := p.snd.2
  have hlt : p.fst.1 < p.snd.1 := p.fst_lt_snd
  constructor
  · rintro ⟨_, hgt⟩
    have hpos : (0 : ℝ) < (p.snd.1 : ℝ) - p.fst.1 := by
      have : (p.fst.1 : ℝ) < (p.snd.1 : ℝ) := Nat.cast_lt.mpr hlt
      linarith
    have hdiff : (2 : ℝ) < (p.snd.1 : ℝ) - p.fst.1 := by
      rw [abs_sub_comm, abs_of_pos hpos] at hgt
      exact hgt
    have hnat : p.fst.1 + 2 < p.snd.1 := by
      have : ((p.fst.1 + 2 : ℕ) : ℝ) < (p.snd.1 : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  · rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩) <;>
      refine ⟨by omega, ?_⟩ <;> simp [h1', h2'] <;> norm_num

private theorem ce_dim0_03 :
    subseqDimDist ceTimeSeries 4 (by decide) cePair03.fst cePair03.snd 0 = 0 := by
  have haff : subseq (ceTimeSeries 0) 4 (by decide) cePair03.snd =
      fun i => 1 * subseq (ceTimeSeries 0) 4 (by decide) cePair03.fst i + 3 := by
    ext i
    fin_cases i <;> simp [subseq_apply, ceTimeSeries, cePair03] <;> norm_num
  rw [subseqDimDist_eq_norm, haff, zNormalize_affine (by decide : 0 < 4) _ zero_lt_one 3,
    sub_self, norm_zero]

private theorem ce_zNormDist_sq_helper (x y : Fin 4 → ℝ) {μx μy vx vy dot : ℝ}
    (hμx : subseqMean x = μx) (hμy : subseqMean y = μy)
    (hvx : ∑ i : Fin 4, (x i - μx) ^ 2 = vx) (hvy : ∑ i : Fin 4, (y i - μy) ^ 2 = vy)
    (hvx_pos : 0 < vx) (hvy_pos : 0 < vy)
    (hdot : ∑ i : Fin 4, (x i - μx) * (y i - μy) = dot) :
    zNormDist x y ^ 2 = 8 * (1 - dot / √(vx * vy)) := by
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hσx : subseqStd x = √vx / 2 := by
    rw [subseqStd_eq, hμx, hvx]
    have hdiv : √(vx / ((4 : ℕ) : ℝ)) = √vx / √4 := by
      push_cast; exact Real.sqrt_div hvx_pos.le 4
    rw [hdiv, hsqrt4]
  have hσy : subseqStd y = √vy / 2 := by
    rw [subseqStd_eq, hμy, hvy]
    have hdiv : √(vy / ((4 : ℕ) : ℝ)) = √vy / √4 := by
      push_cast; exact Real.sqrt_div hvy_pos.le 4
    rw [hdiv, hsqrt4]
  have hσx_pos : 0 < subseqStd x := by rw [hσx]; positivity
  have hσy_pos : 0 < subseqStd y := by rw [hσy]; positivity
  rw [zNormDist_sq_eq (by decide : 0 < 4) hσx_pos hσy_pos]
  have hinner : ⟪zNormalize x, zNormalize y⟫ = 4 * dot / √(vx * vy) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, zNormalize_apply, hμx, hμy, hσx, hσy]
    have hsum : ∑ i : Fin 4, (y i - μy) / (√vy / 2) * ((x i - μx) / (√vx / 2)) =
        (∑ i : Fin 4, (x i - μx) * (y i - μy)) * (4 / (√vx * √vy)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : √vx ≠ 0 := (Real.sqrt_pos.mpr hvx_pos).ne'
      have h2 : √vy ≠ 0 := (Real.sqrt_pos.mpr hvy_pos).ne'
      field_simp
      ring
    rw [hsum, hdot, Real.sqrt_mul hvx_pos.le]
    ring
  rw [hinner]
  push_cast
  ring

private theorem ce_dim0_04_sq :
    subseqDimDist ceTimeSeries 4 (by decide) cePair04.fst cePair04.snd 0 ^ 2 =
      8 * (1 - 2 / √10) := by
  rw [subseqDimDist_eq_zNormDist]
  have h := ce_zNormDist_sq_helper
    (subseq (ceTimeSeries 0) 4 (by decide) cePair04.fst)
    (subseq (ceTimeSeries 0) 4 (by decide) cePair04.snd)
    (μx := 3 / 2) (μy := 5) (vx := 5) (vy := 2) (dot := 2)
    (by simp [subseqMean_eq, Fin.sum_univ_four, subseq_apply, ceTimeSeries, cePair04]; norm_num)
    (by simp [subseqMean_eq, Fin.sum_univ_four, subseq_apply, ceTimeSeries, cePair04]; norm_num)
    (by simp [Fin.sum_univ_four, subseq_apply, ceTimeSeries, cePair04]; norm_num)
    (by simp [Fin.sum_univ_four, subseq_apply, ceTimeSeries, cePair04]; norm_num)
    (by norm_num) (by norm_num)
    (by simp [Fin.sum_univ_four, subseq_apply, ceTimeSeries, cePair04]; norm_num)
  simpa [show (5 : ℝ) * 2 = 10 by norm_num] using h

private theorem ce_dim0_14_sq :
    subseqDimDist ceTimeSeries 4 (by decide) cePair14.fst cePair14.snd 0 ^ 2 =
      8 * (1 - 2 / √10) := by
  rw [subseqDimDist_eq_zNormDist]
  have h := ce_zNormDist_sq_helper
    (subseq (ceTimeSeries 0) 4 (by decide) cePair14.fst)
    (subseq (ceTimeSeries 0) 4 (by decide) cePair14.snd)
    (μx := 5 / 2) (μy := 5) (vx := 5) (vy := 2) (dot := 2)
    (by simp [subseqMean_eq, Fin.sum_univ_four, subseq_apply, ceTimeSeries, cePair14]; norm_num)
    (by simp [subseqMean_eq, Fin.sum_univ_four, subseq_apply, ceTimeSeries, cePair14]; norm_num)
    (by simp [Fin.sum_univ_four, subseq_apply, ceTimeSeries, cePair14]; norm_num)
    (by simp [Fin.sum_univ_four, subseq_apply, ceTimeSeries, cePair14]; norm_num)
    (by norm_num) (by norm_num)
    (by simp [Fin.sum_univ_four, subseq_apply, ceTimeSeries, cePair14]; norm_num)
  simpa [show (5 : ℝ) * 2 = 10 by norm_num] using h

private theorem ce_dim1_03_sq :
    subseqDimDist ceTimeSeries 4 (by decide) cePair03.fst cePair03.snd 1 ^ 2 =
      8 * (1 + 3 / √(75 / 2)) := by
  rw [subseqDimDist_eq_zNormDist]
  have h := ce_zNormDist_sq_helper
    (subseq (ceTimeSeries 1) 4 (by decide) cePair03.fst)
    (subseq (ceTimeSeries 1) 4 (by decide) cePair03.snd)
    (μx := 0) (μy := 1 / 4) (vx := 2) (vy := 75 / 4) (dot := -3)
    (by simp [subseqMean_eq, Fin.sum_univ_four, subseq_apply, ceTimeSeries, cePair03])
    (by simp [subseqMean_eq, Fin.sum_univ_four, subseq_apply, ceTimeSeries, cePair03])
    (by simp [Fin.sum_univ_four, subseq_apply, ceTimeSeries, cePair03]; norm_num)
    (by simp [Fin.sum_univ_four, subseq_apply, ceTimeSeries, cePair03]; norm_num)
    (by norm_num) (by norm_num)
    (by simp [Fin.sum_univ_four, subseq_apply, ceTimeSeries, cePair03]; norm_num)
  rw [h, show (2 : ℝ) * (75 / 4) = 75 / 2 by norm_num]
  ring

private theorem ce_dim1_04_sq :
    subseqDimDist ceTimeSeries 4 (by decide) cePair04.fst cePair04.snd 1 ^ 2 =
      8 * (1 - 4 / √(83 / 2)) := by
  rw [subseqDimDist_eq_zNormDist]
  have h := ce_zNormDist_sq_helper
    (subseq (ceTimeSeries 1) 4 (by decide) cePair04.fst)
    (subseq (ceTimeSeries 1) 4 (by decide) cePair04.snd)
    (μx := 0) (μy := 3 / 4) (vx := 2) (vy := 83 / 4) (dot := 4)
    (by simp [subseqMean_eq, Fin.sum_univ_four, subseq_apply, ceTimeSeries, cePair04])
    (by simp [subseqMean_eq, Fin.sum_univ_four, subseq_apply, ceTimeSeries, cePair04]; norm_num)
    (by simp [Fin.sum_univ_four, subseq_apply, ceTimeSeries, cePair04]; norm_num)
    (by simp [Fin.sum_univ_four, subseq_apply, ceTimeSeries, cePair04]; norm_num)
    (by norm_num) (by norm_num)
    (by simp [Fin.sum_univ_four, subseq_apply, ceTimeSeries, cePair04]; norm_num)
  simpa [show (2 : ℝ) * (83 / 4) = 83 / 2 by norm_num] using h

private theorem ce_dim1_14_sq :
    subseqDimDist ceTimeSeries 4 (by decide) cePair14.fst cePair14.snd 1 ^ 2 =
      8 * (1 + 1 / √(83 / 2)) := by
  rw [subseqDimDist_eq_zNormDist]
  have h := ce_zNormDist_sq_helper
    (subseq (ceTimeSeries 1) 4 (by decide) cePair14.fst)
    (subseq (ceTimeSeries 1) 4 (by decide) cePair14.snd)
    (μx := 0) (μy := 3 / 4) (vx := 2) (vy := 83 / 4) (dot := -1)
    (by simp [subseqMean_eq, Fin.sum_univ_four, subseq_apply, ceTimeSeries, cePair14])
    (by simp [subseqMean_eq, Fin.sum_univ_four, subseq_apply, ceTimeSeries, cePair14]; norm_num)
    (by simp [Fin.sum_univ_four, subseq_apply, ceTimeSeries, cePair14]; norm_num)
    (by simp [Fin.sum_univ_four, subseq_apply, ceTimeSeries, cePair14]; norm_num)
    (by norm_num) (by norm_num)
    (by simp [Fin.sum_univ_four, subseq_apply, ceTimeSeries, cePair14]; norm_num)
  rw [h, show (2 : ℝ) * (83 / 4) = 83 / 2 by norm_num]
  ring

private theorem ce_distD_eq_sum (a b : Fin 5) :
    distD ceTimeSeries 4 (by decide) 2 le_rfl a b =
      subseqDimDist ceTimeSeries 4 (by decide) a b 0 +
        subseqDimDist ceTimeSeries 4 (by decide) a b 1 := by
  have hF : dimsD ceTimeSeries 4 (by decide) 2 le_rfl a b = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [dimsD_card, Fintype.card_fin])
  rw [← sum_dimsD_eq_distD ceTimeSeries 4 (by decide) 2 le_rfl a b, hF, Fin.sum_univ_two]

private theorem ce_distDMax_eq_max (a b : Fin 5) :
    distDMax ceTimeSeries 4 (by decide) 2 (by decide) le_rfl a b =
      max (subseqDimDist ceTimeSeries 4 (by decide) a b 0)
        (subseqDimDist ceTimeSeries 4 (by decide) a b 1) := by
  have hF : IsMinDimSubset ceTimeSeries 4 (by decide) 2 le_rfl a b Finset.univ :=
    isMinDimSubset_iff.mpr ⟨by simp, by rw [Fin.sum_univ_two, ce_distD_eq_sum]⟩
  rw [← distDMax_eq_of_isMin ceTimeSeries 4 (by decide) 2 (by decide) le_rfl a b hF]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp [huniv]

private theorem ce_bounds :
    (1714 / 1000 : ℝ) < subseqDimDist ceTimeSeries 4 (by decide) cePair04.fst cePair04.snd 0 ∧
    subseqDimDist ceTimeSeries 4 (by decide) cePair04.fst cePair04.snd 0 < 1715 / 1000 ∧
    (3452 / 1000 : ℝ) < subseqDimDist ceTimeSeries 4 (by decide) cePair03.fst cePair03.snd 1 ∧
    subseqDimDist ceTimeSeries 4 (by decide) cePair03.fst cePair03.snd 1 < 3453 / 1000 ∧
    (1741 / 1000 : ℝ) < subseqDimDist ceTimeSeries 4 (by decide) cePair04.fst cePair04.snd 1 ∧
    subseqDimDist ceTimeSeries 4 (by decide) cePair04.fst cePair04.snd 1 < 1742 / 1000 ∧
    (3 : ℝ) < subseqDimDist ceTimeSeries 4 (by decide) cePair14.fst cePair14.snd 1 := by
  have hsq10_lo : (31622 / 10000 : ℝ) < √10 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq10_hi : √10 < (31623 / 10000 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq75_lo : (6123 / 1000 : ℝ) < √(75 / 2) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq75_hi : √(75 / 2) < (6124 / 1000 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq83_lo : (6442 / 1000 : ℝ) < √(83 / 2) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq83_hi : √(83 / 2) < (6443 / 1000 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h04_0_sq_lo : (1714 / 1000 : ℝ) ^ 2 <
      subseqDimDist ceTimeSeries 4 (by decide) cePair04.fst cePair04.snd 0 ^ 2 := by
    rw [ce_dim0_04_sq]
    have hdiv : 2 / √10 < 2 / (31622 / 10000 : ℝ) :=
      div_lt_div_of_pos_left two_pos (by norm_num) hsq10_lo
    linarith
  have h04_0_sq_hi : subseqDimDist ceTimeSeries 4 (by decide) cePair04.fst cePair04.snd 0 ^ 2 <
      (1715 / 1000 : ℝ) ^ 2 := by
    rw [ce_dim0_04_sq]
    have hdiv : 2 / (31623 / 10000 : ℝ) < 2 / √10 :=
      div_lt_div_of_pos_left two_pos (Real.sqrt_pos.mpr (by norm_num)) hsq10_hi
    linarith
  have h03_1_sq_lo : (3452 / 1000 : ℝ) ^ 2 <
      subseqDimDist ceTimeSeries 4 (by decide) cePair03.fst cePair03.snd 1 ^ 2 := by
    rw [ce_dim1_03_sq]
    have hdiv : 3 / (6124 / 1000 : ℝ) < 3 / √(75 / 2) :=
      div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.mpr (by norm_num)) hsq75_hi
    linarith
  have h03_1_sq_hi : subseqDimDist ceTimeSeries 4 (by decide) cePair03.fst cePair03.snd 1 ^ 2 <
      (3453 / 1000 : ℝ) ^ 2 := by
    rw [ce_dim1_03_sq]
    have hdiv : 3 / √(75 / 2) < 3 / (6123 / 1000 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hsq75_lo
    linarith
  have h04_1_sq_lo : (1741 / 1000 : ℝ) ^ 2 <
      subseqDimDist ceTimeSeries 4 (by decide) cePair04.fst cePair04.snd 1 ^ 2 := by
    rw [ce_dim1_04_sq]
    have hdiv : 4 / √(83 / 2) < 4 / (6442 / 1000 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hsq83_lo
    linarith
  have h04_1_sq_hi : subseqDimDist ceTimeSeries 4 (by decide) cePair04.fst cePair04.snd 1 ^ 2 <
      (1742 / 1000 : ℝ) ^ 2 := by
    rw [ce_dim1_04_sq]
    have hdiv : 4 / (6443 / 1000 : ℝ) < 4 / √(83 / 2) :=
      div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.mpr (by norm_num)) hsq83_hi
    linarith
  have h14_1_sq_lo : (3 : ℝ) ^ 2 <
      subseqDimDist ceTimeSeries 4 (by decide) cePair14.fst cePair14.snd 1 ^ 2 := by
    rw [ce_dim1_14_sq]
    have hdiv : 1 / (6443 / 1000 : ℝ) < 1 / √(83 / 2) :=
      div_lt_div_of_pos_left one_pos (Real.sqrt_pos.mpr (by norm_num)) hsq83_hi
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [subseqDimDist_nonneg ceTimeSeries 4 (by decide) cePair04.fst cePair04.snd 0]
  · nlinarith [subseqDimDist_nonneg ceTimeSeries 4 (by decide) cePair04.fst cePair04.snd 0]
  · nlinarith [subseqDimDist_nonneg ceTimeSeries 4 (by decide) cePair03.fst cePair03.snd 1]
  · nlinarith [subseqDimDist_nonneg ceTimeSeries 4 (by decide) cePair03.fst cePair03.snd 1]
  · nlinarith [subseqDimDist_nonneg ceTimeSeries 4 (by decide) cePair04.fst cePair04.snd 1]
  · nlinarith [subseqDimDist_nonneg ceTimeSeries 4 (by decide) cePair04.fst cePair04.snd 1]
  · nlinarith [subseqDimDist_nonneg ceTimeSeries 4 (by decide) cePair14.fst cePair14.snd 1]

/-- **Counterexample to unguarded literal Lemma 5.3 & Lemma 5.4 for `d = 2`**
(`lemma:topk` / `lemma:topkdip`, `main.tex:705-723`): on the concrete 2D integer time series
`ceTimeSeries` (`n = 8, w = 4, ε = 2 = w/2, D = 2, d = 2, k = 1, K = 1, L = 25, r = 15`),
`cePair03` is the unique true 2-dimensional top-1 motif (minimizing `dist_2`), yet there exists
`δ ∈ (0, 1)` such that literal Algorithm 1 + Algorithm 2 (`momentiRunLiteral`, ranking `TOP` by
`dist_2` while evaluating `STOP` via `dist_2^max`) returns `cePair03` with probability
**strictly less than `1 - δ`**. -/
theorem counterexample_literal_lemma_topk :
    IsMultiMotif ceTimeSeries 4 (by decide) 2 le_rfl 2 cePair03 ∧
    (∀ q ∈ validPairs 8 4 2, q ≠ cePair03 →
      distD ceTimeSeries 4 (by decide) 2 le_rfl cePair03.fst cePair03.snd <
        distD ceTimeSeries 4 (by decide) 2 le_rfl q.fst q.snd) ∧
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      (momentiMeasure 4 15 2 1 25).real
        {s | cePair03 ∈
          momentiRunLiteral ceTimeSeries (by decide) 15 2 (by decide) le_rfl 2 1 δ s} <
        1 - δ := by
  have hr : (0 : ℝ) < 15 := by norm_num
  have := isProbabilityMeasure_momentiMeasure 4 hr 2 1 25
  obtain ⟨h04_0_lo, h04_0_hi, h03_1_lo, h03_1_hi, h04_1_lo, h04_1_hi, h14_1_lo⟩ := ce_bounds
  -- Step 1: Exact distance ordering dist_2(0,3) < dist_2(0,4) < dist_2(1,4).
  have h04_0_eq_14_0 :
      subseqDimDist ceTimeSeries 4 (by decide) cePair14.fst cePair14.snd 0 =
        subseqDimDist ceTimeSeries 4 (by decide) cePair04.fst cePair04.snd 0 := by
    have h1 := ce_dim0_04_sq
    have h2 := ce_dim0_14_sq
    have hn1 := subseqDimDist_nonneg ceTimeSeries 4 (by decide) cePair04.fst cePair04.snd 0
    have hn2 := subseqDimDist_nonneg ceTimeSeries 4 (by decide) cePair14.fst cePair14.snd 0
    nlinarith
  have hd_03_lt_04 :
      distD ceTimeSeries 4 (by decide) 2 le_rfl cePair03.fst cePair03.snd <
        distD ceTimeSeries 4 (by decide) 2 le_rfl cePair04.fst cePair04.snd := by
    rw [ce_distD_eq_sum, ce_distD_eq_sum, ce_dim0_03, zero_add]
    linarith
  have hd_04_lt_14 :
      distD ceTimeSeries 4 (by decide) 2 le_rfl cePair04.fst cePair04.snd <
        distD ceTimeSeries 4 (by decide) 2 le_rfl cePair14.fst cePair14.snd := by
    rw [ce_distD_eq_sum, ce_distD_eq_sum, h04_0_eq_14_0]
    linarith
  have huniq : ∀ q ∈ validPairs 8 4 2, q ≠ cePair03 →
      distD ceTimeSeries 4 (by decide) 2 le_rfl cePair03.fst cePair03.snd <
        distD ceTimeSeries 4 (by decide) 2 le_rfl q.fst q.snd := by
    intro q hq hne
    rw [ce_validPairs_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact hd_03_lt_04
    · exact hd_03_lt_04.trans hd_04_lt_14
  have hmotif : IsMultiMotif ceTimeSeries 4 (by decide) 2 le_rfl 2 cePair03 := by
    refine isMultiMotif_iff.mpr ⟨by rw [ce_validPairs_eq]; simp, fun q hq => ?_⟩
    by_cases hne : q = cePair03
    · subst hne; exact le_rfl
    · exact (huniq q hq hne).le
  refine ⟨hmotif, huniq, ?_⟩
  -- Step 2: Set δ = (1 - P(dist_2^max(0, 4)) ^ 2) ^ 25 ∈ (0, 1).
  set c₁ : ℝ := subseqDimDist ceTimeSeries 4 (by decide) cePair03.fst cePair03.snd 1
  set c₂ : ℝ := subseqDimDist ceTimeSeries 4 (by decide) cePair04.fst cePair04.snd 1
  have hmax04 : distDMax ceTimeSeries 4 (by decide) 2 (by decide) le_rfl
      cePair04.fst cePair04.snd = c₂ := by
    rw [ce_distDMax_eq_max, max_eq_right (by linarith)]
  set pm : ℝ := drpCollisionProb 15 c₁
  set pq : ℝ := drpCollisionProb 15 c₂ ^ 2
  set δ : ℝ := (1 - pq) ^ 25
  have hpq_lt1 : pq < 1 := by
    have h1 : drpCollisionProb 15 c₂ < 1 := by
      have h := p2StableProb_strictAnti hr le_rfl (by linarith : (0 : ℝ) < c₂)
      rwa [p2StableProb_zero] at h
    have h0 : 0 ≤ drpCollisionProb 15 c₂ := p2StableProb_nonneg _ _
    nlinarith
  have hpq_pos : 0 < pq := pow_pos (p2StableProb_pos hr (by linarith)) 2
  have hδ_pos : 0 < δ := pow_pos (sub_pos.mpr hpq_lt1) 25
  have hδ_lt1 : δ < 1 := pow_lt_one₀ (sub_nonneg.mpr hpq_lt1.le) (by linarith) (by decide)
  refine ⟨δ, hδ_pos, hδ_lt1, ?_⟩
  -- Step 3: Quantitative bound (1 - pm) ^ 25 > 2 * δ via elementary Gaussian bounds.
  have hK_lo : (796 / 1000 : ℝ) < √(2 / π) := by
    rw [Real.lt_sqrt (by norm_num)]
    have hpi : π < 3.15 := Real.pi_lt_d2
    rw [lt_div_iff₀ Real.pi_pos]
    nlinarith
  have hK_hi : √(2 / π) < (799 / 1000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    have hpi : 3.14 < π := Real.pi_gt_d2
    rw [div_lt_iff₀ Real.pi_pos]
    nlinarith
  have hexp_le : Real.exp (-((15 / c₁) ^ 2) / 2) ≤ 2 / 1000 := by
    have hu : (9 : ℝ) ≤ (15 / c₁) ^ 2 / 2 := by
      have h1 : (15 / (3453 / 1000 : ℝ)) ≤ 15 / c₁ :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) h03_1_hi.le
      nlinarith
    have h2pow : (512 : ℝ) ≤ Real.exp 9 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h9 : (2 : ℝ) ^ 9 ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ zero_le_two h1 9
      rw [← Real.exp_nat_mul] at h9
      norm_num at h9
      exact h9
    have hexp9 : Real.exp (-((15 / c₁) ^ 2) / 2) ≤ Real.exp (-9) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg] at hexp9
    have hinv : (Real.exp 9)⁻¹ ≤ 2 / 1000 := by
      rw [inv_le_comm₀ (Real.exp_pos 9) (by norm_num)]
      linarith
    exact hexp9.trans hinv
  have hpm_ub : pm ≤ 8172 / 10000 := by
    have h := p2StableProb_le_one_sub_exp hr (by linarith : (0 : ℝ) < c₁)
    have hfac1 : (796 / 1000 : ℝ) * (3452 / 1000 / 15) ≤ √(2 / π) * (c₁ / 15) := by
      have hdiv : (3452 / 1000 : ℝ) / 15 ≤ c₁ / 15 :=
        div_le_div_of_nonneg_right h03_1_lo.le (by norm_num)
      exact mul_le_mul hK_lo.le hdiv (by norm_num) (Real.sqrt_nonneg _)
    have hfac2 : (998 / 1000 : ℝ) ≤ 1 - Real.exp (-((15 / c₁) ^ 2) / 2) := by linarith
    have hprod : (796 / 1000 : ℝ) * (3452 / 1000 / 15) * (998 / 1000) ≤
        √(2 / π) * (c₁ / 15) * (1 - Real.exp (-((15 / c₁) ^ 2) / 2)) :=
      mul_le_mul hfac1 hfac2 (by norm_num) (by positivity)
    linarith
  have hpq_lb : (8230 / 10000 : ℝ) ≤ pq := by
    have h := one_sub_le_p2StableProb hr (by linarith : (0 : ℝ) ≤ c₂)
    have hprod : √(2 / π) * (c₂ / 15) ≤ (799 / 1000 : ℝ) * (1742 / 1000 / 15) := by
      have hdiv : c₂ / 15 ≤ (1742 / 1000 : ℝ) / 15 :=
        div_le_div_of_nonneg_right h04_1_hi.le (by norm_num)
      exact mul_le_mul hK_hi.le hdiv (by positivity) (by norm_num)
    have h1 : (9072 / 10000 : ℝ) ≤ drpCollisionProb 15 c₂ := by linarith
    have hsq : (9072 / 10000 : ℝ) ^ 2 ≤ pq := pow_le_pow_left₀ (by norm_num) h1 2
    linarith [show (8230 / 10000 : ℝ) ≤ (9072 / 10000 : ℝ) ^ 2 by norm_num]
  have hpow_gt : 2 * δ < (1 - pm) ^ 25 := by
    have h1 : (1 - 8172 / 10000 : ℝ) ^ 25 ≤ (1 - pm) ^ 25 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 25
    have h2 : δ ≤ (1 - 8230 / 10000 : ℝ) ^ 25 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hpq_lt1.le) (by linarith) 25
    have hratio : (103 / 100 : ℝ) ≤ (1 - 8172 / 10000) / (1 - 8230 / 10000) := by norm_num
    have h5 : (115 / 100 : ℝ) ≤ (103 / 100 : ℝ) ^ 5 := by norm_num
    have h25 : (2 : ℝ) < ((103 / 100 : ℝ) ^ 5) ^ 5 :=
      lt_of_lt_of_le (by norm_num : (2 : ℝ) < (115 / 100 : ℝ) ^ 5)
        (pow_le_pow_left₀ (by norm_num) h5 5)
    have hpow_ratio : (2 : ℝ) < ((1 - 8172 / 10000 : ℝ) / (1 - 8230 / 10000)) ^ 25 := by
      have h3 : (103 / 100 : ℝ) ^ 25 ≤ ((1 - 8172 / 10000 : ℝ) / (1 - 8230 / 10000)) ^ 25 :=
        pow_le_pow_left₀ (by norm_num) hratio 25
      rw [← pow_mul] at h25
      exact lt_of_lt_of_le h25 h3
    rw [div_pow, lt_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 1 - 8230 / 10000) 25)] at hpow_ratio
    linarith
  -- Step 4: Exact miss probability for cePair03 is (1 - pm) ^ 25; miss prob for cePair04 ≤ δ.
  set μ := momentiMeasure 4 15 2 1 25
  set A : Set (HashSeeds 4 2 1 25) := {s | missedUpTo ceTimeSeries (by decide) 15 2 s 1 25
    cePair03.fst cePair03.snd}
  set B : Set (HashSeeds 4 2 1 25) := {s | missedUpTo ceTimeSeries (by decide) 15 2 s 1 25
    cePair04.fst cePair04.snd}
  have hμA : μ.real A = (1 - pm) ^ 25 := by
    have haff0 : zNormalize (subseq (ceTimeSeries 0) 4 (by decide) cePair03.snd) =
        zNormalize (subseq (ceTimeSeries 0) 4 (by decide) cePair03.fst) := by
      have haff : subseq (ceTimeSeries 0) 4 (by decide) cePair03.snd =
          fun i => 1 * subseq (ceTimeSeries 0) 4 (by decide) cePair03.fst i + 3 := by
        ext i; fin_cases i <;> simp [subseq_apply, ceTimeSeries, cePair03] <;> norm_num
      rw [haff, zNormalize_affine (by decide : 0 < 4) _ zero_lt_one 3]
    exact prob_missedUpTo_dim2_of_dim0_eq ceTimeSeries (by decide) hr cePair03.fst cePair03.snd
      haff0
  have hμB : μ.real B ≤ δ := by
    have hlem := lemma_stop (K := 1) (L := 25) (i := 1) (j := 25) ceTimeSeries (by decide) hr
      (by decide : 1 ≤ 2) le_rfl le_rfl le_rfl le_rfl cePair04.fst cePair04.snd
    simpa [B, stopBound_top, hmax04, pq, δ] using hlem
  -- Step 5: On A \ B, momentiRunLiteral fails to return cePair03.
  have hsub_fail : A \ B ⊆ {s | cePair03 ∉
      momentiRunLiteral ceTimeSeries (by decide) 15 2 (by decide) le_rfl 2 1 δ s} := by
    intro s ⟨hsA, hsB⟩
    simp only [Set.mem_ofPred_eq]
    have h25_mem : (1, 25) ∈ iterSchedule 1 25 := mem_iterSchedule_iff.mpr ⟨⟨le_rfl, le_rfl⟩,
      ⟨by decide, le_rfl⟩⟩
    set S25 := seenUpTo ceTimeSeries (by decide) 15 2 2 s 1 25
    have h03_not : cePair03 ∉ S25 := fun h => (mem_seenUpTo_iff.mp h).2 hsA
    have h04_in : cePair04 ∈ S25 := mem_seenUpTo_iff.mpr ⟨by rw [ce_validPairs_eq]; simp, hsB⟩
    have htop_eq : topKSet (fun p => distD ceTimeSeries 4 (by decide) 2 le_rfl p.fst p.snd) S25 1 =
        {cePair04} := by
      have hcard1 : (topKSet (fun p => distD ceTimeSeries 4 (by decide) 2 le_rfl p.fst p.snd)
          S25 1).card = 1 := by
        rw [topKSet_card]
        have hpos : 1 ≤ S25.card := Finset.card_pos.mpr ⟨cePair04, h04_in⟩
        omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
      have hx_in : x ∈ S25 := topKSet_subset _ _ _ (hx ▸ Finset.mem_singleton_self x)
      have hx_val : x ∈ validPairs 8 4 2 := seenUpTo_subset_validPairs _ _ _ _ _ _ _ _ hx_in
      have hne03 : x ≠ cePair03 := fun h => h03_not (h ▸ hx_in)
      rw [ce_validPairs_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx_val
      rcases hx_val with rfl | rfl | rfl
      · exact absurd rfl hne03
      · exact hx
      · exfalso
        have hle := pairLE_of_mem_topKSet_of_not_mem
          (fun p => distD ceTimeSeries 4 (by decide) 2 le_rfl p.fst p.snd) S25 1
          (hx ▸ Finset.mem_singleton_self cePair14) h04_in
          (by rw [hx, Finset.mem_singleton]; exact cePair04_ne_cePair14)
        have hsc := score_le_of_pairLE hle
        linarith
    have hstop25 : stopsAt ceTimeSeries (by decide) 15 2 2
        (fun p => distD ceTimeSeries 4 (by decide) 2 le_rfl p.fst p.snd)
        (fun p => drpCollisionProb 15
          (distDMax ceTimeSeries 4 (by decide) 2 (by decide) le_rfl p.fst p.snd) ^ 2)
        1 δ s 1 25 := by
      rw [stopsAt_iff]
      have hne : (topKSet (fun p => distD ceTimeSeries 4 (by decide) 2 le_rfl p.fst p.snd)
          S25 1).Nonempty := by rw [htop_eq]; simp
      refine ⟨hne, by rw [htop_eq]; simp, ?_⟩
      have hmax_mem : topKMax (fun p => distD ceTimeSeries 4 (by decide) 2 le_rfl p.fst p.snd)
          S25 1 hne ∈ ({cePair04} : Finset (SubseqPair 8 4)) := by
        rw [← htop_eq]; exact topKMax_mem ..
      rw [Finset.mem_singleton] at hmax_mem
      rw [hmax_mem, stopCond_iff, stopBound_top, hmax04]
      simp [pq, δ]
    obtain ⟨i', j', hi'm, _, heq⟩ := momentiRun_eq_of_stopsAt_last h25_mem hstop25
    rw [momentiRunLiteral_eq, heq]
    intro hm_in
    have hm_seen : cePair03 ∈ seenUpTo ceTimeSeries (by decide) 15 2 2 s i' j' :=
      topKSet_subset _ _ _ hm_in
    obtain ⟨⟨hi'1, hi'K⟩, ⟨_, hj'L⟩⟩ := mem_iterSchedule_iff.mp hi'm
    have hle_iter : IterLE i' j' 1 25 := by
      have hi'eq : i' = 1 := by omega
      subst hi'eq
      exact iterLE_of_eq hj'L
    exact (mem_seenUpTo_iff.mp hm_seen).2 (missedUpTo_mono_iter hle_iter hsA)
  -- Step 6: Conclude failure probability > δ, hence success probability < 1 - δ.
  have hdiff_ge : μ.real A - μ.real B ≤ μ.real (A \ B) := by
    have hsubA : A ⊆ (A \ B) ∪ B := fun x hx => by
      by_cases hxB : x ∈ B
      · exact Or.inr hxB
      · exact Or.inl ⟨hx, hxB⟩
    have hle := (measureReal_mono (μ := μ) hsubA (measure_ne_top μ _)).trans
      (measureReal_union_le (μ := μ) (A \ B) B)
    linarith
  have hfail_gt : δ < μ.real {s | cePair03 ∉
      momentiRunLiteral ceTimeSeries (by decide) 15 2 (by decide) le_rfl 2 1 δ s} := by
    have h1 : μ.real (A \ B) ≤ μ.real {s | cePair03 ∉
        momentiRunLiteral ceTimeSeries (by decide) 15 2 (by decide) le_rfl 2 1 δ s} :=
      measureReal_mono (μ := μ) hsub_fail (measure_ne_top μ _)
    linarith
  have hmeas_succ : MeasurableSet {s : HashSeeds 4 2 1 25 | cePair03 ∈
      momentiRunLiteral ceTimeSeries (by decide) 15 2 (by decide) le_rfl 2 1 δ s} := by
    simp_rw [momentiRunLiteral_eq]
    exact measurableSet_mem_momentiRun 1 25 ceTimeSeries (by decide) 15 2 2 _ _ 1 δ cePair03
  have hcompl : μ.real {s | cePair03 ∉
      momentiRunLiteral ceTimeSeries (by decide) 15 2 (by decide) le_rfl 2 1 δ s} =
      1 - μ.real {s | cePair03 ∈
        momentiRunLiteral ceTimeSeries (by decide) 15 2 (by decide) le_rfl 2 1 δ s} :=
    probReal_compl_eq_one_sub hmeas_succ
  linarith

/-! ### Non-Vacuity Witness on a Concrete Non-Degenerate Multidimensional Time Series -/

/-- Unconditional intended-domain non-vacuity witness: on `ceTimeSeries` (`n = 8, D = 2, w = 4,
ε = 2, d = 2, k = 2, K = 4, L = 8, r = 4, δ = 1 / 10`), all hypotheses of `lemma_topk_repaired`
and `lemma_topkdip_repaired` hold simultaneously with non-degenerate top-2 motifs. -/
theorem nonvacuity_momenti_correctness :
    (topKSet (fun p => distD ceTimeSeries 4 (by decide) 2 le_rfl p.fst p.snd)
      (validPairs 8 4 2) 2).card = 2 ∧
    1 - (1 / 10 : ℝ) ≤ (momentiMeasure 4 4 2 4 8).real
      {s | momentiRunRepaired ceTimeSeries (by decide) 4 2 le_rfl 2 2 ((1 / 10 : ℝ) / 2) s =
        topKSet (fun p => distD ceTimeSeries 4 (by decide) 2 le_rfl p.fst p.snd)
          (validPairs 8 4 2) 2} := by
  refine ⟨?_, lemma_topkdip_repaired ceTimeSeries (by decide) (by norm_num) (by decide) le_rfl 2
    (by decide) (by norm_num)⟩
  rw [topKSet_card, ce_validPairs_eq]
  have hcard : ({cePair03, cePair04, cePair14} : Finset (SubseqPair 8 4)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [cePair04_ne_cePair14]
    · simp [cePair03_ne_cePair04, cePair03_ne_cePair14]
  rw [hcard]
  decide

end Papers.arxiv_2502_14446
