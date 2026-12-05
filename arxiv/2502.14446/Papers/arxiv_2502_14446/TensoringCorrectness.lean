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

public import Papers.arxiv_2502_14446.Defs
public import Papers.arxiv_2502_14446.Algorithm
public import Papers.arxiv_2502_14446.Complexity
public import Papers.arxiv_2502_14446.Tensoring
public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Defs
import CslibFrontier.Algorithms.Lean.Query.Arith.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Correctness Preservation and Complexity of Tensored MOMENTI (Section 6.1)

This module formalizes the remaining claims of Section 6.1 (Tensoring) of Ceccarello, Monaco, and
Silvestri, *MOMENTI: Scalable Motif Mining in Multidimensional Time Series* (`arXiv:2502.14446`):

## Main definitions

* `Papers.arxiv_2502_14446.tensorSeenUpTo`, `Papers.arxiv_2502_14446.tensorStopsAt`,
  `Papers.arxiv_2502_14446.momentiRunTensor`,
  `Papers.arxiv_2502_14446.momentiRunTensorRepaired`: executable MOMENTI loop under tensoring
  using `tensorMissBound`.
* `Papers.arxiv_2502_14446.buildTensoredHashIndexDotProducts`: FFT-based arithmetic-query
  program computing all `D * (2 * KHalf) * m = D * K * √L` sliding dot products.
* `Papers.arxiv_2502_14446.TensoredHashIndex`,
  `Papers.arxiv_2502_14446.buildTensoredHashIndex`: concrete left/right half-table storage.

## Main results

* `Papers.arxiv_2502_14446.counterexample_lemma_stop_tensoring_full`,
  `Papers.arxiv_2502_14446.counterexample_lemma_stop_tensoring_j_one`,
  `Papers.arxiv_2502_14446.counterexample_lemma_stop_tensoring_lt_K_zero`: three disproofs of
  the literal bound `paperTensorBound` in Lemma 6.1 (`i = K, j = m^2`; `i = K, j = 1`; and
  `i = 1 < K, j = 1` where `paperTensorBound = 0`).
* `Papers.arxiv_2502_14446.momentiRunTensor_mem_prob_ge`,
  `Papers.arxiv_2502_14446.momentiRunTensor_eq_prob_ge`,
  `Papers.arxiv_2502_14446.lemma_topk_tensor_repaired`,
  `Papers.arxiv_2502_14446.lemma_topkdip_tensor_repaired`,
  `Papers.arxiv_2502_14446.lemma_topk_tensor_literal_dim_one`: preservation of Lemmas 5.3 and
  5.4 under tensoring (`main.tex:953`).
* `Papers.arxiv_2502_14446.eval_buildTensoredHashIndexDotProducts`,
  `Papers.arxiv_2502_14446.corollary_line3_tensoring_time`: Corollary 5.6.1 (`main.tex:956-958`),
  exact correctness and `≤ 84 * D * (2 * KHalf) * m * n * log₂ n` arithmetic queries.
* `Papers.arxiv_2502_14446.TensoredHashIndex.entryCount_eq`,
  `Papers.arxiv_2502_14446.TensoredHashIndex.entryCount_le`: tensored space
  `≤ (2 * KHalf) * m * D * n` (`main.tex:1242`).
-/

public section

namespace Papers.arxiv_2502_14446

open MeasureTheory ProbabilityTheory Cslib Cslib.Query Cslib.Probability
open scoped ENNReal

/-! ### Concrete Disproofs of Literal Lemma 6.1 (`paperTensorBound`) -/

/-- Concrete 4-sample 1D time series `[0, 1, 1, 0]` (`w = 2`) with distinct z-normalizations at
subsequences `0` and `2`, giving `p = P(4, dist_1(0, 2)) ∈ (0, 1)`. -/
def tensorCeSeries : MultiTimeSeries 4 1 := fun _ t =>
  match t.1 with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 0
  | _ => 0

private theorem tensorCeSeries_dist_pos :
    0 < distDMax tensorCeSeries 2 (by decide) 1 le_rfl le_rfl ⟨0, by decide⟩ ⟨2, by decide⟩ := by
  have hF : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  have hmin : IsMinDimSubset tensorCeSeries 2 (by decide) 1 le_rfl ⟨0, by decide⟩ ⟨2, by decide⟩
      Finset.univ := by
    have hcard : dimsD tensorCeSeries 2 (by decide) 1 le_rfl ⟨0, by decide⟩ ⟨2, by decide⟩ =
        Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [dimsD_card, Fintype.card_fin])
    refine isMinDimSubset_iff.mpr ⟨by simp, ?_⟩
    rw [← sum_dimsD_eq_distD tensorCeSeries 2 (by decide) 1 le_rfl ⟨0, by decide⟩ ⟨2, by decide⟩,
      hcard]
  rw [← distDMax_eq_of_isMin tensorCeSeries 2 (by decide) 1 le_rfl le_rfl _ _ hmin]
  simp only [hF, Finset.sup'_singleton]
  by_contra hle
  push Not at hle
  have hzero : subseqDimDist tensorCeSeries 2 (by decide) ⟨0, by decide⟩ ⟨2, by decide⟩ 0 = 0 :=
    le_antisymm hle (subseqDimDist_nonneg _ _ _ _ _ _)
  rw [subseqDimDist_eq_norm, norm_eq_zero, sub_eq_zero] at hzero
  have h0 := congrFun (congrArg WithLp.ofLp hzero) ⟨0, by decide⟩
  have hμx : subseqMean (subseq (tensorCeSeries 0) 2 (by decide) ⟨0, by decide⟩) = 1 / 2 := by
    simp [subseqMean_eq, Fin.sum_univ_two, subseq_apply, tensorCeSeries]
  have hμy : subseqMean (subseq (tensorCeSeries 0) 2 (by decide) ⟨2, by decide⟩) = 1 / 2 := by
    simp [subseqMean_eq, Fin.sum_univ_two, subseq_apply, tensorCeSeries]
  have hσx : 0 < subseqStd (subseq (tensorCeSeries 0) 2 (by decide) ⟨0, by decide⟩) := by
    rw [subseqStd_eq, hμx]; apply Real.sqrt_pos.mpr
    simp [Fin.sum_univ_two, subseq_apply, tensorCeSeries]; norm_num
  have hσy : 0 < subseqStd (subseq (tensorCeSeries 0) 2 (by decide) ⟨2, by decide⟩) := by
    rw [subseqStd_eq, hμy]; apply Real.sqrt_pos.mpr
    simp [Fin.sum_univ_two, subseq_apply, tensorCeSeries]; norm_num
  have hn0 : subseq (tensorCeSeries 0) 2 (by decide) ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 := rfl
  have hn1 : subseq (tensorCeSeries 0) 2 (by decide) ⟨2, by decide⟩ ⟨0, by decide⟩ = 1 := rfl
  rw [zNormalize_apply, zNormalize_apply, hμx, hμy, hn0, hn1] at h0
  have hlhs : ((0 : ℝ) - 1 / 2) /
      subseqStd (subseq (tensorCeSeries 0) 2 (by decide) ⟨0, by decide⟩) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) hσx
  have hrhs : 0 < ((1 : ℝ) - 1 / 2) /
      subseqStd (subseq (tensorCeSeries 0) 2 (by decide) ⟨2, by decide⟩) :=
    div_pos (by norm_num) hσy
  linarith

private theorem tensorCeSeries_miss_setup {i j : ℕ} (hi1 : 1 ≤ i) (hiK : i ≤ 2) (hj : j ≤ 4) :
    let p := drpCollisionProb 4 (distDMax tensorCeSeries 2 (by decide) 1 le_rfl le_rfl
      ⟨0, by decide⟩ ⟨2, by decide⟩)
    (tensorMeasure 2 4 1 1 2).real
      {s | tensorMissedUpTo tensorCeSeries (by decide) 4 1 s i j
        ⟨0, by decide⟩ ⟨2, by decide⟩} = tensorMissBound p 2 2 i j ∧
      0 < p ∧ p < 1 := by
  have hr : (0 : ℝ) < 4 := by norm_num
  refine ⟨prob_tensorMissedUpTo_dim_one tensorCeSeries (by decide) hr (by decide) hi1 hiK hj _ _,
    p2StableProb_pos hr tensorCeSeries_dist_pos.le, ?_⟩
  have h := p2StableProb_strictAnti hr le_rfl tensorCeSeries_dist_pos
  rwa [p2StableProb_zero] at h

/-- **Disproof 1 of literal Lemma 6.1 (`lemma:stop-tensoring`, `main.tex:941-952`)**: at
`i = K = 2`, `m = 2 (L = 4)`, `j = 4`, the literal formula claims upper bound `(1 - p)^2`,
whereas the exact tensored miss probability is `2(1 - p)^2 - (1 - p)^4 > (1 - p)^2`. -/
theorem counterexample_lemma_stop_tensoring_full :
    paperTensorBound
        (drpCollisionProb 4 (distDMax tensorCeSeries 2 (by decide) 1 le_rfl le_rfl
          ⟨0, by decide⟩ ⟨2, by decide⟩)) 2 2 2 4 <
      (tensorMeasure 2 4 1 1 2).real
        {s | tensorMissedUpTo tensorCeSeries (by decide) 4 1 s 2 4
          ⟨0, by decide⟩ ⟨2, by decide⟩} := by
  obtain ⟨hmiss, hp0, hp1⟩ := tensorCeSeries_miss_setup (i := 2) (j := 4)
    (by decide) (by decide) (by decide)
  rw [hmiss, paperTensorBound_top, tensorMissBound_top]
  set p := drpCollisionProb 4 (distDMax tensorCeSeries 2 (by decide) 1 le_rfl le_rfl
    ⟨0, by decide⟩ ⟨2, by decide⟩)
  norm_num
  have h1 : 0 < (1 - p) ^ 2 := pow_pos (sub_pos.mpr hp1) 2
  have h2 : 0 < 1 - (1 - p) ^ 2 := by nlinarith
  nlinarith

/-- **Disproof 2 of literal Lemma 6.1 (`lemma:stop-tensoring`, `main.tex:941-952`)**: at
`i = K = 2`, `m = 2 (L = 4)`, `j = 1`, the literal formula claims upper bound `1 - p`, whereas
the exact tensored miss probability is `1 - p^2 > 1 - p`. -/
theorem counterexample_lemma_stop_tensoring_j_one :
    paperTensorBound
        (drpCollisionProb 4 (distDMax tensorCeSeries 2 (by decide) 1 le_rfl le_rfl
          ⟨0, by decide⟩ ⟨2, by decide⟩)) 2 2 2 1 <
      (tensorMeasure 2 4 1 1 2).real
        {s | tensorMissedUpTo tensorCeSeries (by decide) 4 1 s 2 1
          ⟨0, by decide⟩ ⟨2, by decide⟩} := by
  obtain ⟨hmiss, hp0, hp1⟩ := tensorCeSeries_miss_setup (i := 2) (j := 1)
    (by decide) (by decide) (by decide)
  rw [hmiss, paperTensorBound_top, tensorMissBound_top]
  set p := drpCollisionProb 4 (distDMax tensorCeSeries 2 (by decide) 1 le_rfl le_rfl
    ⟨0, by decide⟩ ⟨2, by decide⟩)
  norm_num
  nlinarith

/-- **Disproof 3 of literal Lemma 6.1 (`lemma:stop-tensoring`, `main.tex:941-952`)**: at
`i = 1 < K = 2`, `m = 2 (L = 4)`, `j = 1`, `⌊1/2⌋ = 0` makes `(1 - p^0)^1 = 0`, so the literal
formula evaluates to `0`, whereas the exact tensored miss probability is
`(1 - p)^2 * (1 + p - p^2) > 0`. -/
theorem counterexample_lemma_stop_tensoring_lt_K_zero :
    paperTensorBound
        (drpCollisionProb 4 (distDMax tensorCeSeries 2 (by decide) 1 le_rfl le_rfl
          ⟨0, by decide⟩ ⟨2, by decide⟩)) 2 2 1 1 = 0 ∧
    0 < (tensorMeasure 2 4 1 1 2).real
        {s | tensorMissedUpTo tensorCeSeries (by decide) 4 1 s 1 1
          ⟨0, by decide⟩ ⟨2, by decide⟩} := by
  obtain ⟨hmiss, hp0, hp1⟩ := tensorCeSeries_miss_setup (i := 1) (j := 1)
    (by decide) (by decide) (by decide)
  rw [hmiss]
  set p := drpCollisionProb 4 (distDMax tensorCeSeries 2 (by decide) 1 le_rfl le_rfl
    ⟨0, by decide⟩ ⟨2, by decide⟩)
  have hnot_even : ¬ Even (1 : ℕ) := by decide
  constructor
  · rw [paperTensorBound_of_ne _ (by decide)]
    norm_num
  · rw [tensorMissBound_of_ne_odd _ (by decide) hnot_even]
    norm_num
    have h1 : 0 < (1 - p) ^ 2 * (1 - p) := mul_pos (pow_pos (sub_pos.mpr hp1) 2) (sub_pos.mpr hp1)
    have h2 : 0 ≤ (1 - (1 - p) ^ 2) * (1 - p) ^ 2 :=
      mul_nonneg (by nlinarith) (sq_nonneg _)
    linarith

/-! ### Preservation of Lemmas 5.3 and 5.4 Under Tensoring (`main.tex:953`) -/

/-- Valid pairs seen with weight `≥ d` up to iteration `(i, j)` under tensoring. -/
noncomputable def tensorSeenUpTo {n D w KHalf m : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (d : ℕ) (ε : ℝ) (s : TensorSeeds w D KHalf m) (i j : ℕ) :
    Finset (SubseqPair n w) := by
  classical
  exact (validPairs n w ε).filter fun p => ¬ tensorMissedUpTo T hw r d s i j p.fst p.snd

/-- Membership characterization for `tensorSeenUpTo`. -/
theorem mem_tensorSeenUpTo_iff {n D w KHalf m : ℕ} {T : MultiTimeSeries n D} {hw : w ≤ n}
    {r : ℝ} {d : ℕ} {ε : ℝ} {s : TensorSeeds w D KHalf m} {i j : ℕ} {p : SubseqPair n w} :
    p ∈ tensorSeenUpTo T hw r d ε s i j ↔
      p ∈ validPairs n w ε ∧ ¬ tensorMissedUpTo T hw r d s i j p.fst p.snd := by
  classical
  simp [tensorSeenUpTo]

/-- Every pair in `tensorSeenUpTo` belongs to `validPairs`. -/
theorem tensorSeenUpTo_subset_validPairs {n D w KHalf m : ℕ} (T : MultiTimeSeries n D)
    (hw : w ≤ n) (r : ℝ) (d : ℕ) (ε : ℝ) (s : TensorSeeds w D KHalf m) (i j : ℕ) :
    tensorSeenUpTo T hw r d ε s i j ⊆ validPairs n w ε :=
  fun _ hp => (mem_tensorSeenUpTo_iff.mp hp).1

/-- Monotonicity of `tensorSeenUpTo` along `IterLE`. -/
theorem tensorSeenUpTo_mono {n D w KHalf m : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (d : ℕ) (ε : ℝ) (s : TensorSeeds w D KHalf m) {i₁ j₁ i₂ j₂ : ℕ}
    (hle : IterLE i₁ j₁ i₂ j₂) :
    tensorSeenUpTo T hw r d ε s i₁ j₁ ⊆ tensorSeenUpTo T hw r d ε s i₂ j₂ := by
  intro p hp
  rw [mem_tensorSeenUpTo_iff] at hp ⊢
  exact ⟨hp.1, fun hmiss => hp.2 (tensorMissedUpTo_mono_iter hle hmiss)⟩

/-- Stopping condition at iteration `(i, j)` under tensoring using `tensorMissBound`. -/
def tensorStopsAt {n D w KHalf m : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n) (r : ℝ)
    (d : ℕ) (ε : ℝ) (score stopProb : SubseqPair n w → ℝ) (k : ℕ) (δ : ℝ)
    (s : TensorSeeds w D KHalf m) (i j : ℕ) : Prop :=
  ∃ hne : (topKSet score (tensorSeenUpTo T hw r d ε s i j) k).Nonempty,
    (topKSet score (tensorSeenUpTo T hw r d ε s i j) k).card = k ∧
    tensorMissBound (stopProb (topKMax score (tensorSeenUpTo T hw r d ε s i j) k hne))
      (2 * KHalf) m i j ≤ δ

/-- Recursive execution of Algorithm 1 under tensoring along `iterSchedule (2 * KHalf) (m * m)`. -/
noncomputable def momentiRunTensorAux {n D w KHalf m : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (d : ℕ) (ε : ℝ) (score stopProb : SubseqPair n w → ℝ) (k : ℕ) (δ : ℝ)
    (s : TensorSeeds w D KHalf m) : List (ℕ × ℕ) → Finset (SubseqPair n w)
  | [] => topKSet score (validPairs n w ε) k
  | (i, j) :: rest => by
      classical
      exact if tensorStopsAt T hw r d ε score stopProb k δ s i j then
        topKSet score (tensorSeenUpTo T hw r d ε s i j) k
      else momentiRunTensorAux T hw r d ε score stopProb k δ s rest

/-- Executable output of Algorithm 1 under tensoring with `tensorMissBound`. -/
noncomputable def momentiRunTensor {n D w KHalf m : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (d : ℕ) (ε : ℝ) (score stopProb : SubseqPair n w → ℝ) (k : ℕ) (δ : ℝ)
    (s : TensorSeeds w D KHalf m) : Finset (SubseqPair n w) :=
  momentiRunTensorAux T hw r d ε score stopProb k δ s (iterSchedule (2 * KHalf) (m * m))

/-- Repaired all-`d` Algorithm 1 under tensoring (ranks by `dist_d`, evaluates `tensorMissBound`
at `P(dist_d)^d`). -/
noncomputable def momentiRunTensorRepaired {n D w KHalf m : ℕ} (T : MultiTimeSeries n D)
    (hw : w ≤ n) (r : ℝ) (d : ℕ) (hd : d ≤ D) (ε : ℝ) (k : ℕ) (δ : ℝ)
    (s : TensorSeeds w D KHalf m) : Finset (SubseqPair n w) :=
  momentiRunTensor T hw r d ε
    (fun p => distD T w hw d hd p.fst p.snd)
    (fun p => drpCollisionProb r (distD T w hw d hd p.fst p.snd) ^ d) k δ s

private theorem momentiRunTensorAux_cases {n D w KHalf m : ℕ} (T : MultiTimeSeries n D)
    (hw : w ≤ n) (r : ℝ) (d : ℕ) (ε : ℝ) (score stopProb : SubseqPair n w → ℝ) (k : ℕ) (δ : ℝ)
    (s : TensorSeeds w D KHalf m) (sched : List (ℕ × ℕ)) :
    (∃ i j, (i, j) ∈ sched ∧ tensorStopsAt T hw r d ε score stopProb k δ s i j ∧
      momentiRunTensorAux T hw r d ε score stopProb k δ s sched =
        topKSet score (tensorSeenUpTo T hw r d ε s i j) k) ∨
    momentiRunTensorAux T hw r d ε score stopProb k δ s sched =
      topKSet score (validPairs n w ε) k := by
  induction sched with
  | nil => exact Or.inr rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, j⟩
    classical
    by_cases hst : tensorStopsAt T hw r d ε score stopProb k δ s i j
    · left
      exact ⟨i, j, List.mem_cons_self .., hst, by simp [momentiRunTensorAux, hst]⟩
    · simp only [momentiRunTensorAux, hst, ↓reduceIte]
      rcases ih with ⟨i', j', hmem, hst', heq⟩ | heq
      · exact Or.inl ⟨i', j', List.mem_cons_of_mem _ hmem, hst', heq⟩
      · exact Or.inr heq

private theorem measurableSet_tensorSeenUpTo_eq {n D w KHalf m : ℕ} (T : MultiTimeSeries n D)
    (hw : w ≤ n) (r : ℝ) (d : ℕ) (ε : ℝ) {i j : ℕ} (hi1 : 1 ≤ i) (hiK : i ≤ 2 * KHalf)
    (S : Finset (SubseqPair n w)) :
    MeasurableSet {s : TensorSeeds w D KHalf m | tensorSeenUpTo T hw r d ε s i j = S} := by
  classical
  by_cases hsub : S ⊆ validPairs n w ε
  · have hset : {s : TensorSeeds w D KHalf m | tensorSeenUpTo T hw r d ε s i j = S} =
        (⋂ p ∈ S, {s | tensorMissedUpTo T hw r d s i j p.fst p.snd}ᶜ) ∩
        (⋂ p ∈ validPairs n w ε \ S, {s | tensorMissedUpTo T hw r d s i j p.fst p.snd}) := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
        Finset.mem_sdiff, Finset.ext_iff, mem_tensorSeenUpTo_iff]
      constructor
      · intro h
        refine ⟨fun p hp => ((h p).mpr hp).2, fun p ⟨hpv, hpnot⟩ => ?_⟩
        by_contra hnot
        exact hpnot ((h p).mp ⟨hpv, hnot⟩)
      · rintro ⟨h1, h2⟩ p
        constructor
        · rintro ⟨hpv, hnot⟩
          by_contra hpS
          exact hnot (h2 p ⟨hpv, hpS⟩)
        · intro hpS
          exact ⟨hsub hpS, h1 p hpS⟩
    rw [hset]
    exact MeasurableSet.inter
      (Finset.measurableSet_biInter _ fun p _ =>
        (measurableSet_tensorMissedUpTo T hw r d hi1 hiK p.fst p.snd).compl)
      (Finset.measurableSet_biInter _ fun p _ =>
        measurableSet_tensorMissedUpTo T hw r d hi1 hiK p.fst p.snd)
  · have hemp : {s : TensorSeeds w D KHalf m | tensorSeenUpTo T hw r d ε s i j = S} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      apply hsub
      rw [← h]
      exact tensorSeenUpTo_subset_validPairs T hw r d ε s i j
    rw [hemp]
    exact MeasurableSet.empty

private theorem measurableSet_tensorStopsAt {n D w KHalf m : ℕ} (T : MultiTimeSeries n D)
    (hw : w ≤ n) (r : ℝ) (d : ℕ) (ε : ℝ) (score stopProb : SubseqPair n w → ℝ) (k : ℕ) (δ : ℝ)
    {i j : ℕ} (hi1 : 1 ≤ i) (hiK : i ≤ 2 * KHalf) :
    MeasurableSet {s : TensorSeeds w D KHalf m |
      tensorStopsAt T hw r d ε score stopProb k δ s i j} := by
  classical
  set good : Finset (Finset (SubseqPair n w)) :=
    (validPairs n w ε).powerset.filter fun S =>
      ∃ hne : (topKSet score S k).Nonempty, (topKSet score S k).card = k ∧
        tensorMissBound (stopProb (topKMax score S k hne)) (2 * KHalf) m i j ≤ δ
  have hset : {s : TensorSeeds w D KHalf m |
      tensorStopsAt T hw r d ε score stopProb k δ s i j} =
      ⋃ S ∈ good, {s | tensorSeenUpTo T hw r d ε s i j = S} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, good, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro hst
      exact ⟨tensorSeenUpTo T hw r d ε s i j,
        ⟨tensorSeenUpTo_subset_validPairs T hw r d ε s i j, hst⟩, rfl⟩
    · rintro ⟨S, ⟨_, hst⟩, rfl⟩
      exact hst
  rw [hset]
  exact Finset.measurableSet_biUnion _ fun S _ =>
    measurableSet_tensorSeenUpTo_eq T hw r d ε hi1 hiK S

private theorem measurableSet_mem_momentiRunTensorAux {n D w KHalf m : ℕ}
    (T : MultiTimeSeries n D) (hw : w ≤ n) (r : ℝ) (d : ℕ) (ε : ℝ)
    (score stopProb : SubseqPair n w → ℝ) (k : ℕ) (δ : ℝ) (q : SubseqPair n w)
    (sched : List (ℕ × ℕ)) (hsched : ∀ ij ∈ sched, 1 ≤ ij.1 ∧ ij.1 ≤ 2 * KHalf) :
    MeasurableSet {s : TensorSeeds w D KHalf m |
      q ∈ momentiRunTensorAux T hw r d ε score stopProb k δ s sched} := by
  induction sched with
  | nil =>
    classical
    by_cases hq : q ∈ topKSet score (validPairs n w ε) k
    · have huniv : {s : TensorSeeds w D KHalf m |
          q ∈ momentiRunTensorAux T hw r d ε score stopProb k δ s []} = Set.univ := by
        ext s; simp [momentiRunTensorAux, hq]
      rw [huniv]; exact MeasurableSet.univ
    · have hemp : {s : TensorSeeds w D KHalf m |
          q ∈ momentiRunTensorAux T hw r d ε score stopProb k δ s []} = ∅ := by
        ext s; simp [momentiRunTensorAux, hq]
      rw [hemp]; exact MeasurableSet.empty
  | cons hd tl ih =>
    rcases hd with ⟨i, j⟩
    have hi := hsched (i, j) (List.mem_cons_self ..)
    have htl := ih (fun ij hij => hsched ij (List.mem_cons_of_mem _ hij))
    have hst := measurableSet_tensorStopsAt (m := m) (j := j) T hw r d ε score stopProb k δ
      hi.1 hi.2
    have hseen : MeasurableSet {s : TensorSeeds w D KHalf m |
        q ∈ topKSet score (tensorSeenUpTo T hw r d ε s i j) k} := by
      classical
      have hset : {s : TensorSeeds w D KHalf m |
          q ∈ topKSet score (tensorSeenUpTo T hw r d ε s i j) k} =
          ⋃ S ∈ (validPairs n w ε).powerset.filter (fun S => q ∈ topKSet score S k),
            {s | tensorSeenUpTo T hw r d ε s i j = S} := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset]
        constructor
        · intro hq
          exact ⟨tensorSeenUpTo T hw r d ε s i j,
            ⟨tensorSeenUpTo_subset_validPairs T hw r d ε s i j, hq⟩, rfl⟩
        · rintro ⟨S, ⟨_, hq⟩, rfl⟩; exact hq
      rw [hset]
      exact Finset.measurableSet_biUnion _ fun S _ =>
        measurableSet_tensorSeenUpTo_eq T hw r d ε hi.1 hi.2 S
    have hsplit : {s : TensorSeeds w D KHalf m |
        q ∈ momentiRunTensorAux T hw r d ε score stopProb k δ s ((i, j) :: tl)} =
        ({s | tensorStopsAt T hw r d ε score stopProb k δ s i j} ∩
          {s | q ∈ topKSet score (tensorSeenUpTo T hw r d ε s i j) k}) ∪
        ({s | tensorStopsAt T hw r d ε score stopProb k δ s i j}ᶜ ∩
          {s | q ∈ momentiRunTensorAux T hw r d ε score stopProb k δ s tl}) := by
      ext s
      classical
      by_cases h : tensorStopsAt T hw r d ε score stopProb k δ s i j <;>
        simp [momentiRunTensorAux, h]
    rw [hsplit]
    exact (hst.inter hseen).union (hst.compl.inter htl)

/-- **Master correctness theorem for tensored MOMENTI (`main.tex:953`)**: using `tensorMissBound`
in Algorithm 1's stopping test preserves the `1 - δ` per-motif guarantee of Lemma 5.3. -/
theorem momentiRunTensor_mem_prob_ge {n D w KHalf m : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ D) (hm_pos : 1 ≤ m)
    (ε : ℝ) (score stopProb : SubseqPair n w → ℝ) {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hstop_nonneg : ∀ p ∈ validPairs n w ε, 0 ≤ stopProb p)
    (hstop_le_true : ∀ q ∈ topKSet score (validPairs n w ε) k,
      stopProb q ≤ drpCollisionProb r (distDMax T w hw d hd1 hd q.fst q.snd) ^ d)
    (hstop_anti : ∀ q ∈ topKSet score (validPairs n w ε) k, ∀ p ∈ validPairs n w ε,
      score q ≤ score p → stopProb p ≤ stopProb q)
    {q : SubseqPair n w} (hq : q ∈ topKSet score (validPairs n w ε) k) :
    1 - δ ≤ (tensorMeasure w r D KHalf m).real
      {s | q ∈ momentiRunTensor T hw r d ε score stopProb k δ s} := by
  have := isProbabilityMeasure_tensorMeasure w hr D KHalf m
  set μ := tensorMeasure w r D KHalf m
  have hmeas_out : MeasurableSet
      {s : TensorSeeds w D KHalf m | q ∈ momentiRunTensor T hw r d ε score stopProb k δ s} :=
    measurableSet_mem_momentiRunTensorAux T hw r d ε score stopProb k δ q _
      fun ij hij => (mem_iterSchedule_iff.mp hij).1
  have hcompl : μ.real {s | q ∈ momentiRunTensor T hw r d ε score stopProb k δ s} =
      1 - μ.real {s | q ∉ momentiRunTensor T hw r d ε score stopProb k δ s} := by
    have h := probReal_compl_eq_one_sub (μ := μ) hmeas_out
    have heq : {s : TensorSeeds w D KHalf m |
        q ∈ momentiRunTensor T hw r d ε score stopProb k δ s}ᶜ =
        {s | q ∉ momentiRunTensor T hw r d ε score stopProb k δ s} := rfl
    rw [heq] at h
    linarith
  rw [hcompl]
  suffices hfail : μ.real {s | q ∉ momentiRunTensor T hw r d ε score stopProb k δ s} ≤ δ by
    linarith
  set pm : ℝ := stopProb q
  have hq_valid : q ∈ validPairs n w ε := topKSet_subset _ _ _ hq
  have hpm0 : 0 ≤ pm := hstop_nonneg q hq_valid
  have hpm_le_true : pm ≤ drpCollisionProb r (distDMax T w hw d hd1 hd q.fst q.snd) ^ d :=
    hstop_le_true q hq
  have hpm1 : pm ≤ 1 := hpm_le_true.trans (pow_le_one₀ (p2StableProb_nonneg _ _)
    (p2StableProb_le_one hr (distDMax_nonneg T w hw d hd1 hd q.fst q.snd)))
  set goodIters : List (ℕ × ℕ) :=
    (iterSchedule (2 * KHalf) (m * m)).filter fun ij =>
      decide (tensorMissBound pm (2 * KHalf) m ij.1 ij.2 ≤ δ)
  by_cases hgood : goodIters = []
  · have hemp : {s : TensorSeeds w D KHalf m |
        q ∉ momentiRunTensor T hw r d ε score stopProb k δ s} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      rcases momentiRunTensorAux_cases T hw r d ε score stopProb k δ s
          (iterSchedule (2 * KHalf) (m * m)) with ⟨i, j, hmem, hst, heq⟩ | heq
      · rw [momentiRunTensor, heq]
        by_contra hnot
        have hsub_seen := tensorSeenUpTo_subset_validPairs T hw r d ε s i j
        have hq_not_seen : q ∉ tensorSeenUpTo T hw r d ε s i j := fun hs =>
          hnot (mem_topKSet_of_mem_subset score hsub_seen k hq hs)
        obtain ⟨hne, hfull, hcond⟩ := hst
        obtain ⟨p, hp_in, hqp⟩ := exists_mem_topKSet_pairLE_of_not_mem score
          hsub_seen k hq hq_not_seen hfull
        have hp_max := pairLE_topKMax score (tensorSeenUpTo T hw r d ε s i j) k hne hp_in
        have hq_max := pairLE_trans score hqp hp_max
        have hsc : score q ≤ score (topKMax score (tensorSeenUpTo T hw r d ε s i j) k hne) :=
          score_le_of_pairLE hq_max
        have hmax_valid : topKMax score (tensorSeenUpTo T hw r d ε s i j) k hne ∈
            validPairs n w ε :=
          hsub_seen (topKSet_subset _ _ _ (topKMax_mem ..))
        have hprob_le : stopProb (topKMax score (tensorSeenUpTo T hw r d ε s i j) k hne) ≤ pm :=
          hstop_anti q hq _ hmax_valid hsc
        have hij := mem_iterSchedule_iff.mp hmem
        have hbd_le : tensorMissBound pm (2 * KHalf) m i j ≤ δ :=
          (tensorMissBound_anti_prob (hstop_nonneg _ hmax_valid) hprob_le hpm1 hm_pos
            hij.2.2).trans hcond
        have hin : (i, j) ∈ goodIters :=
          List.mem_filter.mpr ⟨hmem, decide_eq_true hbd_le⟩
        rw [hgood] at hin
        exact List.not_mem_nil hin
      · rw [momentiRunTensor, heq]
        exact hq
    rw [hemp, measureReal_empty]
    exact hδ
  · set ij0 : ℕ × ℕ := goodIters.head hgood
    have hij0_mem : ij0 ∈ goodIters := List.head_mem hgood
    have hij0_sched : ij0 ∈ iterSchedule (2 * KHalf) (m * m) := (List.mem_filter.mp hij0_mem).1
    have hij0_cond : tensorMissBound pm (2 * KHalf) m ij0.1 ij0.2 ≤ δ :=
      of_decide_eq_true (List.mem_filter.mp hij0_mem).2
    have hij0_bounds := mem_iterSchedule_iff.mp hij0_sched
    have hsub : {s : TensorSeeds w D KHalf m |
        q ∉ momentiRunTensor T hw r d ε score stopProb k δ s} ⊆
        {s | tensorMissedUpTo T hw r d s ij0.1 ij0.2 q.fst q.snd} := by
      intro s hs
      simp only [Set.mem_ofPred_eq] at hs ⊢
      rcases momentiRunTensorAux_cases T hw r d ε score stopProb k δ s
          (iterSchedule (2 * KHalf) (m * m)) with ⟨i, j, hmem, hst, heq⟩ | heq
      · rw [momentiRunTensor, heq] at hs
        have hsub_seen := tensorSeenUpTo_subset_validPairs T hw r d ε s i j
        have hq_not_seen : q ∉ tensorSeenUpTo T hw r d ε s i j := fun hseen =>
          hs (mem_topKSet_of_mem_subset score hsub_seen k hq hseen)
        obtain ⟨hne, hfull, hcond⟩ := hst
        obtain ⟨p, hp_in, hqp⟩ := exists_mem_topKSet_pairLE_of_not_mem score
          hsub_seen k hq hq_not_seen hfull
        have hp_max := pairLE_topKMax score (tensorSeenUpTo T hw r d ε s i j) k hne hp_in
        have hsc : score q ≤ score (topKMax score (tensorSeenUpTo T hw r d ε s i j) k hne) :=
          score_le_of_pairLE (pairLE_trans score hqp hp_max)
        have hmax_valid : topKMax score (tensorSeenUpTo T hw r d ε s i j) k hne ∈
            validPairs n w ε :=
          hsub_seen (topKSet_subset _ _ _ (topKMax_mem ..))
        have hprob_le : stopProb (topKMax score (tensorSeenUpTo T hw r d ε s i j) k hne) ≤ pm :=
          hstop_anti q hq _ hmax_valid hsc
        have hij := mem_iterSchedule_iff.mp hmem
        have hbd_le : tensorMissBound pm (2 * KHalf) m i j ≤ δ :=
          (tensorMissBound_anti_prob (hstop_nonneg _ hmax_valid) hprob_le hpm1 hm_pos
            hij.2.2).trans hcond
        have hin : (i, j) ∈ goodIters :=
          List.mem_filter.mpr ⟨hmem, decide_eq_true hbd_le⟩
        have hpair_good : goodIters.Pairwise (fun x y => IterLE x.1 x.2 y.1 y.2) :=
          (pairwise_iterSchedule (2 * KHalf) (m * m)).filter _
        have hle_iter : IterLE ij0.1 ij0.2 i j := by
          cases hgood_eq : goodIters with
          | nil => exact absurd hgood_eq hgood
          | cons hd tl =>
            have hij0_eq : ij0 = hd := by simp [ij0, hgood_eq]
            rw [hij0_eq]
            rw [hgood_eq] at hin hpair_good
            rcases List.mem_cons.mp hin with rfl | htl
            · exact iterLE_refl _ _
            · exact (List.pairwise_cons.mp hpair_good).1 (i, j) htl
        have hmiss_ij : tensorMissedUpTo T hw r d s i j q.fst q.snd := by
          by_contra hnot
          exact hq_not_seen (mem_tensorSeenUpTo_iff.mpr ⟨hq_valid, hnot⟩)
        exact tensorMissedUpTo_mono_iter hle_iter hmiss_ij
      · rw [momentiRunTensor, heq] at hs
        exact absurd hq hs
    have hmono := measureReal_mono (μ := μ) hsub (measure_ne_top μ _)
    have hlem := lemma_stop_tensoring_repaired T hw hr hd1 hd hm_pos hij0_bounds.1.1
      hij0_bounds.1.2 hij0_bounds.2.2 q.fst q.snd
    have hanti := tensorMissBound_anti_prob hpm0 hpm_le_true
      (pow_le_one₀ (p2StableProb_nonneg _ _)
        (p2StableProb_le_one hr (distDMax_nonneg T w hw d hd1 hd q.fst q.snd)))
      hm_pos hij0_bounds.2.2 (K := 2 * KHalf) (i := ij0.1) (j := ij0.2)
    exact hmono.trans (hlem.trans (hanti.trans hij0_cond))

/-- **Master Lemma 5.4 under tensoring (`main.tex:953`)**: invoking tensored MOMENTI with failure
parameter `δ / k` returns the exact top-`k` motif set with probability at least `1 - δ`. -/
theorem momentiRunTensor_eq_prob_ge {n D w KHalf m : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ D) (hm_pos : 1 ≤ m)
    (ε : ℝ) (score stopProb : SubseqPair n w → ℝ) {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 ≤ δ)
    (hstop_nonneg : ∀ p ∈ validPairs n w ε, 0 ≤ stopProb p)
    (hstop_le_true : ∀ q ∈ topKSet score (validPairs n w ε) k,
      stopProb q ≤ drpCollisionProb r (distDMax T w hw d hd1 hd q.fst q.snd) ^ d)
    (hstop_anti : ∀ q ∈ topKSet score (validPairs n w ε) k, ∀ p ∈ validPairs n w ε,
      score q ≤ score p → stopProb p ≤ stopProb q) :
    1 - δ ≤ (tensorMeasure w r D KHalf m).real
      {s | momentiRunTensor T hw r d ε score stopProb k (δ / k) s =
        topKSet score (validPairs n w ε) k} := by
  have := isProbabilityMeasure_tensorMeasure w hr D KHalf m
  set μ := tensorMeasure w r D KHalf m
  set trueK := topKSet score (validPairs n w ε) k
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hmeas_eq : MeasurableSet
      {s : TensorSeeds w D KHalf m |
        momentiRunTensor T hw r d ε score stopProb k (δ / k) s = trueK} := by
    have hset : {s : TensorSeeds w D KHalf m |
        momentiRunTensor T hw r d ε score stopProb k (δ / k) s = trueK} =
        ⋂ q ∈ trueK, {s | q ∈ momentiRunTensor T hw r d ε score stopProb k (δ / k) s} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro heq q hq; rw [heq]; exact hq
      · intro hall
        have hcard : (momentiRunTensor T hw r d ε score stopProb k (δ / k) s).card ≤
            trueK.card := by
          rcases momentiRunTensorAux_cases T hw r d ε score stopProb k (δ / k) s
              (iterSchedule (2 * KHalf) (m * m)) with ⟨i, j, _, _, heq⟩ | heq
          · rw [momentiRunTensor, heq, topKSet_card, topKSet_card]
            exact min_le_min_left k
              (Finset.card_le_card (tensorSeenUpTo_subset_validPairs T hw r d ε s i j))
          · rw [momentiRunTensor, heq]
        exact (Finset.eq_of_subset_of_card_le (fun q hq => hall q hq) hcard).symm
    rw [hset]
    exact Finset.measurableSet_biInter _ fun q _ =>
      measurableSet_mem_momentiRunTensorAux T hw r d ε score stopProb k (δ / k) q _
        fun ij hij => (mem_iterSchedule_iff.mp hij).1
  have hcompl : μ.real {s | momentiRunTensor T hw r d ε score stopProb k (δ / k) s = trueK} =
      1 - μ.real {s | momentiRunTensor T hw r d ε score stopProb k (δ / k) s ≠ trueK} := by
    have h := probReal_compl_eq_one_sub (μ := μ) hmeas_eq
    have heq : {s : TensorSeeds w D KHalf m |
        momentiRunTensor T hw r d ε score stopProb k (δ / k) s = trueK}ᶜ =
        {s | momentiRunTensor T hw r d ε score stopProb k (δ / k) s ≠ trueK} := rfl
    rw [heq] at h
    linarith
  rw [hcompl]
  suffices hfail :
      μ.real {s | momentiRunTensor T hw r d ε score stopProb k (δ / k) s ≠ trueK} ≤ δ by
    linarith
  have hsub : {s : TensorSeeds w D KHalf m |
      momentiRunTensor T hw r d ε score stopProb k (δ / k) s ≠ trueK} ⊆
      ⋃ q ∈ trueK, {s | q ∉ momentiRunTensor T hw r d ε score stopProb k (δ / k) s} := by
    intro s hs
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hs ⊢
    by_contra hnone
    push Not at hnone
    have hcard : (momentiRunTensor T hw r d ε score stopProb k (δ / k) s).card ≤ trueK.card := by
      rcases momentiRunTensorAux_cases T hw r d ε score stopProb k (δ / k) s
          (iterSchedule (2 * KHalf) (m * m)) with ⟨i, j, _, _, heq⟩ | heq
      · rw [momentiRunTensor, heq, topKSet_card, topKSet_card]
        exact min_le_min_left k
          (Finset.card_le_card (tensorSeenUpTo_subset_validPairs T hw r d ε s i j))
      · rw [momentiRunTensor, heq]
    exact hs (Finset.eq_of_subset_of_card_le (fun q hq => hnone q hq) hcard).symm
  have hper : ∀ q ∈ trueK,
      μ.real {s | q ∉ momentiRunTensor T hw r d ε score stopProb k (δ / k) s} ≤ δ / k := by
    intro q hq
    have hge := momentiRunTensor_mem_prob_ge (KHalf := KHalf) (m := m) T hw hr hd1 hd hm_pos ε
      score stopProb (div_nonneg hδ hk_pos.le) hstop_nonneg hstop_le_true hstop_anti hq
    have hmeas : MeasurableSet {s : TensorSeeds w D KHalf m |
        q ∈ momentiRunTensor T hw r d ε score stopProb k (δ / k) s} :=
      measurableSet_mem_momentiRunTensorAux (KHalf := KHalf) (m := m) T hw r d ε score
        stopProb k (δ / k) q (iterSchedule (2 * KHalf) (m * m))
        fun ij hij => (mem_iterSchedule_iff.mp hij).1
    have hc : {s : TensorSeeds w D KHalf m |
        q ∉ momentiRunTensor T hw r d ε score stopProb k (δ / k) s} =
        {s | q ∈ momentiRunTensor T hw r d ε score stopProb k (δ / k) s}ᶜ := rfl
    rw [hc, probReal_compl_eq_one_sub hmeas]
    linarith
  calc μ.real {s | momentiRunTensor T hw r d ε score stopProb k (δ / k) s ≠ trueK}
      ≤ μ.real (⋃ q ∈ trueK, {s | q ∉ momentiRunTensor T hw r d ε score stopProb k (δ / k) s}) :=
        measureReal_mono (μ := μ) hsub (measure_ne_top μ _)
    _ ≤ ∑ q ∈ trueK, μ.real {s | q ∉ momentiRunTensor T hw r d ε score stopProb k (δ / k) s} :=
        measureReal_biUnion_finset_le trueK _
    _ ≤ ∑ _q ∈ trueK, (δ / k) := Finset.sum_le_sum hper
    _ = trueK.card * (δ / k) := by simp
    _ ≤ k * (δ / k) := by
        have hle : (trueK.card : ℝ) ≤ k := by
          exact_mod_cast (by rw [topKSet_card]; exact min_le_left _ _ : trueK.card ≤ k)
        exact mul_le_mul_of_nonneg_right hle (div_nonneg hδ hk_pos.le)
    _ = δ := mul_div_cancel₀ δ hk_pos.ne'

/-- **Preservation of Lemma 5.3 under tensoring (`main.tex:953`)**, repaired for all `1 ≤ d ≤ D`.
-/
theorem lemma_topk_tensor_repaired {n D w KHalf m : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ D) (hm_pos : 1 ≤ m)
    (ε : ℝ) {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {q : SubseqPair n w}
    (hq : q ∈ topKSet (fun p => distD T w hw d hd p.fst p.snd) (validPairs n w ε) k) :
    1 - δ ≤ (tensorMeasure w r D KHalf m).real
      {s | q ∈ momentiRunTensorRepaired T hw r d hd ε k δ s} :=
  momentiRunTensor_mem_prob_ge T hw hr hd1 hd hm_pos ε
    (fun p => distD T w hw d hd p.fst p.snd)
    (fun p => drpCollisionProb r (distD T w hw d hd p.fst p.snd) ^ d) hδ
    (fun _ _ => pow_nonneg (p2StableProb_nonneg _ _) d)
    (fun p _ => pow_le_pow_left₀ (p2StableProb_nonneg _ _)
      (p2StableProb_anti hr (distDMax_nonneg T w hw d hd1 hd p.fst p.snd)
        (distDMax_le_distD T w hw d hd1 hd p.fst p.snd)) d)
    (fun q' _ _ _ hle => pow_le_pow_left₀ (p2StableProb_nonneg _ _)
      (p2StableProb_anti hr (distD_nonneg T w hw d hd q'.fst q'.snd) hle) d) hq

/-- **Preservation of Lemma 5.4 under tensoring (`main.tex:953`)**, repaired for all `1 ≤ d ≤ D`.
-/
theorem lemma_topkdip_tensor_repaired {n D w KHalf m : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ D) (hm_pos : 1 ≤ m)
    (ε : ℝ) {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - δ ≤ (tensorMeasure w r D KHalf m).real
      {s | momentiRunTensorRepaired T hw r d hd ε k (δ / k) s =
        topKSet (fun p => distD T w hw d hd p.fst p.snd) (validPairs n w ε) k} :=
  momentiRunTensor_eq_prob_ge T hw hr hd1 hd hm_pos ε
    (fun p => distD T w hw d hd p.fst p.snd)
    (fun p => drpCollisionProb r (distD T w hw d hd p.fst p.snd) ^ d) hk hδ
    (fun _ _ => pow_nonneg (p2StableProb_nonneg _ _) d)
    (fun p _ => pow_le_pow_left₀ (p2StableProb_nonneg _ _)
      (p2StableProb_anti hr (distDMax_nonneg T w hw d hd1 hd p.fst p.snd)
        (distDMax_le_distD T w hw d hd1 hd p.fst p.snd)) d)
    (fun q' _ _ _ hle => pow_le_pow_left₀ (p2StableProb_nonneg _ _)
      (p2StableProb_anti hr (distD_nonneg T w hw d hd q'.fst q'.snd) hle) d)

/-- **Literal `d = 1` specialization under tensoring**: for `d = 1` (any `D ≥ 1`),
`dist_1^max = dist_1` so `momentiRunTensorRepaired` coincides with using `dist_1^max` in
`tensorMissBound`. -/
theorem lemma_topk_tensor_literal_dim_one {n D w KHalf m : ℕ} (T : MultiTimeSeries n D)
    (hw : w ≤ n) {r : ℝ} (hr : 0 < r) (hD : 1 ≤ D) (hm_pos : 1 ≤ m)
    (ε : ℝ) {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {q : SubseqPair n w}
    (hq : q ∈ topKSet (fun p => distD T w hw 1 hD p.fst p.snd) (validPairs n w ε) k) :
    1 - δ ≤ (tensorMeasure w r D KHalf m).real
      {s | q ∈ momentiRunTensor T hw r 1 ε
        (fun p => distD T w hw 1 hD p.fst p.snd)
        (fun p => drpCollisionProb r (distDMax T w hw 1 le_rfl hD p.fst p.snd) ^ 1) k δ s} := by
  have heq : (fun p : SubseqPair n w =>
      drpCollisionProb r (distDMax T w hw 1 le_rfl hD p.fst p.snd) ^ 1) =
      (fun p => drpCollisionProb r (distD T w hw 1 hD p.fst p.snd) ^ 1) := by
    ext p; rw [distDMax_eq_distD_of_one]
  rw [heq]
  exact lemma_topk_tensor_repaired T hw hr le_rfl hD hm_pos ε hδ hq

/-! ### Corollary 5.6.1 (Tensored Index Construction Time) and Tensored Space Complexity -/

/-- Arithmetic-query program computing all `D * 2 * m * KHalf = D * K * √L` sliding dot products
for the left and right tensored hash tables via `slidingDotProductsFFT` (`main.tex:956-958`). -/
noncomputable def buildTensoredHashIndexDotProducts {n D w KHalf m : ℕ} (T : MultiTimeSeries n D)
    (hw : w ≤ n) (aLeft aRight : Fin D → Fin m → Fin KHalf → Fin w → ℝ) :
    FreeM (ArithQuery ℂ)
      (List.Vector (List.Vector (List.Vector (Fin (n - w + 1) → ℂ) KHalf) m) D ×
       List.Vector (List.Vector (List.Vector (Fin (n - w + 1) → ℂ) KHalf) m) D) := do
  let leftRes ← buildHashIndexDotProducts T hw aLeft
  let rightRes ← buildHashIndexDotProducts T hw aRight
  return (leftRes, rightRes)

/-- **Correctness of `buildTensoredHashIndexDotProducts`**: both half-tables evaluate to the exact
sliding dot products under `ArithQuery.honest`. -/
theorem eval_buildTensoredHashIndexDotProducts {n D w KHalf m : ℕ} (hn : 2 ≤ n) (hw1 : 1 ≤ w)
    (hw : w ≤ n) (T : MultiTimeSeries n D) (aLeft aRight : Fin D → Fin m → Fin KHalf → Fin w → ℝ)
    (f : Fin D) (l : Fin m) (j : Fin KHalf) (u : Fin (n - w + 1)) :
    ((((((buildTensoredHashIndexDotProducts T hw aLeft aRight).eval ArithQuery.honest).1.get
        f).get l).get j u) = (slidingDotProduct (T f) hw (aLeft f l j) u : ℂ)) ∧
    ((((((buildTensoredHashIndexDotProducts T hw aLeft aRight).eval ArithQuery.honest).2.get
        f).get l).get j u) = (slidingDotProduct (T f) hw (aRight f l j) u : ℂ)) := by
  simp only [buildTensoredHashIndexDotProducts, FreeM.eval_bind, FreeM.eval_pure]
  exact ⟨eval_buildHashIndexDotProducts hn hw1 hw T aLeft f l j u,
    eval_buildHashIndexDotProducts hn hw1 hw T aRight f l j u⟩

/-- **Corollary 5.6.1** (`main.tex:956-958`): with tensoring (`K = 2 * KHalf`, `m = √L`), index
construction via FFT cyclic convolution takes at most
`84 * D * (2 * KHalf) * m * n * Nat.log 2 n` arithmetic queries (`O(D * K * √L * n log n)`). -/
theorem corollary_line3_tensoring_time {n D w KHalf m : ℕ} (hn : 2 ≤ n)
    (T : MultiTimeSeries n D) (hw : w ≤ n) (aLeft aRight : Fin D → Fin m → Fin KHalf → Fin w → ℝ)
    (oracle : {ι : Type} → ArithQuery ℂ ι → ι) :
    (buildTensoredHashIndexDotProducts T hw aLeft aRight).countQueries oracle ≤
      84 * D * (2 * KHalf) * m * n * Nat.log 2 n := by
  simp only [buildTensoredHashIndexDotProducts, FreeM.countQueries_bind, FreeM.countQueries_pure,
    add_zero]
  have h1 := lemma_line3_hash_construction_time hn T hw aLeft oracle
  have h2 := lemma_line3_hash_construction_time hn T hw aRight oracle
  calc (buildHashIndexDotProducts T hw aLeft).countQueries oracle +
        (buildHashIndexDotProducts T hw aRight).countQueries oracle
      ≤ 84 * D * KHalf * m * n * Nat.log 2 n + 84 * D * KHalf * m * n * Nat.log 2 n :=
        Nat.add_le_add h1 h2
    _ = 84 * D * (2 * KHalf) * m * n * Nat.log 2 n := by ring

/-- Concrete tensored hash index storing left and right half-tables of size
`D × m × (n - w + 1) × KHalf` each (`main.tex:1242`). -/
@[ext]
structure TensoredHashIndex (n w D KHalf m : ℕ) where
  /-- Left half-table entries `H_l`. -/
  leftEntries : Fin D → Fin m → Fin (n - w + 1) → Fin KHalf → ℤ
  /-- Right half-table entries `H_r`. -/
  rightEntries : Fin D → Fin m → Fin (n - w + 1) → Fin KHalf → ℤ

/-- Populate `TensoredHashIndex` from `T` and `TensorSeeds`. -/
noncomputable def buildTensoredHashIndex {n D w KHalf m : ℕ} (T : MultiTimeSeries n D)
    (hw : w ≤ n) (r : ℝ) (s : TensorSeeds w D KHalf m) : TensoredHashIndex n w D KHalf m where
  leftEntries f l u j := drpHash w r (s.1 l f j) (zNormalize (subseq (T f) w hw u))
  rightEntries f l u j := drpHash w r (s.2 l f j) (zNormalize (subseq (T f) w hw u))

/-- Total number of stored integer hash entries across both half-tables. -/
def TensoredHashIndex.entryCount {n w D KHalf m : ℕ} (_ : TensoredHashIndex n w D KHalf m) : ℕ :=
  Fintype.card (Fin D × Fin m × Fin (n - w + 1) × Fin KHalf) +
    Fintype.card (Fin D × Fin m × Fin (n - w + 1) × Fin KHalf)

/-- Exact entry count of `TensoredHashIndex`: `(2 * KHalf) * m * D * (n - w + 1)`. -/
theorem TensoredHashIndex.entryCount_eq {n w D KHalf m : ℕ}
    (idx : TensoredHashIndex n w D KHalf m) :
    idx.entryCount = (2 * KHalf) * m * D * (n - w + 1) := by
  simp only [TensoredHashIndex.entryCount, Fintype.card_prod, Fintype.card_fin]
  ring

/-- **Tensored space complexity (`main.tex:1242`)**: for `1 ≤ w ≤ n`, the tensored index stores
at most `(2 * KHalf) * m * D * n` integer entries (`O(K * √L * D * n)`). -/
theorem TensoredHashIndex.entryCount_le {n w D KHalf m : ℕ} (hw1 : 1 ≤ w) (hw : w ≤ n)
    (idx : TensoredHashIndex n w D KHalf m) :
    idx.entryCount ≤ (2 * KHalf) * m * D * n := by
  rw [TensoredHashIndex.entryCount_eq]
  exact Nat.mul_le_mul_left ((2 * KHalf) * m * D) (by omega)

/-! ### Non-Vacuity Witness -/

/-- Unconditional intended-domain non-vacuity witness for Section 6.1: on `pabCeTimeSeries`
(`n = 4, w = 2, D = 2, d = 2, KHalf = 2 (K = 4), m = 2 (L = 4), r = 4, δ = 1/10`), repaired
tensored MOMENTI satisfies the `1 - δ` top-1 guarantee, Corollary 5.6.1 query bound, and tensored
space bound simultaneously. -/
theorem nonvacuity_tensoring (aL aR : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (s : TensorSeeds 2 2 2 2) :
    1 - (1 / 10 : ℝ) ≤ (tensorMeasure 2 4 2 2 2).real
      {st | momentiRunTensorRepaired pabCeTimeSeries (by decide) 4 2 le_rfl 1 1 ((1 / 10 : ℝ) / 1)
        st = topKSet (fun p => distD pabCeTimeSeries 2 (by decide) 2 le_rfl p.fst p.snd)
          (validPairs 4 2 1) 1} ∧
    (buildTensoredHashIndexDotProducts pabCeTimeSeries (by decide) aL aR).countQueries
        ArithQuery.honest ≤ 84 * 2 * (2 * 2) * 2 * 4 * Nat.log 2 4 ∧
    (buildTensoredHashIndex pabCeTimeSeries (by decide) 4 s).entryCount ≤ (2 * 2) * 2 * 2 * 4 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using lemma_topkdip_tensor_repaired (w := 2) (KHalf := 2) (m := 2) (r := 4) (d := 2)
      (k := 1) (δ := 1 / 10) pabCeTimeSeries (by decide) (by norm_num) (by decide) le_rfl
      (by decide) 1 (by decide) (by norm_num)
  · exact corollary_line3_tensoring_time (by decide) pabCeTimeSeries (by decide) aL aR
      ArithQuery.honest
  · exact TensoredHashIndex.entryCount_le (by decide) (by decide) _

end Papers.arxiv_2502_14446
