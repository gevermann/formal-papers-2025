module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jin-Duk Park, Jaemin Yoo, and Won-Yong Shin, "Criteria-Aware Graph Filtering: Extremely Fast Yet
Accurate Multi-Criteria Recommendation", arXiv:2502.09046 (v1), https://arxiv.org/abs/2502.09046v1,
published in WWW '25 (DOI 10.1145/3696410.3714799). Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Card

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Positivity

/-!
# Top-K Multi-Criteria Recommendation and Ranking Metrics

This module formalizes the top-$K$ recommendation problem and ranking evaluation metrics from
Sections 2.1 and 4.1 of Jin-Duk Park, Jaemin Yoo, and Won-Yong Shin, *"Criteria-Aware Graph
Filtering: Extremely Fast Yet Accurate Multi-Criteria Recommendation"* (`arXiv:2502.09046v1`):

1. **Top-$K$ recommendation** (Section 2.1, Definition 1):
   `Papers.arxiv_2502_09046.IsTopKRecommendation`,
   `Papers.arxiv_2502_09046.exists_isTopKRecommendation`,
   `Papers.arxiv_2502_09046.topKRecommendation`, and its cardinality and score-optimality
   properties.
2. **Evaluation metrics** (Section 4.1):
   `Papers.arxiv_2502_09046.recallAtK`, `Papers.arxiv_2502_09046.rankDiscount`,
   `Papers.arxiv_2502_09046.dcgAtK`, `Papers.arxiv_2502_09046.idcgAtK`,
   `Papers.arxiv_2502_09046.ndcgAtK`, and `[0, 1]` bounds.

## Source correspondence

- Section 2.1 (Definition 1, Top-$K$ MC recommendation): `IsTopKRecommendation`,
  `exists_isTopKRecommendation`, `topKRecommendation`.
- Section 4.1 (`Recall@K`, `NDCG@K`): `recallAtK`, `rankDiscount`, `dcgAtK`, `idcgAtK`, `ndcgAtK`,
  `dcgAtK_le_idcgAtK`, `ndcgAtK_le_one`.

## Formalization Notes

None in the sections formalized by this module.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2502_09046

noncomputable section

private lemma exists_top_subset_card {I : Type*} (cand : Finset I) (score : I → ℝ) :
    ∀ m ≤ cand.card, ∃ rec ⊆ cand, rec.card = m ∧
      ∀ i ∈ rec, ∀ j ∈ cand, j ∉ rec → score j ≤ score i := by
  classical
  intro m hm
  induction m with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl, fun _ h ↦ by simp at h⟩
  | succ m ih =>
    obtain ⟨acc, hsub, hcard, hdom⟩ := ih (Nat.le_of_succ_le hm)
    have hrem : (cand \ acc).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub]
      omega
    obtain ⟨x, hxmem, hxmax⟩ := Finset.exists_max_image (cand \ acc) score hrem
    have hxcand : x ∈ cand := (Finset.mem_sdiff.mp hxmem).1
    have hxacc : x ∉ acc := (Finset.mem_sdiff.mp hxmem).2
    refine ⟨insert x acc, Finset.insert_subset_iff.mpr ⟨hxcand, hsub⟩, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hxacc, hcard]
    · intro i hi j hj hjn
      have hjcand : j ∈ cand \ acc :=
        Finset.mem_sdiff.mpr ⟨hj, fun hja ↦ hjn (Finset.mem_insert_of_mem hja)⟩
      rcases Finset.mem_insert.mp hi with rfl | hiacc
      · exact hxmax j hjcand
      · exact (hxmax j hjcand).trans (hdom i hiacc x hxcand hxacc)

private lemma sum_antitone_le_sum_range {s : Finset ℕ} {f : ℕ → ℝ} (hf : Antitone f) :
    ∑ r ∈ s, f r ≤ ∑ r ∈ Finset.range s.card, f r := by
  let e : Fin s.card ↪o ℕ := s.orderEmbOfFin rfl
  have hidx : ∀ k : Fin s.card, (k : ℕ) ≤ e k := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hm : m < s.card := Nat.lt_of_succ_lt hk
      have hlt : e ⟨m, hm⟩ < e ⟨m + 1, hk⟩ :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      have ih' := ih hm
      dsimp at hlt ih' ⊢
      omega
  have hs : ∑ r ∈ s, f r = ∑ k : Fin s.card, f (e k) := by
    conv_lhs => rw [← Finset.image_orderEmbOfFin_univ s rfl]
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact e.injective hab
  have hr : ∑ r ∈ Finset.range s.card, f r = ∑ k : Fin s.card, f k := by
    rw [← Fin.sum_univ_eq_sum_range]
  rw [hs, hr]
  exact Finset.sum_le_sum fun k _ ↦ hf (hidx k)

section TopKRecommendation

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A candidate subset `rec` is a top-`K` recommendation among non-interacted items
`Finset.univ \ interacted` with respect to `score : I → ℝ` if `rec ⊆ Finset.univ \ interacted`,
`rec.card = min K (Finset.univ \ interacted).card`, and every selected item has score at least
every non-selected candidate item. -/
def IsTopKRecommendation (interacted : Finset I) (score : I → ℝ) (K : ℕ)
    (rec : Finset I) : Prop :=
  rec ⊆ Finset.univ \ interacted ∧
    rec.card = min K (Finset.univ \ interacted).card ∧
    ∀ i ∈ rec, ∀ j ∈ Finset.univ \ interacted, j ∉ rec → score j ≤ score i

/-- Definitional expansion of `IsTopKRecommendation`. -/
theorem isTopKRecommendation_def (interacted : Finset I) (score : I → ℝ) (K : ℕ)
    (rec : Finset I) :
    IsTopKRecommendation interacted score K rec ↔
      rec ⊆ Finset.univ \ interacted ∧
        rec.card = min K (Finset.univ \ interacted).card ∧
        ∀ i ∈ rec, ∀ j ∈ Finset.univ \ interacted, j ∉ rec → score j ≤ score i :=
  Iff.rfl

/-- Characterization of `IsTopKRecommendation`. -/
@[simp, grind =]
theorem isTopKRecommendation_iff (interacted : Finset I) (score : I → ℝ) (K : ℕ)
    (rec : Finset I) :
    IsTopKRecommendation interacted score K rec ↔
      rec ⊆ Finset.univ \ interacted ∧
        rec.card = min K (Finset.univ \ interacted).card ∧
        ∀ i ∈ rec, ∀ j ∈ Finset.univ \ interacted, j ∉ rec → score j ≤ score i :=
  Iff.rfl

/-- For every interacted set, score vector, and cutoff `K`, a top-`K` recommendation exists. -/
theorem exists_isTopKRecommendation (interacted : Finset I) (score : I → ℝ) (K : ℕ) :
    ∃ rec : Finset I, IsTopKRecommendation interacted score K rec :=
  exists_top_subset_card (Finset.univ \ interacted) score (min K (Finset.univ \ interacted).card)
    (min_le_right _ _)

/-- A canonical top-`K` recommendation selector over `Finset.univ \ interacted`. -/
noncomputable def topKRecommendation (interacted : Finset I) (score : I → ℝ) (K : ℕ) :
    Finset I :=
  Classical.choose (exists_isTopKRecommendation interacted score K)

/-- Definitional specification of `topKRecommendation`. -/
theorem topKRecommendation_spec (interacted : Finset I) (score : I → ℝ) (K : ℕ) :
    IsTopKRecommendation interacted score K (topKRecommendation interacted score K) :=
  Classical.choose_spec (exists_isTopKRecommendation interacted score K)

/-- `topKRecommendation` is contained in the non-interacted item set. -/
theorem topKRecommendation_subset (interacted : Finset I) (score : I → ℝ) (K : ℕ) :
    topKRecommendation interacted score K ⊆ Finset.univ \ interacted :=
  (topKRecommendation_spec interacted score K).1

/-- `topKRecommendation` has cardinality `min K (Finset.univ \ interacted).card`. -/
theorem topKRecommendation_card (interacted : Finset I) (score : I → ℝ) (K : ℕ) :
    (topKRecommendation interacted score K).card = min K (Finset.univ \ interacted).card :=
  (topKRecommendation_spec interacted score K).2.1

/-- Every recommended item has score at least that of any unrecommended candidate item. -/
theorem score_le_of_mem_topKRecommendation (interacted : Finset I) (score : I → ℝ) (K : ℕ)
    {i j : I} (hi : i ∈ topKRecommendation interacted score K)
    (hj : j ∈ Finset.univ \ interacted) (hjnot : j ∉ topKRecommendation interacted score K) :
    score j ≤ score i :=
  (topKRecommendation_spec interacted score K).2.2 i hi j hj hjnot

end TopKRecommendation

section RankingMetrics

/-- Binary-relevance rank discount weight `1 / log₂(r + 2)` at `0`-based position `r`. -/
noncomputable def rankDiscount (r : ℕ) : ℝ :=
  1 / Real.logb 2 ((r : ℝ) + 2)

/-- Positivity of `rankDiscount`. -/
theorem rankDiscount_pos (r : ℕ) : 0 < rankDiscount r := by
  have hlt : (1 : ℝ) < (r : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  exact one_div_pos.mpr (Real.logb_pos (by norm_num) hlt)

/-- Nonincreasing property of `rankDiscount`. -/
theorem rankDiscount_antitone : Antitone rankDiscount := by
  intro a b hab
  have ha1 : (1 : ℝ) < (a : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) a]
  have ha_pos : 0 < Real.logb 2 ((a : ℝ) + 2) := Real.logb_pos (by norm_num) ha1
  have hle : (a : ℝ) + 2 ≤ (b : ℝ) + 2 := by gcongr
  have hlog : Real.logb 2 ((a : ℝ) + 2) ≤ Real.logb 2 ((b : ℝ) + 2) := by
    rw [Real.logb_le_logb (by norm_num) (by linarith) (by linarith)]
    exact hle
  exact one_div_le_one_div_of_le ha_pos hlog

/-- Ideal `IDCG@K` for a positive test set `pos`. -/
noncomputable def idcgAtK {I : Type*} (pos : Finset I) (K : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (min K pos.card), rankDiscount r

/-- Definitional expansion of `idcgAtK`. -/
theorem idcgAtK_def {I : Type*} (pos : Finset I) (K : ℕ) :
    idcgAtK pos K = ∑ r ∈ Finset.range (min K pos.card), rankDiscount r :=
  rfl

/-- Nonnegativity of `idcgAtK`. -/
theorem idcgAtK_nonneg {I : Type*} (pos : Finset I) (K : ℕ) : 0 ≤ idcgAtK pos K := by
  rw [idcgAtK_def]
  exact Finset.sum_nonneg fun r _ ↦ (rankDiscount_pos r).le

/-- Strict positivity of `idcgAtK` whenever `0 < K` and `pos.Nonempty`. -/
theorem idcgAtK_pos {I : Type*} {pos : Finset I} (hpos : pos.Nonempty) {K : ℕ} (hK : 0 < K) :
    0 < idcgAtK pos K := by
  rw [idcgAtK_def]
  have hmin : 0 < min K pos.card := lt_min hK (Finset.card_pos.mpr hpos)
  exact Finset.sum_pos (fun r _ ↦ rankDiscount_pos r) ⟨0, Finset.mem_range.mpr hmin⟩

variable {I : Type*} [DecidableEq I]

/-- `Recall@K` for an ordered recommendation list `rec` and ground-truth positive test set `pos`,
guarded by `pos.Nonempty` (returning `0` when `pos` is empty). -/
noncomputable def recallAtK (rec : List I) (pos : Finset I) (K : ℕ) : ℝ :=
  if pos.Nonempty then (((rec.take K).toFinset ∩ pos).card : ℝ) / (pos.card : ℝ) else 0

/-- Definitional expansion of `recallAtK`. -/
theorem recallAtK_def (rec : List I) (pos : Finset I) (K : ℕ) :
    recallAtK rec pos K =
      if pos.Nonempty then (((rec.take K).toFinset ∩ pos).card : ℝ) / (pos.card : ℝ) else 0 :=
  rfl

/-- Unfolding `recallAtK` on a nonempty positive test set. -/
theorem recallAtK_eq_of_nonempty (rec : List I) {pos : Finset I} (hpos : pos.Nonempty) (K : ℕ) :
    recallAtK rec pos K = (((rec.take K).toFinset ∩ pos).card : ℝ) / (pos.card : ℝ) := by
  simp [recallAtK_def, hpos]

/-- Nonnegativity of `recallAtK`. -/
theorem recallAtK_nonneg (rec : List I) (pos : Finset I) (K : ℕ) :
    0 ≤ recallAtK rec pos K := by
  rw [recallAtK_def]
  split_ifs <;> positivity

/-- `recallAtK` is always at most `1`. -/
theorem recallAtK_le_one (rec : List I) (pos : Finset I) (K : ℕ) :
    recallAtK rec pos K ≤ 1 := by
  rw [recallAtK_def]
  split_ifs with hpos
  · have hpos_card : (0 : ℝ) < (pos.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hpos)
    rw [div_le_one hpos_card]
    exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
  · exact zero_le_one

/-- Binary `DCG@K` of an ordered recommendation list `rec` against positive set `pos`. -/
noncomputable def dcgAtK (rec : List I) (pos : Finset I) (K : ℕ) : ℝ :=
  ∑ p ∈ ((rec.take K).zipIdx.toFinset), if p.1 ∈ pos then rankDiscount p.2 else 0

/-- Definitional expansion of `dcgAtK`. -/
theorem dcgAtK_def (rec : List I) (pos : Finset I) (K : ℕ) :
    dcgAtK rec pos K =
      ∑ p ∈ ((rec.take K).zipIdx.toFinset), if p.1 ∈ pos then rankDiscount p.2 else 0 :=
  rfl

/-- Nonnegativity of `dcgAtK`. -/
theorem dcgAtK_nonneg (rec : List I) (pos : Finset I) (K : ℕ) : 0 ≤ dcgAtK rec pos K := by
  rw [dcgAtK_def]
  exact Finset.sum_nonneg fun p _ ↦ by
    split_ifs
    · exact (rankDiscount_pos p.2).le
    · exact le_rfl

/-- For any duplicate-free recommendation list `rec`, `dcgAtK rec pos K ≤ idcgAtK pos K`. -/
theorem dcgAtK_le_idcgAtK {rec : List I} (hnodup : rec.Nodup) (pos : Finset I) (K : ℕ) :
    dcgAtK rec pos K ≤ idcgAtK pos K := by
  rw [dcgAtK_def, idcgAtK_def]
  let hitPairs : Finset (I × ℕ) := ((rec.take K).zipIdx.toFinset).filter fun p ↦ p.1 ∈ pos
  have hsplit :
      (∑ p ∈ ((rec.take K).zipIdx.toFinset), if p.1 ∈ pos then rankDiscount p.2 else 0) =
        ∑ p ∈ hitPairs, rankDiscount p.2 := by
    rw [Finset.sum_filter]
  rw [hsplit]
  let idxSet : Finset ℕ := hitPairs.image Prod.snd
  have hinj : Set.InjOn Prod.snd (hitPairs : Set (I × ℕ)) := by
    rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    dsimp at heq
    subst heq
    have hmem₁ := List.mem_zipIdx (List.mem_toFinset.mp (Finset.mem_filter.mp hp₁).1)
    have hmem₂ := List.mem_zipIdx (List.mem_toFinset.mp (Finset.mem_filter.mp hp₂).1)
    simp only [Nat.sub_zero] at hmem₁ hmem₂
    ext <;> [exact hmem₁.2.2.trans hmem₂.2.2.symm; rfl]
  have himg_sum : ∑ p ∈ hitPairs, rankDiscount p.2 = ∑ r ∈ idxSet, rankDiscount r := by
    symm
    exact Finset.sum_image fun p₁ hp₁ p₂ hp₂ h ↦ hinj hp₁ hp₂ h
  have hcard_le : idxSet.card ≤ min K pos.card := by
    rw [Finset.card_image_of_injOn hinj]
    have hcard_take : hitPairs.card ≤ K := by
      have h1 : hitPairs.card ≤ ((rec.take K).zipIdx.toFinset).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : ((rec.take K).zipIdx.toFinset).card ≤ (rec.take K).zipIdx.length :=
        List.toFinset_card_le _
      have h3 : (rec.take K).zipIdx.length = (rec.take K).length := List.length_zipIdx
      exact h1.trans (h2.trans (h3.trans_le ((List.length_take).trans_le (min_le_left _ _))))
    have hinj_fst : Set.InjOn Prod.fst (hitPairs : Set (I × ℕ)) := by
      rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
      dsimp at heq
      subst heq
      have hmem₁ := List.mem_zipIdx (List.mem_toFinset.mp (Finset.mem_filter.mp hp₁).1)
      have hmem₂ := List.mem_zipIdx (List.mem_toFinset.mp (Finset.mem_filter.mp hp₂).1)
      simp only [Nat.sub_zero, Nat.zero_add] at hmem₁ hmem₂
      have hnodup_take : (rec.take K).Nodup := hnodup.take
      have hinj_get := List.nodup_iff_injective_getElem.mp hnodup_take
      have hget :
          (⟨b₁, hmem₁.2.1⟩ : Fin (rec.take K).length) = ⟨b₂, hmem₂.2.1⟩ :=
        hinj_get (hmem₁.2.2.symm.trans hmem₂.2.2)
      ext
      · rfl
      · exact congrArg Fin.val hget
    have hcard_pos : hitPairs.card ≤ pos.card := by
      have hsub_pos : hitPairs.image Prod.fst ⊆ pos := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hp).2
      rw [← Finset.card_image_of_injOn hinj_fst]
      exact Finset.card_le_card hsub_pos
    exact le_min hcard_take hcard_pos
  rw [himg_sum]
  calc
    ∑ r ∈ idxSet, rankDiscount r ≤ ∑ r ∈ Finset.range idxSet.card, rankDiscount r :=
      sum_antitone_le_sum_range rankDiscount_antitone
    _ ≤ ∑ r ∈ Finset.range (min K pos.card), rankDiscount r :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcard_le)
        fun r _ _ ↦ (rankDiscount_pos r).le

/-- Normalized Discounted Cumulative Gain `NDCG@K`, guarded by `0 < idcgAtK pos K`. -/
noncomputable def ndcgAtK (rec : List I) (pos : Finset I) (K : ℕ) : ℝ :=
  if 0 < idcgAtK pos K then dcgAtK rec pos K / idcgAtK pos K else 0

/-- Definitional expansion of `ndcgAtK`. -/
theorem ndcgAtK_def (rec : List I) (pos : Finset I) (K : ℕ) :
    ndcgAtK rec pos K =
      if 0 < idcgAtK pos K then dcgAtK rec pos K / idcgAtK pos K else 0 :=
  rfl

/-- Nonnegativity of `ndcgAtK`. -/
theorem ndcgAtK_nonneg (rec : List I) (pos : Finset I) (K : ℕ) : 0 ≤ ndcgAtK rec pos K := by
  rw [ndcgAtK_def]
  split_ifs with h
  · exact div_nonneg (dcgAtK_nonneg rec pos K) h.le
  · exact le_rfl

/-- For any duplicate-free recommendation list `rec`, `ndcgAtK rec pos K ≤ 1`. -/
theorem ndcgAtK_le_one {rec : List I} (hnodup : rec.Nodup) (pos : Finset I) (K : ℕ) :
    ndcgAtK rec pos K ≤ 1 := by
  rw [ndcgAtK_def]
  split_ifs with h
  · rw [div_le_one h]
    exact dcgAtK_le_idcgAtK hnodup pos K
  · exact zero_le_one

end RankingMetrics

end

end Papers.arxiv_2502_09046
