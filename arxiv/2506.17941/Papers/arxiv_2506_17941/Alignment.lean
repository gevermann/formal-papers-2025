module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huitao Yang, "Greedy Selection under
   Independent Increments: A Toy Model Analysis", arXiv:2506.17941,
   https://arxiv.org/abs/2506.17941. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2506_17941.Defs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Collision-Free Rank Bijections and Stagewise Alignment Map

This module constructs the collision-free rank permutations `rankOrderPerm`, `stagePerm`, and
`greedyPerm`, together with the predictable stagewise increment-matching alignment map `alignMap`
and its measurable equivalence `alignEquiv`, for Huitao Yang's *Greedy Selection under
Independent Increments: A Toy Model Analysis* (`arXiv:2506.17941`).

## Main declarations

- `Papers.arxiv_2506_17941.rankOrderPerm`, `stagePerm`, `greedyPerm`:
  collision-free rank bijections placing surviving processes in `S` at positions
  `0, ..., S.card - 1` in descending value order and rejected processes at `S.card, ..., N - 1`.
- `Papers.arxiv_2506_17941.alignMap`, `alignMapInv`, `alignEquiv`, `alignCoordMap`,
  `alignCoordMapInv`, `alignCoordEquiv`:
  predictable stagewise alignment bijection on `PathSpace N T` and `CoordPathSpace N T`.

## Source correspondence

- Section 3 (`Greedy Selection and Alignment`), Temporal/Greedy Index Systems:
  `rankOrderPerm`, `stagePerm`, `greedyPerm`.
- Section 3, Alignment Map:
  `alignMap`, `alignMapInv`, `alignEquiv`, `alignCoordMap`, `alignCoordMapInv`, `alignCoordEquiv`.

## Formalization Notes

- The compiled source's Temporal Index System has index collisions and its Alignment Map matches
  stage-`i` indices circularly rather than stage-`(i-1)` indices; see
  `Papers.arxiv_2506_17941.Errata` for compiling counterexamples.
-/

@[expose] public section

namespace Papers.arxiv_2506_17941

open MeasureTheory

/-! ### 1. Collision-free rank bijections -/

private noncomputable def rankSortList {N : ℕ} (v : Fin N → ℝ) (S : Finset (Fin N)) :
    List (Fin N) :=
  @Finset.sort _ S (descRel v) (Classical.decRel _)
    (descRel_trans v) (descRel_antisymm v) (descRel_total v)

private lemma rankSortList_length {N : ℕ} (v : Fin N → ℝ) (S : Finset (Fin N)) :
    (rankSortList v S).length = S.card := by
  classical
  exact @Finset.length_sort _ S (descRel v) (Classical.decRel _)
    (descRel_trans v) (descRel_antisymm v) (descRel_total v)

private lemma rankSortList_nodup {N : ℕ} (v : Fin N → ℝ) (S : Finset (Fin N)) :
    (rankSortList v S).Nodup := by
  classical
  exact @Finset.sort_nodup _ S (descRel v) (Classical.decRel _)
    (descRel_trans v) (descRel_antisymm v) (descRel_total v)

private lemma mem_rankSortList {N : ℕ} (v : Fin N → ℝ) (S : Finset (Fin N)) (a : Fin N) :
    a ∈ rankSortList v S ↔ a ∈ S := by
  classical
  exact @Finset.mem_sort _ S (descRel v) (Classical.decRel _)
    (descRel_trans v) (descRel_antisymm v) (descRel_total v) a

private lemma pairwise_rankSortList {N : ℕ} (v : Fin N → ℝ) (S : Finset (Fin N)) :
    (rankSortList v S).Pairwise (descRel v) := by
  classical
  exact @Finset.pairwise_sort _ S (descRel v) (Classical.decRel _)
    (descRel_trans v) (descRel_antisymm v) (descRel_total v)

private noncomputable def rankFullList {N : ℕ} (v : Fin N → ℝ) (S : Finset (Fin N)) :
    List (Fin N) :=
  rankSortList v S ++ (Finset.univ \ S).sort (· ≤ ·)

private lemma rankFullList_length {N : ℕ} (v : Fin N → ℝ) (S : Finset (Fin N)) :
    (rankFullList v S).length = N := by
  rw [rankFullList, List.length_append, rankSortList_length, Finset.length_sort,
    Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_fin]
  have hle : S.card ≤ N := by simpa using Finset.card_le_univ S
  omega

private lemma rankFullList_nodup {N : ℕ} (v : Fin N → ℝ) (S : Finset (Fin N)) :
    (rankFullList v S).Nodup := by
  refine List.nodup_append.mpr ⟨rankSortList_nodup v S, Finset.sort_nodup _ _, ?_⟩
  intro a ha b hb hab
  subst hab
  rw [mem_rankSortList] at ha
  rw [Finset.mem_sort, Finset.mem_sdiff] at hb
  exact hb.2 ha

/-- Collision-free rank permutation `rankOrderPerm v S` placing `S` at ranks `0, ..., S.card - 1`
in descending `v`-order (breaking ties by `Fin N`) and `Finset.univ \ S` at `S.card, ..., N - 1`
in increasing `Fin N` order. -/
noncomputable def rankOrderPerm {N : ℕ} (v : Fin N → ℝ) (S : Finset (Fin N)) :
    Equiv.Perm (Fin N) :=
  let L : List (Fin N) :=
    @Finset.sort _ S (descRel v) (Classical.decRel _)
        (descRel_trans v) (descRel_antisymm v) (descRel_total v) ++
      @Finset.sort _ (Finset.univ \ S) (· ≤ ·) (inferInstance)
        (inferInstance) (inferInstance) (inferInstance)
  have hlen : L.length = N := by
    rw [List.length_append,
      @Finset.length_sort _ S (descRel v) (Classical.decRel _)
        (descRel_trans v) (descRel_antisymm v) (descRel_total v),
      @Finset.length_sort _ (Finset.univ \ S) (· ≤ ·) _ _ _ _,
      Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_fin]
    have hle : S.card ≤ N := by simpa using Finset.card_le_univ S
    omega
  have hnodup : L.Nodup := by
    refine List.nodup_append.mpr
      ⟨@Finset.sort_nodup _ S (descRel v) (Classical.decRel _)
          (descRel_trans v) (descRel_antisymm v) (descRel_total v),
        @Finset.sort_nodup _ (Finset.univ \ S) (· ≤ ·) _ _ _ _, ?_⟩
    intro a ha b hb hab
    subst hab
    rw [@Finset.mem_sort _ S (descRel v) (Classical.decRel _)
      (descRel_trans v) (descRel_antisymm v) (descRel_total v)] at ha
    rw [@Finset.mem_sort _ (Finset.univ \ S) (· ≤ ·) _ _ _ _, Finset.mem_sdiff] at hb
    exact hb.2 ha
  let f : Fin N → Fin N := fun r ↦ L[r.1]'(by rw [hlen]; exact r.2)
  have hinj : Function.Injective f := by
    intro r₁ r₂ h
    ext
    exact hnodup.getElem_inj_iff.mp h
  Equiv.ofBijective f hinj.bijective_of_finite

private lemma rankOrderPerm_apply {N : ℕ} (v : Fin N → ℝ) (S : Finset (Fin N)) (r : Fin N) :
    rankOrderPerm v S r =
      (rankFullList v S)[r.1]'(by rw [rankFullList_length]; exact r.2) := rfl

private lemma rankOrderPerm_apply_of_lt {N : ℕ} (v : Fin N → ℝ) (S : Finset (Fin N)) {r : Fin N}
    (hr : r.1 < S.card) :
    rankOrderPerm v S r = (rankSortList v S)[r.1]'(by rw [rankSortList_length]; exact hr) := by
  rw [rankOrderPerm_apply]
  simp only [rankFullList]
  exact List.getElem_append_left (by rw [rankSortList_length]; exact hr)

lemma rankOrderPerm_rejected_mono {N : ℕ} (v : Fin N → ℝ) (S : Finset (Fin N)) {r₁ r₂ : Fin N}
    (h12 : r₁ < r₂) (hr₁ : S.card ≤ r₁.1) :
    rankOrderPerm v S r₁ < rankOrderPerm v S r₂ := by
  rw [rankOrderPerm_apply, rankOrderPerm_apply]
  simp only [rankFullList]
  have h1 : (rankSortList v S).length ≤ r₁.1 := by rw [rankSortList_length]; exact hr₁
  have h2 : (rankSortList v S).length ≤ r₂.1 := h1.trans h12.le
  rw [List.getElem_append_right h1, List.getElem_append_right h2]
  have hlen1 : r₁.1 - (rankSortList v S).length < ((Finset.univ \ S).sort (· ≤ ·)).length := by
    rw [Finset.length_sort, rankSortList_length,
      Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_fin]
    have hle : S.card ≤ N := by simpa using Finset.card_le_univ S
    omega
  have hlen2 : r₂.1 - (rankSortList v S).length < ((Finset.univ \ S).sort (· ≤ ·)).length := by
    rw [Finset.length_sort, rankSortList_length,
      Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_fin]
    have hle : S.card ≤ N := by simpa using Finset.card_le_univ S
    omega
  have hlt_idx : r₁.1 - (rankSortList v S).length < r₂.1 - (rankSortList v S).length := by omega
  have hpair := (Finset.pairwise_sort (Finset.univ \ S) (· ≤ ·)).rel_get_of_lt
    (a := ⟨_, hlen1⟩) (b := ⟨_, hlen2⟩) (Fin.mk_lt_mk.mpr hlt_idx)
  have hne :
      ((Finset.univ \ S).sort (· ≤ ·))[r₁.1 - (rankSortList v S).length] ≠
        ((Finset.univ \ S).sort (· ≤ ·))[r₂.1 - (rankSortList v S).length] :=
    (Finset.sort_nodup _ _).getElem_inj_iff.ne.mpr hlt_idx.ne
  exact lt_of_le_of_ne hpair hne

lemma rankOrderPerm_mem_iff {N : ℕ} (v : Fin N → ℝ) (S : Finset (Fin N)) (r : Fin N) :
    rankOrderPerm v S r ∈ S ↔ r.1 < S.card := by
  rw [rankOrderPerm_apply]
  simp only [rankFullList]
  by_cases hr : r.1 < (rankSortList v S).length
  · rw [List.getElem_append_left hr]
    have hrS : r.1 < S.card := by simpa [rankSortList_length] using hr
    simp only [hrS, iff_true]
    exact (mem_rankSortList v S _).mp (List.getElem_mem hr)
  · have hr' : ¬ r.1 < S.card := by simpa [rankSortList_length] using hr
    simp only [hr', iff_false]
    rw [List.getElem_append_right (Nat.le_of_not_lt hr)]
    have hmem : ((Finset.univ \ S).sort (· ≤ ·))[r.1 - (rankSortList v S).length]'
        (by
          rw [Finset.length_sort, rankSortList_length,
            Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_fin]
          have hle : S.card ≤ N := by simpa using Finset.card_le_univ S
          omega) ∈ (Finset.univ \ S).sort (· ≤ ·) :=
      List.getElem_mem _
    rw [Finset.mem_sort, Finset.mem_sdiff] at hmem
    exact hmem.2

lemma symm_rankOrderPerm_lt_iff {N : ℕ} (v : Fin N → ℝ) (S : Finset (Fin N)) (a : Fin N) :
    ((rankOrderPerm v S).symm a).1 < S.card ↔ a ∈ S := by
  simpa using (rankOrderPerm_mem_iff v S ((rankOrderPerm v S).symm a)).symm

lemma rankOrderPerm_antitone {N : ℕ} (v : Fin N → ℝ) (S : Finset (Fin N)) {r₁ r₂ : Fin N}
    (h12 : r₁ ≤ r₂) (hr₂ : r₂.1 < S.card) :
    v (rankOrderPerm v S r₂) ≤ v (rankOrderPerm v S r₁) := by
  have hr₁ : r₁.1 < S.card := lt_of_le_of_lt h12 hr₂
  have hr₁_len : r₁.1 < (rankSortList v S).length := by rw [rankSortList_length]; exact hr₁
  have hr₂_len : r₂.1 < (rankSortList v S).length := by rw [rankSortList_length]; exact hr₂
  rw [rankOrderPerm_apply_of_lt v S hr₁, rankOrderPerm_apply_of_lt v S hr₂]
  rcases eq_or_lt_of_le (Fin.le_def.mp h12) with heq | hlt
  · simp [heq]
  · have hrel := (pairwise_rankSortList v S).rel_get_of_lt
      (a := ⟨r₁.1, hr₁_len⟩) (b := ⟨r₂.1, hr₂_len⟩) (Fin.mk_lt_mk.mpr hlt)
    rcases (descRel_apply v _ _).mp hrel with hltv | ⟨heqv, _⟩
    · exact hltv.le
    · exact heqv.symm.le

lemma rankOrderPerm_mem_topByValue_iff {N : ℕ} (v : Fin N → ℝ) (S : Finset (Fin N)) (m : ℕ)
    (hm : m ≤ S.card) (r : Fin N) :
    rankOrderPerm v S r ∈ topByValue v S m ↔ r.1 < m := by
  by_cases hrS : r.1 < S.card
  · have hr_len : r.1 < (rankSortList v S).length := by rw [rankSortList_length]; exact hrS
    rw [rankOrderPerm_apply_of_lt v S hrS]
    have hnodup := rankSortList_nodup v S
    change (rankSortList v S)[r.1] ∈ ((rankSortList v S).take m).toFinset ↔ r.1 < m
    rw [List.mem_toFinset]
    constructor
    · intro hmem
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
      have hi_m : i < m := by
        rw [List.length_take] at hi
        exact lt_of_lt_of_le hi (Nat.min_le_left _ _)
      have hi_len : i < (rankSortList v S).length := by
        rw [List.length_take] at hi
        exact lt_of_lt_of_le hi (Nat.min_le_right _ _)
      have heq' : (rankSortList v S)[i] = (rankSortList v S)[r.1] := by
        rw [← heq, List.getElem_take]
      have hir := hnodup.getElem_inj_iff.mp heq'
      omega
    · intro hrm
      have hr_take : r.1 < ((rankSortList v S).take m).length := by
        rw [List.length_take, rankSortList_length]
        exact lt_min hrm hrS
      refine List.mem_of_getElem (i := r.1) (h := hr_take) ?_
      rw [List.getElem_take]
  · have hnot : rankOrderPerm v S r ∉ topByValue v S m := fun hmem ↦
      hrS ((rankOrderPerm_mem_iff v S r).mp (topByValue_subset v S m hmem))
    have hnot_m : ¬ r.1 < m := fun hlt ↦ hrS (lt_of_lt_of_le hlt hm)
    simp [hnot, hnot_m]

private lemma rankSortList_congr {N : ℕ} {u v : Fin N → ℝ} (S : Finset (Fin N))
    (huv : ∀ a ∈ S, ∀ b ∈ S, descRel u a b ↔ descRel v a b) :
    rankSortList u S = rankSortList v S := by
  classical
  have hperm : List.Perm (rankSortList u S) (rankSortList v S) := by
    have hu : List.Perm (rankSortList u S) S.toList := by
      exact @Finset.sort_perm_toList _ S (descRel u) (Classical.decRel _)
        (descRel_trans u) (descRel_antisymm u) (descRel_total u)
    have hv : List.Perm (rankSortList v S) S.toList := by
      exact @Finset.sort_perm_toList _ S (descRel v) (Classical.decRel _)
        (descRel_trans v) (descRel_antisymm v) (descRel_total v)
    exact hu.trans hv.symm
  have hpair_u := pairwise_rankSortList u S
  have hpair_v : (rankSortList v S).Pairwise (descRel u) := by
    refine (pairwise_rankSortList v S).imp_of_mem fun {a b} ha hb hrel ↦ ?_
    rw [mem_rankSortList] at ha hb
    exact (huv a ha b hb).mpr hrel
  have : Std.Antisymm (descRel u) := descRel_antisymm u
  exact hperm.eq_of_pairwise' hpair_u hpair_v

lemma rankOrderPerm_congr {N : ℕ} {u v : Fin N → ℝ} (S : Finset (Fin N))
    (huv : ∀ i ∈ S, u i = v i) :
    rankOrderPerm u S = rankOrderPerm v S := by
  have hsort : rankSortList u S = rankSortList v S := by
    refine rankSortList_congr S fun a ha b hb ↦ ?_
    simp only [descRel_apply, huv a ha, huv b hb]
  ext r
  simp only [rankOrderPerm_apply]
  congr 1
  simp [rankFullList, hsort]

private noncomputable def cmpMatrix {N : ℕ} (v : Fin N → ℝ) : Fin N → Fin N → Bool :=
  fun i j ↦ decide (v i < v j)

private lemma measurable_cmpMatrix {N : ℕ} : Measurable (@cmpMatrix N) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  refine measurable_to_bool ?_
  have hpre : (fun v : Fin N → ℝ ↦ cmpMatrix v i j) ⁻¹' {true} =
      {v : Fin N → ℝ | v i < v j} := by
    ext v
    simp [cmpMatrix]
  rw [hpre]
  exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

lemma measurableSet_rankOrderPerm_eq {N : ℕ} (S : Finset (Fin N)) (σ : Equiv.Perm (Fin N)) :
    MeasurableSet {v : Fin N → ℝ | rankOrderPerm v S = σ} := by
  classical
  have hfactor : ∀ {u v : Fin N → ℝ}, cmpMatrix u = cmpMatrix v →
      rankOrderPerm u S = rankOrderPerm v S := by
    intro u v huv
    have hsort : rankSortList u S = rankSortList v S := by
      refine rankSortList_congr S fun a _ b _ ↦ ?_
      have h1 : u b < u a ↔ v b < v a := by
        simpa [cmpMatrix] using congrArg (fun m ↦ m b a) huv
      have h2 : u a < u b ↔ v a < v b := by
        simpa [cmpMatrix] using congrArg (fun m ↦ m a b) huv
      have heq : u a = u b ↔ v a = v b := by
        constructor
        · intro h
          refine le_antisymm ?_ ?_
          · exact not_lt.mp fun hlt ↦ (not_lt_of_ge h.le) (h1.mpr hlt)
          · exact not_lt.mp fun hlt ↦ (not_lt_of_ge h.ge) (h2.mpr hlt)
        · intro h
          refine le_antisymm ?_ ?_
          · exact not_lt.mp fun hlt ↦ (not_lt_of_ge h.le) (h1.mp hlt)
          · exact not_lt.mp fun hlt ↦ (not_lt_of_ge h.ge) (h2.mp hlt)
      simp only [descRel_apply, h1, heq]
    ext r
    simp only [rankOrderPerm_apply]
    congr 1
    simp [rankFullList, hsort]
  let A : Set (Fin N → Fin N → Bool) :=
    {M | ∃ v : Fin N → ℝ, cmpMatrix v = M ∧ rankOrderPerm v S = σ}
  have heq : {v : Fin N → ℝ | rankOrderPerm v S = σ} = cmpMatrix ⁻¹' A := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, A]
    constructor
    · intro hv
      exact ⟨v, rfl, hv⟩
    · rintro ⟨u, huM, huσ⟩
      rw [← hfactor huM]
      exact huσ
  rw [heq]
  exact measurable_cmpMatrix (MeasurableSet.of_discrete (s := A))

/-- Stagewise collision-free rank permutation for `alg` at stage `j` on path `x`.
Surviving indices in `alg.selected x j` occupy ranks `0, ..., s.sizes j - 1` in descending
`x · (s.timeFin j)` order, and rejected indices occupy `s.sizes j, ..., N - 1`. -/
noncomputable def stagePerm {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (x : PathSpace N T) (j : Fin k) : Equiv.Perm (Fin N) :=
  rankOrderPerm (fun i ↦ x i (s.timeFin j)) (alg.selected x j)

/-- Greedy stagewise rank permutation at stage `j` on path `y`. -/
noncomputable def greedyPerm {N T k : ℕ} (s : SelectionSchedule N T k) (y : PathSpace N T)
    (j : Fin k) : Equiv.Perm (Fin N) :=
  stagePerm s (greedyAlg s) y j

lemma stagePerm_def {N T k : ℕ} (s : SelectionSchedule N T k) (alg : IterativeSelectionAlg s)
    (x : PathSpace N T) (j : Fin k) :
    stagePerm s alg x j = rankOrderPerm (fun i ↦ x i (s.timeFin j)) (alg.selected x j) := rfl

lemma greedyPerm_def {N T k : ℕ} (s : SelectionSchedule N T k) (y : PathSpace N T) (j : Fin k) :
    greedyPerm s y j = stagePerm s (greedyAlg s) y j := rfl

lemma stagePerm_mem_iff {N T k : ℕ} (s : SelectionSchedule N T k) (alg : IterativeSelectionAlg s)
    (x : PathSpace N T) (j : Fin k) (r : Fin N) :
    stagePerm s alg x j r ∈ alg.selected x j ↔ r.1 < s.sizes j := by
  rw [stagePerm_def, rankOrderPerm_mem_iff, alg.selected_card]

lemma greedyPerm_mem_iff {N T k : ℕ} (s : SelectionSchedule N T k) (y : PathSpace N T)
    (j : Fin k) (r : Fin N) :
    greedyPerm s y j r ∈ (greedyAlg s).selected y j ↔ r.1 < s.sizes j :=
  stagePerm_mem_iff s (greedyAlg s) y j r

lemma stagePerm_antitone {N T k : ℕ} (s : SelectionSchedule N T k) (alg : IterativeSelectionAlg s)
    (x : PathSpace N T) (j : Fin k) {r₁ r₂ : Fin N} (h12 : r₁ ≤ r₂) (hr₂ : r₂.1 < s.sizes j) :
    x (stagePerm s alg x j r₂) (s.timeFin j) ≤ x (stagePerm s alg x j r₁) (s.timeFin j) :=
  rankOrderPerm_antitone (fun i ↦ x i (s.timeFin j)) (alg.selected x j) h12
    (by rw [alg.selected_card]; exact hr₂)

lemma stagePerm_congr {N T k : ℕ} (s : SelectionSchedule N T k) (alg : IterativeSelectionAlg s)
    (j : Fin k) {x y : PathSpace N T}
    (hxy : ∀ i (t : Fin (T + 1)), t.1 ≤ s.times j → x i t = y i t) :
    stagePerm s alg x j = stagePerm s alg y j := by
  rw [stagePerm_def, stagePerm_def, alg.selected_congr j hxy]
  exact rankOrderPerm_congr (alg.selected y j) fun i _ ↦ hxy i (s.timeFin j) le_rfl

lemma greedyPerm_congr {N T k : ℕ} (s : SelectionSchedule N T k) (j : Fin k) {x y : PathSpace N T}
    (hxy : ∀ i (t : Fin (T + 1)), t.1 ≤ s.times j → x i t = y i t) :
    greedyPerm s x j = greedyPerm s y j :=
  stagePerm_congr s (greedyAlg s) j hxy

lemma measurableSet_stagePerm_eq {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (j : Fin k) (σ : Equiv.Perm (Fin N)) :
    MeasurableSet {x : PathSpace N T | stagePerm s alg x j = σ} := by
  have heq : {x : PathSpace N T | stagePerm s alg x j = σ} =
      ⋃ S : Finset (Fin N),
        {x : PathSpace N T | alg.selected x j = S} ∩
          {x : PathSpace N T | rankOrderPerm (fun i ↦ x i (s.timeFin j)) S = σ} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, stagePerm_def]
    constructor
    · intro hx
      exact ⟨alg.selected x j, rfl, hx⟩
    · rintro ⟨S, hS, hperm⟩
      rwa [hS]
  rw [heq]
  refine MeasurableSet.iUnion fun S ↦ ?_
  refine (alg.measurable_selected j (MeasurableSet.singleton S)).inter ?_
  have heval : Measurable (fun (x : PathSpace N T) (i : Fin N) ↦ x i (s.timeFin j)) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (s.timeFin j)).comp (measurable_pi_apply i)
  exact heval (measurableSet_rankOrderPerm_eq S σ)

/-! ### 2. Stagewise alignment map and inverse -/

/-- Recursive stagewise construction of `alignMap`: after `r` transition steps, matches increments
on `(t_{j-1}, t_j]` for `0 < j ≤ r` using the stage-`(j-1)` rank pairing
`stagePerm s alg x (j-1) * (greedyPerm s y (j-1))⁻¹`. -/
noncomputable def alignPrefix {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) : ℕ → PathSpace N T → PathSpace N T
  | 0, x => x
  | r + 1, x =>
    let yPrev := alignPrefix s alg r x
    if hr : r + 1 < k then
      let jPrev : Fin k := ⟨r, by omega⟩
      let jCur : Fin k := ⟨r + 1, hr⟩
      let π := stagePerm s alg x jPrev * (greedyPerm s yPrev jPrev)⁻¹
      fun m t ↦
        if s.times jPrev < t.1 ∧ t.1 ≤ s.times jCur then
          yPrev m (s.timeFin jPrev) + (x (π m) t - x (π m) (s.timeFin jPrev))
        else yPrev m t
    else yPrev

/-- Stagewise **alignment map** $\phi$ mapping paths `x : PathSpace N T` to aligned paths
`alignMap s alg x : PathSpace N T`. On `[0, t_1]` it is the identity, and on `(t_{j-1}, t_j]`
(`j > 0`) it transfers increments from `x` to `y` via the stage-`(j-1)` rank bijection. -/
noncomputable def alignMap {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (x : PathSpace N T) : PathSpace N T :=
  alignPrefix s alg (k - 1) x

/-- Recursive stagewise inverse of `alignMap`. -/
noncomputable def alignInvPrefix {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) : ℕ → PathSpace N T → PathSpace N T
  | 0, y => y
  | r + 1, y =>
    let xPrev := alignInvPrefix s alg r y
    if hr : r + 1 < k then
      let jPrev : Fin k := ⟨r, by omega⟩
      let jCur : Fin k := ⟨r + 1, hr⟩
      let ρ := greedyPerm s y jPrev * (stagePerm s alg xPrev jPrev)⁻¹
      fun n t ↦
        if s.times jPrev < t.1 ∧ t.1 ≤ s.times jCur then
          xPrev n (s.timeFin jPrev) + (y (ρ n) t - y (ρ n) (s.timeFin jPrev))
        else xPrev n t
    else xPrev

/-- Inverse of `alignMap s alg` on `PathSpace N T`. -/
noncomputable def alignMapInv {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (y : PathSpace N T) : PathSpace N T :=
  alignInvPrefix s alg (k - 1) y

private lemma alignPrefix_eq_of_le {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (x : PathSpace N T) {r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂)
    (hr₂ : r₂ < k) (m : Fin N) {t : Fin (T + 1)}
    (ht : t.1 ≤ s.times ⟨r₁, lt_of_le_of_lt h12 hr₂⟩) :
    alignPrefix s alg r₂ x m t = alignPrefix s alg r₁ x m t := by
  induction r₂ with
  | zero =>
    have hr1 : r₁ = 0 := by omega
    subst hr1
    rfl
  | succ r ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · rfl
    · have hrk : r < k := by omega
      have h1r : r₁ ≤ r := by omega
      have hnot : ¬ (s.times ⟨r, hrk⟩ < t.1 ∧ t.1 ≤ s.times ⟨r + 1, hr₂⟩) := by
        have htimes : s.times ⟨r₁, lt_of_le_of_lt h1r hrk⟩ ≤ s.times ⟨r, hrk⟩ :=
          s.times_strictMono.monotone (Fin.mk_le_mk.mpr h1r)
        omega
      simp only [alignPrefix, hr₂, ↓reduceDIte, hnot, ↓reduceIte]
      exact ih h1r hrk ht

private lemma alignInvPrefix_eq_of_le {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (y : PathSpace N T) {r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂)
    (hr₂ : r₂ < k) (n : Fin N) {t : Fin (T + 1)}
    (ht : t.1 ≤ s.times ⟨r₁, lt_of_le_of_lt h12 hr₂⟩) :
    alignInvPrefix s alg r₂ y n t = alignInvPrefix s alg r₁ y n t := by
  induction r₂ with
  | zero =>
    have hr1 : r₁ = 0 := by omega
    subst hr1
    rfl
  | succ r ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · rfl
    · have hrk : r < k := by omega
      have h1r : r₁ ≤ r := by omega
      have hnot : ¬ (s.times ⟨r, hrk⟩ < t.1 ∧ t.1 ≤ s.times ⟨r + 1, hr₂⟩) := by
        have htimes : s.times ⟨r₁, lt_of_le_of_lt h1r hrk⟩ ≤ s.times ⟨r, hrk⟩ :=
          s.times_strictMono.monotone (Fin.mk_le_mk.mpr h1r)
        omega
      simp only [alignInvPrefix, hr₂, ↓reduceDIte, hnot, ↓reduceIte]
      exact ih h1r hrk ht

lemma alignMap_eq_of_le_first {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (x : PathSpace N T) (m : Fin N) {t : Fin (T + 1)}
    (ht : t.1 ≤ s.times ⟨0, s.k_pos⟩) :
    alignMap s alg x m t = x m t := by
  rw [alignMap, alignPrefix_eq_of_le s alg x (Nat.zero_le _) (Nat.sub_lt s.k_pos Nat.one_pos) m ht]
  rfl

lemma alignMapInv_eq_of_le_first {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (y : PathSpace N T) (n : Fin N) {t : Fin (T + 1)}
    (ht : t.1 ≤ s.times ⟨0, s.k_pos⟩) :
    alignMapInv s alg y n t = y n t := by
  rw [alignMapInv,
    alignInvPrefix_eq_of_le s alg y (Nat.zero_le _) (Nat.sub_lt s.k_pos Nat.one_pos) n ht]
  rfl

lemma alignMap_zero {N T k : ℕ} (s : SelectionSchedule N T k) (alg : IterativeSelectionAlg s)
    (x : PathSpace N T) (m : Fin N) :
    alignMap s alg x m 0 = x m 0 :=
  alignMap_eq_of_le_first s alg x m (Nat.zero_le _)

private lemma alignPrefix_congr_prefix {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (r : ℕ) (hr : r < k) {x₁ x₂ : PathSpace N T}
    (hx : ∀ i (t : Fin (T + 1)), t.1 ≤ s.times ⟨r, hr⟩ → x₁ i t = x₂ i t) :
    ∀ m (t : Fin (T + 1)), t.1 ≤ s.times ⟨r, hr⟩ →
      alignPrefix s alg r x₁ m t = alignPrefix s alg r x₂ m t := by
  induction r with
  | zero =>
    intro m t ht
    exact hx m t ht
  | succ r ih =>
    intro m t ht
    have hrk : r < k := by omega
    have htimes : s.times ⟨r, hrk⟩ ≤ s.times ⟨r + 1, hr⟩ :=
      s.times_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.le_succ r))
    have hprev : ∀ m' (t' : Fin (T + 1)), t'.1 ≤ s.times ⟨r, hrk⟩ →
        alignPrefix s alg r x₁ m' t' = alignPrefix s alg r x₂ m' t' :=
      ih hrk fun i u hu ↦ hx i u (hu.trans htimes)
    by_cases hcond : s.times ⟨r, hrk⟩ < t.1 ∧ t.1 ≤ s.times ⟨r + 1, hr⟩
    · simp only [alignPrefix, hr, ↓reduceDIte, hcond, and_self, ↓reduceIte]
      have hsp : stagePerm s alg x₁ ⟨r, hrk⟩ = stagePerm s alg x₂ ⟨r, hrk⟩ :=
        stagePerm_congr s alg ⟨r, hrk⟩ fun i u hu ↦ hx i u (hu.trans htimes)
      have hgp : greedyPerm s (alignPrefix s alg r x₁) ⟨r, hrk⟩ =
          greedyPerm s (alignPrefix s alg r x₂) ⟨r, hrk⟩ :=
        greedyPerm_congr s ⟨r, hrk⟩ hprev
      rw [hsp, hgp, hprev m (s.timeFin ⟨r, hrk⟩) le_rfl]
      rw [hx _ t ht, hx _ (s.timeFin ⟨r, hrk⟩) htimes]
    · simp only [alignPrefix, hr, ↓reduceDIte, hcond, ↓reduceIte]
      have htle : t.1 ≤ s.times ⟨r, hrk⟩ := by omega
      exact hprev m t htle

lemma alignMap_congr_prefix {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (r : ℕ) (hr : r < k) {x₁ x₂ : PathSpace N T}
    (hx : ∀ i (t : Fin (T + 1)), t.1 ≤ s.times ⟨r, hr⟩ → x₁ i t = x₂ i t) :
    ∀ m (t : Fin (T + 1)), t.1 ≤ s.times ⟨r, hr⟩ →
      alignMap s alg x₁ m t = alignMap s alg x₂ m t := by
  have hk1 : k - 1 < k := Nat.sub_lt s.k_pos Nat.one_pos
  have hr_le : r ≤ k - 1 := by omega
  intro m t ht
  rw [alignMap, alignMap, alignPrefix_eq_of_le s alg x₁ hr_le hk1 m ht,
    alignPrefix_eq_of_le s alg x₂ hr_le hk1 m ht]
  exact alignPrefix_congr_prefix s alg r hr hx m t ht

private lemma alignInvPrefix_congr_prefix {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (r : ℕ) (hr : r < k) {y₁ y₂ : PathSpace N T}
    (hy : ∀ i (t : Fin (T + 1)), t.1 ≤ s.times ⟨r, hr⟩ → y₁ i t = y₂ i t) :
    ∀ n (t : Fin (T + 1)), t.1 ≤ s.times ⟨r, hr⟩ →
      alignInvPrefix s alg r y₁ n t = alignInvPrefix s alg r y₂ n t := by
  induction r with
  | zero =>
    intro n t ht
    exact hy n t ht
  | succ r ih =>
    intro n t ht
    have hrk : r < k := by omega
    have htimes : s.times ⟨r, hrk⟩ ≤ s.times ⟨r + 1, hr⟩ :=
      s.times_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.le_succ r))
    have hprev : ∀ n' (t' : Fin (T + 1)), t'.1 ≤ s.times ⟨r, hrk⟩ →
        alignInvPrefix s alg r y₁ n' t' = alignInvPrefix s alg r y₂ n' t' :=
      ih hrk fun i u hu ↦ hy i u (hu.trans htimes)
    by_cases hcond : s.times ⟨r, hrk⟩ < t.1 ∧ t.1 ≤ s.times ⟨r + 1, hr⟩
    · simp only [alignInvPrefix, hr, ↓reduceDIte, hcond, and_self, ↓reduceIte]
      have hgp : greedyPerm s y₁ ⟨r, hrk⟩ = greedyPerm s y₂ ⟨r, hrk⟩ :=
        greedyPerm_congr s ⟨r, hrk⟩ fun i u hu ↦ hy i u (hu.trans htimes)
      have hsp : stagePerm s alg (alignInvPrefix s alg r y₁) ⟨r, hrk⟩ =
          stagePerm s alg (alignInvPrefix s alg r y₂) ⟨r, hrk⟩ :=
        stagePerm_congr s alg ⟨r, hrk⟩ hprev
      rw [hgp, hsp, hprev n (s.timeFin ⟨r, hrk⟩) le_rfl]
      rw [hy _ t ht, hy _ (s.timeFin ⟨r, hrk⟩) htimes]
    · simp only [alignInvPrefix, hr, ↓reduceDIte, hcond, ↓reduceIte]
      have htle : t.1 ≤ s.times ⟨r, hrk⟩ := by omega
      exact hprev n t htle

lemma alignMapInv_congr_prefix {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (r : ℕ) (hr : r < k) {y₁ y₂ : PathSpace N T}
    (hy : ∀ i (t : Fin (T + 1)), t.1 ≤ s.times ⟨r, hr⟩ → y₁ i t = y₂ i t) :
    ∀ n (t : Fin (T + 1)), t.1 ≤ s.times ⟨r, hr⟩ →
      alignMapInv s alg y₁ n t = alignMapInv s alg y₂ n t := by
  have hk1 : k - 1 < k := Nat.sub_lt s.k_pos Nat.one_pos
  have hr_le : r ≤ k - 1 := by omega
  intro n t ht
  rw [alignMapInv, alignMapInv, alignInvPrefix_eq_of_le s alg y₁ hr_le hk1 n ht,
    alignInvPrefix_eq_of_le s alg y₂ hr_le hk1 n ht]
  exact alignInvPrefix_congr_prefix s alg r hr hy n t ht

lemma alignMap_increment_eq {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (x : PathSpace N T) {r : ℕ} (hr : r + 1 < k)
    (m : Fin N) {t : Fin (T + 1)}
    (ht1 : s.times ⟨r, by omega⟩ < t.1) (ht2 : t.1 ≤ s.times ⟨r + 1, hr⟩) :
    alignMap s alg x m t - alignMap s alg x m (s.timeFin ⟨r, by omega⟩) =
      x (stagePerm s alg x ⟨r, by omega⟩
          ((greedyPerm s (alignMap s alg x) ⟨r, by omega⟩)⁻¹ m)) t -
        x (stagePerm s alg x ⟨r, by omega⟩
            ((greedyPerm s (alignMap s alg x) ⟨r, by omega⟩)⁻¹ m))
          (s.timeFin ⟨r, by omega⟩) := by
  have hk1 : k - 1 < k := Nat.sub_lt s.k_pos Nat.one_pos
  have hrk : r < k := by omega
  have h1 : alignMap s alg x m t = alignPrefix s alg (r + 1) x m t := by
    rw [alignMap]
    exact alignPrefix_eq_of_le s alg x (by omega) hk1 m ht2
  have h2 : alignMap s alg x m (s.timeFin ⟨r, hrk⟩) =
      alignPrefix s alg r x m (s.timeFin ⟨r, hrk⟩) := by
    rw [alignMap]
    exact alignPrefix_eq_of_le s alg x (by omega) hk1 m le_rfl
  have hgp : greedyPerm s (alignMap s alg x) ⟨r, hrk⟩ =
      greedyPerm s (alignPrefix s alg r x) ⟨r, hrk⟩ := by
    refine greedyPerm_congr s ⟨r, hrk⟩ fun i u hu ↦ ?_
    rw [alignMap]
    exact alignPrefix_eq_of_le s alg x (by omega) hk1 i hu
  rw [h1, h2, hgp]
  simp only [alignPrefix, hr, ↓reduceDIte, ht1, ht2, and_self, ↓reduceIte,
    Equiv.Perm.coe_mul, Function.comp_apply]
  ring

private lemma alignInvPrefix_alignMap {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (x : PathSpace N T) (r : ℕ) (hr : r < k) :
    ∀ n (t : Fin (T + 1)), t.1 ≤ s.times ⟨r, hr⟩ →
      alignInvPrefix s alg r (alignMap s alg x) n t = x n t := by
  induction r with
  | zero =>
    intro n t ht
    exact alignMap_eq_of_le_first s alg x n ht
  | succ r ih =>
    intro n t ht
    have hrk : r < k := by omega
    have htimes : s.times ⟨r, hrk⟩ ≤ s.times ⟨r + 1, hr⟩ :=
      s.times_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.le_succ r))
    by_cases hcond : s.times ⟨r, hrk⟩ < t.1 ∧ t.1 ≤ s.times ⟨r + 1, hr⟩
    · simp only [alignInvPrefix, hr, ↓reduceDIte, hcond, and_self, ↓reduceIte]
      have hx_prev : alignInvPrefix s alg r (alignMap s alg x) n (s.timeFin ⟨r, hrk⟩) =
          x n (s.timeFin ⟨r, hrk⟩) := ih hrk n (s.timeFin ⟨r, hrk⟩) le_rfl
      have hsp : stagePerm s alg (alignInvPrefix s alg r (alignMap s alg x)) ⟨r, hrk⟩ =
          stagePerm s alg x ⟨r, hrk⟩ :=
        stagePerm_congr s alg ⟨r, hrk⟩ (ih hrk)
      set ρ := greedyPerm s (alignMap s alg x) ⟨r, hrk⟩ *
        (stagePerm s alg (alignInvPrefix s alg r (alignMap s alg x)) ⟨r, hrk⟩)⁻¹
      have hdiff := alignMap_increment_eq s alg x hr (ρ n) hcond.1 hcond.2
      have hperm_cancel :
          stagePerm s alg x ⟨r, hrk⟩
            ((greedyPerm s (alignMap s alg x) ⟨r, hrk⟩)⁻¹ (ρ n)) = n := by
        simp [ρ, hsp]
      rw [hperm_cancel] at hdiff
      linarith [hx_prev, hdiff]
    · simp only [alignInvPrefix, hr, ↓reduceDIte, hcond, ↓reduceIte]
      exact ih hrk n t (by omega)

private lemma alignPrefix_alignMapInv {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (y : PathSpace N T) (r : ℕ) (hr : r < k) :
    ∀ m (t : Fin (T + 1)), t.1 ≤ s.times ⟨r, hr⟩ →
      alignPrefix s alg r (alignMapInv s alg y) m t = y m t := by
  induction r with
  | zero =>
    intro m t ht
    exact alignMapInv_eq_of_le_first s alg y m ht
  | succ r ih =>
    intro m t ht
    have hrk : r < k := by omega
    have hk1 : k - 1 < k := Nat.sub_lt s.k_pos Nat.one_pos
    have htimes : s.times ⟨r, hrk⟩ ≤ s.times ⟨r + 1, hr⟩ :=
      s.times_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.le_succ r))
    by_cases hcond : s.times ⟨r, hrk⟩ < t.1 ∧ t.1 ≤ s.times ⟨r + 1, hr⟩
    · simp only [alignPrefix, hr, ↓reduceDIte, hcond, and_self, ↓reduceIte]
      have hy_prev : alignPrefix s alg r (alignMapInv s alg y) m (s.timeFin ⟨r, hrk⟩) =
          y m (s.timeFin ⟨r, hrk⟩) := ih hrk m (s.timeFin ⟨r, hrk⟩) le_rfl
      have hgp : greedyPerm s (alignPrefix s alg r (alignMapInv s alg y)) ⟨r, hrk⟩ =
          greedyPerm s y ⟨r, hrk⟩ :=
        greedyPerm_congr s ⟨r, hrk⟩ (ih hrk)
      set π := stagePerm s alg (alignMapInv s alg y) ⟨r, hrk⟩ *
        (greedyPerm s (alignPrefix s alg r (alignMapInv s alg y)) ⟨r, hrk⟩)⁻¹
      have h1 : alignMapInv s alg y (π m) t =
          alignInvPrefix s alg (r + 1) y (π m) t := by
        rw [alignMapInv]
        exact alignInvPrefix_eq_of_le s alg y (by omega) hk1 (π m) hcond.2
      have h2 : alignMapInv s alg y (π m) (s.timeFin ⟨r, hrk⟩) =
          alignInvPrefix s alg r y (π m) (s.timeFin ⟨r, hrk⟩) := by
        rw [alignMapInv]
        exact alignInvPrefix_eq_of_le s alg y (by omega) hk1 (π m) le_rfl
      have hsp : stagePerm s alg (alignMapInv s alg y) ⟨r, hrk⟩ =
          stagePerm s alg (alignInvPrefix s alg r y) ⟨r, hrk⟩ := by
        refine stagePerm_congr s alg ⟨r, hrk⟩ fun i u hu ↦ ?_
        rw [alignMapInv]
        exact alignInvPrefix_eq_of_le s alg y (by omega) hk1 i hu
      rw [h1, h2]
      simp only [alignInvPrefix, hr, ↓reduceDIte, hcond, and_self, ↓reduceIte,
        Equiv.Perm.coe_mul, Function.comp_apply]
      have hperm_cancel :
          greedyPerm s y ⟨r, hrk⟩
            ((stagePerm s alg (alignInvPrefix s alg r y) ⟨r, hrk⟩)⁻¹ (π m)) = m := by
        simp [π, hgp, hsp]
      rw [hperm_cancel]
      linarith [hy_prev]
    · simp only [alignPrefix, hr, ↓reduceDIte, hcond, ↓reduceIte]
      exact ih hrk m t (by omega)

lemma alignMapInv_alignMap {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (x : PathSpace N T) :
    alignMapInv s alg (alignMap s alg x) = x := by
  ext n t
  have hk1 : k - 1 < k := Nat.sub_lt s.k_pos Nat.one_pos
  have ht : t.1 ≤ s.times ⟨k - 1, hk1⟩ := by
    have heq : (⟨k - 1, hk1⟩ : Fin k) = s.lastStage := rfl
    rw [heq, s.times_lastStage]
    omega
  exact alignInvPrefix_alignMap s alg x (k - 1) hk1 n t ht

lemma alignMap_alignMapInv {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (y : PathSpace N T) :
    alignMap s alg (alignMapInv s alg y) = y := by
  ext m t
  have hk1 : k - 1 < k := Nat.sub_lt s.k_pos Nat.one_pos
  have ht : t.1 ≤ s.times ⟨k - 1, hk1⟩ := by
    have heq : (⟨k - 1, hk1⟩ : Fin k) = s.lastStage := rfl
    rw [heq, s.times_lastStage]
    omega
  exact alignPrefix_alignMapInv s alg y (k - 1) hk1 m t ht

lemma alignMap_bijective {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) : Function.Bijective (alignMap s alg) :=
  ⟨Function.LeftInverse.injective (alignMapInv_alignMap s alg),
    Function.RightInverse.surjective (alignMap_alignMapInv s alg)⟩

@[fun_prop]
lemma measurable_alignPrefix {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (r : ℕ) :
    Measurable (alignPrefix s alg r) := by
  induction r with
  | zero => exact measurable_id
  | succ r ih =>
    by_cases hr : r + 1 < k
    · have heq : alignPrefix s alg (r + 1) = fun x m t ↦
          if s.times ⟨r, by omega⟩ < t.1 ∧ t.1 ≤ s.times ⟨r + 1, hr⟩ then
            alignPrefix s alg r x m (s.timeFin ⟨r, by omega⟩) +
              (x ((stagePerm s alg x ⟨r, by omega⟩ *
                (greedyPerm s (alignPrefix s alg r x) ⟨r, by omega⟩)⁻¹) m) t -
               x ((stagePerm s alg x ⟨r, by omega⟩ *
                (greedyPerm s (alignPrefix s alg r x) ⟨r, by omega⟩)⁻¹) m)
                (s.timeFin ⟨r, by omega⟩))
          else alignPrefix s alg r x m t := by
        ext x m t
        simp [alignPrefix, hr]
      rw [heq]
      refine measurable_pi_iff.mpr fun m ↦ measurable_pi_iff.mpr fun t ↦ ?_
      by_cases hcond : s.times ⟨r, by omega⟩ < t.1 ∧ t.1 ≤ s.times ⟨r + 1, hr⟩
      · simp only [hcond, and_self, ↓reduceIte]
        have hprev_m : Measurable (fun x : PathSpace N T ↦
            alignPrefix s alg r x m (s.timeFin ⟨r, by omega⟩)) :=
          (measurable_pi_apply _).comp ((measurable_pi_apply m).comp ih)
        have hperm_meas : ∀ π : Equiv.Perm (Fin N),
            MeasurableSet {x : PathSpace N T |
              stagePerm s alg x ⟨r, by omega⟩ *
                (greedyPerm s (alignPrefix s alg r x) ⟨r, by omega⟩)⁻¹ = π} := by
          intro π
          have hset :
              {x : PathSpace N T |
                stagePerm s alg x ⟨r, by omega⟩ *
                  (greedyPerm s (alignPrefix s alg r x) ⟨r, by omega⟩)⁻¹ = π} =
              ⋃ σ₁ : Equiv.Perm (Fin N), ⋃ σ₂ : Equiv.Perm (Fin N),
                if σ₁ * σ₂⁻¹ = π then
                  {x | stagePerm s alg x ⟨r, by omega⟩ = σ₁} ∩
                    {x | greedyPerm s (alignPrefix s alg r x) ⟨r, by omega⟩ = σ₂}
                else ∅ := by
            ext x
            simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
            constructor
            · intro hx
              refine ⟨stagePerm s alg x ⟨r, by omega⟩,
                greedyPerm s (alignPrefix s alg r x) ⟨r, by omega⟩, ?_⟩
              simp [hx]
            · rintro ⟨σ₁, σ₂, h⟩
              split_ifs at h with hmul
              · rw [h.1, h.2, hmul]
              · simp at h
          rw [hset]
          refine MeasurableSet.iUnion fun σ₁ ↦ MeasurableSet.iUnion fun σ₂ ↦ ?_
          split_ifs
          · exact (measurableSet_stagePerm_eq s alg ⟨r, by omega⟩ σ₁).inter
              (ih (measurableSet_stagePerm_eq s (greedyAlg s) ⟨r, by omega⟩ σ₂))
          · exact MeasurableSet.empty
        have hdiff_meas : Measurable (fun x : PathSpace N T ↦
            x ((stagePerm s alg x ⟨r, by omega⟩ *
              (greedyPerm s (alignPrefix s alg r x) ⟨r, by omega⟩)⁻¹) m) t -
            x ((stagePerm s alg x ⟨r, by omega⟩ *
              (greedyPerm s (alignPrefix s alg r x) ⟨r, by omega⟩)⁻¹) m)
              (s.timeFin ⟨r, by omega⟩)) := by
          classical
          intro B hB
          have hpre :
              (fun x : PathSpace N T ↦
                x ((stagePerm s alg x ⟨r, by omega⟩ *
                  (greedyPerm s (alignPrefix s alg r x) ⟨r, by omega⟩)⁻¹) m) t -
                x ((stagePerm s alg x ⟨r, by omega⟩ *
                  (greedyPerm s (alignPrefix s alg r x) ⟨r, by omega⟩)⁻¹) m)
                  (s.timeFin ⟨r, by omega⟩)) ⁻¹' B =
              ⋃ π : Equiv.Perm (Fin N),
                {x | stagePerm s alg x ⟨r, by omega⟩ *
                  (greedyPerm s (alignPrefix s alg r x) ⟨r, by omega⟩)⁻¹ = π} ∩
                  (fun x : PathSpace N T ↦
                    x (π m) t - x (π m) (s.timeFin ⟨r, by omega⟩)) ⁻¹' B := by
            ext x
            simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
            constructor
            · intro hx
              exact ⟨_, rfl, hx⟩
            · rintro ⟨π, hπ, hx⟩
              rwa [hπ]
          rw [hpre]
          refine MeasurableSet.iUnion fun π ↦ (hperm_meas π).inter ?_
          have hm1 : Measurable (fun x : PathSpace N T ↦ x (π m) t) :=
            (measurable_pi_apply t).comp (measurable_pi_apply (π m))
          have hm2 : Measurable (fun x : PathSpace N T ↦ x (π m) (s.timeFin ⟨r, by omega⟩)) :=
            (measurable_pi_apply _).comp (measurable_pi_apply (π m))
          exact (hm1.sub hm2) hB
        exact hprev_m.add hdiff_meas
      · simp only [hcond, ↓reduceIte]
        exact (measurable_pi_apply t).comp ((measurable_pi_apply m).comp ih)
    · have heq : alignPrefix s alg (r + 1) = alignPrefix s alg r := by
        ext x m t
        simp [alignPrefix, hr]
      rw [heq]
      exact ih

@[fun_prop]
lemma measurable_alignMap {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) :
    Measurable (alignMap s alg) :=
  measurable_alignPrefix s alg (k - 1)

@[fun_prop]
lemma measurable_alignInvPrefix {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (r : ℕ) :
    Measurable (alignInvPrefix s alg r) := by
  induction r with
  | zero => exact measurable_id
  | succ r ih =>
    by_cases hr : r + 1 < k
    · have heq : alignInvPrefix s alg (r + 1) = fun y n t ↦
          if s.times ⟨r, by omega⟩ < t.1 ∧ t.1 ≤ s.times ⟨r + 1, hr⟩ then
            alignInvPrefix s alg r y n (s.timeFin ⟨r, by omega⟩) +
              (y ((greedyPerm s y ⟨r, by omega⟩ *
                (stagePerm s alg (alignInvPrefix s alg r y) ⟨r, by omega⟩)⁻¹) n) t -
               y ((greedyPerm s y ⟨r, by omega⟩ *
                (stagePerm s alg (alignInvPrefix s alg r y) ⟨r, by omega⟩)⁻¹) n)
                (s.timeFin ⟨r, by omega⟩))
          else alignInvPrefix s alg r y n t := by
        ext y n t
        simp [alignInvPrefix, hr]
      rw [heq]
      refine measurable_pi_iff.mpr fun n ↦ measurable_pi_iff.mpr fun t ↦ ?_
      by_cases hcond : s.times ⟨r, by omega⟩ < t.1 ∧ t.1 ≤ s.times ⟨r + 1, hr⟩
      · simp only [hcond, and_self, ↓reduceIte]
        have hprev_n : Measurable (fun y : PathSpace N T ↦
            alignInvPrefix s alg r y n (s.timeFin ⟨r, by omega⟩)) :=
          (measurable_pi_apply _).comp ((measurable_pi_apply n).comp ih)
        have hperm_meas : ∀ ρ : Equiv.Perm (Fin N),
            MeasurableSet {y : PathSpace N T |
              greedyPerm s y ⟨r, by omega⟩ *
                (stagePerm s alg (alignInvPrefix s alg r y) ⟨r, by omega⟩)⁻¹ = ρ} := by
          intro ρ
          have hset :
              {y : PathSpace N T |
                greedyPerm s y ⟨r, by omega⟩ *
                  (stagePerm s alg (alignInvPrefix s alg r y) ⟨r, by omega⟩)⁻¹ = ρ} =
              ⋃ σ₁ : Equiv.Perm (Fin N), ⋃ σ₂ : Equiv.Perm (Fin N),
                if σ₁ * σ₂⁻¹ = ρ then
                  {y | greedyPerm s y ⟨r, by omega⟩ = σ₁} ∩
                    {y | stagePerm s alg (alignInvPrefix s alg r y) ⟨r, by omega⟩ = σ₂}
                else ∅ := by
            ext y
            simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
            constructor
            · intro hy
              refine ⟨greedyPerm s y ⟨r, by omega⟩,
                stagePerm s alg (alignInvPrefix s alg r y) ⟨r, by omega⟩, ?_⟩
              simp [hy]
            · rintro ⟨σ₁, σ₂, h⟩
              split_ifs at h with hmul
              · rw [h.1, h.2, hmul]
              · simp at h
          rw [hset]
          refine MeasurableSet.iUnion fun σ₁ ↦ MeasurableSet.iUnion fun σ₂ ↦ ?_
          split_ifs
          · exact (measurableSet_stagePerm_eq s (greedyAlg s) ⟨r, by omega⟩ σ₁).inter
              (ih (measurableSet_stagePerm_eq s alg ⟨r, by omega⟩ σ₂))
          · exact MeasurableSet.empty
        have hdiff_meas : Measurable (fun y : PathSpace N T ↦
            y ((greedyPerm s y ⟨r, by omega⟩ *
              (stagePerm s alg (alignInvPrefix s alg r y) ⟨r, by omega⟩)⁻¹) n) t -
            y ((greedyPerm s y ⟨r, by omega⟩ *
              (stagePerm s alg (alignInvPrefix s alg r y) ⟨r, by omega⟩)⁻¹) n)
              (s.timeFin ⟨r, by omega⟩)) := by
          classical
          intro B hB
          have hpre :
              (fun y : PathSpace N T ↦
                y ((greedyPerm s y ⟨r, by omega⟩ *
                  (stagePerm s alg (alignInvPrefix s alg r y) ⟨r, by omega⟩)⁻¹) n) t -
                y ((greedyPerm s y ⟨r, by omega⟩ *
                  (stagePerm s alg (alignInvPrefix s alg r y) ⟨r, by omega⟩)⁻¹) n)
                  (s.timeFin ⟨r, by omega⟩)) ⁻¹' B =
              ⋃ ρ : Equiv.Perm (Fin N),
                {y | greedyPerm s y ⟨r, by omega⟩ *
                  (stagePerm s alg (alignInvPrefix s alg r y) ⟨r, by omega⟩)⁻¹ = ρ} ∩
                  (fun y : PathSpace N T ↦
                    y (ρ n) t - y (ρ n) (s.timeFin ⟨r, by omega⟩)) ⁻¹' B := by
            ext y
            simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
            constructor
            · intro hy
              exact ⟨_, rfl, hy⟩
            · rintro ⟨ρ, hρ, hy⟩
              rwa [hρ]
          rw [hpre]
          refine MeasurableSet.iUnion fun ρ ↦ (hperm_meas ρ).inter ?_
          have hm1 : Measurable (fun y : PathSpace N T ↦ y (ρ n) t) :=
            (measurable_pi_apply t).comp (measurable_pi_apply (ρ n))
          have hm2 : Measurable (fun y : PathSpace N T ↦ y (ρ n) (s.timeFin ⟨r, by omega⟩)) :=
            (measurable_pi_apply _).comp (measurable_pi_apply (ρ n))
          exact (hm1.sub hm2) hB
        exact hprev_n.add hdiff_meas
      · simp only [hcond, ↓reduceIte]
        exact (measurable_pi_apply t).comp ((measurable_pi_apply n).comp ih)
    · have heq : alignInvPrefix s alg (r + 1) = alignInvPrefix s alg r := by
        ext y n t
        simp [alignInvPrefix, hr]
      rw [heq]
      exact ih

@[fun_prop]
lemma measurable_alignMapInv {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) :
    Measurable (alignMapInv s alg) :=
  measurable_alignInvPrefix s alg (k - 1)

/-- Bundled measurable equivalence of the alignment map on `PathSpace N T`. -/
noncomputable def alignEquiv {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) : PathSpace N T ≃ᵐ PathSpace N T where
  toFun := alignMap s alg
  invFun := alignMapInv s alg
  left_inv := alignMapInv_alignMap s alg
  right_inv := alignMap_alignMapInv s alg
  measurable_toFun := measurable_alignMap s alg
  measurable_invFun := measurable_alignMapInv s alg

@[simp]
lemma alignEquiv_apply {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (x : PathSpace N T) :
    alignEquiv s alg x = alignMap s alg x := rfl

@[simp]
lemma alignEquiv_symm_apply {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (y : PathSpace N T) :
    (alignEquiv s alg).symm y = alignMapInv s alg y := rfl

/-- Coordinate restriction of `alignMap` to positive times `CoordPathSpace N T`. -/
noncomputable def alignCoordMap {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (z : CoordPathSpace N T) : CoordPathSpace N T :=
  extractPositive (alignMap s alg (prependZero z))

/-- Definition lemma for `alignCoordMap`. -/
lemma alignCoordMap_def {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (z : CoordPathSpace N T) :
    alignCoordMap s alg z = extractPositive (alignMap s alg (prependZero z)) := rfl

/-- Inverse of `alignCoordMap` on `CoordPathSpace N T`. -/
noncomputable def alignCoordMapInv {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (w : CoordPathSpace N T) : CoordPathSpace N T :=
  extractPositive (alignMapInv s alg (prependZero w))

/-- Definition lemma for `alignCoordMapInv`. -/
lemma alignCoordMapInv_def {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (w : CoordPathSpace N T) :
    alignCoordMapInv s alg w = extractPositive (alignMapInv s alg (prependZero w)) := rfl

lemma alignMap_prependZero_zero {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (z : CoordPathSpace N T) (m : Fin N) :
    alignMap s alg (prependZero z) m 0 = 0 := by
  rw [alignMap_zero, prependZero_zero]

lemma alignMapInv_prependZero_zero {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (w : CoordPathSpace N T) (n : Fin N) :
    alignMapInv s alg (prependZero w) n 0 = 0 := by
  rw [alignMapInv_eq_of_le_first s alg (prependZero w) n (Nat.zero_le _), prependZero_zero]

lemma alignCoordMapInv_alignCoordMap {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (z : CoordPathSpace N T) :
    alignCoordMapInv s alg (alignCoordMap s alg z) = z := by
  rw [alignCoordMapInv, alignCoordMap]
  rw [prependZero_extractPositive (alignMap_prependZero_zero s alg z)]
  rw [alignMapInv_alignMap, extractPositive_prependZero]

lemma alignCoordMap_alignCoordMapInv {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (w : CoordPathSpace N T) :
    alignCoordMap s alg (alignCoordMapInv s alg w) = w := by
  rw [alignCoordMap, alignCoordMapInv]
  rw [prependZero_extractPositive (alignMapInv_prependZero_zero s alg w)]
  rw [alignMap_alignMapInv, extractPositive_prependZero]

/-- Bundled measurable equivalence of the alignment map on `CoordPathSpace N T`. -/
noncomputable def alignCoordEquiv {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) : CoordPathSpace N T ≃ᵐ CoordPathSpace N T where
  toFun := alignCoordMap s alg
  invFun := alignCoordMapInv s alg
  left_inv := alignCoordMapInv_alignCoordMap s alg
  right_inv := alignCoordMap_alignCoordMapInv s alg
  measurable_toFun :=
    measurable_extractPositive.comp ((measurable_alignMap s alg).comp measurable_prependZero)
  measurable_invFun :=
    measurable_extractPositive.comp ((measurable_alignMapInv s alg).comp measurable_prependZero)

@[simp]
lemma alignCoordEquiv_apply {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (z : CoordPathSpace N T) :
    alignCoordEquiv s alg z = alignCoordMap s alg z := rfl

@[simp]
lemma alignCoordEquiv_symm_apply {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (w : CoordPathSpace N T) :
    (alignCoordEquiv s alg).symm w = alignCoordMapInv s alg w := rfl

end Papers.arxiv_2506_17941
