module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, Sonwabile Mafunda,
   Sufiyan Mallu, "Proximity and radius in outerplanar graphs with bounded faces",
   arXiv:2508.10077, https://arxiv.org/abs/2508.10077, DOI:
   https://doi.org/10.1016/j.disc.2026.115250. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10077.WeakDualBase

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Outer-Arc Decomposition Around Interior Faces and Lemma 3.4

Formalizes the outer-arc decomposition around any interior face `F`, the component and
weak-dual branch-weight correspondence, distance bounds along outer arcs, and Lemma 3.4 of
`arXiv:2508.10077` ("Proximity and radius in outerplanar graphs with bounded faces" by Peter
Dankelmann, Sonwabile Mafunda, and Sufiyan Mallu), proved under standard Lean axioms.

## Main declarations

- **Outer-arc decomposition around an interior face**:
  `arcNext`, `arcFinset`, `closedArc`, `closedArcVert`, `arcVert`, `closedArcVertHom`,
  `compl_eq_biUnion_arcFinset`, `card_face_add_sum_arcFinset`,
  `not_adj_of_mem_arcFinset_notMem_closedArc`, `sum_arcFinset_eq_sum_arcVert`,
  `sum_univ_eq_sum_face_add_sum_arcVert`.
- **Component and weak-dual branch-weight correspondence**:
  `connected_induce_arcFinset`, `exists_arcFinset_of_connectedComponent_compl`,
  `exists_connectedComponent_of_arcFinset`,
  `exists_adj_weakDual_bridgeReachSet_sum_of_arcFinset`, `arcFinset_card_le_branchWeight`.
- **Facial and outer-arc distance bounds**:
  `dist_orderEmb_le_cycleGraph`, `dist_orderEmb_eq_cycleGraph`, `dist_arcVert_left_le`,
  `dist_arcVert_right_le`, `dist_orderEmb_arcVert_le_left`,
  `dist_orderEmb_arcVert_le_right`, `dist_closedArc_le_half`.
- **Lemma 3.4 (`lemm:face-component-has-at-most-n-2/2 vertices`)**:
  `exists_interiorFace_component_ncard_le`, `exists_median_face_arc_decomposition`.
-/

public section

namespace Papers.arxiv_2508_10077

open SimpleGraph

/-! ### Outer-Arc Partition Around an Ordered Face -/

section ArcPartition

private lemma fin_val_one {k : ℕ} (hk : 1 < k) [NeZero k] : (1 : Fin k).val = 1 := by
  change 1 % k = 1
  exact Nat.mod_eq_of_lt hk

/-- Cyclic successor index along `Fin k`. -/
@[expose] def arcNext {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ i.pos⟩

lemma arcNext_def {k : ℕ} (i : Fin k) :
    arcNext i = ⟨(i.val + 1) % k, Nat.mod_lt _ i.pos⟩ := rfl

lemma arcNext_of_lt {k : ℕ} {i : Fin k} (hi : i.val + 1 < k) :
    arcNext i = ⟨i.val + 1, hi⟩ :=
  Fin.ext (Nat.mod_eq_of_lt hi)

lemma arcNext_of_last {k : ℕ} {i : Fin k} (hi : ¬ i.val + 1 < k) :
    arcNext i = ⟨0, i.pos⟩ := by
  apply Fin.ext
  have := i.isLt
  have heq : i.val + 1 = k := by omega
  change (i.val + 1) % k = 0
  rw [heq, Nat.mod_self]

lemma arcNext_eq_add_one {k : ℕ} [NeZero k] (hk : 1 < k) (i : Fin k) :
    arcNext i = i + 1 := by
  apply Fin.ext
  change (i.val + 1) % k = (i.val + (1 : Fin k).val) % k
  rw [fin_val_one hk]

lemma arcNext_ne_self {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : arcNext i ≠ i := by
  intro h
  have := congrArg Fin.val h
  by_cases hi : i.val + 1 < k
  · rw [arcNext_of_lt hi] at this; dsimp at this; omega
  · rw [arcNext_of_last hi] at this; dsimp at this; have := i.isLt; omega

lemma arcNext_injective {k : ℕ} : Function.Injective (@arcNext k) := by
  intro i j hij
  rcases Nat.lt_or_ge 1 k with hk | hk
  · have : NeZero k := ⟨by omega⟩
    rw [arcNext_eq_add_one hk, arcNext_eq_add_one hk] at hij
    exact add_right_cancel hij
  · have : Subsingleton (Fin k) :=
      ⟨fun a b ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
    exact Subsingleton.elim i j

lemma sum_arcNext {k : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin k → M) :
    ∑ i : Fin k, f (arcNext i) = ∑ i : Fin k, f i := by
  refine Fintype.sum_bijective arcNext ⟨arcNext_injective, fun y ↦ ?_⟩ (f ∘ arcNext) f
    (fun _ ↦ rfl)
  rcases Nat.lt_or_ge 1 k with hk | hk
  · have : NeZero k := ⟨by omega⟩
    exact ⟨y - 1, by rw [arcNext_eq_add_one hk, sub_add_cancel]⟩
  · exact ⟨y, Fin.ext (by have := (arcNext y).isLt; have := y.isLt; omega)⟩

/-- Strict open outer arc between `a i` and `a (arcNext i)` along `Fin n`. -/
@[expose] def arcFinset {n k : ℕ} (a : Fin k ↪o Fin n) (i : Fin k) : Finset (Fin n) :=
  if h : i.val + 1 < k then
    Finset.univ.filter fun x ↦ a i < x ∧ x < a ⟨i.val + 1, h⟩
  else
    Finset.univ.filter fun x ↦ a i < x ∨ x < a ⟨0, i.pos⟩

lemma arcFinset_def {n k : ℕ} (a : Fin k ↪o Fin n) (i : Fin k) :
    arcFinset a i =
      if h : i.val + 1 < k then
        Finset.univ.filter fun x ↦ a i < x ∧ x < a ⟨i.val + 1, h⟩
      else
        Finset.univ.filter fun x ↦ a i < x ∨ x < a ⟨0, i.pos⟩ := rfl

lemma mem_arcFinset_of_lt {n k : ℕ} {a : Fin k ↪o Fin n} {i : Fin k}
    (hi : i.val + 1 < k) {x : Fin n} :
    x ∈ arcFinset a i ↔ a i < x ∧ x < a ⟨i.val + 1, hi⟩ := by
  rw [arcFinset_def]
  split_ifs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma mem_arcFinset_of_last {n k : ℕ} {a : Fin k ↪o Fin n} {i : Fin k}
    (hi : ¬ i.val + 1 < k) {x : Fin n} :
    x ∈ arcFinset a i ↔ a i < x ∨ x < a ⟨0, i.pos⟩ := by
  rw [arcFinset_def]
  split_ifs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Closed outer arc consisting of `arcFinset a i` together with endpoints `a i` and
`a (arcNext i)`. -/
@[expose] def closedArc {n k : ℕ} (a : Fin k ↪o Fin n) (i : Fin k) : Finset (Fin n) :=
  insert (a i) (insert (a (arcNext i)) (arcFinset a i))

lemma closedArc_def {n k : ℕ} (a : Fin k ↪o Fin n) (i : Fin k) :
    closedArc a i = insert (a i) (insert (a (arcNext i)) (arcFinset a i)) := rfl

@[simp]
lemma mem_closedArc_iff {n k : ℕ} {a : Fin k ↪o Fin n} {i : Fin k} {x : Fin n} :
    x ∈ closedArc a i ↔ x = a i ∨ x = a (arcNext i) ∨ x ∈ arcFinset a i := by
  simp [closedArc_def]

lemma orderEmb_mem_closedArc {n k : ℕ} (a : Fin k ↪o Fin n) (i : Fin k) :
    a i ∈ closedArc a i :=
  mem_closedArc_iff.mpr (Or.inl rfl)

lemma orderEmb_arcNext_mem_closedArc {n k : ℕ} (a : Fin k ↪o Fin n) (i : Fin k) :
    a (arcNext i) ∈ closedArc a i :=
  mem_closedArc_iff.mpr (Or.inr (Or.inl rfl))

lemma arcFinset_subset_closedArc {n k : ℕ} (a : Fin k ↪o Fin n) (i : Fin k) :
    arcFinset a i ⊆ closedArc a i := fun _ hx ↦
  mem_closedArc_iff.mpr (Or.inr (Or.inr hx))

lemma orderEmb_notMem_arcFinset {n k : ℕ} (a : Fin k ↪o Fin n) (i j : Fin k) :
    a j ∉ arcFinset a i := by
  intro hx
  by_cases hi : i.val + 1 < k
  · rcases (mem_arcFinset_of_lt hi).mp hx with ⟨h1, h2⟩
    rw [a.lt_iff_lt, Fin.lt_def] at h1 h2
    dsimp at h2; omega
  · have := i.isLt
    have := j.isLt
    rcases (mem_arcFinset_of_last hi).mp hx with h1 | h2
    · rw [a.lt_iff_lt, Fin.lt_def] at h1; omega
    · rw [a.lt_iff_lt, Fin.lt_def] at h2; dsimp at h2; omega

lemma disjoint_arcFinset {n k : ℕ} (a : Fin k ↪o Fin n) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (arcFinset a i) (arcFinset a j) := by
  wlog hij_lt : i < j generalizing i j
  · exact (this hij.symm ((lt_or_gt_of_ne hij).resolve_left hij_lt)).symm
  rw [Finset.disjoint_left]
  intro x hxi hxj
  have hi_lt : i.val + 1 < k := by have := j.isLt; rw [Fin.lt_def] at hij_lt; omega
  rcases (mem_arcFinset_of_lt hi_lt).mp hxi with ⟨hix, hxi1⟩
  have hle_ij : ⟨i.val + 1, hi_lt⟩ ≤ j :=
    Fin.le_def.mpr (by rw [Fin.lt_def] at hij_lt; exact hij_lt)
  have hle_0i : ⟨0, i.pos⟩ ≤ i := Fin.le_def.mpr (Nat.zero_le _)
  by_cases hj_lt : j.val + 1 < k
  · rcases (mem_arcFinset_of_lt hj_lt).mp hxj with ⟨hjx, _⟩
    exact lt_asymm hxi1 ((a.le_iff_le.mpr hle_ij).trans_lt hjx)
  · rcases (mem_arcFinset_of_last hj_lt).mp hxj with hjx | hx0
    · exact lt_asymm hxi1 ((a.le_iff_le.mpr hle_ij).trans_lt hjx)
    · exact lt_asymm hx0 ((a.le_iff_le.mpr hle_0i).trans_lt hix)

lemma pairwiseDisjoint_arcFinset {n k : ℕ} (a : Fin k ↪o Fin n) :
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) (arcFinset a) := fun _ _ _ _ hij ↦
  disjoint_arcFinset a hij

lemma exists_mem_arcFinset_of_notMem_range {n k : ℕ} (a : Fin k ↪o Fin n) (hk : 0 < k)
    {x : Fin n} (hx : ∀ j : Fin k, a j ≠ x) : ∃ i : Fin k, x ∈ arcFinset a i := by
  let S : Finset (Fin k) := Finset.univ.filter fun j ↦ a j < x
  by_cases hS : S.Nonempty
  · refine ⟨S.max' hS, ?_⟩
    have hax : a (S.max' hS) < x := (Finset.mem_filter.mp (S.max'_mem hS)).2
    by_cases hi : (S.max' hS).val + 1 < k
    · rw [mem_arcFinset_of_lt hi]
      refine ⟨hax, ?_⟩
      have hnot : ⟨(S.max' hS).val + 1, hi⟩ ∉ S := fun hm ↦ by
        have hle := S.le_max' _ hm
        rw [Fin.le_def] at hle; dsimp at hle; omega
      have hnotlt : ¬ a ⟨(S.max' hS).val + 1, hi⟩ < x := fun hlt ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      exact lt_of_le_of_ne (not_lt.mp hnotlt) (hx _).symm
    · exact (mem_arcFinset_of_last hi).mpr (Or.inl hax)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hnotlt : ¬ a ⟨0, hk⟩ < x := fun hlt ↦ by
      have hm : (⟨0, hk⟩ : Fin k) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      rw [hS] at hm; simp at hm
    have hx0 : x < a ⟨0, hk⟩ := lt_of_le_of_ne (not_lt.mp hnotlt) (hx _).symm
    have hlast : ¬ (k - 1) + 1 < k := by omega
    exact ⟨⟨k - 1, by omega⟩, (mem_arcFinset_of_last hlast).mpr (Or.inr hx0)⟩

lemma orderEmb_image_eq {n : ℕ} {H : SimpleGraph (Fin n)} (F : InteriorFace H) :
    Finset.univ.image F.orderEmb = F.1 := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ F.orderEmb_mem i, fun hx ↦ F.exists_orderEmb_eq hx⟩

lemma compl_eq_biUnion_arcFinset {n : ℕ} {H : SimpleGraph (Fin n)} (F : InteriorFace H) :
    Finset.univ \ F.1 = Finset.univ.biUnion (arcFinset F.orderEmb) := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion]
  constructor
  · intro hx
    refine exists_mem_arcFinset_of_notMem_range F.orderEmb (by have := F.2.1; omega) ?_
    intro j hj
    exact hx (hj ▸ F.orderEmb_mem j)
  · rintro ⟨i, hi⟩ hxF
    obtain ⟨j, hj⟩ := F.exists_orderEmb_eq hxF
    exact orderEmb_notMem_arcFinset F.orderEmb i j (hj.symm ▸ hi)

theorem card_face_add_sum_arcFinset {n : ℕ} {H : SimpleGraph (Fin n)} (F : InteriorFace H) :
    F.1.card + ∑ i : Fin F.1.card, (arcFinset F.orderEmb i).card = n := by
  have hdisj :
      Set.PairwiseDisjoint (Finset.univ : Finset (Fin F.1.card)) (arcFinset F.orderEmb) :=
    pairwiseDisjoint_arcFinset F.orderEmb
  have hsum : (Finset.univ \ F.1).card = ∑ i : Fin F.1.card, (arcFinset F.orderEmb i).card := by
    rw [compl_eq_biUnion_arcFinset F, Finset.card_biUnion (fun i _ j _ hij ↦
      hdisj (Finset.mem_univ i) (Finset.mem_univ j) hij)]
  have hsdiff : (Finset.univ \ F.1).card = n - F.1.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hle : F.1.card ≤ n := by
    simpa using Finset.card_le_univ F.1
  omega

/-- No edge of a non-crossing graph `H` leaves a closed outer arc `closedArc F.orderEmb i` from
its strict interior `arcFinset F.orderEmb i`. -/
theorem not_adj_of_mem_arcFinset_notMem_closedArc {n : ℕ} {H : SimpleGraph (Fin n)}
    (hNC : H.HasNoncrossingEdges) (F : InteriorFace H) (i : Fin F.1.card)
    {x y : Fin n} (hx : x ∈ arcFinset F.orderEmb i) (hadj : H.Adj x y) :
    y ∈ closedArc F.orderEmb i := by
  by_contra hy
  have hne_ai : x ≠ F.orderEmb i := fun h ↦
    orderEmb_notMem_arcFinset F.orderEmb i i (h ▸ hx)
  have hne_aj : x ≠ F.orderEmb (arcNext i) := fun h ↦
    orderEmb_notMem_arcFinset F.orderEmb i (arcNext i) (h ▸ hx)
  have hy_ai : y ≠ F.orderEmb i := fun h ↦ hy (mem_closedArc_iff.mpr (Or.inl h))
  have hy_aj : y ≠ F.orderEmb (arcNext i) := fun h ↦
    hy (mem_closedArc_iff.mpr (Or.inr (Or.inl h)))
  let W : H.Walk x y := Walk.cons hadj Walk.nil
  have hsupp : ∀ z ∈ W.support, z = x ∨ z = y := by
    intro z hz
    simp only [W, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    exact hz
  have hnot_ai : F.orderEmb i ∉ W.support := fun hm ↦
    (hsupp _ hm).elim (fun h ↦ hne_ai h.symm) (fun h ↦ hy_ai h.symm)
  have hnot_aj : F.orderEmb (arcNext i) ∉ W.support := fun hm ↦
    (hsupp _ hm).elim (fun h ↦ hne_aj h.symm) (fun h ↦ hy_aj h.symm)
  have hadj_ij : H.Adj (F.orderEmb i) (F.orderEmb (arcNext i)) := by
    simpa [arcNext_def] using F.adj_orderEmb_succ hNC i
  by_cases hi : i.val + 1 < F.1.card
  · have hilt : i < arcNext i := by
      rw [arcNext_of_lt hi, Fin.lt_def]; dsimp; omega
    have hlt_a : F.orderEmb i < F.orderEmb (arcNext i) := F.orderEmb.lt_iff_lt.mpr hilt
    have hwalk := hasNoncrossingEdges_mem_Ioo_of_walk hNC hlt_a hadj_ij W hnot_ai hnot_aj
    have hx_Ioo : F.orderEmb i < x ∧ x < F.orderEmb (arcNext i) := by
      rw [arcNext_of_lt hi]; exact (mem_arcFinset_of_lt hi).mp hx
    have hy_Ioo : F.orderEmb i < y ∧ y < F.orderEmb (arcNext i) := hwalk.mp hx_Ioo
    rw [arcNext_of_lt hi] at hy_Ioo
    exact hy (mem_closedArc_iff.mpr (Or.inr (Or.inr ((mem_arcFinset_of_lt hi).mpr hy_Ioo))))
  · have h3 : 3 ≤ F.1.card := F.2.1
    have hjlt : arcNext i < i := by
      rw [arcNext_of_last hi, Fin.lt_def]; dsimp; have := i.isLt; omega
    have hlt_a : F.orderEmb (arcNext i) < F.orderEmb i := F.orderEmb.lt_iff_lt.mpr hjlt
    have hwalk := hasNoncrossingEdges_mem_Ioo_of_walk hNC hlt_a hadj_ij.symm W hnot_aj hnot_ai
    have hy_not_arc : ¬ (F.orderEmb i < y ∨ y < F.orderEmb (arcNext i)) := fun h ↦ by
      rw [arcNext_of_last hi] at h
      exact hy (mem_closedArc_iff.mpr (Or.inr (Or.inr ((mem_arcFinset_of_last hi).mpr h))))
    have hy_Ioo : F.orderEmb (arcNext i) < y ∧ y < F.orderEmb i := by
      push Not at hy_not_arc
      exact ⟨lt_of_le_of_ne hy_not_arc.2 hy_aj.symm, lt_of_le_of_ne hy_not_arc.1 hy_ai⟩
    have hx_Ioo := hwalk.mpr hy_Ioo
    rcases (mem_arcFinset_of_last hi).mp hx with hx_gt | hx_lt
    · exact lt_asymm hx_gt hx_Ioo.2
    · rw [← arcNext_of_last hi] at hx_lt
      exact lt_asymm hx_lt hx_Ioo.1

lemma arcFinset_card_of_lt {n k : ℕ} {a : Fin k ↪o Fin n} {i : Fin k}
    (hi : i.val + 1 < k) :
    (arcFinset a i).card = (a ⟨i.val + 1, hi⟩).val - (a i).val - 1 := by
  have hlt : a i < a ⟨i.val + 1, hi⟩ := a.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; omega))
  rw [Fin.lt_def] at hlt
  have hbij : (arcFinset a i).card =
      (Finset.range ((a ⟨i.val + 1, hi⟩).val - (a i).val - 1)).card := by
    refine Finset.card_bij (fun x _ ↦ x.val - (a i).val - 1) (fun x hx ↦ ?_)
      (fun x hx y hy hxy ↦ ?_) (fun t ht ↦ ?_)
    · rcases (mem_arcFinset_of_lt hi).mp hx with ⟨h1, h2⟩
      rw [Fin.lt_def] at h1 h2
      rw [Finset.mem_range]; omega
    · rcases (mem_arcFinset_of_lt hi).mp hx with ⟨h1x, _⟩
      rcases (mem_arcFinset_of_lt hi).mp hy with ⟨h1y, _⟩
      rw [Fin.lt_def] at h1x h1y
      exact Fin.ext (by omega)
    · rw [Finset.mem_range] at ht
      have hlt_n := (a ⟨i.val + 1, hi⟩).isLt
      refine ⟨⟨(a i).val + 1 + t, by omega⟩, (mem_arcFinset_of_lt hi).mpr ?_, by dsimp; omega⟩
      exact ⟨Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega)⟩
  rw [hbij, Finset.card_range]

lemma arcFinset_card_of_last {n k : ℕ} {a : Fin k ↪o Fin n} (hk : 2 ≤ k) {i : Fin k}
    (hi : ¬ i.val + 1 < k) :
    (arcFinset a i).card = n - ((a i).val - (a ⟨0, i.pos⟩).val) - 1 := by
  have h0i : (⟨0, i.pos⟩ : Fin k) < i := by
    rw [Fin.lt_def]; dsimp; have := i.isLt; omega
  have hlt : a ⟨0, i.pos⟩ < a i := a.lt_iff_lt.mpr h0i
  rw [Fin.lt_def] at hlt
  have hri : (a i).val < n := (a i).isLt
  have hbij : (arcFinset a i).card =
      (Finset.range (n - ((a i).val - (a ⟨0, i.pos⟩).val) - 1)).card := by
    refine Finset.card_bij
      (fun x _ ↦ if a i < x then x.val - (a i).val - 1 else (n - 1 - (a i).val) + x.val)
      (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_) (fun t ht ↦ ?_)
    · rw [Finset.mem_range]
      rcases (mem_arcFinset_of_last hi).mp hx with hx_gt | hx_lt
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hx_gt).elim]
        have := x.isLt; rw [Fin.lt_def] at hx_gt; omega
      · have hnot : ¬ a i < x := fun h ↦ lt_asymm hx_lt (hlt.trans (Fin.lt_def.mp h))
        rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
        rw [Fin.lt_def] at hx_lt; omega
    · rcases (mem_arcFinset_of_last hi).mp hx with hx_gt | hx_lt <;>
        rcases (mem_arcFinset_of_last hi).mp hy with hy_gt | hy_lt
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hx_gt).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hy_gt).elim)] at hxy
        rw [Fin.lt_def] at hx_gt hy_gt
        exact Fin.ext (by omega)
      · have hnot : ¬ a i < y := fun h ↦ lt_asymm hy_lt (hlt.trans (Fin.lt_def.mp h))
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hx_gt).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)] at hxy
        have := x.isLt; rw [Fin.lt_def] at hx_gt hy_lt; omega
      · have hnot : ¬ a i < x := fun h ↦ lt_asymm hx_lt (hlt.trans (Fin.lt_def.mp h))
        rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hy_gt).elim)] at hxy
        have := y.isLt; rw [Fin.lt_def] at hx_lt hy_gt; omega
      · have hnotx : ¬ a i < x := fun h ↦ lt_asymm hx_lt (hlt.trans (Fin.lt_def.mp h))
        have hnoty : ¬ a i < y := fun h ↦ lt_asymm hy_lt (hlt.trans (Fin.lt_def.mp h))
        rw [ite_eq_right_iff.mpr (fun h ↦ (hnotx h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hnoty h).elim)] at hxy
        exact Fin.ext (by omega)
    · rw [Finset.mem_range] at ht
      by_cases htl : t < n - 1 - (a i).val
      · refine ⟨⟨(a i).val + 1 + t, by omega⟩,
          (mem_arcFinset_of_last hi).mpr (Or.inl (Fin.lt_def.mpr (by dsimp; omega))), ?_⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ (h (Fin.lt_def.mpr (by dsimp; omega))).elim)]
        dsimp; omega
      · refine ⟨⟨t - (n - 1 - (a i).val), by omega⟩,
          (mem_arcFinset_of_last hi).mpr (Or.inr (Fin.lt_def.mpr (by dsimp; omega))), ?_⟩
        have hnot : ¬ a i < ⟨t - (n - 1 - (a i).val), by omega⟩ := fun h ↦ by
          rw [Fin.lt_def] at h; dsimp at h; omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
        dsimp; omega
  rw [hbij, Finset.card_range]

/-! ### Parametrization of Closed and Open Outer Arcs -/

/-- Canonical cyclic parametrization of `closedArc a i` starting at `a i` and ending at
`a (arcNext i)`. -/
@[expose] def closedArcVert {n k : ℕ} (a : Fin k ↪o Fin n) (i : Fin k)
    (t : Fin ((arcFinset a i).card + 2)) : Fin n :=
  ⟨((a i).val + t.val) % n, Nat.mod_lt _ (a i).pos⟩

lemma closedArcVert_def {n k : ℕ} (a : Fin k ↪o Fin n) (i : Fin k)
    (t : Fin ((arcFinset a i).card + 2)) :
    closedArcVert a i t = ⟨((a i).val + t.val) % n, Nat.mod_lt _ (a i).pos⟩ := rfl

/-- Canonical increasing-arc parametrization of the `p i` internal vertices of `arcFinset a i`. -/
@[expose] def arcVert {n k : ℕ} (a : Fin k ↪o Fin n) (i : Fin k)
    (m : Fin (arcFinset a i).card) : Fin n :=
  closedArcVert a i ⟨m.val + 1, by omega⟩

lemma arcVert_def {n k : ℕ} (a : Fin k ↪o Fin n) (i : Fin k)
    (m : Fin (arcFinset a i).card) :
    arcVert a i m = closedArcVert a i ⟨m.val + 1, by omega⟩ := rfl

lemma closedArcVert_zero {n k : ℕ} (a : Fin k ↪o Fin n) (i : Fin k) :
    closedArcVert a i 0 = a i := by
  apply Fin.ext
  change ((a i).val + 0) % n = (a i).val
  rw [add_zero, Nat.mod_eq_of_lt (a i).isLt]

private lemma arc_card_add_one_lt {n k : ℕ} (a : Fin k ↪o Fin n) (hk : 2 ≤ k) (i : Fin k) :
    (arcFinset a i).card + 1 < n := by
  by_cases hi : i.val + 1 < k
  · rw [arcFinset_card_of_lt hi]
    have hlt : a i < a ⟨i.val + 1, hi⟩ := a.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; omega))
    rw [Fin.lt_def] at hlt
    have := (a ⟨i.val + 1, hi⟩).isLt
    omega
  · rw [arcFinset_card_of_last hk hi]
    have hlt : a ⟨0, i.pos⟩ < a i :=
      a.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; have := i.isLt; omega))
    rw [Fin.lt_def] at hlt
    have := (a i).isLt
    omega

lemma closedArcVert_last {n k : ℕ} {a : Fin k ↪o Fin n} (hk : 2 ≤ k) (i : Fin k) :
    closedArcVert a i ⟨(arcFinset a i).card + 1, by omega⟩ = a (arcNext i) := by
  apply Fin.ext
  change ((a i).val + ((arcFinset a i).card + 1)) % n = (a (arcNext i)).val
  by_cases hi : i.val + 1 < k
  · rw [arcFinset_card_of_lt hi, arcNext_of_lt hi]
    have hlt : a i < a ⟨i.val + 1, hi⟩ := a.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; omega))
    rw [Fin.lt_def] at hlt
    rw [show (a i).val + ((a ⟨i.val + 1, hi⟩).val - (a i).val - 1 + 1) =
        (a ⟨i.val + 1, hi⟩).val by omega, Nat.mod_eq_of_lt (a ⟨i.val + 1, hi⟩).isLt]
  · rw [arcFinset_card_of_last hk hi, arcNext_of_last hi]
    have hlt : a ⟨0, i.pos⟩ < a i :=
      a.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; have := i.isLt; omega))
    rw [Fin.lt_def] at hlt
    have := (a i).isLt
    rw [show (a i).val + (n - ((a i).val - (a ⟨0, i.pos⟩).val) - 1 + 1) =
        n + (a ⟨0, i.pos⟩).val by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (a ⟨0, i.pos⟩).isLt]

lemma closedArcVert_mem_arcFinset {n k : ℕ} {a : Fin k ↪o Fin n} (hk : 2 ≤ k) (i : Fin k)
    {t : Fin ((arcFinset a i).card + 2)} (ht1 : 1 ≤ t.val) (ht2 : t.val ≤ (arcFinset a i).card) :
    closedArcVert a i t ∈ arcFinset a i := by
  by_cases hi : i.val + 1 < k
  · have ht2' : t.val ≤ (a ⟨i.val + 1, hi⟩).val - (a i).val - 1 :=
      ht2.trans_eq (arcFinset_card_of_lt hi)
    have hlt : a i < a ⟨i.val + 1, hi⟩ := a.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; omega))
    rw [Fin.lt_def] at hlt
    have hlt_n := (a ⟨i.val + 1, hi⟩).isLt
    rw [mem_arcFinset_of_lt hi]
    have hval : (closedArcVert a i t).val = (a i).val + t.val := by
      change ((a i).val + t.val) % n = (a i).val + t.val
      exact Nat.mod_eq_of_lt (by omega)
    exact ⟨Fin.lt_def.mpr (by rw [hval]; omega), Fin.lt_def.mpr (by rw [hval]; omega)⟩
  · have ht2' : t.val ≤ n - ((a i).val - (a ⟨0, i.pos⟩).val) - 1 :=
      ht2.trans_eq (arcFinset_card_of_last hk hi)
    have hlt : a ⟨0, i.pos⟩ < a i :=
      a.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; have := i.isLt; omega))
    rw [Fin.lt_def] at hlt
    have hri := (a i).isLt
    rw [mem_arcFinset_of_last hi]
    by_cases hwrap_lt : (a i).val + t.val < n
    · have hval : (closedArcVert a i t).val = (a i).val + t.val :=
        Nat.mod_eq_of_lt hwrap_lt
      exact Or.inl (Fin.lt_def.mpr (by rw [hval]; omega))
    · have hlt2n : (a i).val + t.val < n + (a ⟨0, i.pos⟩).val := by omega
      have hval : (closedArcVert a i t).val = (a i).val + t.val - n := by
        change ((a i).val + t.val) % n = (a i).val + t.val - n
        conv_lhs =>
          rw [show (a i).val + t.val = n + ((a i).val + t.val - n) by omega, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      exact Or.inr (Fin.lt_def.mpr (by rw [hval]; omega))

lemma arcVert_mem {n k : ℕ} {a : Fin k ↪o Fin n} (hk : 2 ≤ k) (i : Fin k)
    (m : Fin (arcFinset a i).card) :
    arcVert a i m ∈ arcFinset a i :=
  closedArcVert_mem_arcFinset hk i (by dsimp; omega) (by dsimp; omega)

lemma closedArcVert_mem_closedArc {n k : ℕ} {a : Fin k ↪o Fin n} (hk : 2 ≤ k) (i : Fin k)
    (t : Fin ((arcFinset a i).card + 2)) :
    closedArcVert a i t ∈ closedArc a i := by
  by_cases ht0 : t.val = 0
  · have ht0' : t = 0 := Fin.ext ht0
    rw [ht0', closedArcVert_zero]
    exact orderEmb_mem_closedArc a i
  · by_cases htl : t.val = (arcFinset a i).card + 1
    · have htl' : t = ⟨(arcFinset a i).card + 1, by omega⟩ := Fin.ext htl
      rw [htl', closedArcVert_last hk i]
      exact orderEmb_arcNext_mem_closedArc a i
    · have ht_lt := t.isLt
      exact arcFinset_subset_closedArc a i
        (closedArcVert_mem_arcFinset hk i (by omega) (by omega))

private lemma eq_of_add_mod_eq_of_sub_lt {n A B : ℕ} (hAB : A ≤ B)
    (hsub : B - A < n) (hmod : A % n = B % n) : A = B := by
  have hA : A / n * n + A % n = A := by simpa [Nat.mul_comm] using Nat.div_add_mod A n
  have hB : B / n * n + B % n = B := by simpa [Nat.mul_comm] using Nat.div_add_mod B n
  have hdiv : A / n ≤ B / n := Nat.div_le_div_right hAB
  have hmul : (B / n - A / n) * n = B - A := by
    rw [Nat.sub_mul]
    omega
  by_contra hne
  have hlt : A / n < B / n := by
    rcases lt_or_eq_of_le hdiv with h | heq
    · exact h
    · exact absurd (by rw [← hA, ← hB, heq, hmod]) hne
  have hge : n ≤ (B / n - A / n) * n := by
    simpa using Nat.mul_le_mul_right n (by omega : 1 ≤ B / n - A / n)
  omega

lemma closedArcVert_injective {n k : ℕ} {a : Fin k ↪o Fin n} (hk : 2 ≤ k) (i : Fin k) :
    Function.Injective (closedArcVert a i) := by
  intro t₁ t₂ h
  have hmod : ((a i).val + t₁.val) % n = ((a i).val + t₂.val) % n := congrArg Fin.val h
  have hlt := arc_card_add_one_lt a hk i
  have ht₁ := t₁.isLt
  have ht₂ := t₂.isLt
  apply Fin.ext
  rcases le_total t₁.val t₂.val with h12 | h21
  · exact Nat.add_left_cancel (eq_of_add_mod_eq_of_sub_lt (by omega) (by omega) hmod)
  · exact (Nat.add_left_cancel (eq_of_add_mod_eq_of_sub_lt (by omega) (by omega) hmod.symm)).symm

lemma arcVert_injective {n k : ℕ} {a : Fin k ↪o Fin n} (hk : 2 ≤ k) (i : Fin k) :
    Function.Injective (arcVert a i) := fun m₁ m₂ h ↦ by
  have h' := closedArcVert_injective hk i h
  exact Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega)

lemma exists_arcVert_eq {n k : ℕ} {a : Fin k ↪o Fin n} (hk : 2 ≤ k) (i : Fin k)
    {x : Fin n} (hx : x ∈ arcFinset a i) :
    ∃ m : Fin (arcFinset a i).card, arcVert a i m = x := by
  by_cases hi : i.val + 1 < k
  · rcases (mem_arcFinset_of_lt hi).mp hx with ⟨h1, h2⟩
    rw [Fin.lt_def] at h1 h2
    have hm_lt : x.val - (a i).val - 1 < (arcFinset a i).card := by
      rw [arcFinset_card_of_lt hi]; omega
    refine ⟨⟨x.val - (a i).val - 1, hm_lt⟩, Fin.ext ?_⟩
    change ((a i).val + (x.val - (a i).val - 1 + 1)) % n = x.val
    rw [show (a i).val + (x.val - (a i).val - 1 + 1) = x.val by omega, Nat.mod_eq_of_lt x.isLt]
  · rcases (mem_arcFinset_of_last hi).mp hx with hgt | hlt
    · rw [Fin.lt_def] at hgt
      have h0i : a ⟨0, i.pos⟩ < a i :=
        a.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; have := i.isLt; omega))
      rw [Fin.lt_def] at h0i
      have hcard := arcFinset_card_of_last (a := a) hk hi
      have hxi := x.isLt
      have hm_lt : x.val - (a i).val - 1 < (arcFinset a i).card := by omega
      refine ⟨⟨x.val - (a i).val - 1, hm_lt⟩, Fin.ext ?_⟩
      change ((a i).val + (x.val - (a i).val - 1 + 1)) % n = x.val
      rw [show (a i).val + (x.val - (a i).val - 1 + 1) = x.val by omega, Nat.mod_eq_of_lt x.isLt]
    · rw [Fin.lt_def] at hlt
      have h0i : a ⟨0, i.pos⟩ < a i :=
        a.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; have := i.isLt; omega))
      rw [Fin.lt_def] at h0i
      have hcard := arcFinset_card_of_last (a := a) hk hi
      have hri := (a i).isLt
      have hm_lt : n - 1 - (a i).val + x.val < (arcFinset a i).card := by omega
      refine ⟨⟨n - 1 - (a i).val + x.val, hm_lt⟩, Fin.ext ?_⟩
      change ((a i).val + (n - 1 - (a i).val + x.val + 1)) % n = x.val
      rw [show (a i).val + (n - 1 - (a i).val + x.val + 1) = n + x.val by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt x.isLt]

lemma exists_closedArcVert_eq {n k : ℕ} {a : Fin k ↪o Fin n} (hk : 2 ≤ k) (i : Fin k)
    {x : Fin n} (hx : x ∈ closedArc a i) :
    ∃ t : Fin ((arcFinset a i).card + 2), closedArcVert a i t = x := by
  rcases mem_closedArc_iff.mp hx with rfl | rfl | hx_arc
  · exact ⟨0, closedArcVert_zero a i⟩
  · exact ⟨⟨(arcFinset a i).card + 1, by omega⟩, closedArcVert_last hk i⟩
  · obtain ⟨m, rfl⟩ := exists_arcVert_eq hk i hx_arc
    exact ⟨⟨m.val + 1, by omega⟩, rfl⟩

lemma sum_arcFinset_eq_sum_arcVert {n k : ℕ} {M : Type*} [AddCommMonoid M]
    {a : Fin k ↪o Fin n} (hk : 2 ≤ k) (i : Fin k) (f : Fin n → M) :
    ∑ x ∈ arcFinset a i, f x = ∑ m : Fin (arcFinset a i).card, f (arcVert a i m) := by
  refine (Finset.sum_bij (fun m _ ↦ arcVert a i m)
    (fun m _ ↦ arcVert_mem hk i m)
    (fun m₁ _ m₂ _ h ↦ arcVert_injective hk i h)
    (fun x hx ↦ let ⟨m, hm⟩ := exists_arcVert_eq hk i hx; ⟨m, Finset.mem_univ m, hm⟩)
    (fun _ _ ↦ rfl)).symm

theorem sum_univ_eq_sum_face_add_sum_arcVert {n : ℕ} {M : Type*} [AddCommMonoid M]
    {H : SimpleGraph (Fin n)} (F : InteriorFace H) (f : Fin n → M) :
    ∑ x : Fin n, f x =
      (∑ j : Fin F.1.card, f (F.orderEmb j)) +
        ∑ i : Fin F.1.card, ∑ m : Fin (arcFinset F.orderEmb i).card,
          f (arcVert F.orderEmb i m) := by
  have hsplit : ∑ x : Fin n, f x = (∑ x ∈ F.1, f x) + ∑ x ∈ Finset.univ \ F.1, f x := by
    rw [← Finset.sum_sdiff (Finset.subset_univ F.1), add_comm]
  have hface : ∑ x ∈ F.1, f x = ∑ j : Fin F.1.card, f (F.orderEmb j) := by
    conv_lhs => rw [← orderEmb_image_eq F]
    exact Finset.sum_image (fun j₁ _ j₂ _ h ↦ F.orderEmb.injective h)
  have harcs : ∑ x ∈ Finset.univ \ F.1, f x =
      ∑ i : Fin F.1.card, ∑ m : Fin (arcFinset F.orderEmb i).card,
        f (arcVert F.orderEmb i m) := by
    rw [compl_eq_biUnion_arcFinset F,
      Finset.sum_biUnion (fun i _ j _ hij ↦ disjoint_arcFinset F.orderEmb hij)]
    exact Finset.sum_congr rfl fun i _ ↦
      sum_arcFinset_eq_sum_arcVert (by have := F.2.1; omega) i f
  rw [hsplit, hface, harcs]

private lemma closedArcVert_succ_eq_add_one {n k : ℕ} [NeZero n] (a : Fin k ↪o Fin n) (i : Fin k)
    (hn : 2 ≤ n) (t : Fin ((arcFinset a i).card + 2))
    (ht : t.val + 1 < (arcFinset a i).card + 2) :
    closedArcVert a i ⟨t.val + 1, ht⟩ = closedArcVert a i t + 1 := by
  have h1 : (1 : Fin n).val = 1 := fin_val_one (by omega)
  apply Fin.ext
  change ((a i).val + (t.val + 1)) % n = (((a i).val + t.val) % n + (1 : Fin n).val) % n
  rw [h1, ← add_assoc, Nat.add_mod ((a i).val + t.val) 1 n, Nat.mod_eq_of_lt (by omega : 1 < n)]

lemma closedArcVert_adj_succ {n : ℕ} {H : SimpleGraph (Fin n)} (hn : 3 ≤ n)
    (hNI : H.IsNoncrossingInterval) (hwrap : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩)
    {k : ℕ} (a : Fin k ↪o Fin n) (i : Fin k) (t : Fin ((arcFinset a i).card + 2))
    (ht : t.val + 1 < (arcFinset a i).card + 2) :
    H.Adj (closedArcVert a i t) (closedArcVert a i ⟨t.val + 1, ht⟩) := by
  have : NeZero n := ⟨by omega⟩
  rw [closedArcVert_succ_eq_add_one a i (by omega) t ht]
  exact isNoncrossingInterval_cycleGraph_le hn hNI hwrap
    (TauCeti.cycleGraph_adj_add_one hn (closedArcVert a i t))

private lemma fin_add_one_eq_of_lt {m : ℕ} [NeZero m] (hm : 2 ≤ m) {s : Fin m}
    (hs : s.val + 1 < m) : s + 1 = ⟨s.val + 1, hs⟩ := by
  apply Fin.ext
  change (s.val + (1 : Fin m).val) % m = s.val + 1
  rw [fin_val_one (by omega), Nat.mod_eq_of_lt hs]

private lemma fin_add_one_eq_zero_of_last {m : ℕ} [NeZero m] (hm : 2 ≤ m) {s : Fin m}
    (hs : ¬ s.val + 1 < m) : s = ⟨m - 1, by omega⟩ ∧ s + 1 = 0 := by
  have hs_lt := s.isLt
  have hs_val : s.val = m - 1 := by omega
  refine ⟨Fin.ext hs_val, Fin.ext ?_⟩
  change (s.val + (1 : Fin m).val) % m = 0
  rw [fin_val_one (by omega), hs_val, show m - 1 + 1 = m by omega, Nat.mod_self]

/-- The outer-arc graph homomorphism from `cycleGraph (p i + 2)` onto
`H.induce (closedArc a i)`. -/
def closedArcVertHom {n : ℕ} {H : SimpleGraph (Fin n)} (hn : 3 ≤ n)
    (hNI : H.IsNoncrossingInterval) (hwrap : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩)
    (F : InteriorFace H) (i : Fin F.1.card) :
    cycleGraph ((arcFinset F.orderEmb i).card + 2) →g
      H.induce (closedArc F.orderEmb i : Set (Fin n)) where
  toFun t :=
    ⟨closedArcVert F.orderEmb i t,
      Finset.mem_coe.mpr (closedArcVert_mem_closedArc (by have := F.2.1; omega) i t)⟩
  map_rel' := @fun u v huv ↦ by
    have hp2 : 2 ≤ (arcFinset F.orderEmb i).card + 2 := by omega
    have hstep : ∀ s : Fin ((arcFinset F.orderEmb i).card + 2),
        H.Adj (closedArcVert F.orderEmb i s) (closedArcVert F.orderEmb i (s + 1)) := by
      intro s
      by_cases hs : s.val + 1 < (arcFinset F.orderEmb i).card + 2
      · rw [fin_add_one_eq_of_lt hp2 hs]
        exact closedArcVert_adj_succ hn hNI hwrap F.orderEmb i s hs
      · obtain ⟨hs_last, hs1_zero⟩ := fin_add_one_eq_zero_of_last hp2 hs
        have h_last_eq : (⟨(arcFinset F.orderEmb i).card + 2 - 1, by omega⟩ :
            Fin ((arcFinset F.orderEmb i).card + 2)) =
            ⟨(arcFinset F.orderEmb i).card + 1, by omega⟩ := Fin.ext rfl
        rw [hs1_zero, hs_last, h_last_eq, closedArcVert_last (by have := F.2.1; omega) i,
          closedArcVert_zero]
        simpa [arcNext_def] using (F.adj_orderEmb_succ hNI.hasNoncrossingEdges i).symm
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with rfl | rfl
    · exact hstep u
    · exact (hstep v).symm

end ArcPartition

/-! ### Component and Weak-Dual Branch-Weight Correspondence -/

section ComponentsAndBranchWeight

private lemma exists_walk_closedArcVert_of_add {n : ℕ} {H : SimpleGraph (Fin n)} (hn : 3 ≤ n)
    (hNI : H.IsNoncrossingInterval) (hwrap : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩)
    {k : ℕ} (a : Fin k ↪o Fin n) (i : Fin k) (hk : 2 ≤ k) (t₁ d : ℕ)
    (h1 : 1 ≤ t₁) (h2 : t₁ + d ≤ (arcFinset a i).card) :
    ∃ W : (H.induce (arcFinset a i : Set (Fin n))).Walk
      ⟨closedArcVert a i ⟨t₁, by omega⟩,
        Finset.mem_coe.mpr (closedArcVert_mem_arcFinset hk i
          (t := ⟨t₁, by omega⟩) (by dsimp; omega) (by dsimp; omega))⟩
      ⟨closedArcVert a i ⟨t₁ + d, by omega⟩,
        Finset.mem_coe.mpr (closedArcVert_mem_arcFinset hk i
          (t := ⟨t₁ + d, by omega⟩) (by dsimp; omega) (by dsimp; omega))⟩,
      W.length = d := by
  induction d with
  | zero => exact ⟨Walk.nil, rfl⟩
  | succ d ih =>
    obtain ⟨W, hW⟩ := ih (by omega)
    have hstep : (H.induce (arcFinset a i : Set (Fin n))).Adj
        ⟨closedArcVert a i ⟨t₁ + d, by omega⟩,
          Finset.mem_coe.mpr (closedArcVert_mem_arcFinset hk i
            (t := ⟨t₁ + d, by omega⟩) (by dsimp; omega) (by dsimp; omega))⟩
        ⟨closedArcVert a i ⟨t₁ + d + 1, by omega⟩,
          Finset.mem_coe.mpr (closedArcVert_mem_arcFinset hk i
            (t := ⟨t₁ + d + 1, by omega⟩) (by dsimp; omega) (by dsimp; omega))⟩ :=
      closedArcVert_adj_succ hn hNI hwrap a i ⟨t₁ + d, by omega⟩ (by dsimp; omega)
    exact ⟨W.concat hstep, by rw [Walk.length_concat, hW]⟩

private lemma exists_walk_closedArcVert_of_le {n : ℕ} {H : SimpleGraph (Fin n)} (hn : 3 ≤ n)
    (hNI : H.IsNoncrossingInterval) (hwrap : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩)
    {k : ℕ} (a : Fin k ↪o Fin n) (i : Fin k) (hk : 2 ≤ k) (t₁ t₂ : ℕ)
    (h12 : t₁ ≤ t₂) (h1 : 1 ≤ t₁) (h2 : t₂ ≤ (arcFinset a i).card) :
    ∃ W : (H.induce (arcFinset a i : Set (Fin n))).Walk
      ⟨closedArcVert a i ⟨t₁, by omega⟩,
        Finset.mem_coe.mpr (closedArcVert_mem_arcFinset hk i
          (t := ⟨t₁, by omega⟩) (by dsimp; omega) (by dsimp; omega))⟩
      ⟨closedArcVert a i ⟨t₂, by omega⟩,
        Finset.mem_coe.mpr (closedArcVert_mem_arcFinset hk i
          (t := ⟨t₂, by omega⟩) (by dsimp; omega) (by dsimp; omega))⟩,
      W.length = t₂ - t₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  obtain ⟨W, hW⟩ := exists_walk_closedArcVert_of_add hn hNI hwrap a i hk t₁ d h1 h2
  exact ⟨W, by omega⟩

/-- Every nonempty strict outer arc `arcFinset a i` induces a connected subgraph of `H`. -/
theorem connected_induce_arcFinset {n : ℕ} {H : SimpleGraph (Fin n)} (hn : 3 ≤ n)
    (hNI : H.IsNoncrossingInterval) (hwrap : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩)
    {k : ℕ} (a : Fin k ↪o Fin n) (hk : 2 ≤ k) (i : Fin k)
    (hp : 0 < (arcFinset a i).card) :
    (H.induce (arcFinset a i : Set (Fin n))).Connected := by
  have : Nonempty (arcFinset a i : Set (Fin n)) :=
    ⟨⟨arcVert a i ⟨0, hp⟩, Finset.mem_coe.mpr (arcVert_mem hk i ⟨0, hp⟩)⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨mx, hmx⟩ := exists_arcVert_eq hk i (Finset.mem_coe.mp x.2)
  obtain ⟨my, hmy⟩ := exists_arcVert_eq hk i (Finset.mem_coe.mp y.2)
  let b : (arcFinset a i : Set (Fin n)) :=
    ⟨closedArcVert a i ⟨1, by omega⟩, Finset.mem_coe.mpr (arcVert_mem hk i ⟨0, hp⟩)⟩
  have hreach_x : (H.induce (arcFinset a i : Set (Fin n))).Reachable b x := by
    obtain ⟨W, _⟩ := exists_walk_closedArcVert_of_le hn hNI hwrap a i hk 1 (mx.val + 1)
      (by omega) le_rfl (by omega)
    have hx_eq : (⟨closedArcVert a i ⟨mx.val + 1, by omega⟩,
        Finset.mem_coe.mpr (arcVert_mem hk i mx)⟩ : (arcFinset a i : Set (Fin n))) = x :=
      Subtype.ext hmx
    exact ⟨hx_eq ▸ W⟩
  have hreach_y : (H.induce (arcFinset a i : Set (Fin n))).Reachable b y := by
    obtain ⟨W, _⟩ := exists_walk_closedArcVert_of_le hn hNI hwrap a i hk 1 (my.val + 1)
      (by omega) le_rfl (by omega)
    have hy_eq : (⟨closedArcVert a i ⟨my.val + 1, by omega⟩,
        Finset.mem_coe.mpr (arcVert_mem hk i my)⟩ : (arcFinset a i : Set (Fin n))) = y :=
      Subtype.ext hmy
    exact ⟨hy_eq ▸ W⟩
  exact hreach_x.symm.trans hreach_y

private lemma mem_arcFinset_of_walk_compl {n : ℕ} {H : SimpleGraph (Fin n)}
    (hNC : H.HasNoncrossingEdges) (F : InteriorFace H) (i : Fin F.1.card)
    {u v : (F.1ᶜ : Set (Fin n))} (W : (H.induce (F.1ᶜ : Set (Fin n))).Walk u v)
    (hu : u.1 ∈ arcFinset F.orderEmb i) : v.1 ∈ arcFinset F.orderEmb i := by
  induction W with
  | nil => exact hu
  | @cons a b c hab _ ih =>
    have hb_closed : b.1 ∈ closedArc F.orderEmb i :=
      not_adj_of_mem_arcFinset_notMem_closedArc hNC F i hu hab
    have hb_arc : b.1 ∈ arcFinset F.orderEmb i := by
      rcases mem_closedArc_iff.mp hb_closed with h | h | h
      · exact False.elim (b.2 (h ▸ F.orderEmb_mem i))
      · exact False.elim (b.2 (h ▸ F.orderEmb_mem (arcNext i)))
      · exact h
    exact ih hb_arc

private lemma walk_induce_compl_of_arcFinset {n : ℕ} {H : SimpleGraph (Fin n)} (hn : 3 ≤ n)
    (hNI : H.IsNoncrossingInterval) (hwrap : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩)
    (F : InteriorFace H) (i : Fin F.1.card) (hp : 0 < (arcFinset F.orderEmb i).card)
    {x y : Fin n} (hx : x ∈ arcFinset F.orderEmb i) (hy : y ∈ arcFinset F.orderEmb i) :
    ∃ (hxF : x ∈ (F.1ᶜ : Set (Fin n))) (hyF : y ∈ (F.1ᶜ : Set (Fin n))),
      (H.induce (F.1ᶜ : Set (Fin n))).Reachable ⟨x, hxF⟩ ⟨y, hyF⟩ := by
  have hk2 : 2 ≤ F.1.card := by have := F.2.1; omega
  have hnotF : ∀ z ∈ arcFinset F.orderEmb i, z ∈ (F.1ᶜ : Set (Fin n)) := fun z hz hzF ↦ by
    obtain ⟨j, hj⟩ := F.exists_orderEmb_eq hzF
    exact orderEmb_notMem_arcFinset F.orderEmb i j (hj.symm ▸ hz)
  have hxF := hnotF x hx
  have hyF := hnotF y hy
  refine ⟨hxF, hyF, ?_⟩
  have hconn := connected_induce_arcFinset hn hNI hwrap F.orderEmb hk2 i hp
  obtain ⟨W⟩ := hconn.preconnected ⟨x, Finset.mem_coe.mpr hx⟩ ⟨y, Finset.mem_coe.mpr hy⟩
  let incl : H.induce (arcFinset F.orderEmb i : Set (Fin n)) →g H.induce (F.1ᶜ : Set (Fin n)) :=
    { toFun := fun z ↦ ⟨z.1, hnotF z.1 (Finset.mem_coe.mp z.2)⟩
      map_rel' := id }
  exact ⟨W.map incl⟩

/-- Every connected component of `H - F.1` corresponds to a unique nonempty outer arc
`arcFinset F.orderEmb i`. -/
theorem exists_arcFinset_of_connectedComponent_compl {n : ℕ} {H : SimpleGraph (Fin n)}
    (hn : 3 ≤ n) (hNI : H.IsNoncrossingInterval) (hwrap : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩)
    (F : InteriorFace H) (K : (H.induce (F.1ᶜ : Set (Fin n))).ConnectedComponent) :
    ∃! i : Fin F.1.card,
      0 < (arcFinset F.orderEmb i).card ∧
        Subtype.val '' K.supp = (arcFinset F.orderEmb i : Set (Fin n)) := by
  obtain ⟨x₀, hx₀⟩ := K.nonempty_supp
  have hx₀_sdiff : x₀.1 ∈ Finset.univ \ F.1 :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x₀.2⟩
  rw [compl_eq_biUnion_arcFinset F, Finset.mem_biUnion] at hx₀_sdiff
  obtain ⟨i, _, hxi⟩ := hx₀_sdiff
  have hp : 0 < (arcFinset F.orderEmb i).card := Finset.card_pos.mpr ⟨x₀.1, hxi⟩
  have heq : Subtype.val '' K.supp = (arcFinset F.orderEmb i : Set (Fin n)) := by
    ext y
    simp only [Set.mem_image, ConnectedComponent.mem_supp_iff, Finset.mem_coe]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hK_eq : (H.induce (F.1ᶜ : Set (Fin n))).connectedComponentMk x₀ =
          (H.induce (F.1ᶜ : Set (Fin n))).connectedComponentMk z :=
        ((ConnectedComponent.mem_supp_iff K x₀).mp hx₀).trans hz.symm
      rw [ConnectedComponent.eq] at hK_eq
      obtain ⟨W⟩ := hK_eq
      exact mem_arcFinset_of_walk_compl hNI.hasNoncrossingEdges F i W hxi
    · intro hy
      obtain ⟨_, hyF, hreach⟩ := walk_induce_compl_of_arcFinset hn hNI hwrap F i hp hxi hy
      refine ⟨⟨y, hyF⟩, ?_, rfl⟩
      rw [← ConnectedComponent.eq] at hreach
      exact hreach.symm.trans ((ConnectedComponent.mem_supp_iff K x₀).mp hx₀)
  refine ⟨i, ⟨hp, heq⟩, ?_⟩
  rintro j ⟨_, hj_eq⟩
  have hx_mem : x₀.1 ∈ (arcFinset F.orderEmb i : Set (Fin n)) ∩
      (arcFinset F.orderEmb j : Set (Fin n)) := by
    rw [← heq, ← hj_eq]
    exact ⟨⟨x₀, hx₀, rfl⟩, ⟨x₀, hx₀, rfl⟩⟩
  by_contra hij
  exact Finset.disjoint_left.mp (disjoint_arcFinset F.orderEmb (Ne.symm hij)) hx_mem.1 hx_mem.2

/-- Conversely, every nonempty outer arc `arcFinset F.orderEmb i` is the vertex set of a connected
component of `H - F.1`. -/
theorem exists_connectedComponent_of_arcFinset {n : ℕ} {H : SimpleGraph (Fin n)}
    (hn : 3 ≤ n) (hNI : H.IsNoncrossingInterval) (hwrap : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩)
    (F : InteriorFace H) (i : Fin F.1.card) (hp : 0 < (arcFinset F.orderEmb i).card) :
    ∃ K : (H.induce (F.1ᶜ : Set (Fin n))).ConnectedComponent,
      Subtype.val '' K.supp = (arcFinset F.orderEmb i : Set (Fin n)) := by
  have hk2 : 2 ≤ F.1.card := by have := F.2.1; omega
  let x₀ := arcVert F.orderEmb i ⟨0, hp⟩
  have hx₀ : x₀ ∈ arcFinset F.orderEmb i := arcVert_mem hk2 i ⟨0, hp⟩
  have hx₀F : x₀ ∈ (F.1ᶜ : Set (Fin n)) := fun hxF ↦ by
    obtain ⟨j, hj⟩ := F.exists_orderEmb_eq hxF
    exact orderEmb_notMem_arcFinset F.orderEmb i j (hj.symm ▸ hx₀)
  let K : (H.induce (F.1ᶜ : Set (Fin n))).ConnectedComponent :=
    (H.induce (F.1ᶜ : Set (Fin n))).connectedComponentMk ⟨x₀, hx₀F⟩
  obtain ⟨j, ⟨_, hj⟩, _⟩ := exists_arcFinset_of_connectedComponent_compl hn hNI hwrap F K
  have hmem_j : x₀ ∈ arcFinset F.orderEmb j := by
    have : x₀ ∈ Subtype.val '' K.supp := ⟨⟨x₀, hx₀F⟩, rfl, rfl⟩
    rw [hj] at this
    exact this
  have hij : i = j := by
    by_contra hne
    exact Finset.disjoint_left.mp (disjoint_arcFinset F.orderEmb hne) hx₀ hmem_j
  exact ⟨K, hij ▸ hj⟩

private lemma weakDual_no_triangle {V : Type*} {G : SimpleGraph V} (htree : G.IsTree)
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) : False := by
  let c : G.Walk x x := Walk.cons hxy (Walk.cons hyz (Walk.cons hzx Walk.nil))
  have h12 : s(x, y) ≠ s(y, z) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hxy.ne h1
    · exact hzx.ne h1.symm
  have h13 : s(x, y) ≠ s(z, x) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hzx.ne h1.symm
    · exact hyz.ne h2
  have h23 : s(y, z) ≠ s(z, x) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hyz.ne h1
    · exact hxy.ne h1.symm
  have hedges : c.edges.Nodup := by
    simp [c, h12, h13, h23]
  have hsupp : c.support.tail.Nodup := by
    simp [c, hxy.ne.symm, hyz.ne, hzx.ne]
  exact htree.isAcyclic c ⟨⟨⟨hedges⟩, by simp [c]⟩, hsupp⟩

private lemma exists_mem_erase_two {n : ℕ} {S : Finset (Fin n)} (hS : 3 ≤ S.card) (u v : Fin n) :
    ∃ w ∈ S, w ≠ u ∧ w ≠ v := by
  have hcard : 1 ≤ ((S.erase u).erase v).card := by
    have h1 : S.card - 1 ≤ (S.erase u).card := Finset.pred_card_le_card_erase
    have h2 : (S.erase u).card - 1 ≤ ((S.erase u).erase v).card := Finset.pred_card_le_card_erase
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase u).erase v).card)
  rw [Finset.mem_erase, Finset.mem_erase] at hw
  exact ⟨w, hw.2.2, hw.2.1, hw.1⟩

/-- For any nonempty outer arc `arcFinset F.orderEmb i`, there is an adjacent face `Fᵢ` in
`weakDual H` whose `bridgeReachSet Fᵢ F` has sum of `F'.1.card - 2` equal to
`(arcFinset F.orderEmb i).card`. -/
theorem exists_adj_weakDual_bridgeReachSet_sum_of_arcFinset {n : ℕ} {H : SimpleGraph (Fin n)}
    (hn : 3 ≤ n) (hNI : H.IsNoncrossingInterval) (hwrap : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩)
    (F : InteriorFace H) (i : Fin F.1.card) (hp : 0 < (arcFinset F.orderEmb i).card) :
    ∃ Fᵢ : InteriorFace H, (weakDual H).Adj F Fᵢ ∧
      ∑ F' ∈ (Set.toFinite ((weakDual H).bridgeReachSet Fᵢ F)).toFinset, (F'.1.card - 2) =
        (arcFinset F.orderEmb i).card := by
  have h3 : 3 ≤ F.1.card := F.2.1
  have htree := weakDual_isTree_of_isNoncrossingInterval hn hNI hwrap
  have hadj_succ : H.Adj (F.orderEmb i) (F.orderEmb (arcNext i)) := by
    simpa [arcNext_def] using F.adj_orderEmb_succ hNI.hasNoncrossingEdges i
  by_cases hi : i.val + 1 < F.1.card
  · let u := F.orderEmb i
    let v := F.orderEmb ⟨i.val + 1, hi⟩
    have huv_eq : F.orderEmb (arcNext i) = v := congrArg F.orderEmb (arcNext_of_lt hi)
    have hadj_uv : H.Adj u v := huv_eq ▸ hadj_succ
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hp
    rcases (mem_arcFinset_of_lt hi).mp hx with ⟨hux, hxv⟩
    rw [Fin.lt_def] at hux hxv
    have huv_le : u.val + 2 ≤ v.val := by omega
    have hnot : ¬ (u.val = 0 ∧ v.val + 1 = n) := by
      rintro ⟨hu0, hvn⟩
      by_cases hi0 : 0 < i.val
      · have h0lt : F.orderEmb ⟨0, i.pos⟩ < u :=
          F.orderEmb.lt_iff_lt.mpr (Fin.lt_def.mpr hi0)
        rw [Fin.lt_def] at h0lt; omega
      · have h2lt : i.val + 1 < F.1.card - 1 := by omega
        have hlt_last : v < F.orderEmb ⟨F.1.card - 1, by omega⟩ :=
          F.orderEmb.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; omega))
        rw [Fin.lt_def] at hlt_last
        have := (F.orderEmb ⟨F.1.card - 1, by omega⟩).isLt
        omega
    obtain ⟨F₁, F₂, hF₁_mem, hu₁, hv₁, hF₂_mem, hu₂, hv₂, hadj₁₂, hsum₁, _⟩ :=
      exists_adj_weakDual_bridgeReachSet_sum_of_chord hn hNI hwrap huv_le hnot hadj_uv
    have hF_mem : ∀ z ∈ F.1, z ≤ u ∨ v ≤ z := fun z hz ↦ by
      obtain ⟨j, rfl⟩ := F.exists_orderEmb_eq hz
      by_cases hji : j ≤ i
      · exact Or.inl (F.orderEmb.le_iff_le.mpr hji)
      · have hij : ⟨i.val + 1, hi⟩ ≤ j := Fin.le_def.mpr (by
          rw [Fin.le_def] at hji; dsimp; omega)
        exact Or.inr (F.orderEmb.le_iff_le.mpr hij)
    have hF₁_ne_F : F₁ ≠ F := by
      obtain ⟨w, hw, hwu, hwv⟩ := exists_mem_erase_two F₁.2.1 u v
      have hwin := hF₁_mem w hw
      have hlu : u < w := lt_of_le_of_ne hwin.1 hwu.symm
      have hrv : w < v := lt_of_le_of_ne hwin.2 hwv
      intro heq
      rw [heq] at hw
      rcases hF_mem w hw with h1 | h2
      · exact absurd (hlu.trans_le h1) (lt_irrefl _)
      · exact absurd (hrv.trans_le h2) (lt_irrefl _)
    have hF_eq : F = F₂ := by
      by_contra hne
      have huF : u ∈ F.1 := F.orderEmb_mem i
      have hvF : v ∈ F.1 := F.orderEmb_mem ⟨i.val + 1, hi⟩
      have hadj_F_F1 : (weakDual H).Adj F F₁ :=
        weakDual_adj.mpr ⟨hF₁_ne_F.symm, u, huF, hu₁, v, hvF, hv₁, by
          intro h; have := congrArg Fin.val h; omega, hadj_uv⟩
      have hadj_F2_F : (weakDual H).Adj F₂ F :=
        weakDual_adj.mpr ⟨Ne.symm hne, u, hu₂, huF, v, hv₂, hvF, by
          intro h; have := congrArg Fin.val h; omega, hadj_uv⟩
      exact weakDual_no_triangle htree hadj_F_F1 hadj₁₂ hadj_F2_F
    have hadj' : (weakDual H).Adj F F₁ := hF_eq ▸ hadj₁₂.symm
    have hsum' :
        ∑ F' ∈ (Set.toFinite ((weakDual H).bridgeReachSet F₁ F)).toFinset, (F'.1.card - 2) =
          v.val - u.val - 1 := hF_eq ▸ hsum₁
    exact ⟨F₁, hadj', hsum'.trans (arcFinset_card_of_lt hi).symm⟩
  · let u := F.orderEmb ⟨0, i.pos⟩
    let v := F.orderEmb i
    have huv_eq : F.orderEmb (arcNext i) = u := congrArg F.orderEmb (arcNext_of_last hi)
    have hadj_uv : H.Adj u v := (huv_eq ▸ hadj_succ).symm
    have hi_last : i.val = F.1.card - 1 := by have := i.isLt; omega
    have huv_le : u.val + 2 ≤ v.val := by
      have h01 : (⟨0, i.pos⟩ : Fin F.1.card) < ⟨1, by omega⟩ := Fin.lt_def.mpr (by dsimp; omega)
      have h1i : (⟨1, by omega⟩ : Fin F.1.card) < i := Fin.lt_def.mpr (by dsimp; omega)
      have h01' := Fin.lt_def.mp (F.orderEmb.lt_iff_lt.mpr h01)
      have h1i' := Fin.lt_def.mp (F.orderEmb.lt_iff_lt.mpr h1i)
      omega
    have hnot : ¬ (u.val = 0 ∧ v.val + 1 = n) := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hp
      rcases (mem_arcFinset_of_last hi).mp hx with hvx | hxu
      · rw [Fin.lt_def] at hvx
        have := x.isLt; omega
      · rw [Fin.lt_def] at hxu; omega
    obtain ⟨F₁, F₂, hF₁_mem, hu₁, hv₁, hF₂_mem, hu₂, hv₂, hadj₁₂, _, hsum₂⟩ :=
      exists_adj_weakDual_bridgeReachSet_sum_of_chord hn hNI hwrap huv_le hnot hadj_uv
    have hF_mem : ∀ z ∈ F.1, u ≤ z ∧ z ≤ v := fun z hz ↦ by
      obtain ⟨j, rfl⟩ := F.exists_orderEmb_eq hz
      refine ⟨F.orderEmb.le_iff_le.mpr (Fin.le_def.mpr (Nat.zero_le _)),
        F.orderEmb.le_iff_le.mpr (Fin.le_def.mpr (by have := j.isLt; omega))⟩
    have hF₂_ne_F : F₂ ≠ F := by
      obtain ⟨w, hw, hwu, hwv⟩ := exists_mem_erase_two F₂.2.1 u v
      have hwout := hF₂_mem w hw
      intro heq
      rw [heq] at hw
      have hwin := hF_mem w hw
      rcases hwout with h1 | h2
      · exact hwu (le_antisymm h1 hwin.1)
      · exact hwv (le_antisymm hwin.2 h2)
    have hF_eq : F = F₁ := by
      by_contra hne
      have huF : u ∈ F.1 := F.orderEmb_mem ⟨0, i.pos⟩
      have hvF : v ∈ F.1 := F.orderEmb_mem i
      have hadj_F_F1 : (weakDual H).Adj F F₁ :=
        weakDual_adj.mpr ⟨hne, u, huF, hu₁, v, hvF, hv₁, by
          intro h; have := congrArg Fin.val h; omega, hadj_uv⟩
      have hadj_F2_F : (weakDual H).Adj F₂ F :=
        weakDual_adj.mpr ⟨hF₂_ne_F, u, hu₂, huF, v, hv₂, hvF, by
          intro h; have := congrArg Fin.val h; omega, hadj_uv⟩
      exact weakDual_no_triangle htree hadj_F_F1 hadj₁₂ hadj_F2_F
    have hadj' : (weakDual H).Adj F F₂ := hF_eq ▸ hadj₁₂
    have hsum' :
        ∑ F' ∈ (Set.toFinite ((weakDual H).bridgeReachSet F₂ F)).toFinset, (F'.1.card - 2) =
          n - (v.val - u.val) - 1 := hF_eq ▸ hsum₂
    exact ⟨F₂, hadj', hsum'.trans (arcFinset_card_of_last (by omega) hi).symm⟩

/-- Each outer arc size `(arcFinset F.orderEmb i).card` is bounded above by the branch weight of
`F` in `weakDual H` under weights `G ↦ (G.1.card - 2 : ℝ)`. -/
theorem arcFinset_card_le_branchWeight {n : ℕ} {H : SimpleGraph (Fin n)}
    (hn : 3 ≤ n) (hNI : H.IsNoncrossingInterval) (hwrap : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩)
    (F : InteriorFace H) (i : Fin F.1.card) :
    ((arcFinset F.orderEmb i).card : ℝ) ≤
      branchWeight (weakDual H) (fun G ↦ ((G.1.card - 2 : ℕ) : ℝ)) F := by
  rcases Nat.eq_zero_or_pos (arcFinset F.orderEmb i).card with hp0 | hp_pos
  · rw [hp0, Nat.cast_zero]
    exact branchWeight_nonneg _ _ _
  · obtain ⟨Fᵢ, hadj, hsum⟩ :=
      exists_adj_weakDual_bridgeReachSet_sum_of_arcFinset hn hNI hwrap F i hp_pos
    have htree := weakDual_isTree_of_isNoncrossingInterval hn hNI hwrap
    have hle := (IsTree.branchWeight_le_iff_bridgeReachSet htree
      (branchWeight_nonneg (weakDual H) (fun G ↦ ((G.1.card - 2 : ℕ) : ℝ)) F)).mp le_rfl Fᵢ hadj
    have hsum_cast :
        (∑ F' ∈ (Set.toFinite ((weakDual H).bridgeReachSet Fᵢ F)).toFinset,
          ((F'.1.card - 2 : ℕ) : ℝ)) = ((arcFinset F.orderEmb i).card : ℝ) := by
      exact_mod_cast hsum
    exact hsum_cast ▸ hle

end ComponentsAndBranchWeight

/-! ### Distance Bounds Around an Interior Face -/

section ArcDistanceBounds

/-- `F.orderEmb` embeds `cycleGraph F.1.card` into `H`, so distances along `F` are bounded by
cycle distances. -/
theorem dist_orderEmb_le_cycleGraph {n : ℕ} {H : SimpleGraph (Fin n)} (F : InteriorFace H)
    (hNC : H.HasNoncrossingEdges) (j i : Fin F.1.card) :
    H.dist (F.orderEmb j) (F.orderEmb i) ≤ (cycleGraph F.1.card).dist j i := by
  let f : cycleGraph F.1.card →g H :=
    { toFun := F.orderEmb
      map_rel' := fun hij ↦ (F.adj_orderEmb_iff hNC _ _).mpr hij }
  have hk1 : 1 ≤ F.1.card := by have := F.2.1; omega
  exact Hom.dist_le f ((connected_cycleGraph hk1).preconnected j i)

private def closedArcHalf {n k : ℕ} (a : Fin k ↪o Fin n) (i : Fin k) : Finset (Fin n) :=
  insert (a i) (arcFinset a i)

private lemma mem_closedArcHalf_iff {n k : ℕ} {a : Fin k ↪o Fin n} {i : Fin k} {x : Fin n} :
    x ∈ closedArcHalf a i ↔ x = a i ∨ x ∈ arcFinset a i :=
  Finset.mem_insert

private lemma disjoint_closedArcHalf {n k : ℕ} (a : Fin k ↪o Fin n) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (closedArcHalf a i) (closedArcHalf a j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rcases mem_closedArcHalf_iff.mp hxi with rfl | hxi <;>
    rcases mem_closedArcHalf_iff.mp hxj with h | hxj
  · exact hij (a.injective h)
  · exact orderEmb_notMem_arcFinset a j i hxj
  · exact orderEmb_notMem_arcFinset a i j (h ▸ hxi)
  · exact Finset.disjoint_left.mp (disjoint_arcFinset a hij) hxi hxj

private lemma exists_mem_closedArcHalf {n : ℕ} {H : SimpleGraph (Fin n)} (F : InteriorFace H)
    (x : Fin n) : ∃ i : Fin F.1.card, x ∈ closedArcHalf F.orderEmb i := by
  by_cases hxF : x ∈ F.1
  · obtain ⟨i, hi⟩ := F.exists_orderEmb_eq hxF
    exact ⟨i, mem_closedArcHalf_iff.mpr (Or.inl hi.symm)⟩
  · have hxs : x ∈ Finset.univ \ F.1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxF⟩
    rw [compl_eq_biUnion_arcFinset F, Finset.mem_biUnion] at hxs
    obtain ⟨i, _, hi⟩ := hxs
    exact ⟨i, mem_closedArcHalf_iff.mpr (Or.inr hi)⟩

private noncomputable def arcIndex {n : ℕ} {H : SimpleGraph (Fin n)} (F : InteriorFace H)
    (x : Fin n) : Fin F.1.card :=
  Classical.choose (exists_mem_closedArcHalf F x)

private lemma mem_closedArcHalf_arcIndex {n : ℕ} {H : SimpleGraph (Fin n)} (F : InteriorFace H)
    (x : Fin n) : x ∈ closedArcHalf F.orderEmb (arcIndex F x) :=
  Classical.choose_spec (exists_mem_closedArcHalf F x)

private lemma arcIndex_eq_of_mem {n : ℕ} {H : SimpleGraph (Fin n)} (F : InteriorFace H)
    {x : Fin n} {i : Fin F.1.card} (hx : x ∈ closedArcHalf F.orderEmb i) :
    arcIndex F x = i := by
  by_contra hne
  exact Finset.disjoint_left.mp (disjoint_closedArcHalf F.orderEmb hne)
    (mem_closedArcHalf_arcIndex F x) hx

private lemma arcIndex_adj_or_eq {n : ℕ} {H : SimpleGraph (Fin n)}
    (hNC : H.HasNoncrossingEdges) (F : InteriorFace H) {x y : Fin n} (hadj : H.Adj x y) :
    arcIndex F x = arcIndex F y ∨ (cycleGraph F.1.card).Adj (arcIndex F x) (arcIndex F y) := by
  have hadj_next : ∀ r : Fin F.1.card, (cycleGraph F.1.card).Adj r (arcNext r) := fun r ↦ by
    rw [← F.adj_orderEmb_iff hNC]
    simpa [arcNext_def] using F.adj_orderEmb_succ hNC r
  have hx := mem_closedArcHalf_arcIndex F x
  have hy := mem_closedArcHalf_arcIndex F y
  rcases mem_closedArcHalf_iff.mp hx with hxr | hx_arc
  · rcases mem_closedArcHalf_iff.mp hy with hys | hy_arc
    · refine Or.inr ?_
      rw [← F.adj_orderEmb_iff hNC, ← hxr, ← hys]
      exact hadj
    · have hx_closed := not_adj_of_mem_arcFinset_notMem_closedArc hNC F (arcIndex F y) hy_arc
        hadj.symm
      rw [hxr] at hx_closed
      rcases mem_closedArc_iff.mp hx_closed with h | h | h
      · exact Or.inl (F.orderEmb.injective h)
      · exact Or.inr ((F.orderEmb.injective h) ▸ (hadj_next (arcIndex F y)).symm)
      · exact False.elim (orderEmb_notMem_arcFinset F.orderEmb _ _ h)
  · have hy_closed := not_adj_of_mem_arcFinset_notMem_closedArc hNC F (arcIndex F x) hx_arc hadj
    rcases mem_closedArc_iff.mp hy_closed with h | h | h
    · exact Or.inl (arcIndex_eq_of_mem F (mem_closedArcHalf_iff.mpr (Or.inl h))).symm
    · exact Or.inr ((arcIndex_eq_of_mem F (mem_closedArcHalf_iff.mpr (Or.inl h))) ▸
        hadj_next (arcIndex F x))
    · exact Or.inl (arcIndex_eq_of_mem F (mem_closedArcHalf_iff.mpr (Or.inr h))).symm

private lemma cycleGraph_dist_arcIndex_le_walk_length {n : ℕ} {H : SimpleGraph (Fin n)}
    (hNC : H.HasNoncrossingEdges) (F : InteriorFace H) {x y : Fin n} (W : H.Walk x y) :
    (cycleGraph F.1.card).dist (arcIndex F x) (arcIndex F y) ≤ W.length := by
  have hk1 : 1 ≤ F.1.card := by have := F.2.1; omega
  induction W with
  | nil => simp
  | @cons a b c hab _ ih =>
    rw [Walk.length_cons]
    rcases arcIndex_adj_or_eq hNC F hab with heq | hadj
    · rw [heq]; omega
    · have htri : (cycleGraph F.1.card).dist (arcIndex F a) (arcIndex F c) ≤
          (cycleGraph F.1.card).dist (arcIndex F a) (arcIndex F b) +
            (cycleGraph F.1.card).dist (arcIndex F b) (arcIndex F c) :=
        (connected_cycleGraph hk1).dist_triangle
      have h1 : (cycleGraph F.1.card).dist (arcIndex F a) (arcIndex F b) = 1 :=
        (cycleGraph F.1.card).dist_eq_one_iff_adj.mpr hadj
      omega

/-- Every walk in `H` projects onto `F` without increasing distance along
`cycleGraph F.1.card`. -/
theorem cycleGraph_dist_le_dist_orderEmb {n : ℕ} {H : SimpleGraph (Fin n)}
    (hNC : H.HasNoncrossingEdges) (F : InteriorFace H) (j i : Fin F.1.card)
    (hreach : H.Reachable (F.orderEmb j) (F.orderEmb i)) :
    (cycleGraph F.1.card).dist j i ≤ H.dist (F.orderEmb j) (F.orderEmb i) := by
  obtain ⟨W, hW⟩ := hreach.exists_walk_length_eq_dist
  have hj : arcIndex F (F.orderEmb j) = j :=
    arcIndex_eq_of_mem F (mem_closedArcHalf_iff.mpr (Or.inl rfl))
  have hi : arcIndex F (F.orderEmb i) = i :=
    arcIndex_eq_of_mem F (mem_closedArcHalf_iff.mpr (Or.inl rfl))
  simpa [hj, hi, hW] using cycleGraph_dist_arcIndex_le_walk_length hNC F W

/-- For any interior face `F` of a connected non-crossing graph `H`, distances between face
vertices in `H` coincide with distances along `cycleGraph F.1.card`. -/
theorem dist_orderEmb_eq_cycleGraph {n : ℕ} {H : SimpleGraph (Fin n)} (hn : 3 ≤ n)
    (hNI : H.IsNoncrossingInterval) (hwrap : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩)
    (F : InteriorFace H) (j i : Fin F.1.card) :
    H.dist (F.orderEmb j) (F.orderEmb i) = (cycleGraph F.1.card).dist j i := by
  have hconn : H.Connected :=
    (connected_cycleGraph (by omega : 1 ≤ n)).mono
      (isNoncrossingInterval_cycleGraph_le hn hNI hwrap)
  exact le_antisymm (dist_orderEmb_le_cycleGraph F hNI.hasNoncrossingEdges j i)
    (cycleGraph_dist_le_dist_orderEmb hNI.hasNoncrossingEdges F j i (hconn _ _))

private lemma exists_walk_closedArcVert_zero_le {n : ℕ} {H : SimpleGraph (Fin n)} (hn : 3 ≤ n)
    (hNI : H.IsNoncrossingInterval) (hwrap : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩)
    {k : ℕ} (a : Fin k ↪o Fin n) (i : Fin k)
    (t : ℕ) (ht : t < (arcFinset a i).card + 2) :
    ∃ W : H.Walk (closedArcVert a i 0) (closedArcVert a i ⟨t, ht⟩), W.length = t := by
  induction t with
  | zero => exact ⟨Walk.nil, rfl⟩
  | succ t ih =>
    obtain ⟨W, hW⟩ := ih (by omega)
    have hstep := closedArcVert_adj_succ hn hNI hwrap a i ⟨t, by omega⟩ ht
    exact ⟨W.concat hstep, by rw [Walk.length_concat, hW]⟩

private lemma exists_walk_closedArcVert_le_last {n : ℕ} {H : SimpleGraph (Fin n)} (hn : 3 ≤ n)
    (hNI : H.IsNoncrossingInterval) (hwrap : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩)
    {k : ℕ} (a : Fin k ↪o Fin n) (i : Fin k) (d : ℕ)
    (hd : d ≤ (arcFinset a i).card + 1) :
    ∃ W : H.Walk
      (closedArcVert a i ⟨(arcFinset a i).card + 1 - d, by omega⟩)
      (closedArcVert a i ⟨(arcFinset a i).card + 1, by omega⟩),
      W.length = d := by
  induction d with
  | zero =>
    simp only [Nat.sub_zero]
    exact ⟨Walk.nil, rfl⟩
  | succ d ih =>
    obtain ⟨W, hW⟩ := ih (by omega)
    have hstep := closedArcVert_adj_succ hn hNI hwrap a i
      ⟨(arcFinset a i).card + 1 - (d + 1), by omega⟩ (by dsimp; omega)
    have hstep' : H.Adj
        (closedArcVert a i ⟨(arcFinset a i).card + 1 - (d + 1), by omega⟩)
        (closedArcVert a i ⟨(arcFinset a i).card + 1 - d, by omega⟩) := by
      convert hstep using 2
      exact Fin.ext (by dsimp; omega)
    exact ⟨Walk.cons hstep' W, by rw [Walk.length_cons, hW]⟩

lemma dist_arcVert_left_le {n : ℕ} {H : SimpleGraph (Fin n)} (hn : 3 ≤ n)
    (hNI : H.IsNoncrossingInterval) (hwrap : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩)
    {k : ℕ} (a : Fin k ↪o Fin n) (i : Fin k) (m : Fin (arcFinset a i).card) :
    H.dist (a i) (arcVert a i m) ≤ m.val + 1 := by
  obtain ⟨W, hW⟩ := exists_walk_closedArcVert_zero_le hn hNI hwrap a i (m.val + 1) (by omega)
  have hdist := (H.dist_le W).trans_eq hW
  rw [closedArcVert_zero] at hdist
  exact hdist

lemma dist_arcVert_right_le {n : ℕ} {H : SimpleGraph (Fin n)} (hn : 3 ≤ n)
    (hNI : H.IsNoncrossingInterval) (hwrap : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩)
    {k : ℕ} (a : Fin k ↪o Fin n) (hk : 2 ≤ k) (i : Fin k) (m : Fin (arcFinset a i).card) :
    H.dist (a (arcNext i)) (arcVert a i m) ≤ (arcFinset a i).card - m.val := by
  have hm := m.isLt
  obtain ⟨W, hW⟩ := exists_walk_closedArcVert_le_last hn hNI hwrap a i
    ((arcFinset a i).card - m.val) (by omega)
  have h1 : (arcFinset a i).card + 1 - ((arcFinset a i).card - m.val) = m.val + 1 := by omega
  have hlast : closedArcVert a i ⟨(arcFinset a i).card + 1, by omega⟩ = a (arcNext i) :=
    closedArcVert_last hk i
  have hstart : closedArcVert a i
      ⟨(arcFinset a i).card + 1 - ((arcFinset a i).card - m.val), by omega⟩ =
      arcVert a i m := by
    rw [arcVert_def]
    congr 1
    exact Fin.ext h1
  have hdist := (H.dist_le W).trans_eq hW
  rw [hstart, hlast, H.dist_comm] at hdist
  exact hdist

/-- Left arc-endpoint distance bound: `H.dist (F.orderEmb j) (arcVert F.orderEmb i m) ≤
(cycleGraph F.1.card).dist j i + (m.val + 1)`. -/
theorem dist_orderEmb_arcVert_le_left {n : ℕ} {H : SimpleGraph (Fin n)} (hn : 3 ≤ n)
    (hNI : H.IsNoncrossingInterval) (hwrap : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩)
    (F : InteriorFace H) (j i : Fin F.1.card) (m : Fin (arcFinset F.orderEmb i).card) :
    H.dist (F.orderEmb j) (arcVert F.orderEmb i m) ≤
      (cycleGraph F.1.card).dist j i + (m.val + 1) := by
  have hconn : H.Connected :=
    (connected_cycleGraph (by omega : 1 ≤ n)).mono
      (isNoncrossingInterval_cycleGraph_le hn hNI hwrap)
  have htri : H.dist (F.orderEmb j) (arcVert F.orderEmb i m) ≤
      H.dist (F.orderEmb j) (F.orderEmb i) + H.dist (F.orderEmb i) (arcVert F.orderEmb i m) :=
    hconn.dist_triangle
  exact htri.trans (Nat.add_le_add
    (dist_orderEmb_le_cycleGraph F hNI.hasNoncrossingEdges j i)
    (dist_arcVert_left_le hn hNI hwrap F.orderEmb i m))

/-- Right arc-endpoint distance bound: `H.dist (F.orderEmb j) (arcVert F.orderEmb i m) ≤
(cycleGraph F.1.card).dist j (arcNext i) + ((arcFinset F.orderEmb i).card - m.val)`. -/
theorem dist_orderEmb_arcVert_le_right {n : ℕ} {H : SimpleGraph (Fin n)} (hn : 3 ≤ n)
    (hNI : H.IsNoncrossingInterval) (hwrap : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩)
    (F : InteriorFace H) (j i : Fin F.1.card) (m : Fin (arcFinset F.orderEmb i).card) :
    H.dist (F.orderEmb j) (arcVert F.orderEmb i m) ≤
      (cycleGraph F.1.card).dist j (arcNext i) + ((arcFinset F.orderEmb i).card - m.val) := by
  have hconn : H.Connected :=
    (connected_cycleGraph (by omega : 1 ≤ n)).mono
      (isNoncrossingInterval_cycleGraph_le hn hNI hwrap)
  have htri : H.dist (F.orderEmb j) (arcVert F.orderEmb i m) ≤
      H.dist (F.orderEmb j) (F.orderEmb (arcNext i)) +
        H.dist (F.orderEmb (arcNext i)) (arcVert F.orderEmb i m) :=
    hconn.dist_triangle
  exact htri.trans (Nat.add_le_add
    (dist_orderEmb_le_cycleGraph F hNI.hasNoncrossingEdges j (arcNext i))
    (dist_arcVert_right_le hn hNI hwrap F.orderEmb (by have := F.2.1; omega) i m))

/-- Half-arc radius bound along `closedArc F.orderEmb i`: every vertex of `closedArc F.orderEmb i`
has `H`-distance at most `((arcFinset F.orderEmb i).card + 2) / 2` to both `F.orderEmb i` and
`F.orderEmb (arcNext i)`. -/
theorem dist_closedArc_le_half {n : ℕ} {H : SimpleGraph (Fin n)} (hn : 3 ≤ n)
    (hNI : H.IsNoncrossingInterval) (hwrap : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩)
    (F : InteriorFace H) (i : Fin F.1.card) {x y : Fin n}
    (hx : x ∈ closedArc F.orderEmb i)
    (hy : y ∈ ({F.orderEmb i, F.orderEmb (arcNext i)} : Set (Fin n))) :
    H.dist x y ≤ ((arcFinset F.orderEmb i).card + 2) / 2 := by
  have hk2 : 2 ≤ F.1.card := by have := F.2.1; omega
  obtain ⟨tx, rfl⟩ := exists_closedArcVert_eq hk2 i hx
  have hy_closed : y ∈ closedArc F.orderEmb i := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact orderEmb_mem_closedArc _ _
    · exact orderEmb_arcNext_mem_closedArc _ _
  obtain ⟨ty, rfl⟩ := exists_closedArcVert_eq hk2 i hy_closed
  let f : cycleGraph ((arcFinset F.orderEmb i).card + 2) →g H :=
    (Embedding.induce (closedArc F.orderEmb i : Set (Fin n))).toHom.comp
      (closedArcVertHom hn hNI hwrap F i)
  have h1 : 1 ≤ (arcFinset F.orderEmb i).card + 2 := by omega
  have hreach : (cycleGraph ((arcFinset F.orderEmb i).card + 2)).Reachable tx ty :=
    (connected_cycleGraph h1).preconnected tx ty
  have hle : H.dist (closedArcVert F.orderEmb i tx) (closedArcVert F.orderEmb i ty) ≤
      (cycleGraph ((arcFinset F.orderEmb i).card + 2)).dist tx ty :=
    Hom.dist_le f hreach
  rw [dist_cycleGraph] at hle
  exact hle.trans (cycleDist_le_half tx ty)

end ArcDistanceBounds

/-! ### Lemma 3.4: Weighted-Median Interior Face Component Bound -/

section Lemma3_4

private lemma exists_median_face_of_isNoncrossingInterval {n : ℕ} {H : SimpleGraph (Fin n)}
    (hn : 3 ≤ n) (hNI : H.IsNoncrossingInterval) (hwrap : H.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩) :
    ∃ F : InteriorFace H,
      ∀ i : Fin F.1.card, (arcFinset F.orderEmb i).card ≤ (n - 2) / 2 := by
  let c : InteriorFace H → ℝ := fun G ↦ ((G.1.card - 2 : ℕ) : ℝ)
  have htree := weakDual_isTree_of_isNoncrossingInterval hn hNI hwrap
  have hc : ∀ G : InteriorFace H, 0 ≤ c G := fun G ↦ Nat.cast_nonneg _
  obtain ⟨F, hF⟩ := IsTree.exists_isWeightedMedian_branchWeight_le_half htree hc
  refine ⟨F, fun i ↦ ?_⟩
  have hsum_nat := sum_interiorFace_card_sub_two_of_isNoncrossingInterval hn hNI hwrap
  have hsum_real : (∑ G : InteriorFace H, c G) = ((n - 2 : ℕ) : ℝ) := by
    change (∑ G : InteriorFace H, ((G.1.card - 2 : ℕ) : ℝ)) = ((n - 2 : ℕ) : ℝ)
    exact_mod_cast hsum_nat
  have hbw : ((arcFinset F.orderEmb i).card : ℝ) ≤ ((n - 2 : ℕ) : ℝ) / 2 :=
    (arcFinset_card_le_branchWeight hn hNI hwrap F i).trans (hF.trans_eq (by rw [hsum_real]))
  have hmul : 2 * (arcFinset F.orderEmb i).card ≤ n - 2 := by
    exact_mod_cast (by
      push_cast
      linarith : ((2 * (arcFinset F.orderEmb i).card : ℕ) : ℝ) ≤ ((n - 2 : ℕ) : ℝ))
  omega

/-- **Lemma 3.4 (`lemm:face-component-has-at-most-n-2/2 vertices`)**: every finite
`2`-vertex-connected outerplanar graph `G` has an interior face `F` such that every connected
component of `G - F` has at most `(Fintype.card V - 2) / 2` vertices. -/
theorem exists_interiorFace_component_ncard_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hO : G.IsOuterplanar) (h2 : G.IsVertexConnected 2) :
    ∃ F : InteriorFace G,
      ∀ K : (G.induce (F.1ᶜ : Set V)).ConnectedComponent,
        K.supp.ncard ≤ (Fintype.card V - 2) / 2 := by
  obtain ⟨hn, e, hNI, hwrap⟩ := exists_noncrossingInterval_finCard hO h2
  let H := G.comap e.toEmbedding
  obtain ⟨F_H, hF_H⟩ := exists_median_face_of_isNoncrossingInterval hn hNI hwrap
  let hiso : H ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  let F := InteriorFace.congrEquiv hiso F_H
  refine ⟨F, fun K ↦ ?_⟩
  let φ : H.induce (F_H.1ᶜ : Set (Fin (Fintype.card V))) ≃g G.induce (F.1ᶜ : Set V) :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨e x.1, fun hx ↦ by
            apply x.2
            rw [Finset.mem_coe, InteriorFace.congrEquiv_apply, Finset.mem_map] at hx
            obtain ⟨y, hy, hyx⟩ := hx
            exact (e.injective hyx) ▸ hy⟩
          invFun := fun y ↦ ⟨e.symm y.1, fun hx ↦ by
            apply y.2
            exact Finset.mem_coe.mpr
              ((congrArg (y.1 ∈ ·) (InteriorFace.congrEquiv_apply hiso F_H)).mpr
                (Finset.mem_map.mpr ⟨e.symm y.1, hx, e.apply_symm_apply y.1⟩))⟩
          left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
      map_rel_iff' := Iff.rfl }
  let K_H : (H.induce (F_H.1ᶜ : Set (Fin (Fintype.card V)))).ConnectedComponent :=
    K.map φ.symm.toHom
  have hsupp_eq : φ '' K_H.supp = K.supp := by
    ext y
    simp only [Set.mem_image, ConnectedComponent.mem_supp_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : (H.induce (F_H.1ᶜ : Set (Fin (Fintype.card V)))).connectedComponentMk x =
          K.map φ.symm.toHom := hx
      have hmap := congrArg (ConnectedComponent.map φ.toHom) hx'
      simpa [K_H, ConnectedComponent.map_mk, φ.apply_symm_apply] using hmap
    · intro hy
      refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
      have hy' : (G.induce (F.1ᶜ : Set V)).connectedComponentMk y = K := hy
      have hmap := congrArg (ConnectedComponent.map φ.symm.toHom) hy'
      simpa [K_H, ConnectedComponent.map_mk, φ.symm_apply_apply] using hmap
  have hncard_K : K.supp.ncard = K_H.supp.ncard := by
    rw [← hsupp_eq, Set.ncard_image_of_injective _ φ.injective]
  obtain ⟨i, ⟨_, hi_eq⟩, _⟩ :=
    exists_arcFinset_of_connectedComponent_compl hn hNI hwrap F_H K_H
  have hncard_KH : K_H.supp.ncard = (arcFinset F_H.orderEmb i).card := by
    rw [← Set.ncard_image_of_injective K_H.supp Subtype.val_injective, hi_eq,
      Set.ncard_coe_finset]
  rw [hncard_K, hncard_KH]
  exact hF_H i

/-- Combined non-crossing outer-arc decomposition around a weighted-median interior face
(Lemma 3.4), bundled cleanly for downstream metric proofs. -/
theorem exists_median_face_arc_decomposition {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hO : G.IsOuterplanar) (h2 : G.IsVertexConnected 2) :
    ∃ (hn : 3 ≤ Fintype.card V) (e : Fin (Fintype.card V) ≃ V)
      (F : InteriorFace (G.comap e.toEmbedding)),
      (G.comap e.toEmbedding).IsNoncrossingInterval ∧
      (G.comap e.toEmbedding).Adj ⟨0, by omega⟩ ⟨Fintype.card V - 1, by omega⟩ ∧
      (∀ i : Fin F.1.card, (arcFinset F.orderEmb i).card ≤ (Fintype.card V - 2) / 2) ∧
      F.1.card + ∑ i : Fin F.1.card, (arcFinset F.orderEmb i).card = Fintype.card V := by
  obtain ⟨hn, e, hNI, hwrap⟩ := exists_noncrossingInterval_finCard hO h2
  obtain ⟨F, hF⟩ := exists_median_face_of_isNoncrossingInterval hn hNI hwrap
  exact ⟨hn, e, F, hNI, hwrap, hF, card_face_add_sum_arcFinset F⟩

end Lemma3_4

end Papers.arxiv_2508_10077
