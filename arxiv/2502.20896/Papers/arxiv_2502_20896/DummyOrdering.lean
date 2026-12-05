module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Jakob Roithinger,
   "Layered Graph Drawing with Few Gaps and Few Crossings", arXiv:2502.20896,
   https://arxiv.org/abs/2502.20896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Defs
public import Papers.arxiv_2502_20896.Defs
public import Papers.arxiv_2502_20896.Gaps

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Ordering Dummy Nodes — Lemma 1 (`lemma:ordvirt`)

Formalization of Lemma 1 (`lemma:ordvirt`, `main.tex:205-221`) and the canonical sorted dummy
ordering `π₂^dm` (`main.tex:222-223`) from `arXiv:2502.20896`.

## Main results

- `crossings_swap_dummy_lt`: exchanging two crossing degree-1 dummy nodes strictly decreases the
  total number of crossings.
- `crossings_swap_dummy_eq_of_same_neighbor`: exchanging two degree-1 dummy nodes with the same
  bottom-layer neighbor leaves the crossing count unchanged.
- `lemma_ordvirt`: **Lemma 1** (`main.tex:205-208`) — if two edges incident to dummy nodes cross,
  there exists `π₂'` with strictly fewer crossings, at most as many gaps, and preserving the
  side-gap property.
- `sortedDummyPerm`, `crossings_sortedDummy_eq_zero`, `exists_sortedDummy_le`: canonical sorted
  dummy order `π₂^dm` with zero dummy-dummy crossings and in-place sorting of any layer-2
  permutation without increasing crossings or changing real-node order, gap count, or side-gap
  validity.
-/

public section

namespace Papers.arxiv_2502_20896

section DummySwap

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]

private theorem crossings_split_two (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁)
    (π₂ : PermList V₂) {v₁ v₂ : V₂} (hne : v₁ ≠ v₂) :
    crossings G π₁ π₂ =
      (∑ u ∈ Finset.univ.filter (fun x ↦ x ≠ v₁ ∧ x ≠ v₂),
        ∑ v ∈ Finset.univ.filter (fun x ↦ x ≠ v₁ ∧ x ≠ v₂),
          if π₂.Before u v then vertexPairCrossings G π₁ u v else 0) +
      (if π₂.Before v₁ v₂ then vertexPairCrossings G π₁ v₁ v₂
       else vertexPairCrossings G π₁ v₂ v₁) +
      (∑ w ∈ Finset.univ.filter (fun x ↦ x ≠ v₁ ∧ x ≠ v₂),
        ((if π₂.Before v₁ w then vertexPairCrossings G π₁ v₁ w
          else vertexPairCrossings G π₁ w v₁) +
         (if π₂.Before v₂ w then vertexPairCrossings G π₁ v₂ w
          else vertexPairCrossings G π₁ w v₂))) := by
  let S : Finset V₂ := {v₁, v₂}
  let T : Finset V₂ := Finset.univ.filter (fun x ↦ x ≠ v₁ ∧ x ≠ v₂)
  have hdisj : Disjoint T S := by
    rw [Finset.disjoint_left]
    intro x hx hxs
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxs
    rcases hxs with rfl | rfl
    · exact hx.1 rfl
    · exact hx.2 rfl
  have hunion : T ∪ S = Finset.univ := by
    ext x
    simp only [T, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, iff_true]
    by_cases h1 : x = v₁
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : x = v₂
      · exact Or.inr (Or.inr h2)
      · exact Or.inl ⟨h1, h2⟩
  have hpart : ∀ f : V₂ → ℕ, ∑ x : V₂, f x = (∑ x ∈ T, f x) + ∑ x ∈ S, f x := by
    intro f
    rw [← hunion, Finset.sum_union hdisj]
  have hS_sum : ∀ f : V₂ → ℕ, ∑ x ∈ S, f x = f v₁ + f v₂ := by
    intro f
    simp [S, Finset.sum_pair hne]
  have hSS :
      (∑ u ∈ S, ∑ v ∈ S, if π₂.Before u v then vertexPairCrossings G π₁ u v else 0) =
      if π₂.Before v₁ v₂ then vertexPairCrossings G π₁ v₁ v₂
      else vertexPairCrossings G π₁ v₂ v₁ := by
    simp only [hS_sum, PermList.before_irrefl, ↓reduceIte, zero_add, add_zero]
    by_cases h12 : π₂.Before v₁ v₂
    · have h21 : ¬π₂.Before v₂ v₁ := π₂.before_asymm h12
      simp [h12, h21]
    · have h21 : π₂.Before v₂ v₁ := (π₂.not_before_iff hne).mp h12
      simp [h12, h21]
  have hTS_ST :
      (∑ u ∈ T, ∑ v ∈ S, if π₂.Before u v then vertexPairCrossings G π₁ u v else 0) +
      (∑ u ∈ S, ∑ v ∈ T, if π₂.Before u v then vertexPairCrossings G π₁ u v else 0) =
      ∑ w ∈ T,
        ((if π₂.Before v₁ w then vertexPairCrossings G π₁ v₁ w
          else vertexPairCrossings G π₁ w v₁) +
         (if π₂.Before v₂ w then vertexPairCrossings G π₁ v₂ w
          else vertexPairCrossings G π₁ w v₂)) := by
    rw [Finset.sum_comm (s := S) (t := T), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [hS_sum]
    have h1 : (if π₂.Before w v₁ then vertexPairCrossings G π₁ w v₁ else 0) +
        (if π₂.Before v₁ w then vertexPairCrossings G π₁ v₁ w else 0) =
        if π₂.Before v₁ w then vertexPairCrossings G π₁ v₁ w
        else vertexPairCrossings G π₁ w v₁ := by
      by_cases h : π₂.Before v₁ w
      · simp [h, π₂.before_asymm h]
      · have h' : π₂.Before w v₁ := (π₂.not_before_iff (Ne.symm hw.1)).mp h
        simp [h, h']
    have h2 : (if π₂.Before w v₂ then vertexPairCrossings G π₁ w v₂ else 0) +
        (if π₂.Before v₂ w then vertexPairCrossings G π₁ v₂ w else 0) =
        if π₂.Before v₂ w then vertexPairCrossings G π₁ v₂ w
        else vertexPairCrossings G π₁ w v₂ := by
      by_cases h : π₂.Before v₂ w
      · simp [h, π₂.before_asymm h]
      · have h' : π₂.Before w v₂ := (π₂.not_before_iff (Ne.symm hw.2)).mp h
        simp [h, h']
    omega
  rw [crossings_eq_sum, hpart]
  simp_rw [hpart]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hSS]
  linarith [hTS_ST]

/-- Exchanging two crossing degree-1 dummy nodes strictly decreases `crossings`
(proof of Lemma 1, `main.tex:210-220`). -/
theorem crossings_swap_dummy_lt (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁)
    (π₂ : PermList V₂) {v₁ v₂ : V₂} (hv₁ : G.degreeV₂ v₁ = 1) (hv₂ : G.degreeV₂ v₂ = 1)
    (h12 : π₂.Before v₁ v₂)
    (hcross : π₁.Before (G.uniqueNeighbor hv₂) (G.uniqueNeighbor hv₁)) :
    crossings G π₁ (π₂.swap v₁ v₂) < crossings G π₁ π₂ := by
  have hne : v₁ ≠ v₂ := π₂.before_ne h12
  rw [crossings_split_two G π₁ (π₂.swap v₁ v₂) hne, crossings_split_two G π₁ π₂ hne]
  have hTT :
      (∑ u ∈ Finset.univ.filter (fun x ↦ x ≠ v₁ ∧ x ≠ v₂),
        ∑ v ∈ Finset.univ.filter (fun x ↦ x ≠ v₁ ∧ x ≠ v₂),
          if (π₂.swap v₁ v₂).Before u v then vertexPairCrossings G π₁ u v else 0) =
      ∑ u ∈ Finset.univ.filter (fun x ↦ x ≠ v₁ ∧ x ≠ v₂),
        ∑ v ∈ Finset.univ.filter (fun x ↦ x ≠ v₁ ∧ x ≠ v₂),
          if π₂.Before u v then vertexPairCrossings G π₁ u v else 0 := by
    refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    simp only [π₂.swap_before_iff, Equiv.swap_apply_of_ne_of_ne hu.1 hu.2,
      Equiv.swap_apply_of_ne_of_ne hv.1 hv.2]
  have hpair_old :
      (if π₂.Before v₁ v₂ then vertexPairCrossings G π₁ v₁ v₂
       else vertexPairCrossings G π₁ v₂ v₁) = 1 := by
    simp only [h12, ↓reduceIte, vertexPairCrossings_of_unitDegree_both G π₁ hv₁ hv₂, hcross]
  have hpair_new :
      (if (π₂.swap v₁ v₂).Before v₁ v₂ then vertexPairCrossings G π₁ v₁ v₂
       else vertexPairCrossings G π₁ v₂ v₁) = 0 := by
    have hnot : ¬(π₂.swap v₁ v₂).Before v₁ v₂ := by
      rw [π₂.swap_before_iff, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact π₂.before_asymm h12
    simp only [hnot, ↓reduceIte, vertexPairCrossings_of_unitDegree_both G π₁ hv₂ hv₁,
      π₁.before_asymm hcross]
  have hW_le :
      (∑ w ∈ Finset.univ.filter (fun x ↦ x ≠ v₁ ∧ x ≠ v₂),
        ((if (π₂.swap v₁ v₂).Before v₁ w then vertexPairCrossings G π₁ v₁ w
          else vertexPairCrossings G π₁ w v₁) +
         (if (π₂.swap v₁ v₂).Before v₂ w then vertexPairCrossings G π₁ v₂ w
          else vertexPairCrossings G π₁ w v₂))) ≤
      ∑ w ∈ Finset.univ.filter (fun x ↦ x ≠ v₁ ∧ x ≠ v₂),
        ((if π₂.Before v₁ w then vertexPairCrossings G π₁ v₁ w
          else vertexPairCrossings G π₁ w v₁) +
         (if π₂.Before v₂ w then vertexPairCrossings G π₁ v₂ w
          else vertexPairCrossings G π₁ w v₂)) := by
    refine Finset.sum_le_sum fun w hw ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hsw1 : (π₂.swap v₁ v₂).Before v₁ w ↔ π₂.Before v₂ w := by
      rw [π₂.swap_before_iff, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hw.1 hw.2]
    have hsw2 : (π₂.swap v₁ v₂).Before v₂ w ↔ π₂.Before v₁ w := by
      rw [π₂.swap_before_iff, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hw.1 hw.2]
    simp only [hsw1, hsw2]
    by_cases h1w : π₂.Before v₁ w
    · by_cases h2w : π₂.Before v₂ w
      · simp [h1w, h2w]
      · simp only [h1w, h2w, ↓reduceIte]
        rw [vertexPairCrossings_of_unitDegree_right G π₁ w hv₁,
          vertexPairCrossings_of_unitDegree_left G π₁ hv₂ w,
          vertexPairCrossings_of_unitDegree_left G π₁ hv₁ w,
          vertexPairCrossings_of_unitDegree_right G π₁ w hv₂,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        by_cases hx2 : π₁.Before x (G.uniqueNeighbor hv₂)
        · have hx1 : π₁.Before x (G.uniqueNeighbor hv₁) := π₁.before_trans hx2 hcross
          have h1x : ¬π₁.Before (G.uniqueNeighbor hv₁) x := π₁.before_asymm hx1
          have h2x : ¬π₁.Before (G.uniqueNeighbor hv₂) x := π₁.before_asymm hx2
          simp [hx2, hx1, h1x, h2x]
        · by_cases h1x : π₁.Before (G.uniqueNeighbor hv₁) x
          · have h2x : π₁.Before (G.uniqueNeighbor hv₂) x := π₁.before_trans hcross h1x
            have hx1 : ¬π₁.Before x (G.uniqueNeighbor hv₁) := π₁.before_asymm h1x
            simp [hx2, h1x, h2x, hx1]
          · simp [hx2, h1x]
    · have h2w : ¬π₂.Before v₂ w := fun h ↦ h1w (π₂.before_trans h12 h)
      simp [h1w, h2w]
  rw [hTT, hpair_old, hpair_new]
  omega

/-- Exchanging two degree-1 dummy nodes that share the same neighbor in `V₁` leaves `crossings`
unchanged (`main.tex:222-223`). -/
theorem crossings_swap_dummy_eq_of_same_neighbor (G : TwoLayerGraph V₁ V₂) (π₁ : PermList V₁)
    (π₂ : PermList V₂) {v₁ v₂ : V₂} (hv₁ : G.degreeV₂ v₁ = 1) (hv₂ : G.degreeV₂ v₂ = 1)
    (hsame : G.uniqueNeighbor hv₁ = G.uniqueNeighbor hv₂) :
    crossings G π₁ (π₂.swap v₁ v₂) = crossings G π₁ π₂ := by
  by_cases hne : v₁ = v₂
  · subst hne
    have hsw : π₂.swap v₁ v₁ = π₂ := by
      apply PermList.ext_before
      intro u v
      simp [PermList.swap_before_iff]
    rw [hsw]
  · rw [crossings_split_two G π₁ (π₂.swap v₁ v₂) hne, crossings_split_two G π₁ π₂ hne]
    have hTT :
        (∑ u ∈ Finset.univ.filter (fun x ↦ x ≠ v₁ ∧ x ≠ v₂),
          ∑ v ∈ Finset.univ.filter (fun x ↦ x ≠ v₁ ∧ x ≠ v₂),
            if (π₂.swap v₁ v₂).Before u v then vertexPairCrossings G π₁ u v else 0) =
        ∑ u ∈ Finset.univ.filter (fun x ↦ x ≠ v₁ ∧ x ≠ v₂),
          ∑ v ∈ Finset.univ.filter (fun x ↦ x ≠ v₁ ∧ x ≠ v₂),
            if π₂.Before u v then vertexPairCrossings G π₁ u v else 0 := by
      refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      simp only [π₂.swap_before_iff, Equiv.swap_apply_of_ne_of_ne hu.1 hu.2,
        Equiv.swap_apply_of_ne_of_ne hv.1 hv.2]
    have hvp12 : vertexPairCrossings G π₁ v₁ v₂ = 0 := by
      simp only [vertexPairCrossings_of_unitDegree_both G π₁ hv₁ hv₂, hsame,
        π₁.before_irrefl, ↓reduceIte]
    have hvp21 : vertexPairCrossings G π₁ v₂ v₁ = 0 := by
      simp only [vertexPairCrossings_of_unitDegree_both G π₁ hv₂ hv₁, hsame,
        π₁.before_irrefl, ↓reduceIte]
    have hvpL : ∀ w, vertexPairCrossings G π₁ v₁ w = vertexPairCrossings G π₁ v₂ w := by
      intro w
      rw [vertexPairCrossings_of_unitDegree_left G π₁ hv₁ w,
        vertexPairCrossings_of_unitDegree_left G π₁ hv₂ w, hsame]
    have hvpR : ∀ w, vertexPairCrossings G π₁ w v₁ = vertexPairCrossings G π₁ w v₂ := by
      intro w
      rw [vertexPairCrossings_of_unitDegree_right G π₁ w hv₁,
        vertexPairCrossings_of_unitDegree_right G π₁ w hv₂, hsame]
    have hW :
        (∑ w ∈ Finset.univ.filter (fun x ↦ x ≠ v₁ ∧ x ≠ v₂),
          ((if (π₂.swap v₁ v₂).Before v₁ w then vertexPairCrossings G π₁ v₁ w
            else vertexPairCrossings G π₁ w v₁) +
           (if (π₂.swap v₁ v₂).Before v₂ w then vertexPairCrossings G π₁ v₂ w
            else vertexPairCrossings G π₁ w v₂))) =
        ∑ w ∈ Finset.univ.filter (fun x ↦ x ≠ v₁ ∧ x ≠ v₂),
          ((if π₂.Before v₁ w then vertexPairCrossings G π₁ v₁ w
            else vertexPairCrossings G π₁ w v₁) +
           (if π₂.Before v₂ w then vertexPairCrossings G π₁ v₂ w
            else vertexPairCrossings G π₁ w v₂)) := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hsw1 : (π₂.swap v₁ v₂).Before v₁ w ↔ π₂.Before v₂ w := by
        rw [π₂.swap_before_iff, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hw.1 hw.2]
      have hsw2 : (π₂.swap v₁ v₂).Before v₂ w ↔ π₂.Before v₁ w := by
        rw [π₂.swap_before_iff, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hw.1 hw.2]
      simp only [hsw1, hsw2, hvpL w, hvpR w]
      omega
    rw [hTT, hW, hvp12, hvp21]
    simp

/-- **Lemma 1** (`lemma:ordvirt`, `main.tex:205-208`): given `π₁, π₂` such that a pair of edges
`e₁, e₂ ∈ V₁ × V₂^dm` crosses, there exists `π₂'` such that:
1. `crossings G π₁ π₂' < crossings G π₁ π₂`,
2. `gapCount isDummy π₂' ≤ gapCount isDummy π₂`, and
3. if `π₂` is a side-gap permutation, then so is `π₂'`. -/
theorem lemma_ordvirt (G : TwoLayerGraph V₁ V₂) (isDummy : V₂ → Bool)
    (hunit : G.HasUnitDummyDegree isDummy) (π₁ : PermList V₁) (π₂ : PermList V₂)
    {e₁ e₂ : V₁ × V₂} (he₁ : 0 < G.edgeMult e₁.1 e₁.2) (he₂ : 0 < G.edgeMult e₂.1 e₂.2)
    (hd₁ : isDummy e₁.2 = true) (hd₂ : isDummy e₂.2 = true)
    (hcross : EdgesCross π₁ π₂ e₁ e₂) :
    ∃ π₂' : PermList V₂,
      crossings G π₁ π₂' < crossings G π₁ π₂ ∧
      gapCount isDummy π₂' ≤ gapCount isDummy π₂ ∧
      (IsSideGapPerm isDummy π₂ → IsSideGapPerm isDummy π₂') := by
  have hv₁ : G.degreeV₂ e₁.2 = 1 := (G.hasUnitDummyDegree_iff isDummy).mp hunit e₁.2 hd₁
  have hv₂ : G.degreeV₂ e₂.2 = 1 := (G.hasUnitDummyDegree_iff isDummy).mp hunit e₂.2 hd₂
  have hu₁ : e₁.1 = G.uniqueNeighbor hv₁ := G.eq_uniqueNeighbor_of_pos hv₁ he₁
  have hu₂ : e₂.1 = G.uniqueNeighbor hv₂ := G.eq_uniqueNeighbor_of_pos hv₂ he₂
  rcases (edgesCross_iff π₁ π₂ e₁ e₂).mp hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨π₂.swap e₂.2 e₁.2, ?_, ?_, ?_⟩
    · rw [hu₁, hu₂] at h1
      exact crossings_swap_dummy_lt G π₁ π₂ hv₂ hv₁ h2 h1
    · rw [gapCount_swap_dummy isDummy π₂ hd₂ hd₁]
    · exact (isSideGapPerm_swap_dummy isDummy π₂ hd₂ hd₁).mpr
  · refine ⟨π₂.swap e₁.2 e₂.2, ?_, ?_, ?_⟩
    · rw [hu₁, hu₂] at h1
      exact crossings_swap_dummy_lt G π₁ π₂ hv₁ hv₂ h2 h1
    · rw [gapCount_swap_dummy isDummy π₂ hd₁ hd₂]
    · exact (isSideGapPerm_swap_dummy isDummy π₂ hd₁ hd₂).mpr

/-! ### Canonical Sorted Dummy Ordering `π₂^dm` and In-Place Sorting -/

/-- Predicate stating that a permutation of dummy nodes is sorted in non-decreasing order of
their unique bottom-layer neighbors in `π₁` (`main.tex:222`). -/
def IsDummySorted (G : TwoLayerGraph V₁ V₂) (isDummy : V₂ → Bool)
    (hunit : G.HasUnitDummyDegree isDummy) (π₁ : PermList V₁)
    (π_dm : PermList {v : V₂ // isDummy v = true}) : Prop :=
  ∀ a b : {v : V₂ // isDummy v = true},
    π_dm.Before a b →
      π₁.pos (G.uniqueNeighbor ((G.hasUnitDummyDegree_iff isDummy).mp hunit a.1 a.2)) ≤
        π₁.pos (G.uniqueNeighbor ((G.hasUnitDummyDegree_iff isDummy).mp hunit b.1 b.2))

/-- Characterization of `IsDummySorted`. -/
theorem isDummySorted_iff (G : TwoLayerGraph V₁ V₂) (isDummy : V₂ → Bool)
    (hunit : G.HasUnitDummyDegree isDummy) (π₁ : PermList V₁)
    (π_dm : PermList {v : V₂ // isDummy v = true}) :
    IsDummySorted G isDummy hunit π₁ π_dm ↔
      ∀ a b : {v : V₂ // isDummy v = true},
        π_dm.Before a b →
          π₁.pos (G.uniqueNeighbor ((G.hasUnitDummyDegree_iff isDummy).mp hunit a.1 a.2)) ≤
            π₁.pos (G.uniqueNeighbor ((G.hasUnitDummyDegree_iff isDummy).mp hunit b.1 b.2)) :=
  Iff.rfl

/-- Canonical sorted dummy permutation `π₂^dm` obtained by sorting `V₂^dm` ascending by neighbor
position in `π₁`, breaking ties using a reference permutation `π₀` (`main.tex:222`). -/
noncomputable def sortedDummyPerm (G : TwoLayerGraph V₁ V₂) (isDummy : V₂ → Bool)
    (hunit : G.HasUnitDummyDegree isDummy) (π₁ : PermList V₁) (π₀ : PermList V₂) :
    PermList {v : V₂ // isDummy v = true} := by
  classical
  let nbr : {v : V₂ // isDummy v = true} → ℕ :=
    fun v ↦ π₁.pos (G.uniqueNeighbor ((G.hasUnitDummyDegree_iff isDummy).mp hunit v.1 v.2))
  let r : {v : V₂ // isDummy v = true} → {v : V₂ // isDummy v = true} → Prop :=
    fun a b ↦ nbr a < nbr b ∨ (nbr a = nbr b ∧ π₀.Before a.1 b.1)
  refine PermList.ofStrictTotalOrder r ?_ ?_ ?_
  · intro x hx
    rcases hx with h | ⟨_, h⟩
    · exact Nat.lt_irrefl _ h
    · exact π₀.before_irrefl x.1 h
  · intro x y z hxy hyz
    rcases hxy with h1 | ⟨he1, h1⟩ <;> rcases hyz with h2 | ⟨he2, h2⟩
    · exact Or.inl (Nat.lt_trans h1 h2)
    · exact Or.inl (he2 ▸ h1)
    · exact Or.inl (he1.symm ▸ h2)
    · exact Or.inr ⟨he1.trans he2, π₀.before_trans h1 h2⟩
  · intro x y hne
    have hne' : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
    by_cases hlt : nbr x < nbr y
    · exact Or.inl (Or.inl hlt)
    · by_cases hgt : nbr y < nbr x
      · exact Or.inr (Or.inl hgt)
      · have heq : nbr x = nbr y := by omega
        rcases π₀.before_trichotomous hne' with h | h
        · exact Or.inl (Or.inr ⟨heq, h⟩)
        · exact Or.inr (Or.inr ⟨heq.symm, h⟩)

/-- `sortedDummyPerm` satisfies `IsDummySorted`. -/
theorem sortedDummyPerm_isDummySorted (G : TwoLayerGraph V₁ V₂) (isDummy : V₂ → Bool)
    (hunit : G.HasUnitDummyDegree isDummy) (π₁ : PermList V₁) (π₀ : PermList V₂) :
    IsDummySorted G isDummy hunit π₁ (sortedDummyPerm G isDummy hunit π₁ π₀) := by
  classical
  intro a b hab
  unfold sortedDummyPerm at hab
  rw [PermList.ofStrictTotalOrder_before_iff] at hab
  dsimp only at hab
  rcases hab with h | ⟨h, _⟩
  · exact Nat.le_of_lt h
  · exact le_of_eq h

/-- Any `IsDummySorted` permutation of dummy nodes has zero dummy-dummy crossings. -/
theorem crossings_dummy_eq_zero_of_isDummySorted (G : TwoLayerGraph V₁ V₂) (isDummy : V₂ → Bool)
    (hunit : G.HasUnitDummyDegree isDummy) (π₁ : PermList V₁)
    {π_dm : PermList {v : V₂ // isDummy v = true}}
    (hsort : IsDummySorted G isDummy hunit π₁ π_dm) :
    crossings (G.restrictV₂ (Subtype.val : {v : V₂ // isDummy v = true} → V₂)) π₁ π_dm = 0 := by
  rw [crossings_eq_sum]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases hab : π_dm.Before a b
  · simp only [hab, ↓reduceIte, vertexPairCrossings_restrictV₂]
    have ha : G.degreeV₂ a.1 = 1 := (G.hasUnitDummyDegree_iff isDummy).mp hunit a.1 a.2
    have hb : G.degreeV₂ b.1 = 1 := (G.hasUnitDummyDegree_iff isDummy).mp hunit b.1 b.2
    have hle := hsort a b hab
    rw [vertexPairCrossings_of_unitDegree_both G π₁ ha hb]
    have hnot : ¬π₁.Before (G.uniqueNeighbor hb) (G.uniqueNeighbor ha) := by
      rw [PermList.before_iff_pos_lt]
      omega
    simp [hnot]
  · simp [hab]

private theorem swap_dummy_induced_real (isDummy : V₂ → Bool) (π₂ : PermList V₂)
    {a b : V₂} (ha : isDummy a = true) (hb : isDummy b = true) :
    (π₂.swap a b).induced (fun v ↦ isDummy v = false) =
      π₂.induced (fun v ↦ isDummy v = false) := by
  apply PermList.ext_before
  intro x y
  rw [PermList.induced_before_iff, PermList.induced_before_iff, PermList.swap_before_iff]
  have hxa : x.1 ≠ a := by intro h; have hx2 := x.2; rw [h, ha] at hx2; exact Bool.noConfusion hx2
  have hxb : x.1 ≠ b := by intro h; have hx2 := x.2; rw [h, hb] at hx2; exact Bool.noConfusion hx2
  have hya : y.1 ≠ a := by intro h; have hy2 := y.2; rw [h, ha] at hy2; exact Bool.noConfusion hy2
  have hyb : y.1 ≠ b := by intro h; have hy2 := y.2; rw [h, hb] at hy2; exact Bool.noConfusion hy2
  rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hya hyb]

private def inversionCount {α : Type*} [Fintype α] [DecidableEq α]
    (π τ : PermList α) : ℕ :=
  (Finset.univ.filter (fun p : α × α ↦ π.Before p.1 p.2 ∧ τ.Before p.2 p.1)).card

private theorem exists_adjacent_inversion {α : Type*} [Fintype α] [DecidableEq α]
    (π τ : PermList α) (hne : π ≠ τ) :
    ∃ a b : α, π.pos b = π.pos a + 1 ∧ τ.Before b a := by
  by_contra hall
  push Not at hall
  have hmono : ∀ i j (hi : i < π.toList.length) (hj : j < π.toList.length),
      i < j → τ.pos (π.toList[i]'hi) < τ.pos (π.toList[j]'hj) := by
    intro i j hi hj hij
    induction j with
    | zero => omega
    | succ k ih =>
      have hk : k < π.toList.length := by omega
      have hstep : τ.pos (π.toList[k]'hk) < τ.pos (π.toList[k + 1]'hj) := by
        let a := π.toList[k]'hk
        let b := π.toList[k + 1]'hj
        have hpos : π.pos b = π.pos a + 1 := by simp [a, b]
        have hnb : ¬τ.Before b a := hall a b hpos
        have hab_ne : a ≠ b := by
          intro heq
          have := congrArg π.pos heq
          omega
        exact (τ.before_iff_pos_lt a b).mp ((τ.not_before_iff (Ne.symm hab_ne)).mp hnb)
      by_cases hik : i = k
      · subst hik; exact hstep
      · exact Nat.lt_trans (ih hk (by omega)) hstep
  apply hne
  apply PermList.ext_before
  intro u v
  constructor
  · intro huv
    have hlt := hmono (π.pos u) (π.pos v) (π.pos_lt_length u) (π.pos_lt_length v)
      ((π.before_iff_pos_lt u v).mp huv)
    simpa [PermList.before_iff_pos_lt] using hlt
  · intro huv
    by_contra hnot
    have hne_uv : u ≠ v := τ.before_ne huv
    have hvu : π.Before v u := (π.not_before_iff hne_uv).mp hnot
    have hlt := hmono (π.pos v) (π.pos u) (π.pos_lt_length v) (π.pos_lt_length u)
      ((π.before_iff_pos_lt v u).mp hvu)
    simp only [PermList.getElem_pos] at hlt
    exact Nat.lt_asymm ((τ.before_iff_pos_lt u v).mp huv) hlt

private theorem inversionCount_swap_adjacent_lt {α : Type*} [Fintype α] [DecidableEq α]
    (π τ : PermList α) {a b : α} (hadj : π.pos b = π.pos a + 1) (hinv : τ.Before b a) :
    inversionCount (π.swap a b) τ < inversionCount π τ := by
  unfold inversionCount
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  have hab_ne : a ≠ b := (τ.before_ne hinv).symm
  have hab_bef : π.Before a b := by rw [PermList.before_iff_pos_lt]; omega
  refine ⟨?_, ?_⟩
  · intro ⟨x, y⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
    rcases hmem with ⟨hxy_sw, hyx_tau⟩
    refine ⟨?_, hyx_tau⟩
    rw [PermList.swap_before_iff] at hxy_sw
    by_cases hxa : x = a
    · subst x
      rw [Equiv.swap_apply_left] at hxy_sw
      by_cases hyb : y = b
      · subst y
        rw [Equiv.swap_apply_right] at hxy_sw
        exact absurd hxy_sw (π.before_asymm hab_bef)
      · have hya : y ≠ a := fun h ↦ by subst y; exact τ.before_irrefl a hyx_tau
        rw [Equiv.swap_apply_of_ne_of_ne hya hyb] at hxy_sw
        exact π.before_trans hab_bef hxy_sw
    · by_cases hxb : x = b
      · subst x
        rw [Equiv.swap_apply_right] at hxy_sw
        by_cases hya : y = a
        · subst y
          exact absurd hyx_tau (τ.before_asymm hinv)
        · have hyb : y ≠ b := fun h ↦ by subst y; exact τ.before_irrefl b hyx_tau
          rw [Equiv.swap_apply_of_ne_of_ne hya hyb] at hxy_sw
          rw [PermList.before_iff_pos_lt] at hxy_sw ⊢
          have hpos_ne : π.pos y ≠ π.pos b := fun h ↦ hyb (π.pos_injective h)
          omega
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb] at hxy_sw
        by_cases hya : y = a
        · subst y
          rw [Equiv.swap_apply_left] at hxy_sw
          rw [PermList.before_iff_pos_lt] at hxy_sw ⊢
          have hpos_ne : π.pos x ≠ π.pos a := fun h ↦ hxa (π.pos_injective h)
          omega
        · by_cases hyb : y = b
          · subst y
            rw [Equiv.swap_apply_right] at hxy_sw
            exact π.before_trans hxy_sw hab_bef
          · rw [Equiv.swap_apply_of_ne_of_ne hya hyb] at hxy_sw
            exact hxy_sw
  · intro heq
    have hmem :
        (a, b) ∈ Finset.univ.filter (fun p : α × α ↦ π.Before p.1 p.2 ∧ τ.Before p.2 p.1) := by
      simp [hab_bef, hinv]
    rw [← heq] at hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, PermList.swap_before_iff,
      Equiv.swap_apply_left, Equiv.swap_apply_right] at hmem
    exact π.before_asymm hab_bef hmem.1

/-- **Post-Lemma 1 sorting theorem** (`main.tex:222-223`): given any permutation `π₂` and any
target dummy ordering `π_dm` that is sorted ascending by neighbor position in `π₁`, we can
transform `π₂` in-place into `π₂'` such that:
1. `π₂'[V₂^dm] = π_dm`,
2. `π₂'[V₂^r] = π₂[V₂^r]`,
3. `crossings G π₁ π₂' ≤ crossings G π₁ π₂`,
4. `gapCount isDummy π₂' = gapCount isDummy π₂`, and
5. `IsSideGapPerm isDummy π₂' ↔ IsSideGapPerm isDummy π₂`. -/
theorem exists_sortedDummy_le (G : TwoLayerGraph V₁ V₂) (isDummy : V₂ → Bool)
    (hunit : G.HasUnitDummyDegree isDummy) (π₁ : PermList V₁) (π₂ : PermList V₂)
    (π_dm : PermList {v : V₂ // isDummy v = true})
    (hsort : IsDummySorted G isDummy hunit π₁ π_dm) :
    ∃ π₂' : PermList V₂,
      π₂'.induced (fun v ↦ isDummy v = true) = π_dm ∧
      π₂'.induced (fun v ↦ isDummy v = false) = π₂.induced (fun v ↦ isDummy v = false) ∧
      crossings G π₁ π₂' ≤ crossings G π₁ π₂ ∧
      gapCount isDummy π₂' = gapCount isDummy π₂ ∧
      (IsSideGapPerm isDummy π₂' ↔ IsSideGapPerm isDummy π₂) := by
  suffices ∀ n (π : PermList V₂),
      inversionCount (π.induced (fun v ↦ isDummy v = true)) π_dm = n →
      ∃ π' : PermList V₂,
        π'.induced (fun v ↦ isDummy v = true) = π_dm ∧
        π'.induced (fun v ↦ isDummy v = false) = π.induced (fun v ↦ isDummy v = false) ∧
        crossings G π₁ π' ≤ crossings G π₁ π ∧
        gapCount isDummy π' = gapCount isDummy π ∧
        (IsSideGapPerm isDummy π' ↔ IsSideGapPerm isDummy π) by
    exact this _ π₂ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro π hn
    by_cases heq : π.induced (fun v ↦ isDummy v = true) = π_dm
    · exact ⟨π, heq, rfl, le_rfl, rfl, Iff.rfl⟩
    · obtain ⟨a, b, hadj, hinv⟩ :=
        exists_adjacent_inversion (π.induced (fun v ↦ isDummy v = true)) π_dm heq
      let π_sw := π.swap a.1 b.1
      have hsw_ind : π_sw.induced (fun v ↦ isDummy v = true) =
          (π.induced (fun v ↦ isDummy v = true)).swap a b := by
        apply PermList.ext_before
        intro x y
        rw [PermList.induced_before_iff, PermList.swap_before_iff, PermList.swap_before_iff,
          PermList.induced_before_iff]
        have hval : ∀ z : {v : V₂ // isDummy v = true},
            Equiv.swap a.1 b.1 z.1 = (Equiv.swap a b z).1 := by
          intro z
          by_cases hza : z = a
          · subst hza; simp
          · by_cases hzb : z = b
            · subst hzb; simp
            · have h1 : z.1 ≠ a.1 := fun h ↦ hza (Subtype.ext h)
              have h2 : z.1 ≠ b.1 := fun h ↦ hzb (Subtype.ext h)
              rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hza hzb]
        rw [hval x, hval y]
      have hlt_inv : inversionCount (π_sw.induced (fun v ↦ isDummy v = true)) π_dm < n := by
        rw [← hn, hsw_ind]
        exact inversionCount_swap_adjacent_lt _ π_dm hadj hinv
      have ha_deg : G.degreeV₂ a.1 = 1 := (G.hasUnitDummyDegree_iff isDummy).mp hunit a.1 a.2
      have hb_deg : G.degreeV₂ b.1 = 1 := (G.hasUnitDummyDegree_iff isDummy).mp hunit b.1 b.2
      have hcr_le : crossings G π₁ π_sw ≤ crossings G π₁ π := by
        have hpos_le := hsort b a hinv
        by_cases hlt : π₁.pos (G.uniqueNeighbor hb_deg) < π₁.pos (G.uniqueNeighbor ha_deg)
        · have hab_bef : π.Before a.1 b.1 := by
            rw [← PermList.induced_before_iff (p := fun v ↦ isDummy v = true)]
            rw [PermList.before_iff_pos_lt]
            omega
          exact Nat.le_of_lt
            (crossings_swap_dummy_lt G π₁ π ha_deg hb_deg hab_bef
              ((π₁.before_iff_pos_lt _ _).mpr hlt))
        · have hpos_eq : π₁.pos (G.uniqueNeighbor ha_deg) = π₁.pos (G.uniqueNeighbor hb_deg) := by
            omega
          have hnbr_eq : G.uniqueNeighbor ha_deg = G.uniqueNeighbor hb_deg :=
            π₁.pos_injective hpos_eq
          exact le_of_eq (crossings_swap_dummy_eq_of_same_neighbor G π₁ π ha_deg hb_deg hnbr_eq)
      obtain ⟨π', hdm', hr', hcr', hgap', hsg'⟩ := ih _ hlt_inv π_sw rfl
      refine ⟨π', hdm', ?_, le_trans hcr' hcr_le, ?_, ?_⟩
      · rw [hr', swap_dummy_induced_real isDummy π a.2 b.2]
      · rw [hgap', gapCount_swap_dummy isDummy π a.2 b.2]
      · exact hsg'.trans (isSideGapPerm_swap_dummy isDummy π a.2 b.2)

end DummySwap

end Papers.arxiv_2502_20896
