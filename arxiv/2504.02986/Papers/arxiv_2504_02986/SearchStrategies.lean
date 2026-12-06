module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Le Digabel, Antoine
   Lesage-Landry, Ludovic Salomon, Christophe Tribes, "Efficient search strategies for
   constrained multiobjective blackbox optimization", arXiv:2504.02986 (v1),
   https://arxiv.org/abs/2504.02986v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Hypervolume
public import Papers.arxiv_2504_02986.DirectSearch
public import Papers.arxiv_2504_02986.DominanceMoveFormulation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DMulti-MADS MultiMADS and Dominance-Move Search Strategies

This module formalizes under standard Lean axioms the MultiMADS and dominance-move search
strategies introduced for the DMulti-MADS constrained multiobjective blackbox optimization
algorithm in Sections 6.1 and 6.2 of Le Digabel, Lesage-Landry, Salomon, and Tribes,
`arXiv:2504.02986v1`, together with their connections to the single-objective distance and
dominance-move formulations of Section 5.

## Main declarations

- **MultiMADS search strategy and reference point computation**:
  `IsCurrentExtremeFor`, `IsCurrentExtreme`, `sortedIterateList`, `computeDistRefPoint`,
  `le_computeDistRefPoint`, `computeDistRefPoint_dominates_or_eq`,
  `lt_computeDistRefPoint_of_injOn`, `objStrictlyDominates_computeDistRefPoint_fin_two`,
  `extremeZoneOfInterest`, `distZoneOfInterest`,
  `distFormulationPhi_nonpos_iff_mem_distZoneOfInterest`,
  `isSingleObjectiveFormulation_computeDistRefPoint`, `biobjectiveExampleList`,
  `biobjectiveExample_properties`.
- **Dominance move search strategy and reference objective set**:
  `domMoveRefSet`, `domMoveRefSet_nonempty_iff`, `domMoveRefSet_nonempty`,
  `domMoveRefSet_nonempty_of_injOn`, `not_objDominates_of_mem_domMoveRefSet`,
  `domMoveRefSet_nonempty_and_pairwise_nondominated`, `isReferenceSet_domMoveRefSet`,
  `fullIterateRefSet_not_dominated`, `fullIterateRefSet_inf_posDiff_eq_zero`,
  `fullIterateRefSet_inf_negDiff_eq_zero`, `domMovePsi_fullIterateRefSet_eq_zero`,
  `domMovePsi_domMoveRefSet_neg`, `domMoveZoneOfInterest`,
  `domMovePhi_nonpos_iff_mem_domMoveZoneOfInterest`,
  `iUnion_distZoneOfInterest_subset_domMoveZoneOfInterest`.

## Source correspondence

- Section 6.1 (`main.tex:583–732`, Algorithms 2–3, Figure 3):
  `IsCurrentExtremeFor`, `IsCurrentExtreme`, `sortedIterateList`, `computeDistRefPoint`,
  `computeDistRefPoint_dominates_or_eq`, `extremeZoneOfInterest`, `distZoneOfInterest`,
  `distFormulationPhi_nonpos_iff_mem_distZoneOfInterest`,
  `isSingleObjectiveFormulation_computeDistRefPoint`, `biobjectiveExample_properties`.
- Section 6.2 (`main.tex:734–841`, Algorithm 4, Figure 4):
  `domMoveRefSet`, `domMoveRefSet_nonempty`, `not_objDominates_of_mem_domMoveRefSet`,
  `isReferenceSet_domMoveRefSet`, `fullIterateRefSet_inf_posDiff_eq_zero`,
  `domMovePsi_fullIterateRefSet_eq_zero`, `domMovePsi_domMoveRefSet_neg`, `domMoveZoneOfInterest`,
  `domMovePhi_nonpos_iff_mem_domMoveZoneOfInterest`.

## Formalization Notes

None.
-/

public section

open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2504_02986

/-! ### MultiMADS search strategy and single-objective distance reference point -/

section MultiMadsSearch

variable {n m : ℕ}

/-- Current extreme iterate condition on objective component `i` relative to a nonempty iterate list
`L`: `f xk i = min_{(x, Δ) ∈ L} f x i`. -/
@[expose, nolint defsWithUnderscore]
def IsCurrentExtremeFor (L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)) (hL : L.Nonempty)
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (i : Fin m)
    (xk : EuclideanSpace ℝ (Fin n)) : Prop :=
  f xk i = L.inf' hL fun p ↦ f p.1 i

/-- Definitional unfolding of `IsCurrentExtremeFor`. -/
theorem isCurrentExtremeFor_def (L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)) (hL : L.Nonempty)
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (i : Fin m) (xk : EuclideanSpace ℝ (Fin n)) :
    IsCurrentExtremeFor L hL f i xk = (f xk i = L.inf' hL fun p ↦ f p.1 i) := rfl

/-- Characterization of `IsCurrentExtremeFor`. -/
@[simp, grind =]
theorem isCurrentExtremeFor_iff {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)} {hL : L.Nonempty}
    {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {i : Fin m} {xk : EuclideanSpace ℝ (Fin n)} :
    IsCurrentExtremeFor L hL f i xk ↔ f xk i = L.inf' hL fun p ↦ f p.1 i := Iff.rfl

/-- For an iterate `(xk, Δk) ∈ L`, `IsCurrentExtremeFor L hL f i xk` holds iff `f xk i ≤ f p.1 i`
for all `p ∈ L`. -/
theorem isCurrentExtremeFor_iff_forall_le {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)}
    {hL : L.Nonempty} {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {i : Fin m}
    {xk : EuclideanSpace ℝ (Fin n)} {Δk : ℝ} (hmem : (xk, Δk) ∈ L) :
    IsCurrentExtremeFor L hL f i xk ↔ ∀ p ∈ L, f xk i ≤ f p.1 i := by
  rw [isCurrentExtremeFor_iff]
  refine ⟨fun heq p hp ↦ heq ▸ Finset.inf'_le (s := L) (fun q ↦ f q.1 i) hp,
    fun hle ↦ le_antisymm ?_ ?_⟩
  · exact Finset.le_inf' hL (fun q ↦ f q.1 i) hle
  · exact Finset.inf'_le (s := L) (fun q ↦ f q.1 i) hmem

/-- Every nonempty iterate list `L` contains a current extreme iterate for each objective `i`. -/
theorem exists_mem_isCurrentExtremeFor (L : Finset (EuclideanSpace ℝ (Fin n) × ℝ))
    (hL : L.Nonempty) (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (i : Fin m) :
    ∃ p ∈ L, IsCurrentExtremeFor L hL f i p.1 := by
  obtain ⟨p, hp, heq⟩ := Finset.exists_mem_eq_inf' hL fun q ↦ f q.1 i
  exact ⟨p, hp, heq.symm⟩

/-- Current extreme iterate condition across some objective index `i : Fin m`. -/
@[expose, nolint defsWithUnderscore]
def IsCurrentExtreme (L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)) (hL : L.Nonempty)
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xk : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ i : Fin m, IsCurrentExtremeFor L hL f i xk

/-- Definitional unfolding of `IsCurrentExtreme`. -/
theorem isCurrentExtreme_def (L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)) (hL : L.Nonempty)
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xk : EuclideanSpace ℝ (Fin n)) :
    IsCurrentExtreme L hL f xk = ∃ i : Fin m, IsCurrentExtremeFor L hL f i xk := rfl

/-- Characterization of `IsCurrentExtreme`. -/
@[simp, grind =]
theorem isCurrentExtreme_iff {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)} {hL : L.Nonempty}
    {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {xk : EuclideanSpace ℝ (Fin n)} :
    IsCurrentExtreme L hL f xk ↔ ∃ i : Fin m, IsCurrentExtremeFor L hL f i xk := Iff.rfl

/-- In positive objective dimension `[NeZero m]`, the unique element of a singleton iterate list
`{(xk, Δk)}` is a current extreme iterate. -/
theorem isCurrentExtreme_singleton [NeZero m] (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) (Δk : ℝ) :
    IsCurrentExtreme {(xk, Δk)} (Finset.singleton_nonempty _) f xk :=
  ⟨0, by simp [IsCurrentExtremeFor]⟩

/-- Canonical ordering of an iterate list `L` by nondecreasing `i`-th objective value `f p.1 i`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sortedIterateList (L : Finset (EuclideanSpace ℝ (Fin n) × ℝ))
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (i : Fin m) :
    List (EuclideanSpace ℝ (Fin n) × ℝ) :=
  L.toList.mergeSort fun p q ↦ @decide (f p.1 i ≤ f q.1 i) (Classical.propDecidable _)

/-- Definitional unfolding of `sortedIterateList`. -/
theorem sortedIterateList_def (L : Finset (EuclideanSpace ℝ (Fin n) × ℝ))
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (i : Fin m) :
    sortedIterateList L f i =
      L.toList.mergeSort fun p q ↦ @decide (f p.1 i ≤ f q.1 i) (Classical.propDecidable _) := rfl

/-- `sortedIterateList L f i` is a permutation of `L.toList`. -/
theorem sortedIterateList_perm_toList (L : Finset (EuclideanSpace ℝ (Fin n) × ℝ))
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (i : Fin m) :
    (sortedIterateList L f i).Perm L.toList :=
  List.mergeSort_perm L.toList _

/-- `sortedIterateList L f i` has no duplicate elements. -/
theorem sortedIterateList_nodup (L : Finset (EuclideanSpace ℝ (Fin n) × ℝ))
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (i : Fin m) :
    (sortedIterateList L f i).Nodup :=
  (sortedIterateList_perm_toList L f i).nodup_iff.mpr L.nodup_toList

/-- Membership in `sortedIterateList L f i` is equivalent to membership in `L`. -/
@[simp, grind =]
theorem mem_sortedIterateList_iff {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)}
    {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {i : Fin m}
    {p : EuclideanSpace ℝ (Fin n) × ℝ} :
    p ∈ sortedIterateList L f i ↔ p ∈ L :=
  (sortedIterateList_perm_toList L f i).mem_iff.trans Finset.mem_toList

/-- The length of `sortedIterateList L f i` equals `L.card`. -/
@[simp, grind =]
theorem length_sortedIterateList (L : Finset (EuclideanSpace ℝ (Fin n) × ℝ))
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (i : Fin m) :
    (sortedIterateList L f i).length = L.card :=
  (sortedIterateList_perm_toList L f i).length_eq.trans L.length_toList

/-- `sortedIterateList L f i` is pairwise ordered by `f p.1 i ≤ f q.1 i`. -/
theorem sortedIterateList_pairwise (L : Finset (EuclideanSpace ℝ (Fin n) × ℝ))
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (i : Fin m) :
    (sortedIterateList L f i).Pairwise fun p q ↦ f p.1 i ≤ f q.1 i := by
  let le : (EuclideanSpace ℝ (Fin n) × ℝ) → (EuclideanSpace ℝ (Fin n) × ℝ) → Bool :=
    fun p q ↦ @decide (f p.1 i ≤ f q.1 i) (Classical.propDecidable _)
  have htr : ∀ a b c, le a b = true → le b c = true → le a c = true := fun a b c hab hbc ↦ by
    simp only [le, decide_eq_true_eq] at hab hbc ⊢
    exact hab.trans hbc
  have htot : ∀ a b, (le a b || le b a) = true := fun a b ↦ by
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total (f a.1 i) (f b.1 i)
  have hp := List.pairwise_mergeSort htr htot L.toList
  simpa only [sortedIterateList_def, le, decide_eq_true_eq] using hp

/-- Monotonicity of objective component `i` along indices of `sortedIterateList L f i`. -/
theorem sortedIterateList_mono {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)}
    {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {i : Fin m} {a b : ℕ}
    (ha : a < (sortedIterateList L f i).length) (hb : b < (sortedIterateList L f i).length)
    (hab : a ≤ b) :
    f (sortedIterateList L f i)[a].1 i ≤ f (sortedIterateList L f i)[b].1 i := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp (sortedIterateList_pairwise L f i) a b ha hb hlt

/-- Reference objective vector `r^k` for the MultiMADS single-objective distance formulation:
for each objective `i`, sorts `L` by nondecreasing `f_i`, finds the index `j_k` of `(xk, Δk)`,
and selects `j_select = min(j_k + 1, |L| - 1)` (0-indexed), falling back to `f xk i` if `L` is
empty. -/
@[expose, nolint defsWithUnderscore]
noncomputable def computeDistRefPoint (L : Finset (EuclideanSpace ℝ (Fin n) × ℝ))
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) (Δk : ℝ) : Fin m → ℝ :=
  let := Classical.decEq (EuclideanSpace ℝ (Fin n) × ℝ)
  fun i ↦
    let l := sortedIterateList L f i
    let jk := List.idxOf (xk, Δk) l
    match l[min (jk + 1) (l.length - 1)]? with
    | some p => f p.1 i
    | none => f xk i

/-- Definitional unfolding of `computeDistRefPoint`. -/
theorem computeDistRefPoint_def (L : Finset (EuclideanSpace ℝ (Fin n) × ℝ))
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) (Δk : ℝ) :
    computeDistRefPoint L f xk Δk =
      let := Classical.decEq (EuclideanSpace ℝ (Fin n) × ℝ)
      fun i ↦
        let l := sortedIterateList L f i
        let jk := List.idxOf (xk, Δk) l
        match l[min (jk + 1) (l.length - 1)]? with
        | some p => f p.1 i
        | none => f xk i := rfl

/-- Explicit index formula for `computeDistRefPoint` whenever `(xk, Δk) ∈ L`. -/
theorem computeDistRefPoint_apply_of_mem {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)}
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    {xk : EuclideanSpace ℝ (Fin n)} {Δk : ℝ} (hmem : (xk, Δk) ∈ L) (i : Fin m) :
    let := Classical.decEq (EuclideanSpace ℝ (Fin n) × ℝ)
    let l := sortedIterateList L f i
    let jk := List.idxOf (xk, Δk) l
    have hlt : min (jk + 1) (l.length - 1) < l.length := by
      have hpos : 0 < l.length := List.length_pos_of_mem (mem_sortedIterateList_iff.mpr hmem)
      omega
    computeDistRefPoint L f xk Δk i = f l[min (jk + 1) (l.length - 1)].1 i := by
  intro _ l jk hlt
  dsimp only [computeDistRefPoint]
  rw [List.getElem?_eq_getElem hlt]

/-- Every coordinate `computeDistRefPoint L f xk Δk i` arises as `f p.1 i` for some `p ∈ L`
whenever `(xk, Δk) ∈ L`. -/
theorem computeDistRefPoint_mem_image {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)}
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    {xk : EuclideanSpace ℝ (Fin n)} {Δk : ℝ} (hmem : (xk, Δk) ∈ L) (i : Fin m) :
    ∃ p ∈ L, computeDistRefPoint L f xk Δk i = f p.1 i := by
  let := Classical.decEq (EuclideanSpace ℝ (Fin n) × ℝ)
  let l := sortedIterateList L f i
  let jk := List.idxOf (xk, Δk) l
  have hpos : 0 < l.length := List.length_pos_of_mem (mem_sortedIterateList_iff.mpr hmem)
  have hlt : min (jk + 1) (l.length - 1) < l.length := by omega
  refine ⟨l[min (jk + 1) (l.length - 1)],
    mem_sortedIterateList_iff.mp (List.getElem_mem hlt), ?_⟩
  exact computeDistRefPoint_apply_of_mem f hmem i

/-- Componentwise lower bound `f xk ≤ computeDistRefPoint L f xk Δk` for every `(xk, Δk) ∈ L`. -/
theorem le_computeDistRefPoint {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)}
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    {xk : EuclideanSpace ℝ (Fin n)} {Δk : ℝ} (hmem : (xk, Δk) ∈ L) (i : Fin m) :
    f xk i ≤ computeDistRefPoint L f xk Δk i := by
  classical
  let l := sortedIterateList L f i
  have hmem_l : (xk, Δk) ∈ l := mem_sortedIterateList_iff.mpr hmem
  have hjk_lt : List.idxOf (xk, Δk) l < l.length := List.idxOf_lt_length_of_mem hmem_l
  have hsel_lt : min (List.idxOf (xk, Δk) l + 1) (l.length - 1) < l.length := by omega
  have hle_idx : List.idxOf (xk, Δk) l ≤ min (List.idxOf (xk, Δk) l + 1) (l.length - 1) := by omega
  have hget : l[List.idxOf (xk, Δk) l] = (xk, Δk) := List.getElem_idxOf hjk_lt
  have hmono := sortedIterateList_mono hjk_lt hsel_lt hle_idx
  have happ := computeDistRefPoint_apply_of_mem f hmem i
  dsimp only at happ
  rw [happ]
  exact (congrArg (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ f p.1 i) hget.symm).trans_le hmono

/-- Reference-point dominance dichotomy: for every `(xk, Δk) ∈ L`, the computed reference point
`r = computeDistRefPoint L f xk Δk` satisfies `ObjDominates (f xk) r ∨ r = f xk`. -/
theorem computeDistRefPoint_dominates_or_eq {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)}
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    {xk : EuclideanSpace ℝ (Fin n)} {Δk : ℝ} (hmem : (xk, Δk) ∈ L) :
    ObjDominates (f xk) (computeDistRefPoint L f xk Δk) ∨
      computeDistRefPoint L f xk Δk = f xk := by
  have hle : f xk ≤ computeDistRefPoint L f xk Δk := fun i ↦ le_computeDistRefPoint f hmem i
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact Or.inr heq.symm
  · exact Or.inl (objDominates_iff_lt.mpr hlt)

/-- Strict coordinate increase `f xk i < computeDistRefPoint L f xk Δk i` whenever `(xk, Δk) ∈ L`
is not maximal for `f ·.1 i` on `L` and no other element of `L` shares the value `f xk i`. -/
theorem lt_computeDistRefPoint_of_unique_val {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)}
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    {xk : EuclideanSpace ℝ (Fin n)} {Δk : ℝ} (hmem : (xk, Δk) ∈ L) {i : Fin m}
    (hnot_max : ∃ q ∈ L, f xk i < f q.1 i)
    (huniq : ∀ p ∈ L, f p.1 i = f xk i → p = (xk, Δk)) :
    f xk i < computeDistRefPoint L f xk Δk i := by
  classical
  obtain ⟨q, hqL, hlt_q⟩ := hnot_max
  let l := sortedIterateList L f i
  have hmem_l : (xk, Δk) ∈ l := mem_sortedIterateList_iff.mpr hmem
  have hq_l : q ∈ l := mem_sortedIterateList_iff.mpr hqL
  have hjk_lt : List.idxOf (xk, Δk) l < l.length := List.idxOf_lt_length_of_mem hmem_l
  have hjq_lt : List.idxOf q l < l.length := List.idxOf_lt_length_of_mem hq_l
  have hjk_lt_jq : List.idxOf (xk, Δk) l < List.idxOf q l := by
    by_contra hge
    push Not at hge
    have hle := sortedIterateList_mono hjq_lt hjk_lt hge
    rw [List.getElem_idxOf hjq_lt, List.getElem_idxOf hjk_lt] at hle
    exact ( not_le_of_gt hlt_q ) hle
  have hmin_eq : min (List.idxOf (xk, Δk) l + 1) (l.length - 1) = List.idxOf (xk, Δk) l + 1 := by
    omega
  have hsucc_lt : List.idxOf (xk, Δk) l + 1 < l.length := by omega
  have hne_elem : l[List.idxOf (xk, Δk) l + 1] ≠ (xk, Δk) := by
    intro heq
    have hget : l[List.idxOf (xk, Δk) l] = (xk, Δk) := List.getElem_idxOf hjk_lt
    have hinj := (sortedIterateList_nodup L f i).getElem_inj_iff (hi := hsucc_lt) (hj := hjk_lt)
    have hidx_eq : List.idxOf (xk, Δk) l + 1 = List.idxOf (xk, Δk) l :=
      hinj.mp (heq.trans hget.symm)
    omega
  have hval_ne : f l[List.idxOf (xk, Δk) l + 1].1 i ≠ f xk i := fun hval ↦
    hne_elem (huniq _ (mem_sortedIterateList_iff.mp (List.getElem_mem hsucc_lt)) hval)
  have hle := le_computeDistRefPoint f hmem i
  have happ := computeDistRefPoint_apply_of_mem f hmem i
  dsimp only at happ
  have hget_eq : l[min (List.idxOf (xk, Δk) l + 1) (l.length - 1)] =
      l[List.idxOf (xk, Δk) l + 1] := by
    simp only [hmin_eq]
  have happ' : computeDistRefPoint L f xk Δk i = f l[List.idxOf (xk, Δk) l + 1].1 i :=
    happ.trans (congrArg (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ f p.1 i) hget_eq)
  rw [happ'] at hle ⊢
  exact lt_of_le_of_ne hle hval_ne.symm

/-- Strict coordinate increase of `computeDistRefPoint` under coordinate injectivity on `L`. -/
theorem lt_computeDistRefPoint_of_injOn {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)}
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    {xk : EuclideanSpace ℝ (Fin n)} {Δk : ℝ} (hmem : (xk, Δk) ∈ L) {i : Fin m}
    (hnot_max : ∃ q ∈ L, f xk i < f q.1 i)
    (hinj : Set.InjOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ f p.1 i) L) :
    f xk i < computeDistRefPoint L f xk Δk i :=
  lt_computeDistRefPoint_of_unique_val f hmem hnot_max fun _ hp hval ↦ hinj hp hmem hval

/-- In the biobjective case (`m = 2`), for any non-extreme iterate `(xk, Δk) ∈ L` of a list with
distinct pairwise Pareto-nondominated objective vectors, `f xk` strictly dominates
`computeDistRefPoint L f xk Δk` in both components. -/
theorem objStrictlyDominates_computeDistRefPoint_fin_two
    {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)} (hL : L.Nonempty)
    (f : EuclideanSpace ℝ (Fin n) → Fin 2 → ℝ)
    {xk : EuclideanSpace ℝ (Fin n)} {Δk : ℝ} (hmem : (xk, Δk) ∈ L)
    (hinj : Set.InjOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ f p.1) L)
    (hnondom : ∀ p ∈ L, ∀ q ∈ L, ¬ ObjDominates (f p.1) (f q.1))
    (hnot_ext : ¬ IsCurrentExtreme L hL f xk) :
    ObjStrictlyDominates (f xk) (computeDistRefPoint L f xk Δk) := by
  intro i
  let j : Fin 2 := 1 - i
  have hij : j ≠ i := by fin_cases i <;> decide
  have hnot_ext_j : ¬ IsCurrentExtremeFor L hL f j xk := fun hj ↦ hnot_ext ⟨j, hj⟩
  rw [isCurrentExtremeFor_iff_forall_le hmem] at hnot_ext_j
  push Not at hnot_ext_j
  obtain ⟨q, hqL, hqj⟩ := hnot_ext_j
  have hqi : f xk i < f q.1 i := by
    by_contra hle
    push Not at hle
    refine hnondom q hqL (xk, Δk) hmem ⟨fun k ↦ ?_, j, hqj⟩
    fin_cases i <;> fin_cases k
    · exact hle
    · exact hqj.le
    · exact hqj.le
    · exact hle
  refine lt_computeDistRefPoint_of_unique_val f hmem ⟨q, hqL, hqi⟩ fun p hp hpi ↦ ?_
  by_contra hpne
  have hfp_ne : f p.1 ≠ f xk := fun hfeq ↦ hpne (hinj hp hmem hfeq)
  have hpj_ne : f p.1 j ≠ f xk j := fun hpj ↦ hfp_ne <| by
    ext k
    fin_cases i <;> fin_cases k <;> assumption
  rcases lt_or_gt_of_ne hpj_ne with hlt | hgt
  · refine hnondom p hp (xk, Δk) hmem ⟨fun k ↦ ?_, j, hlt⟩
    fin_cases i <;> fin_cases k <;> [exact hpi.le; exact hlt.le; exact hlt.le; exact hpi.le]
  · refine hnondom (xk, Δk) hmem p hp ⟨fun k ↦ ?_, j, hgt⟩
    fin_cases i <;> fin_cases k <;> [exact hpi.symm.le; exact hgt.le; exact hgt.le;
      exact hpi.symm.le]

/-- Objective-space zone of interest `{y | y i ≤ b}` when exploring an extreme iterate along
objective `i` from current value `b = f xk i`. -/
@[expose, nolint defsWithUnderscore]
def extremeZoneOfInterest (i : Fin m) (b : ℝ) : Set (Fin m → ℝ) :=
  {y | y i ≤ b}

/-- Definitional unfolding of `extremeZoneOfInterest`. -/
theorem extremeZoneOfInterest_def (i : Fin m) (b : ℝ) :
    extremeZoneOfInterest i b = {y | y i ≤ b} := rfl

/-- Membership in `extremeZoneOfInterest`. -/
@[simp, grind =]
theorem mem_extremeZoneOfInterest_iff {i : Fin m} {b : ℝ} {y : Fin m → ℝ} :
    y ∈ extremeZoneOfInterest i b ↔ y i ≤ b := Iff.rfl

/-- Objective-space dominance zone of interest `{y | y ≤ r}` associated with a reference objective
vector `r`. -/
@[expose, nolint defsWithUnderscore]
def distZoneOfInterest (r : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {y | y ≤ r}

/-- Definitional unfolding of `distZoneOfInterest`. -/
theorem distZoneOfInterest_def (r : Fin m → ℝ) :
    distZoneOfInterest r = {y | y ≤ r} := rfl

/-- Membership in `distZoneOfInterest`. -/
@[simp, grind =]
theorem mem_distZoneOfInterest_iff {r y : Fin m → ℝ} :
    y ∈ distZoneOfInterest r ↔ y ≤ r := Iff.rfl

/-- For every `(xk, Δk) ∈ L`, `f xk` belongs to `distZoneOfInterest (computeDistRefPoint ...)`. -/
theorem mem_distZoneOfInterest_computeDistRefPoint {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)}
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    {xk : EuclideanSpace ℝ (Fin n)} {Δk : ℝ} (hmem : (xk, Δk) ∈ L) :
    f xk ∈ distZoneOfInterest (computeDistRefPoint L f xk Δk) :=
  fun i ↦ le_computeDistRefPoint f hmem i

/-- Exact sublevel-set bridge between the squared-distance formulation `distFormulationPhi` and the
dominance zone of interest `distZoneOfInterest`: for `m ≥ 1` (`[NeZero m]`),
`distFormulationPhi r y ≤ 0 ↔ y ∈ distZoneOfInterest r`. -/
theorem distFormulationPhi_nonpos_iff_mem_distZoneOfInterest [NeZero m] (r y : Fin m → ℝ) :
    distFormulationPhi r y ≤ 0 ↔ y ∈ distZoneOfInterest r := by
  rw [distFormulationPhi_eq_closedForm, mem_distZoneOfInterest_iff]
  constructor
  · intro hle i
    by_contra hlt
    push Not at hlt
    have hinf_zero : Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin m ↦ (max 0 (r j - y j)) ^ 2) = 0 := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun _ _ ↦ sq_nonneg _)
      calc Finset.univ.inf' Finset.univ_nonempty (fun j : Fin m ↦ (max 0 (r j - y j)) ^ 2)
          ≤ (max 0 (r i - y i)) ^ 2 := Finset.inf'_le _ (Finset.mem_univ i)
        _ = 0 := by rw [max_eq_left (sub_nonpos.mpr hlt.le), zero_pow two_ne_zero]
    have hpos : 0 < ∑ j : Fin m, (max 0 (y j - r j)) ^ 2 := by
      refine lt_of_lt_of_le (b := (max 0 (y i - r i)) ^ 2) ?_
        (Finset.single_le_sum (f := fun j : Fin m ↦ (max (0 : ℝ) (y j - r j)) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
      rw [max_eq_right (sub_nonneg.mpr hlt.le)]
      exact sq_pos_of_pos (sub_pos.mpr hlt)
    linarith
  · intro hyr
    have hsum0 : ∑ j : Fin m, (max 0 (y j - r j)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [max_eq_left (sub_nonpos.mpr (hyr j)), zero_pow two_ne_zero]
    have hinf_nn : 0 ≤ Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin m ↦ (max 0 (r j - y j)) ^ 2) :=
      Finset.le_inf' _ _ fun _ _ ↦ sq_nonneg _
    linarith

/-- For `m ≥ 1` (`[NeZero m]`), the distance scalarization parameterized by the computed reference
point `computeDistRefPoint L f xk Δk` satisfies `IsSingleObjectiveFormulation`. -/
theorem isSingleObjectiveFormulation_computeDistRefPoint [NeZero m]
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (L : Finset (EuclideanSpace ℝ (Fin n) × ℝ))
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xk : EuclideanSpace ℝ (Fin n)) (Δk : ℝ) :
    IsSingleObjectiveFormulation Ω f {computeDistRefPoint L f xk Δk}
      (distFormulationPhi (computeDistRefPoint L f xk Δk)) :=
  isSingleObjectiveFormulation_distFormulation Ω f (computeDistRefPoint L f xk Δk)

/-- Four-point biobjective Pareto-incomparable iterate list in `ℝ²` with objective coordinates
`(3/4, 9/2)`, `(9/4, 3)`, `(3, 3/2)`, and `(17/4, 3/4)`. -/
@[nolint defsWithUnderscore]
noncomputable def biobjectiveExampleList : Finset (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  let := Classical.decEq (EuclideanSpace ℝ (Fin 2) × ℝ)
  {(WithLp.toLp 2 ![3 / 4, 9 / 2], 1), (WithLp.toLp 2 ![9 / 4, 3], 1),
   (WithLp.toLp 2 ![3, 3 / 2], 1), (WithLp.toLp 2 ![17 / 4, 3 / 4], 1)}

/-- Nonemptiness of `biobjectiveExampleList`. -/
theorem biobjectiveExampleList_nonempty : biobjectiveExampleList.Nonempty := by
  classical
  exact ⟨(WithLp.toLp 2 ![3 / 4, 9 / 2], 1), by simp [biobjectiveExampleList]⟩

/-- Verification of the four biobjective configurations on `biobjectiveExampleList`:
`(3/4, 9/2)` is extreme for objective `0`, `(17/4, 3/4)` is extreme for objective `1`, and the two
intermediary points `(9/4, 3)` and `(3, 3/2)` are non-extreme with reference vectors `(3, 9/2)`
and `(17/4, 3)`. -/
theorem biobjectiveExample_properties :
    let f : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := WithLp.ofLp
    let hL := biobjectiveExampleList_nonempty
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 9 / 2]
    let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![9 / 4, 3]
    let x₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 3 / 2]
    let x₄ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![17 / 4, 3 / 4]
    IsCurrentExtremeFor biobjectiveExampleList hL f 0 x₁ ∧
      IsCurrentExtremeFor biobjectiveExampleList hL f 1 x₄ ∧
      ¬ IsCurrentExtreme biobjectiveExampleList hL f x₂ ∧
      ¬ IsCurrentExtreme biobjectiveExampleList hL f x₃ ∧
      computeDistRefPoint biobjectiveExampleList f x₂ 1 = ![3, 9 / 2] ∧
      computeDistRefPoint biobjectiveExampleList f x₃ 1 = ![17 / 4, 3] := by
  classical
  let f : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := WithLp.ofLp
  let hL := biobjectiveExampleList_nonempty
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 9 / 2]
  let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![9 / 4, 3]
  let x₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 3 / 2]
  let x₄ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![17 / 4, 3 / 4]
  have hx₁ : (x₁, (1 : ℝ)) ∈ biobjectiveExampleList := by simp [biobjectiveExampleList, x₁]
  have hx₂ : (x₂, (1 : ℝ)) ∈ biobjectiveExampleList := by simp [biobjectiveExampleList, x₂]
  have hx₃ : (x₃, (1 : ℝ)) ∈ biobjectiveExampleList := by simp [biobjectiveExampleList, x₃]
  have hx₄ : (x₄, (1 : ℝ)) ∈ biobjectiveExampleList := by simp [biobjectiveExampleList, x₄]
  have hmem_iff : ∀ p, p ∈ biobjectiveExampleList ↔
      p = (x₁, 1) ∨ p = (x₂, 1) ∨ p = (x₃, 1) ∨ p = (x₄, 1) := by
    intro p; simp [biobjectiveExampleList, x₁, x₂, x₃, x₄]
  have hext₁ : IsCurrentExtremeFor biobjectiveExampleList hL f 0 x₁ := by
    rw [isCurrentExtremeFor_iff_forall_le hx₁]
    intro p hp
    rcases (hmem_iff p).mp hp with rfl | rfl | rfl | rfl <;> norm_num [f, x₁, x₂, x₃, x₄]
  have hext₄ : IsCurrentExtremeFor biobjectiveExampleList hL f 1 x₄ := by
    rw [isCurrentExtremeFor_iff_forall_le hx₄]
    intro p hp
    rcases (hmem_iff p).mp hp with rfl | rfl | rfl | rfl <;> norm_num [f, x₁, x₂, x₃, x₄]
  have hnot₂ : ¬ IsCurrentExtreme biobjectiveExampleList hL f x₂ := by
    rintro ⟨i, hi⟩
    rw [isCurrentExtremeFor_iff_forall_le hx₂] at hi
    fin_cases i
    · have h := hi (x₁, 1) hx₁; norm_num [f, x₁, x₂] at h
    · have h := hi (x₄, 1) hx₄; norm_num [f, x₂, x₄] at h
  have hnot₃ : ¬ IsCurrentExtreme biobjectiveExampleList hL f x₃ := by
    rintro ⟨i, hi⟩
    rw [isCurrentExtremeFor_iff_forall_le hx₃] at hi
    fin_cases i
    · have h := hi (x₁, 1) hx₁; norm_num [f, x₁, x₃] at h
    · have h := hi (x₄, 1) hx₄; norm_num [f, x₃, x₄] at h
  have hinj : Set.InjOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ f p.1) biobjectiveExampleList := by
    intro p hp q hq hfq
    rcases (hmem_iff p).mp hp with rfl | rfl | rfl | rfl <;>
      rcases (hmem_iff q).mp hq with rfl | rfl | rfl | rfl
    all_goals first | rfl | (exfalso; have h0 := congrFun hfq 0; norm_num [f, x₁, x₂, x₃, x₄] at h0)
  have hnondom : ∀ p ∈ biobjectiveExampleList, ∀ q ∈ biobjectiveExampleList,
      ¬ ObjDominates (f p.1) (f q.1) := by
    intro p hp q hq ⟨hle, _⟩
    rcases (hmem_iff p).mp hp with rfl | rfl | rfl | rfl <;>
      rcases (hmem_iff q).mp hq with rfl | rfl | rfl | rfl
    · exact ObjDominates.irrefl (f x₁) ⟨hle, ‹_›⟩
    · have := hle 1; norm_num [f, x₁, x₂] at this
    · have := hle 1; norm_num [f, x₁, x₃] at this
    · have := hle 1; norm_num [f, x₁, x₄] at this
    · have := hle 0; norm_num [f, x₁, x₂] at this
    · exact ObjDominates.irrefl (f x₂) ⟨hle, ‹_›⟩
    · have := hle 1; norm_num [f, x₂, x₃] at this
    · have := hle 1; norm_num [f, x₂, x₄] at this
    · have := hle 0; norm_num [f, x₁, x₃] at this
    · have := hle 0; norm_num [f, x₂, x₃] at this
    · exact ObjDominates.irrefl (f x₃) ⟨hle, ‹_›⟩
    · have := hle 1; norm_num [f, x₃, x₄] at this
    · have := hle 0; norm_num [f, x₁, x₄] at this
    · have := hle 0; norm_num [f, x₂, x₄] at this
    · have := hle 0; norm_num [f, x₃, x₄] at this
    · exact ObjDominates.irrefl (f x₄) ⟨hle, ‹_›⟩
  have hstr₂ := objStrictlyDominates_computeDistRefPoint_fin_two hL f hx₂ hinj hnondom hnot₂
  have hstr₃ := objStrictlyDominates_computeDistRefPoint_fin_two hL f hx₃ hinj hnondom hnot₃
  have href₂ : computeDistRefPoint biobjectiveExampleList f x₂ 1 = ![3, 9 / 2] := by
    ext i
    fin_cases i
    · change computeDistRefPoint biobjectiveExampleList f x₂ 1 0 = 3
      obtain ⟨p, hp, hp_eq⟩ := computeDistRefPoint_mem_image f hx₂ 0
      have hgt : f x₂ 0 < computeDistRefPoint biobjectiveExampleList f x₂ 1 0 := hstr₂ 0
      have hle_x₃ : computeDistRefPoint biobjectiveExampleList f x₂ 1 0 ≤ f x₃ 0 := by
        let l := sortedIterateList biobjectiveExampleList f 0
        have hx₂_l : (x₂, 1) ∈ l := mem_sortedIterateList_iff.mpr hx₂
        have hx₃_l : (x₃, 1) ∈ l := mem_sortedIterateList_iff.mpr hx₃
        have hj₂ : List.idxOf (x₂, 1) l < l.length := List.idxOf_lt_length_of_mem hx₂_l
        have hj₃ : List.idxOf (x₃, 1) l < l.length := List.idxOf_lt_length_of_mem hx₃_l
        have hlt_idx : List.idxOf (x₂, 1) l < List.idxOf (x₃, 1) l := by
          by_contra hge; push Not at hge
          have hm := sortedIterateList_mono hj₃ hj₂ hge
          rw [List.getElem_idxOf hj₃, List.getElem_idxOf hj₂] at hm
          norm_num [f, x₂, x₃] at hm
        have hsel_le : min (List.idxOf (x₂, 1) l + 1) (l.length - 1) ≤ List.idxOf (x₃, 1) l := by
          omega
        have hsel_lt : min (List.idxOf (x₂, 1) l + 1) (l.length - 1) < l.length := by omega
        rw [computeDistRefPoint_apply_of_mem f hx₂ 0]
        exact (sortedIterateList_mono hsel_lt hj₃ hsel_le).trans_eq
          (congrArg (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ f q.1 0) (List.getElem_idxOf hj₃))
      rcases (hmem_iff p).mp hp with rfl | rfl | rfl | rfl <;>
        (rw [hp_eq] at hgt hle_x₃ ⊢;
          dsimp only [f, x₁, x₂, x₃, x₄] at hgt hle_x₃ ⊢;
          simp only [Matrix.cons_val_zero] at hgt hle_x₃;
          first | rfl | linarith)
    · change computeDistRefPoint biobjectiveExampleList f x₂ 1 1 = 9 / 2
      obtain ⟨p, hp, hp_eq⟩ := computeDistRefPoint_mem_image f hx₂ 1
      have hgt : f x₂ 1 < computeDistRefPoint biobjectiveExampleList f x₂ 1 1 := hstr₂ 1
      rcases (hmem_iff p).mp hp with rfl | rfl | rfl | rfl <;>
        (rw [hp_eq] at hgt ⊢;
          dsimp only [f, x₁, x₂, x₃, x₄] at hgt ⊢;
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hgt;
          first | rfl | linarith)
  have href₃ : computeDistRefPoint biobjectiveExampleList f x₃ 1 = ![17 / 4, 3] := by
    ext i
    fin_cases i
    · change computeDistRefPoint biobjectiveExampleList f x₃ 1 0 = 17 / 4
      obtain ⟨p, hp, hp_eq⟩ := computeDistRefPoint_mem_image f hx₃ 0
      have hgt : f x₃ 0 < computeDistRefPoint biobjectiveExampleList f x₃ 1 0 := hstr₃ 0
      rcases (hmem_iff p).mp hp with rfl | rfl | rfl | rfl <;>
        (rw [hp_eq] at hgt ⊢;
          dsimp only [f, x₁, x₂, x₃, x₄] at hgt ⊢;
          simp only [Matrix.cons_val_zero] at hgt;
          first | rfl | linarith)
    · change computeDistRefPoint biobjectiveExampleList f x₃ 1 1 = 3
      obtain ⟨p, hp, hp_eq⟩ := computeDistRefPoint_mem_image f hx₃ 1
      have hgt : f x₃ 1 < computeDistRefPoint biobjectiveExampleList f x₃ 1 1 := hstr₃ 1
      have hle_x₂ : computeDistRefPoint biobjectiveExampleList f x₃ 1 1 ≤ f x₂ 1 := by
        let l := sortedIterateList biobjectiveExampleList f 1
        have hx₃_l : (x₃, 1) ∈ l := mem_sortedIterateList_iff.mpr hx₃
        have hx₂_l : (x₂, 1) ∈ l := mem_sortedIterateList_iff.mpr hx₂
        have hj₃ : List.idxOf (x₃, 1) l < l.length := List.idxOf_lt_length_of_mem hx₃_l
        have hj₂ : List.idxOf (x₂, 1) l < l.length := List.idxOf_lt_length_of_mem hx₂_l
        have hlt_idx : List.idxOf (x₃, 1) l < List.idxOf (x₂, 1) l := by
          by_contra hge; push Not at hge
          have hm := sortedIterateList_mono hj₂ hj₃ hge
          rw [List.getElem_idxOf hj₂, List.getElem_idxOf hj₃] at hm
          norm_num [f, x₂, x₃] at hm
        have hsel_le : min (List.idxOf (x₃, 1) l + 1) (l.length - 1) ≤ List.idxOf (x₂, 1) l := by
          omega
        have hsel_lt : min (List.idxOf (x₃, 1) l + 1) (l.length - 1) < l.length := by omega
        rw [computeDistRefPoint_apply_of_mem f hx₃ 1]
        exact (sortedIterateList_mono hsel_lt hj₂ hsel_le).trans_eq
          (congrArg (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ f q.1 1) (List.getElem_idxOf hj₂))
      rcases (hmem_iff p).mp hp with rfl | rfl | rfl | rfl <;>
        (rw [hp_eq] at hgt hle_x₂ ⊢;
          dsimp only [f, x₁, x₂, x₃, x₄] at hgt hle_x₂ ⊢;
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hgt hle_x₂;
          first | rfl | linarith)
  exact ⟨hext₁, hext₄, hnot₂, hnot₃, href₂, href₃⟩

end MultiMadsSearch

/-! ### Dominance move search strategy and reference objective set -/

section DomMoveSearch

variable {n m : ℕ}

/-- Reference objective set `R^k` constructed by the dominance move search strategy:
`{f xk}` when `L.card = 1`, and `{f x : (x, Δ) ∈ L} \ {f xk}` otherwise. -/
@[expose, nolint defsWithUnderscore]
noncomputable def domMoveRefSet (L : Finset (EuclideanSpace ℝ (Fin n) × ℝ))
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) : Finset (Fin m → ℝ) :=
  let := Classical.decEq (Fin m → ℝ)
  if L.card = 1 then {f xk} else (Multiobjective.objImageFinset L fun p ↦ f p.1).erase (f xk)

/-- Definitional unfolding of `domMoveRefSet`. -/
theorem domMoveRefSet_def (L : Finset (EuclideanSpace ℝ (Fin n) × ℝ))
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) :
    domMoveRefSet L f xk =
      (let := Classical.decEq (Fin m → ℝ)
      if L.card = 1 then {f xk}
      else (Multiobjective.objImageFinset L fun p ↦ f p.1).erase (f xk)) := rfl

/-- When `L.card = 1`, `domMoveRefSet L f xk` equals `{f xk}`. -/
theorem domMoveRefSet_of_card_eq_one {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)}
    (h : L.card = 1) (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) :
    domMoveRefSet L f xk = {f xk} := by
  simp only [domMoveRefSet_def, ite_eq_left h]

/-- When `L.card ≠ 1`, `domMoveRefSet L f xk` erases `f xk` from the objective image of `L`. -/
theorem domMoveRefSet_of_card_ne_one {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)}
    (h : L.card ≠ 1) (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) :
    domMoveRefSet L f xk =
      (let := Classical.decEq (Fin m → ℝ)
      (Multiobjective.objImageFinset L fun p ↦ f p.1).erase (f xk)) := by
  simp only [domMoveRefSet_def, ite_eq_right h]

/-- Membership characterization for `domMoveRefSet`. -/
@[simp, grind =]
theorem mem_domMoveRefSet_iff {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)}
    {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {xk : EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ} :
    y ∈ domMoveRefSet L f xk ↔
      if L.card = 1 then y = f xk else y ≠ f xk ∧ ∃ p ∈ L, f p.1 = y := by
  classical
  rw [domMoveRefSet_def]
  split_ifs with h
  · simp
  · simp [Multiobjective.mem_objImageFinset_iff]

/-- Every element of `domMoveRefSet L f xk` belongs to the objective image of `L` whenever
`(xk, Δk) ∈ L`. -/
theorem domMoveRefSet_subset_objImage {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)}
    {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {xk : EuclideanSpace ℝ (Fin n)} {Δk : ℝ} (hmem : (xk, Δk) ∈ L) :
    domMoveRefSet L f xk ⊆ Multiobjective.objImageFinset L fun p ↦ f p.1 := by
  intro y hy
  rw [mem_domMoveRefSet_iff] at hy
  rw [Multiobjective.mem_objImageFinset_iff]
  split_ifs at hy with h
  · exact ⟨(xk, Δk), hmem, hy.symm⟩
  · exact hy.2

/-- Exact nonemptiness characterization of `domMoveRefSet L f xk`: nonempty iff either
`L.card = 1` or `L` contains an iterate whose objective vector differs from `f xk`. -/
theorem domMoveRefSet_nonempty_iff {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)}
    {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {xk : EuclideanSpace ℝ (Fin n)} :
    (domMoveRefSet L f xk).Nonempty ↔ L.card = 1 ∨ ∃ p ∈ L, f p.1 ≠ f xk := by
  by_cases h : L.card = 1
  · simp [domMoveRefSet_of_card_eq_one h, h]
  · simp only [Finset.Nonempty, mem_domMoveRefSet_iff, h, ↓reduceIte, false_or]
    exact ⟨fun ⟨y, hyne, p, hp, hfp⟩ ↦ ⟨p, hp, hfp ▸ hyne⟩,
      fun ⟨p, hp, hfp⟩ ↦ ⟨f p.1, hfp, p, hp, rfl⟩⟩

/-- Nonemptiness of `domMoveRefSet L f xk` when `L.card ≠ 1` implies an iterate with distinct
objective vector. -/
theorem domMoveRefSet_nonempty {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)}
    {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {xk : EuclideanSpace ℝ (Fin n)}
    (hdistinct : L.card ≠ 1 → ∃ p ∈ L, f p.1 ≠ f xk) :
    (domMoveRefSet L f xk).Nonempty := by
  rw [domMoveRefSet_nonempty_iff]
  by_cases h : L.card = 1
  · exact Or.inl h
  · exact Or.inr (hdistinct h)

/-- Nonemptiness of `domMoveRefSet L f xk` when `(xk, Δk) ∈ L` and `p ↦ f p.1` is injective on
`L`. -/
theorem domMoveRefSet_nonempty_of_injOn {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)}
    {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {xk : EuclideanSpace ℝ (Fin n)} {Δk : ℝ} (hmem : (xk, Δk) ∈ L)
    (hinj : Set.InjOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ f p.1) L) :
    (domMoveRefSet L f xk).Nonempty := by
  refine domMoveRefSet_nonempty fun hne ↦ ?_
  have hpos : 0 < L.card := Finset.card_pos.mpr ⟨(xk, Δk), hmem⟩
  have hgt : 1 < L.card := by omega
  obtain ⟨p, hp, hpne⟩ := Finset.exists_mem_ne hgt (xk, Δk)
  exact ⟨p, hp, fun hfeq ↦ hpne (hinj hp hmem hfeq)⟩

/-- Pairwise Pareto nondominance of `domMoveRefSet L f xk` inherited from `L`. -/
theorem not_objDominates_of_mem_domMoveRefSet {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)}
    {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {xk : EuclideanSpace ℝ (Fin n)} {Δk : ℝ} (hmem : (xk, Δk) ∈ L)
    (hnondom : ∀ p ∈ L, ∀ q ∈ L, ¬ ObjDominates (f p.1) (f q.1))
    {r₁ r₂ : Fin m → ℝ} (hr₁ : r₁ ∈ domMoveRefSet L f xk) (hr₂ : r₂ ∈ domMoveRefSet L f xk) :
    ¬ ObjDominates r₁ r₂ := by
  obtain ⟨p₁, hp₁, rfl⟩ := Multiobjective.mem_objImageFinset_iff.mp
    (domMoveRefSet_subset_objImage hmem hr₁)
  obtain ⟨p₂, hp₂, rfl⟩ := Multiobjective.mem_objImageFinset_iff.mp
    (domMoveRefSet_subset_objImage hmem hr₂)
  exact hnondom p₁ hp₁ p₂ hp₂

/-- Joint reference-set validity of `domMoveRefSet L f xk`: nonemptiness and pairwise Pareto
nondominance. -/
theorem domMoveRefSet_nonempty_and_pairwise_nondominated
    {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)}
    {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {xk : EuclideanSpace ℝ (Fin n)} {Δk : ℝ} (hmem : (xk, Δk) ∈ L)
    (hnondom : ∀ p ∈ L, ∀ q ∈ L, ¬ ObjDominates (f p.1) (f q.1))
    (hdistinct : L.card ≠ 1 → ∃ p ∈ L, f p.1 ≠ f xk) :
    (domMoveRefSet L f xk).Nonempty ∧
      ∀ r₁ ∈ domMoveRefSet L f xk, ∀ r₂ ∈ domMoveRefSet L f xk, ¬ ObjDominates r₁ r₂ :=
  ⟨domMoveRefSet_nonempty hdistinct,
    fun _ hr₁ _ hr₂ ↦ not_objDominates_of_mem_domMoveRefSet hmem hnondom hr₁ hr₂⟩

/-- On the unreduced reference set `R_full = {f x : (x, Δ) ∈ L}` of a pairwise nondominated list
`L`, no element `r ∈ R_full` dominates `f p.1` for any `p ∈ L`. -/
theorem fullIterateRefSet_not_dominated {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)}
    {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hnondom : ∀ p ∈ L, ∀ q ∈ L, ¬ ObjDominates (f p.1) (f q.1))
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ L) :
    ¬ ∃ r ∈ Multiobjective.objImageFinset L (fun q ↦ f q.1), ObjDominates r (f p.1) := by
  rintro ⟨r, hr, hdom⟩
  obtain ⟨q, hq, rfl⟩ := Multiobjective.mem_objImageFinset_iff.mp hr
  exact hnondom q hq p hp hdom

/-- On the unreduced reference set `R_full = {f x : (x, Δ) ∈ L}`, the minimum positive-part sum
`min_{r ∈ R_full} ∑_i max(0, r_i - f_i(p.1))` vanishes identically for every `p ∈ L` (justifying
the exclusion of `f xk` when `L.card > 1`). -/
theorem fullIterateRefSet_inf_posDiff_eq_zero {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)}
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ L) :
    (Multiobjective.objImageFinset L fun q ↦ f q.1).inf'
      (Multiobjective.objImageFinset_nonempty_iff.mpr ⟨p, hp⟩)
      (fun r ↦ ∑ i : Fin m, max 0 (r i - f p.1 i)) = 0 := by
  have hmem : f p.1 ∈ Multiobjective.objImageFinset L fun q ↦ f q.1 :=
    Multiobjective.mem_objImageFinset_iff.mpr ⟨p, hp, rfl⟩
  refine le_antisymm ?_ ?_
  · calc (Multiobjective.objImageFinset L fun q ↦ f q.1).inf'
          (Multiobjective.objImageFinset_nonempty_iff.mpr ⟨p, hp⟩)
          (fun r ↦ ∑ i : Fin m, max 0 (r i - f p.1 i))
        ≤ ∑ i : Fin m, max 0 (f p.1 i - f p.1 i) := Finset.inf'_le _ hmem
      _ = 0 := by simp
  · exact Finset.le_inf' _ _ fun r _ ↦ Finset.sum_nonneg fun i _ ↦ le_max_left 0 _

/-- On the unreduced reference set `R_full = {f x : (x, Δ) ∈ L}`, the minimum reverse positive-part
sum `min_{r ∈ R_full} ∑_i max(0, f_i(p.1) - r_i)` also vanishes for every `p ∈ L`. -/
theorem fullIterateRefSet_inf_negDiff_eq_zero {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)}
    (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ L) :
    (Multiobjective.objImageFinset L fun q ↦ f q.1).inf'
      (Multiobjective.objImageFinset_nonempty_iff.mpr ⟨p, hp⟩)
      (fun r ↦ ∑ i : Fin m, max 0 (f p.1 i - r i)) = 0 := by
  have hmem : f p.1 ∈ Multiobjective.objImageFinset L fun q ↦ f q.1 :=
    Multiobjective.mem_objImageFinset_iff.mpr ⟨p, hp, rfl⟩
  refine le_antisymm ?_ ?_
  · calc (Multiobjective.objImageFinset L fun q ↦ f q.1).inf'
          (Multiobjective.objImageFinset_nonempty_iff.mpr ⟨p, hp⟩)
          (fun r ↦ ∑ i : Fin m, max 0 (f p.1 i - r i))
        ≤ ∑ i : Fin m, max 0 (f p.1 i - f p.1 i) := Finset.inf'_le _ hmem
      _ = 0 := by simp
  · exact Finset.le_inf' _ _ fun r _ ↦ Finset.sum_nonneg fun i _ ↦ le_max_left 0 _

/-- Objective-space non-dominated zone of interest `{y | ∀ r ∈ R, ¬ ObjDominates r y}` prioritized
by the dominance move search strategy. -/
@[expose, nolint defsWithUnderscore]
def domMoveZoneOfInterest (R : Finset (Fin m → ℝ)) : Set (Fin m → ℝ) :=
  {y | ∀ r ∈ R, ¬ ObjDominates r y}

/-- Definitional unfolding of `domMoveZoneOfInterest`. -/
theorem domMoveZoneOfInterest_def (R : Finset (Fin m → ℝ)) :
    domMoveZoneOfInterest R = {y | ∀ r ∈ R, ¬ ObjDominates r y} := rfl

/-- Membership in `domMoveZoneOfInterest`. -/
@[simp, grind =]
theorem mem_domMoveZoneOfInterest_iff {R : Finset (Fin m → ℝ)} {y : Fin m → ℝ} :
    y ∈ domMoveZoneOfInterest R ↔ ∀ r ∈ R, ¬ ObjDominates r y := Iff.rfl

/-- Whenever `R` is pairwise Pareto-nondominated, the union of single-point dominance zones
`⋃ r ∈ R, distZoneOfInterest r` is contained in `domMoveZoneOfInterest R`. -/
theorem iUnion_distZoneOfInterest_subset_domMoveZoneOfInterest {R : Finset (Fin m → ℝ)}
    (hnondom : ∀ r₁ ∈ R, ∀ r₂ ∈ R, ¬ ObjDominates r₁ r₂) :
    (⋃ r ∈ R, distZoneOfInterest r) ⊆ domMoveZoneOfInterest R := by
  intro y hy r hr hdom
  simp only [Set.mem_iUnion, mem_distZoneOfInterest_iff] at hy
  obtain ⟨r₀, hr₀, hyr₀⟩ := hy
  exact hnondom r hr r₀ hr₀ (objDominates_iff_lt.mpr ((objDominates_iff_lt.mp hdom).trans_le hyr₀))

/-- For a pairwise Pareto-nondominated iterate list `L`, the current incumbent objective `f xk`
belongs to `domMoveZoneOfInterest (domMoveRefSet L f xk)`. -/
theorem incumbent_mem_domMoveZoneOfInterest {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)}
    {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {xk : EuclideanSpace ℝ (Fin n)} {Δk : ℝ} (hmem : (xk, Δk) ∈ L)
    (hnondom : ∀ p ∈ L, ∀ q ∈ L, ¬ ObjDominates (f p.1) (f q.1)) :
    f xk ∈ domMoveZoneOfInterest (domMoveRefSet L f xk) := by
  intro r hr
  obtain ⟨p, hp, rfl⟩ := Multiobjective.mem_objImageFinset_iff.mp
    (domMoveRefSet_subset_objImage hmem hr)
  exact hnondom p hp (xk, Δk) hmem


/-- Reference-set validity (`IsReferenceSet`) of `domMoveRefSet L f xk`. -/
theorem isReferenceSet_domMoveRefSet {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)}
    {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {xk : EuclideanSpace ℝ (Fin n)} {Δk : ℝ} (hmem : (xk, Δk) ∈ L)
    (hnondom : ∀ p ∈ L, ∀ q ∈ L, ¬ ObjDominates (f p.1) (f q.1))
    (hdistinct : L.card ≠ 1 → ∃ p ∈ L, f p.1 ≠ f xk) :
    IsReferenceSet (domMoveRefSet L f xk) :=
  domMoveRefSet_nonempty_and_pairwise_nondominated hmem hnondom hdistinct

/-- On the unreduced reference set `R_full = {f x : (x, Δ) ∈ L}` of a pairwise nondominated iterate
list `L`, `domMovePsi R_full f p.1 = 0` for every `p ∈ L` (justifying the removal of `f xk` in
`domMoveRefSet` when `L.card > 1`). -/
theorem domMovePsi_fullIterateRefSet_eq_zero {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)}
    {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hnondom : ∀ p ∈ L, ∀ q ∈ L, ¬ ObjDominates (f p.1) (f q.1))
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ L) :
    domMovePsi (Multiobjective.objImageFinset L fun q ↦ f q.1) f p.1 = 0 := by
  have hR : IsReferenceSet (Multiobjective.objImageFinset L fun q ↦ f q.1) := by
    refine ⟨Multiobjective.objImageFinset_nonempty_iff.mpr ⟨p, hp⟩, fun r₁ hr₁ r₂ hr₂ ↦ ?_⟩
    obtain ⟨q₁, hq₁, rfl⟩ := Multiobjective.mem_objImageFinset_iff.mp hr₁
    obtain ⟨q₂, hq₂, rfl⟩ := Multiobjective.mem_objImageFinset_iff.mp hr₂
    exact hnondom q₁ hq₁ q₂ hq₂
  exact domMovePhi_eq_zero_of_mem hR (Multiobjective.mem_objImageFinset_iff.mpr ⟨p, hp, rfl⟩)

/-- When `1 < L.card` and `L` is pairwise Pareto-nondominated with at least one objective vector
distinct from `f xk`, removing `f xk` in `domMoveRefSet L f xk` places `xk` strictly inside the
negative dominance-move region (`domMovePsi (domMoveRefSet L f xk) f xk < 0`). -/
theorem domMovePsi_domMoveRefSet_neg {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)}
    {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {xk : EuclideanSpace ℝ (Fin n)} {Δk : ℝ} (hmem : (xk, Δk) ∈ L)
    (hcard : 1 < L.card)
    (hnondom : ∀ p ∈ L, ∀ q ∈ L, ¬ ObjDominates (f p.1) (f q.1))
    (hdistinct : ∃ p ∈ L, f p.1 ≠ f xk) :
    domMovePsi (domMoveRefSet L f xk) f xk < 0 := by
  have hne1 : L.card ≠ 1 := by omega
  have hR : IsReferenceSet (domMoveRefSet L f xk) :=
    isReferenceSet_domMoveRefSet hmem hnondom fun _ ↦ hdistinct
  have hndom : ¬ ∃ r ∈ domMoveRefSet L f xk, ObjDominates r (f xk) := fun ⟨r, hr, hdom⟩ ↦
    incumbent_mem_domMoveZoneOfInterest hmem hnondom r hr hdom
  rw [domMovePsi_apply, domMovePhi_of_not_dominated hndom, domMovePhi1_of_nonempty hR.1,
    neg_lt_zero, Finset.lt_inf'_iff]
  intro r hr
  have hr_iff := (mem_domMoveRefSet_iff.mp hr)
  rw [ite_eq_right hne1] at hr_iff
  obtain ⟨hr_ne, p, hp, rfl⟩ := hr_iff
  have hex_lt : ∃ i : Fin m, f xk i < f p.1 i := by
    by_contra hge
    push Not at hge
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hr_ne
    exact hnondom p hp (xk, Δk) hmem ⟨hge, i, lt_of_le_of_ne (hge i) hi⟩
  obtain ⟨i, hi⟩ := hex_lt
  refine lt_of_lt_of_le (b := max 0 (f p.1 i - f xk i)) ?_
    (Finset.single_le_sum (f := fun j : Fin m ↦ max (0 : ℝ) (f p.1 j - f xk j))
      (fun _ _ ↦ le_max_left 0 _) (Finset.mem_univ i))
  rw [max_eq_right (sub_nonneg.mpr hi.le)]
  exact sub_pos.mpr hi

/-- Exact sublevel-set bridge between `domMovePhi` and the dominance-move zone of interest
`domMoveZoneOfInterest`: for every reference set `R` (`IsReferenceSet R`),
`domMovePhi R y ≤ 0 ↔ y ∈ domMoveZoneOfInterest R`. -/
theorem domMovePhi_nonpos_iff_mem_domMoveZoneOfInterest {R : Finset (Fin m → ℝ)}
    (hR : IsReferenceSet R) (y : Fin m → ℝ) :
    domMovePhi R y ≤ 0 ↔ y ∈ domMoveZoneOfInterest R := by
  rw [mem_domMoveZoneOfInterest_iff]
  by_cases hdom : ∃ r ∈ R, ObjDominates r y
  · rw [domMovePhi_of_dominated hdom, domMovePhi2_of_nonempty hR.1]
    obtain ⟨r₀, hr₀, hdom₀⟩ := hdom
    have hpos : 0 < R.inf' hR.1 (fun r ↦ ∑ i : Fin m, max 0 (y i - r i)) := by
      rw [Finset.lt_inf'_iff]
      intro r hr
      have hex : ∃ i : Fin m, r i < y i := by
        by_contra hle
        push Not at hle
        obtain ⟨hle₀, i₀, hlt₀⟩ := objDominates_iff.mp hdom₀
        exact hR.2 r₀ hr₀ r hr
          (objDominates_iff.mpr ⟨fun i ↦ (hle₀ i).trans (hle i), i₀, hlt₀.trans_le (hle i₀)⟩)
      obtain ⟨i, hi⟩ := hex
      refine lt_of_lt_of_le (b := max 0 (y i - r i)) ?_
        (Finset.single_le_sum (f := fun j : Fin m ↦ max (0 : ℝ) (y j - r j))
          (fun _ _ ↦ le_max_left 0 _) (Finset.mem_univ i))
      rw [max_eq_right (sub_nonneg.mpr hi.le)]
      exact sub_pos.mpr hi
    exact ⟨fun hle ↦ absurd hpos (not_lt_of_ge hle), fun hall ↦ absurd hdom₀ (hall r₀ hr₀)⟩
  · rw [domMovePhi_of_not_dominated hdom]
    push Not at hdom
    exact ⟨fun _ ↦ hdom, fun _ ↦ neg_nonpos.mpr (domMovePhi1_nonneg R y)⟩

end DomMoveSearch

end Papers.arxiv_2504_02986
