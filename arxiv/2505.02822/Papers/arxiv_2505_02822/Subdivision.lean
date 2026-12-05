module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Breuer, Caroline J Klivans, "The
   Arboricity Polynomial", arXiv:2505.02822, https://arxiv.org/abs/2505.02822. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Matroid.BasePolytopeEhrhart
public import PaperLib.Combinatorics.Matroid.Rank

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Matroid Base Polytope Subdivision of $U_{2,4}$

This module constructs the matroids and base-polytope subdivision used in Section 4.3 of *The
Arboricity Polynomial* by Felix Breuer and Caroline J. Klivans
(`arXiv:2505.02822`), under standard Lean axioms.

The base polytope of the uniform matroid `U_{2,4}` (`Matroid.unif 2 4` on `Fin 4`) is the
octahedron in `Fin 4 → ℝ`. Slicing it along the hyperplane `x 0 + x 1 = 1` decomposes the
octahedron into two isomorphic pyramids `matroidM1` and `matroidM2` intersecting along the square
equator `matroidMPrime`. We construct `matroidM1` and `matroidMPrime` as graphic cycle matroids
(and `matroidMPrime` also as the direct sum `unif 1 2 ⊕ unif 1 2` and the 1-sum of two digons),
and establish the exact polytope subdivision and indicator identity.

## Main declarations

- **Graphs and matroids**: `pyramidGraph1`, `matroidM1`, `swapPairsPerm`, `matroidM2`,
  `matroidM1_isIso_matroidM2`, `middleGraph`, `matroidMPrime`, `finFourEquivSum`,
  `matroidMPrime_isIso_unif_sum`, `matroidMPrime_isIso_oneSum_banana`.
- **Base polytope subdivision**: `basePolytope_matroidM1_eq`, `basePolytope_matroidM2_eq`,
  `basePolytope_matroidMPrime_eq`, `basePolytope_unif_two_four_eq_union`,
  `basePolytope_matroidM1_inter_matroidM2`, `indicator_basePolytope_subdivision`,
  `basePolytope_subdivision_witnesses`.

## Source correspondence

Corresponds to the geometric decomposition in Section 4.3 (`\label{value}`, lines 654–685) of
`Arborarxiv.tex` (with 0-based `Fin 4` indexing corresponding to
`{1, 2, 3, 4}`):
- `U_{2,4}` pair independence and triple circuits: `unif_two_four_indep_of_ncard_le_two`,
  `unif_two_four_isCircuit_iff`.
- Polytope decomposition into `M_1`, `M_2`, `M'` (`M_1 ≅ M_2`, `M' ≅ U_{1,2} ⊕ U_{1,2}` and
  1-sum of two digons): `matroidM1`, `matroidM2`, `matroidMPrime`, `matroidM1_isIso_matroidM2`,
  `matroidMPrime_isIso_unif_sum`, `matroidMPrime_isIso_oneSum_banana`,
  `basePolytope_unif_two_four_eq_union`, `basePolytope_matroidM1_inter_matroidM2`,
  `indicator_basePolytope_subdivision`, `basePolytope_subdivision_witnesses`.

## Formalization Notes

None for Section 4.3.
-/

@[expose] public section

open Set
open scoped Graph Matroid

namespace Papers.arxiv_2505_02822

/-! ### 1. Graphs and Matroids of the Octahedron Subdivision -/

section GraphsAndMatroids

private lemma connected_fin3_of_reachable {K : Graph (Fin 3) (Fin 4)} (hV : V(K) = Set.univ)
    (h01 : K.Reachable 0 1) (h02 : K.Reachable 0 2) : K.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, hV ▸ Set.mem_univ 0⟩, fun x y _ _ ↦ ?_⟩
  have h0x : ∀ z : Fin 3, K.Reachable 0 z := fun z ↦ by
    fin_cases z
    · exact Graph.Reachable.refl (hV ▸ Set.mem_univ 0)
    · exact h01
    · exact h02
  exact (h0x x).symm.trans (h0x y)

private lemma ncard_le_two_of_subset_pair {α : Type*} {S : Set α} {a b : α}
    (hS : S ⊆ {a, b}) : S.ncard ≤ 2 := by
  calc S.ncard ≤ ({a, b} : Set α).ncard := Set.ncard_le_ncard hS (Set.toFinite _)
    _ ≤ ({b} : Set α).ncard + 1 := Set.ncard_insert_le a {b}
    _ = 2 := by rw [Set.ncard_singleton]

private lemma mem_fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

/-- Three-vertex, four-edge multigraph with single edges `0` (`{0, 1}`) and `1` (`{1, 2}`) and
parallel edges `2, 3` (`{0, 2}`). Its cycle matroid is `matroidM1`, whose bases are all pairs of
`Fin 4` except `{2, 3}`. -/
def pyramidGraph1 : Graph (Fin 3) (Fin 4) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := match e with
    | 0 => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
    | 1 => (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
    | 2 => (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0)
    | 3 => (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0)
  isLink_symm e _ := ⟨fun _ _ h ↦ by
    rcases mem_fin4_cases e with rfl | rfl | rfl | rfl <;>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  eq_or_eq_of_isLink_of_isLink e _ _ _ _ h₁ h₂ := by
    rcases mem_fin4_cases e with rfl | rfl | rfl | rfl <;>
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := by
    refine ⟨fun _ ↦ ?_, fun _ ↦ Set.mem_univ e⟩
    fin_cases e
    · exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨1, 2, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, 2, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, 2, Or.inl ⟨rfl, rfl⟩⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp]
lemma pyramidGraph1_vertexSet : V(pyramidGraph1) = Set.univ := rfl

@[simp]
lemma pyramidGraph1_edgeSet : E(pyramidGraph1) = Set.univ := rfl

@[simp]
lemma pyramidGraph1_isLink_zero (x y : Fin 3) :
    pyramidGraph1.IsLink 0 x y ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := Iff.rfl

@[simp]
lemma pyramidGraph1_isLink_one (x y : Fin 3) :
    pyramidGraph1.IsLink 1 x y ↔ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := Iff.rfl

@[simp]
lemma pyramidGraph1_isLink_two (x y : Fin 3) :
    pyramidGraph1.IsLink 2 x y ↔ (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) := Iff.rfl

@[simp]
lemma pyramidGraph1_isLink_three (x y : Fin 3) :
    pyramidGraph1.IsLink 3 x y ↔ (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) := Iff.rfl

lemma pyramidGraph1_connected : pyramidGraph1.Connected := by
  refine connected_fin3_of_reachable pyramidGraph1_vertexSet ?_ ?_
  · exact Graph.IsLink.reachable (show pyramidGraph1.IsLink 0 0 1 by simp)
  · exact Graph.IsLink.reachable (show pyramidGraph1.IsLink 2 0 2 by simp)

lemma pyramidGraph1_loopless : pyramidGraph1.Loopless := by
  refine ⟨fun e x hx ↦ ?_⟩
  rw [← Graph.isLink_self_iff] at hx
  rcases mem_fin4_cases e with rfl | rfl | rfl | rfl
  · simp only [pyramidGraph1_isLink_zero] at hx; fin_cases x <;> simp at hx
  · simp only [pyramidGraph1_isLink_one] at hx; fin_cases x <;> simp at hx
  · simp only [pyramidGraph1_isLink_two] at hx; fin_cases x <;> simp at hx
  · simp only [pyramidGraph1_isLink_three] at hx; fin_cases x <;> simp at hx

/-- The top pyramid matroid `M_1` on `Fin 4`, defined as `pyramidGraph1.cycleMatroid`, whose bases
are all `2`-element subsets of `Fin 4` except `{2, 3}`. -/
noncomputable def matroidM1 : Matroid (Fin 4) := pyramidGraph1.cycleMatroid

lemma matroidM1_def : matroidM1 = pyramidGraph1.cycleMatroid := rfl

@[simp, grind =]
lemma matroidM1_ground : matroidM1.E = Set.univ := by
  rw [matroidM1_def, Graph.cycleMatroid_ground, pyramidGraph1_edgeSet]

instance instFiniteMatroidM1 : matroidM1.Finite := ⟨Set.toFinite _⟩

lemma matroidM1_rank : matroidM1.rank = 2 := by
  rw [matroidM1_def, Graph.cycleMatroid_rank_eq, pyramidGraph1_vertexSet,
    Graph.componentCount_eq_one_iff.mpr pyramidGraph1_connected]
  simp

private lemma pyramidGraph1_restrict_connected_of_base {B : Set (Fin 4)}
    (hcard : B.ncard = 2) (hne : B ≠ {2, 3}) : (pyramidGraph1.restrict B).Connected := by
  have h01 : (0 : Fin 4) ∈ B ∨ (1 : Fin 4) ∈ B := by
    by_contra h
    push Not at h
    have hsub : B ⊆ {2, 3} := fun e he ↦ by
      rcases mem_fin4_cases e with rfl | rfl | rfl | rfl
      · exact (h.1 he).elim
      · exact (h.2 he).elim
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ rfl
    exact hne (Set.eq_of_subset_of_ncard_le hsub
      (by rw [hcard, Set.ncard_pair (by decide : (2 : Fin 4) ≠ 3)]) (Set.toFinite _))
  have h02 : (0 : Fin 4) ∈ B → (1 : Fin 4) ∈ B ∨ (2 : Fin 4) ∈ B ∨ (3 : Fin 4) ∈ B := by
    intro h0
    by_contra h
    push Not at h
    have hsub : B ⊆ {0} := fun e he ↦ by
      rcases mem_fin4_cases e with rfl | rfl | rfl | rfl
      · rfl
      · exact (h.1 he).elim
      · exact (h.2.1 he).elim
      · exact (h.2.2 he).elim
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_singleton 0).le
    omega
  have h12 : (1 : Fin 4) ∈ B → (0 : Fin 4) ∈ B ∨ (2 : Fin 4) ∈ B ∨ (3 : Fin 4) ∈ B := by
    intro h1
    by_contra h
    push Not at h
    have hsub : B ⊆ {1} := fun e he ↦ by
      rcases mem_fin4_cases e with rfl | rfl | rfl | rfl
      · exact (h.1 he).elim
      · rfl
      · exact (h.2.1 he).elim
      · exact (h.2.2 he).elim
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_singleton 1).le
    omega
  refine connected_fin3_of_reachable (by simp) ?_ ?_
  · rcases h01 with h0 | h1
    · exact Graph.IsLink.reachable (show (pyramidGraph1.restrict B).IsLink 0 0 1 by simp [h0])
    · rcases h12 h1 with h0 | h2 | h3
      · exact Graph.IsLink.reachable (show (pyramidGraph1.restrict B).IsLink 0 0 1 by simp [h0])
      · exact (Graph.IsLink.reachable
            (show (pyramidGraph1.restrict B).IsLink 2 0 2 by simp [h2])).trans
          (Graph.IsLink.reachable (show (pyramidGraph1.restrict B).IsLink 1 2 1 by simp [h1]))
      · exact (Graph.IsLink.reachable
            (show (pyramidGraph1.restrict B).IsLink 3 0 2 by simp [h3])).trans
          (Graph.IsLink.reachable (show (pyramidGraph1.restrict B).IsLink 1 2 1 by simp [h1]))
  · rcases h01 with h0 | h1
    · rcases h02 h0 with h1 | h2 | h3
      · exact (Graph.IsLink.reachable
            (show (pyramidGraph1.restrict B).IsLink 0 0 1 by simp [h0])).trans
          (Graph.IsLink.reachable (show (pyramidGraph1.restrict B).IsLink 1 1 2 by simp [h1]))
      · exact Graph.IsLink.reachable (show (pyramidGraph1.restrict B).IsLink 2 0 2 by simp [h2])
      · exact Graph.IsLink.reachable (show (pyramidGraph1.restrict B).IsLink 3 0 2 by simp [h3])
    · rcases h12 h1 with h0 | h2 | h3
      · exact (Graph.IsLink.reachable
            (show (pyramidGraph1.restrict B).IsLink 0 0 1 by simp [h0])).trans
          (Graph.IsLink.reachable (show (pyramidGraph1.restrict B).IsLink 1 1 2 by simp [h1]))
      · exact Graph.IsLink.reachable (show (pyramidGraph1.restrict B).IsLink 2 0 2 by simp [h2])
      · exact Graph.IsLink.reachable (show (pyramidGraph1.restrict B).IsLink 3 0 2 by simp [h3])

/-- Bases of `matroidM1` are precisely the `2`-element subsets of `Fin 4` other than `{2, 3}`. -/
theorem matroidM1_isBase_iff {B : Set (Fin 4)} :
    matroidM1.IsBase B ↔ B.ncard = 2 ∧ B ≠ {2, 3} := by
  constructor
  · intro hB
    refine ⟨hB.ncard_eq_rank.trans matroidM1_rank, ?_⟩
    rintro rfl
    have hF : (pyramidGraph1.restrict ({2, 3} : Set (Fin 4))).IsForest := by
      have hi := hB.indep
      rw [matroidM1_def, Graph.cycleMatroid_indep_iff] at hi
      exact hi.2
    have h2 : (pyramidGraph1.restrict ({2, 3} : Set (Fin 4))).IsLink 2 0 2 := by simp
    have h3 : (pyramidGraph1.restrict ({2, 3} : Set (Fin 4))).IsLink 3 0 2 := by simp
    have heq : (2 : Fin 4) = 3 := hF.eq_of_isLink h3 h2
    exact absurd heq (by decide)
  · rintro ⟨hcard, hne⟩
    rw [matroidM1_def, pyramidGraph1_connected.cycleMatroid_isBase_iff]
    refine ⟨Set.subset_univ B, ?_⟩
    rw [Graph.isSpanningTree_def]
    refine ⟨Graph.restrict_isSpanningSubgraph _ _, ?_⟩
    rw [Graph.isTree_iff_connected_and_ncard_vertexSet_eq]
    refine ⟨pyramidGraph1_restrict_connected_of_base hcard hne, ?_⟩
    rw [Graph.vertexSet_restrict, Graph.edgeSet_restrict, pyramidGraph1_vertexSet,
      pyramidGraph1_edgeSet, Set.univ_inter, Set.ncard_univ, Nat.card_fin, hcard]

/-- Independent sets of `matroidM1` are precisely the subsets of size at most `2` other than
`{2, 3}`. -/
theorem matroidM1_indep_iff {I : Set (Fin 4)} :
    matroidM1.Indep I ↔ I.ncard ≤ 2 ∧ I ≠ {2, 3} := by
  constructor
  · intro hI
    obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
    obtain ⟨hBcard, hBne⟩ := matroidM1_isBase_iff.mp hB
    refine ⟨(Set.ncard_le_ncard hIB (Set.toFinite B)).trans_eq hBcard, ?_⟩
    rintro rfl
    exact hBne (Set.eq_of_subset_of_ncard_le hIB
      (by rw [hBcard, Set.ncard_pair (by decide : (2 : Fin 4) ≠ 3)]) (Set.toFinite _)).symm
  · rintro ⟨hcard, hne⟩
    rcases Nat.eq_or_lt_of_le hcard with h2 | hlt
    · exact (matroidM1_isBase_iff.mpr ⟨h2, hne⟩).indep
    · have hle1 : I.ncard ≤ 1 := Nat.lt_succ_iff.mp hlt
      rcases I.eq_empty_or_nonempty with rfl | ⟨e, he⟩
      · exact matroidM1.empty_indep
      · have hIeq : I = {e} := (Set.eq_of_subset_of_ncard_le
          (Set.singleton_subset_iff.mpr he) (by simpa using hle1) (Set.toFinite _)).symm
        subst hIeq
        rcases mem_fin4_cases e with rfl | rfl | rfl | rfl
        · exact (matroidM1_isBase_iff.mpr ⟨Set.ncard_pair (by decide : (0 : Fin 4) ≠ 1), by
            intro h
            have h0 : (0 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := h ▸ Set.mem_insert _ _
            simp at h0⟩).indep.subset (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
        · exact (matroidM1_isBase_iff.mpr ⟨Set.ncard_pair (by decide : (0 : Fin 4) ≠ 1), by
            intro h
            have h0 : (0 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := h ▸ Set.mem_insert _ _
            simp at h0⟩).indep.subset (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl))
        · exact (matroidM1_isBase_iff.mpr ⟨Set.ncard_pair (by decide : (0 : Fin 4) ≠ 2), by
            intro h
            have h0 : (0 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := h ▸ Set.mem_insert _ _
            simp at h0⟩).indep.subset (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl))
        · exact (matroidM1_isBase_iff.mpr ⟨Set.ncard_pair (by decide : (0 : Fin 4) ≠ 3), by
            intro h
            have h0 : (0 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := h ▸ Set.mem_insert _ _
            simp at h0⟩).indep.subset (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl))

instance instLooplessMatroidM1 : matroidM1.Loopless := by
  rw [Matroid.loopless_iff_forall_isNonloop]
  intro e _
  rw [← Matroid.indep_singleton, matroidM1_indep_iff]
  refine ⟨by simp, ?_⟩
  intro h
  have hc := congr_arg Set.ncard h
  rw [Set.ncard_singleton, Set.ncard_pair (by decide : (2 : Fin 4) ≠ 3)] at hc
  omega

/-- Exact rank function of `matroidM1`: every subset has the same rank as in `U_{2,4}` except
`{2, 3}`, which has rank `1`. -/
theorem matroidM1_rk_eq (S : Set (Fin 4)) :
    matroidM1.rk S = if S = {2, 3} then 1 else min S.ncard 2 := by
  split_ifs with hS
  · subst hS
    obtain ⟨I, hI⟩ := matroidM1.exists_isBasis ({2, 3} : Set (Fin 4))
    have hIsub : I ⊂ {2, 3} := ssubset_iff_subset_ne.mpr
      ⟨hI.subset, (matroidM1_indep_iff.mp hI.indep).2⟩
    have hIlt : I.ncard < ({2, 3} : Set (Fin 4)).ncard :=
      Set.ncard_lt_ncard hIsub (Set.toFinite _)
    rw [Set.ncard_pair (by decide : (2 : Fin 4) ≠ 3)] at hIlt
    have hge : 1 ≤ matroidM1.rk {2, 3} := by
      have h2ind : matroidM1.Indep ({2} : Set (Fin 4)) := by
        rw [matroidM1_indep_iff]
        refine ⟨by simp, ?_⟩
        intro h
        have hc := congr_arg Set.ncard h
        rw [Set.ncard_singleton, Set.ncard_pair (by decide : (2 : Fin 4) ≠ 3)] at hc
        omega
      calc 1 = ({2} : Set (Fin 4)).ncard := (Set.ncard_singleton _).symm
        _ = matroidM1.rk {2} := h2ind.rk_eq_ncard.symm
        _ ≤ matroidM1.rk {2, 3} :=
            matroidM1.rk_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    have hle : matroidM1.rk {2, 3} ≤ 1 := by
      rw [hI.rk_eq_ncard]
      omega
    omega
  · rcases le_or_gt S.ncard 2 with hle | hlt
    · rw [min_eq_left hle]
      exact (matroidM1_indep_iff.mpr ⟨hle, hS⟩).rk_eq_ncard
    · rw [min_eq_right hlt.le]
      have hle_rk : matroidM1.rk S ≤ 2 := matroidM1_rank ▸ matroidM1.rk_le_rank S
      have hnot_sub : ¬ S ⊆ {2, 3} := fun hsub ↦ by
        have := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq
          (Set.ncard_pair (by decide : (2 : Fin 4) ≠ 3))
        omega
      obtain ⟨a, haS, ha23⟩ := Set.not_subset.mp hnot_sub
      have hSrem : (S \ {a}).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        have := (Set.ncard_le_ncard hemp (Set.toFinite _)).trans_eq (Set.ncard_singleton a)
        omega
      obtain ⟨b, hbS, hba⟩ := hSrem
      have hB : matroidM1.IsBase {a, b} := by
        rw [matroidM1_isBase_iff]
        refine ⟨Set.ncard_pair (Ne.symm hba), fun h ↦ ha23 (h ▸ Set.mem_insert _ _)⟩
      have hge_rk : 2 ≤ matroidM1.rk S := by
        calc 2 = ({a, b} : Set (Fin 4)).ncard := (Set.ncard_pair (Ne.symm hba)).symm
          _ = matroidM1.rk {a, b} := hB.indep.rk_eq_ncard.symm
          _ ≤ matroidM1.rk S := matroidM1.rk_mono (Set.pair_subset haS hbS)
      omega

/-- Involution on `Fin 4` swapping `{0, 1}` and `{2, 3}` (`0 ↔ 2`, `1 ↔ 3`). -/
def swapPairsPerm : Equiv.Perm (Fin 4) where
  toFun
    | 0 => 2
    | 1 => 3
    | 2 => 0
    | 3 => 1
  invFun
    | 0 => 2
    | 1 => 3
    | 2 => 0
    | 3 => 1
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

lemma swapPairsPerm_def (x : Fin 4) :
    swapPairsPerm x = match x with | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 := rfl

@[simp] lemma swapPairsPerm_zero : swapPairsPerm 0 = 2 := rfl
@[simp] lemma swapPairsPerm_one : swapPairsPerm 1 = 3 := rfl
@[simp] lemma swapPairsPerm_two : swapPairsPerm 2 = 0 := rfl
@[simp] lemma swapPairsPerm_three : swapPairsPerm 3 = 1 := rfl
@[simp] lemma swapPairsPerm_symm : swapPairsPerm.symm = swapPairsPerm := rfl

private lemma swapPairsPerm_image_eq_two_three_iff (S : Set (Fin 4)) :
    swapPairsPerm '' S = {2, 3} ↔ S = {0, 1} := by
  have himg : swapPairsPerm '' ({0, 1} : Set (Fin 4)) = {2, 3} := by
    ext x
    fin_cases x <;> simp
  constructor
  · intro h
    have h2 := congr_arg (fun T ↦ swapPairsPerm '' T) h
    have hinvol : swapPairsPerm '' (swapPairsPerm '' S) = S := by
      ext x
      simp only [Set.mem_image]
      exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ by
          have : z = x := by
            rw [← hx, ← hy]
            fin_cases z <;> rfl
          exact this ▸ hz,
        fun hx ↦ ⟨swapPairsPerm x, ⟨x, hx, rfl⟩, by fin_cases x <;> rfl⟩⟩
    rw [hinvol] at h2
    rw [h2]
    ext x
    fin_cases x <;> simp
  · rintro rfl
    exact himg

/-- The bottom pyramid matroid `M_2` on `Fin 4`, obtained by relabeling `matroidM1` via
`swapPairsPerm`, whose bases are all `2`-element subsets of `Fin 4` except `{0, 1}`. -/
noncomputable def matroidM2 : Matroid (Fin 4) := matroidM1.mapEquiv swapPairsPerm

lemma matroidM2_def : matroidM2 = matroidM1.mapEquiv swapPairsPerm := rfl

@[simp, grind =]
lemma matroidM2_ground : matroidM2.E = Set.univ := by
  simp [matroidM2_def]

instance instFiniteMatroidM2 : matroidM2.Finite := ⟨Set.toFinite _⟩

/-- Bases of `matroidM2` are precisely the `2`-element subsets of `Fin 4` other than `{0, 1}`. -/
theorem matroidM2_isBase_iff {B : Set (Fin 4)} :
    matroidM2.IsBase B ↔ B.ncard = 2 ∧ B ≠ {0, 1} := by
  rw [matroidM2_def, Matroid.mapEquiv_isBase_iff, matroidM1_isBase_iff, swapPairsPerm_symm,
    Set.ncard_image_of_injective _ swapPairsPerm.injective,
    ne_eq, ne_eq, swapPairsPerm_image_eq_two_three_iff]

/-- Independent sets of `matroidM2` are precisely the subsets of size at most `2` other than
`{0, 1}`. -/
theorem matroidM2_indep_iff {I : Set (Fin 4)} :
    matroidM2.Indep I ↔ I.ncard ≤ 2 ∧ I ≠ {0, 1} := by
  rw [matroidM2_def, Matroid.mapEquiv_indep_iff, matroidM1_indep_iff, swapPairsPerm_symm,
    Set.ncard_image_of_injective _ swapPairsPerm.injective,
    ne_eq, ne_eq, swapPairsPerm_image_eq_two_three_iff]

instance instLooplessMatroidM2 : matroidM2.Loopless := by
  rw [Matroid.loopless_iff_forall_isNonloop]
  intro e _
  rw [← Matroid.indep_singleton, matroidM2_indep_iff]
  refine ⟨by simp, ?_⟩
  intro h
  have hc := congr_arg Set.ncard h
  rw [Set.ncard_singleton, Set.ncard_pair (by decide : (0 : Fin 4) ≠ 1)] at hc
  omega

/-- The top and bottom pyramids `matroidM1` and `matroidM2` are isomorphic matroids. -/
theorem matroidM1_isIso_matroidM2 : matroidM1.IsIso matroidM2 :=
  ⟨Matroid.Iso.ofEquiv (matroidM2_def.symm)⟩

lemma matroidM2_rank : matroidM2.rank = 2 := by
  obtain ⟨e⟩ := matroidM1_isIso_matroidM2
  rw [← e.rank_eq, matroidM1_rank]

/-- Three-vertex, four-edge multigraph consisting of two double edges `{0, 1}` (edges `0, 1`) and
`{1, 2}` (edges `2, 3`) identified at vertex `1`. Its cycle matroid is `matroidMPrime`. -/
def middleGraph : Graph (Fin 3) (Fin 4) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := match e with
    | 0 => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
    | 1 => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
    | 2 => (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
    | 3 => (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
  isLink_symm e _ := ⟨fun _ _ h ↦ by
    rcases mem_fin4_cases e with rfl | rfl | rfl | rfl <;>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  eq_or_eq_of_isLink_of_isLink e _ _ _ _ h₁ h₂ := by
    rcases mem_fin4_cases e with rfl | rfl | rfl | rfl <;>
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := by
    refine ⟨fun _ ↦ ?_, fun _ ↦ Set.mem_univ e⟩
    fin_cases e
    · exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨1, 2, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨1, 2, Or.inl ⟨rfl, rfl⟩⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp]
lemma middleGraph_vertexSet : V(middleGraph) = Set.univ := rfl

@[simp]
lemma middleGraph_edgeSet : E(middleGraph) = Set.univ := rfl

@[simp]
lemma middleGraph_isLink_zero (x y : Fin 3) :
    middleGraph.IsLink 0 x y ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := Iff.rfl

@[simp]
lemma middleGraph_isLink_one (x y : Fin 3) :
    middleGraph.IsLink 1 x y ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := Iff.rfl

@[simp]
lemma middleGraph_isLink_two (x y : Fin 3) :
    middleGraph.IsLink 2 x y ↔ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := Iff.rfl

@[simp]
lemma middleGraph_isLink_three (x y : Fin 3) :
    middleGraph.IsLink 3 x y ↔ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := Iff.rfl

lemma middleGraph_connected : middleGraph.Connected := by
  refine connected_fin3_of_reachable middleGraph_vertexSet ?_ ?_
  · exact Graph.IsLink.reachable (show middleGraph.IsLink 0 0 1 by simp)
  · exact (Graph.IsLink.reachable (show middleGraph.IsLink 0 0 1 by simp)).trans
      (Graph.IsLink.reachable (show middleGraph.IsLink 2 1 2 by simp))

lemma middleGraph_loopless : middleGraph.Loopless := by
  refine ⟨fun e x hx ↦ ?_⟩
  rw [← Graph.isLink_self_iff] at hx
  rcases mem_fin4_cases e with rfl | rfl | rfl | rfl
  · simp only [middleGraph_isLink_zero] at hx; fin_cases x <;> simp at hx
  · simp only [middleGraph_isLink_one] at hx; fin_cases x <;> simp at hx
  · simp only [middleGraph_isLink_two] at hx; fin_cases x <;> simp at hx
  · simp only [middleGraph_isLink_three] at hx; fin_cases x <;> simp at hx

/-- The equator matroid `M'` on `Fin 4`, defined as `middleGraph.cycleMatroid`, whose bases are
`{0, 2}`, `{0, 3}`, `{1, 2}`, `{1, 3}`. -/
noncomputable def matroidMPrime : Matroid (Fin 4) := middleGraph.cycleMatroid

lemma matroidMPrime_def : matroidMPrime = middleGraph.cycleMatroid := rfl

@[simp, grind =]
lemma matroidMPrime_ground : matroidMPrime.E = Set.univ := by
  rw [matroidMPrime_def, Graph.cycleMatroid_ground, middleGraph_edgeSet]

instance instFiniteMatroidMPrime : matroidMPrime.Finite := ⟨Set.toFinite _⟩

lemma matroidMPrime_rank : matroidMPrime.rank = 2 := by
  rw [matroidMPrime_def, Graph.cycleMatroid_rank_eq, middleGraph_vertexSet,
    Graph.componentCount_eq_one_iff.mpr middleGraph_connected]
  simp

private lemma middleGraph_restrict_connected_of_base {B : Set (Fin 4)}
    (hcard : B.ncard = 2) (hne01 : B ≠ {0, 1}) (hne23 : B ≠ {2, 3}) :
    (middleGraph.restrict B).Connected := by
  have h01 : (0 : Fin 4) ∈ B ∨ (1 : Fin 4) ∈ B := by
    by_contra h
    push Not at h
    have hsub : B ⊆ {2, 3} := fun e he ↦ by
      rcases mem_fin4_cases e with rfl | rfl | rfl | rfl
      · exact (h.1 he).elim
      · exact (h.2 he).elim
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ rfl
    exact hne23 (Set.eq_of_subset_of_ncard_le hsub
      (by rw [hcard, Set.ncard_pair (by decide : (2 : Fin 4) ≠ 3)]) (Set.toFinite _))
  have h23 : (2 : Fin 4) ∈ B ∨ (3 : Fin 4) ∈ B := by
    by_contra h
    push Not at h
    have hsub : B ⊆ {0, 1} := fun e he ↦ by
      rcases mem_fin4_cases e with rfl | rfl | rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ rfl
      · exact (h.1 he).elim
      · exact (h.2 he).elim
    exact hne01 (Set.eq_of_subset_of_ncard_le hsub
      (by rw [hcard, Set.ncard_pair (by decide : (0 : Fin 4) ≠ 1)]) (Set.toFinite _))
  have r01 : (middleGraph.restrict B).Reachable 0 1 := by
    rcases h01 with h0 | h1
    · exact Graph.IsLink.reachable (show (middleGraph.restrict B).IsLink 0 0 1 by simp [h0])
    · exact Graph.IsLink.reachable (show (middleGraph.restrict B).IsLink 1 0 1 by simp [h1])
  have r12 : (middleGraph.restrict B).Reachable 1 2 := by
    rcases h23 with h2 | h3
    · exact Graph.IsLink.reachable (show (middleGraph.restrict B).IsLink 2 1 2 by simp [h2])
    · exact Graph.IsLink.reachable (show (middleGraph.restrict B).IsLink 3 1 2 by simp [h3])
  exact connected_fin3_of_reachable (by simp) r01 (r01.trans r12)

/-- Bases of `matroidMPrime` are precisely the `2`-element subsets of `Fin 4` other than `{0, 1}`
and `{2, 3}`. -/
theorem matroidMPrime_isBase_iff {B : Set (Fin 4)} :
    matroidMPrime.IsBase B ↔ B.ncard = 2 ∧ B ≠ {0, 1} ∧ B ≠ {2, 3} := by
  constructor
  · intro hB
    refine ⟨hB.ncard_eq_rank.trans matroidMPrime_rank, ?_, ?_⟩
    · rintro rfl
      have hF : (middleGraph.restrict ({0, 1} : Set (Fin 4))).IsForest := by
        have hi := hB.indep
        rw [matroidMPrime_def, Graph.cycleMatroid_indep_iff] at hi
        exact hi.2
      have h0 : (middleGraph.restrict ({0, 1} : Set (Fin 4))).IsLink 0 0 1 := by simp
      have h1 : (middleGraph.restrict ({0, 1} : Set (Fin 4))).IsLink 1 0 1 := by simp
      have heq : (0 : Fin 4) = 1 := hF.eq_of_isLink h1 h0
      exact absurd heq (by decide)
    · rintro rfl
      have hF : (middleGraph.restrict ({2, 3} : Set (Fin 4))).IsForest := by
        have hi := hB.indep
        rw [matroidMPrime_def, Graph.cycleMatroid_indep_iff] at hi
        exact hi.2
      have h2 : (middleGraph.restrict ({2, 3} : Set (Fin 4))).IsLink 2 1 2 := by simp
      have h3 : (middleGraph.restrict ({2, 3} : Set (Fin 4))).IsLink 3 1 2 := by simp
      have heq : (2 : Fin 4) = 3 := hF.eq_of_isLink h3 h2
      exact absurd heq (by decide)
  · rintro ⟨hcard, hne01, hne23⟩
    rw [matroidMPrime_def, middleGraph_connected.cycleMatroid_isBase_iff]
    refine ⟨Set.subset_univ B, ?_⟩
    rw [Graph.isSpanningTree_def]
    refine ⟨Graph.restrict_isSpanningSubgraph _ _, ?_⟩
    rw [Graph.isTree_iff_connected_and_ncard_vertexSet_eq]
    refine ⟨middleGraph_restrict_connected_of_base hcard hne01 hne23, ?_⟩
    rw [Graph.vertexSet_restrict, Graph.edgeSet_restrict, middleGraph_vertexSet,
      middleGraph_edgeSet, Set.univ_inter, Set.ncard_univ, Nat.card_fin, hcard]

private lemma ncard_split_pairs (S : Set (Fin 4)) :
    (S ∩ {0, 1}).ncard + (S ∩ {2, 3}).ncard = S.ncard := by
  have hunion : (S ∩ {0, 1}) ∪ (S ∩ {2, 3}) = S := by
    ext e
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    · intro he
      rcases mem_fin4_cases e with rfl | rfl | rfl | rfl <;> simp [he]
  have hdisj : Disjoint (S ∩ {0, 1}) (S ∩ {2, 3}) := by
    rw [Set.disjoint_left]
    rintro e ⟨_, he01⟩ ⟨_, he23⟩
    rcases mem_fin4_cases e with rfl | rfl | rfl | rfl <;> simp at he01 he23
  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion]

/-- A subset `B : Set (Fin 4)` is a base of `matroidMPrime` if and only if it picks exactly one
edge from `{0, 1}` and one edge from `{2, 3}`. -/
theorem matroidMPrime_isBase_iff_ncard_inter {B : Set (Fin 4)} :
    matroidMPrime.IsBase B ↔ (B ∩ {0, 1}).ncard = 1 ∧ (B ∩ {2, 3}).ncard = 1 := by
  rw [matroidMPrime_isBase_iff]
  have hsplit := ncard_split_pairs B
  have hle01 : (B ∩ {0, 1}).ncard ≤ 2 := ncard_le_two_of_subset_pair Set.inter_subset_right
  have hle23 : (B ∩ {2, 3}).ncard ≤ 2 := ncard_le_two_of_subset_pair Set.inter_subset_right
  constructor
  · rintro ⟨hcard, hne01, hne23⟩
    have hlt01 : (B ∩ {0, 1}).ncard < 2 := by
      refine lt_of_le_of_ne hle01 fun h2 ↦ hne01 ?_
      have h01_eq : B ∩ {0, 1} = {0, 1} := Set.eq_of_subset_of_ncard_le Set.inter_subset_right
        (by rw [h2, Set.ncard_pair (by decide : (0 : Fin 4) ≠ 1)]) (Set.toFinite _)
      have hB01 : {0, 1} ⊆ B := h01_eq ▸ Set.inter_subset_left
      exact (Set.eq_of_subset_of_ncard_le hB01
        (by rw [hcard, Set.ncard_pair (by decide : (0 : Fin 4) ≠ 1)]) (Set.toFinite _)).symm
    have hlt23 : (B ∩ {2, 3}).ncard < 2 := by
      refine lt_of_le_of_ne hle23 fun h2 ↦ hne23 ?_
      have h23_eq : B ∩ {2, 3} = {2, 3} := Set.eq_of_subset_of_ncard_le Set.inter_subset_right
        (by rw [h2, Set.ncard_pair (by decide : (2 : Fin 4) ≠ 3)]) (Set.toFinite _)
      have hB23 : {2, 3} ⊆ B := h23_eq ▸ Set.inter_subset_left
      exact (Set.eq_of_subset_of_ncard_le hB23
        (by rw [hcard, Set.ncard_pair (by decide : (2 : Fin 4) ≠ 3)]) (Set.toFinite _)).symm
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, ?_, ?_⟩
    · rintro rfl
      have : ({0, 1} ∩ {0, 1} : Set (Fin 4)).ncard = 2 := by
        rw [Set.inter_self, Set.ncard_pair (by decide : (0 : Fin 4) ≠ 1)]
      omega
    · rintro rfl
      have : ({2, 3} ∩ {2, 3} : Set (Fin 4)).ncard = 2 := by
        rw [Set.inter_self, Set.ncard_pair (by decide : (2 : Fin 4) ≠ 3)]
      omega

/-- Independent sets of `matroidMPrime` are precisely the subsets containing at most one edge from
`{0, 1}` and at most one edge from `{2, 3}`. -/
theorem matroidMPrime_indep_iff {I : Set (Fin 4)} :
    matroidMPrime.Indep I ↔ (I ∩ {0, 1}).ncard ≤ 1 ∧ (I ∩ {2, 3}).ncard ≤ 1 := by
  classical
  constructor
  · intro hI
    obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
    obtain ⟨h1, h2⟩ := matroidMPrime_isBase_iff_ncard_inter.mp hB
    exact ⟨(Set.ncard_le_ncard (Set.inter_subset_inter_left _ hIB) (Set.toFinite _)).trans_eq h1,
      (Set.ncard_le_ncard (Set.inter_subset_inter_left _ hIB) (Set.toFinite _)).trans_eq h2⟩
  · rintro ⟨h1, h2⟩
    let a : Fin 4 := if (0 : Fin 4) ∈ I then 0 else 1
    let b : Fin 4 := if (2 : Fin 4) ∈ I then 2 else 3
    have ha01 : a ∈ ({0, 1} : Set (Fin 4)) := by
      by_cases h0 : (0 : Fin 4) ∈ I <;> simp [a, h0]
    have hb23 : b ∈ ({2, 3} : Set (Fin 4)) := by
      by_cases h2' : (2 : Fin 4) ∈ I <;> simp [b, h2']
    have hab : a ≠ b := by
      rcases ha01 with ha0 | ha1 <;> rcases hb23 with hb2 | hb3
      · simp [ha0, hb2]
      · rw [ha0, Set.mem_singleton_iff.mp hb3]; decide
      · rw [Set.mem_singleton_iff.mp ha1, hb2]; decide
      · rw [Set.mem_singleton_iff.mp ha1, Set.mem_singleton_iff.mp hb3]; decide
    have hB : matroidMPrime.IsBase {a, b} := by
      rw [matroidMPrime_isBase_iff]
      refine ⟨Set.ncard_pair hab, ?_, ?_⟩
      · intro h
        have hmem : b ∈ ({0, 1} : Set (Fin 4)) := h ▸ Set.mem_insert_of_mem _ rfl
        rcases hb23 with hb2 | hb3
        · rw [hb2] at hmem; simp at hmem
        · rw [Set.mem_singleton_iff.mp hb3] at hmem; simp at hmem
      · intro h
        have hmem : a ∈ ({2, 3} : Set (Fin 4)) := h ▸ Set.mem_insert _ _
        rcases ha01 with ha0 | ha1
        · rw [ha0] at hmem; simp at hmem
        · rw [Set.mem_singleton_iff.mp ha1] at hmem; simp at hmem
    refine hB.indep.subset fun e he ↦ ?_
    rcases mem_fin4_cases e with rfl | rfl | rfl | rfl
    · simp [a, he]
    · have h0not : (0 : Fin 4) ∉ I := fun h0 ↦ by
        have hsub : {0, 1} ⊆ I ∩ {0, 1} := Set.pair_subset ⟨h0, by simp⟩ ⟨he, by simp⟩
        have hc := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans h1
        rw [Set.ncard_pair (by decide : (0 : Fin 4) ≠ 1)] at hc
        omega
      simp [a, h0not]
    · simp [b, he]
    · have h2not : (2 : Fin 4) ∉ I := fun h2m ↦ by
        have hsub : {2, 3} ⊆ I ∩ {2, 3} := Set.pair_subset ⟨h2m, by simp⟩ ⟨he, by simp⟩
        have hc := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans h2
        rw [Set.ncard_pair (by decide : (2 : Fin 4) ≠ 3)] at hc
        omega
      simp [b, h2not]

instance instLooplessMatroidMPrime : matroidMPrime.Loopless := by
  rw [Matroid.loopless_iff_forall_isNonloop]
  intro e _
  rw [← Matroid.indep_singleton, matroidMPrime_indep_iff]
  exact ⟨(Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)).trans (by simp),
    (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)).trans (by simp)⟩

/-- Equivalence identifying `Fin 4` with `Fin 2 ⊕ Fin 2` (`0, 1` on the left and `2, 3` on the
right). -/
def finFourEquivSum : Fin 4 ≃ Fin 2 ⊕ Fin 2 where
  toFun
    | 0 => Sum.inl 0
    | 1 => Sum.inl 1
    | 2 => Sum.inr 0
    | 3 => Sum.inr 1
  invFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inr 0 => 2
    | Sum.inr 1 => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by rcases x with x | x <;> fin_cases x <;> rfl

@[simp] lemma finFourEquivSum_zero : finFourEquivSum 0 = Sum.inl 0 := rfl
@[simp] lemma finFourEquivSum_one : finFourEquivSum 1 = Sum.inl 1 := rfl
@[simp] lemma finFourEquivSum_two : finFourEquivSum 2 = Sum.inr 0 := rfl
@[simp] lemma finFourEquivSum_three : finFourEquivSum 3 = Sum.inr 1 := rfl
@[simp] lemma finFourEquivSum_symm_inl_zero : finFourEquivSum.symm (Sum.inl 0) = 0 := rfl
@[simp] lemma finFourEquivSum_symm_inl_one : finFourEquivSum.symm (Sum.inl 1) = 1 := rfl
@[simp] lemma finFourEquivSum_symm_inr_zero : finFourEquivSum.symm (Sum.inr 0) = 2 := rfl
@[simp] lemma finFourEquivSum_symm_inr_one : finFourEquivSum.symm (Sum.inr 1) = 3 := rfl

lemma matroidMPrime_mapEquiv_finFourEquivSum :
    matroidMPrime.mapEquiv finFourEquivSum = (Matroid.unif 1 2).sum (Matroid.unif 1 2) := by
  refine Matroid.ext_indep (by simp) fun J _ ↦ ?_
  rw [Matroid.mapEquiv_indep_iff, matroidMPrime_indep_iff, Matroid.sum_indep_iff,
    Matroid.unif_indep_iff, Matroid.unif_indep_iff]
  have h1 : (finFourEquivSum.symm '' J) ∩ {0, 1} =
      (fun x : Fin 2 ↦ finFourEquivSum.symm (Sum.inl x)) '' (Sum.inl ⁻¹' J) := by
    ext e
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_preimage, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨u, huJ, rfl⟩, h01⟩
      rcases u with x | x
      · exact ⟨x, huJ, rfl⟩
      · fin_cases x <;> simp at h01
    · rintro ⟨x, hxJ, rfl⟩
      refine ⟨⟨Sum.inl x, hxJ, rfl⟩, ?_⟩
      fin_cases x <;> simp
  have h2 : (finFourEquivSum.symm '' J) ∩ {2, 3} =
      (fun x : Fin 2 ↦ finFourEquivSum.symm (Sum.inr x)) '' (Sum.inr ⁻¹' J) := by
    ext e
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_preimage, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨u, huJ, rfl⟩, h23⟩
      rcases u with x | x
      · fin_cases x <;> simp at h23
      · exact ⟨x, huJ, rfl⟩
    · rintro ⟨x, hxJ, rfl⟩
      refine ⟨⟨Sum.inr x, hxJ, rfl⟩, ?_⟩
      fin_cases x <;> simp
  have hinj1 : Function.Injective (fun x : Fin 2 ↦ finFourEquivSum.symm (Sum.inl x)) :=
    fun x y h ↦ Sum.inl.inj (finFourEquivSum.symm.injective h)
  have hinj2 : Function.Injective (fun x : Fin 2 ↦ finFourEquivSum.symm (Sum.inr x)) :=
    fun x y h ↦ Sum.inr.inj (finFourEquivSum.symm.injective h)
  rw [h1, h2, Set.ncard_image_of_injective _ hinj1, Set.ncard_image_of_injective _ hinj2,
    ← (Set.toFinite (Sum.inl ⁻¹' J)).cast_ncard_eq,
    ← (Set.toFinite (Sum.inr ⁻¹' J)).cast_ncard_eq]
  norm_cast

/-- The equator matroid `matroidMPrime` is isomorphic to
`(Matroid.unif 1 2).sum (Matroid.unif 1 2)`. -/
theorem matroidMPrime_isIso_unif_sum :
    matroidMPrime.IsIso ((Matroid.unif 1 2).sum (Matroid.unif 1 2)) :=
  ⟨Matroid.Iso.ofEquiv matroidMPrime_mapEquiv_finFourEquivSum⟩

/-- The cycle matroid of the two-edge digon `Graph.banana (0 : Fin 2) 1 Set.univ` coincides with
`Matroid.unif 1 2`. -/
theorem cycleMatroid_banana_eq_unif_one_two :
    (Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))).cycleMatroid = Matroid.unif 1 2 := by
  refine Matroid.ext_indep (by simp) fun I _ ↦ ?_
  rw [Graph.cycleMatroid_indep_iff, Matroid.unif_indep_iff, Graph.edgeSet_banana,
    and_iff_right (Set.subset_univ I), ← (Set.toFinite I).cast_ncard_eq]
  norm_cast
  constructor
  · intro hF
    by_contra hgt
    have hcard : 2 ≤ I.ncard := by omega
    have hIeq : I = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ I)
      (by simp [hcard]) (Set.toFinite _)
    rw [hIeq] at hF
    have h0 : ((Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))).restrict Set.univ).IsLink
        0 0 1 := by simp
    have h1 : ((Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))).restrict Set.univ).IsLink
        1 0 1 := by simp
    have heq : (0 : Fin 2) = 1 := hF.eq_of_isLink h0 h1
    exact absurd heq (by decide)
  · intro hle
    rcases I.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · have heq : (Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))).restrict (∅ : Set (Fin 2)) =
          Graph.noEdge V(Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))) (Fin 2) := by
        ext <;> simp
      exact heq ▸ Graph.isForest_noEdge _
    · have hIeq : I = {e} := (Set.eq_of_subset_of_ncard_le
        (Set.singleton_subset_iff.mpr he) (by simpa using hle) (Set.toFinite _)).symm
      rw [hIeq]
      have heq : (Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))).restrict
          ({e} : Set (Fin 2)) = Graph.banana (0 : Fin 2) 1 {e} := by
        ext <;> simp
      exact heq ▸ Graph.isForest_banana_singleton (by decide : (0 : Fin 2) ≠ 1) e

/-- The equator matroid `matroidMPrime` is isomorphic to the cycle matroid of the graph 1-sum of
two digons identified at a vertex. -/
theorem matroidMPrime_isIso_oneSum_banana :
    matroidMPrime.IsIso
      ((Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))).oneSum
        (Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))) 1 0).cycleMatroid := by
  rw [Graph.cycleMatroid_oneSum, cycleMatroid_banana_eq_unif_one_two]
  exact matroidMPrime_isIso_unif_sum

/-- All pairs of elements in `Matroid.unif 2 4` are independent. -/
theorem unif_two_four_indep_of_ncard_le_two {I : Set (Fin 4)} (hI : I.ncard ≤ 2) :
    (Matroid.unif 2 4).Indep I := by
  rw [Matroid.unif_indep_iff, ← (Set.toFinite I).cast_ncard_eq]
  exact Nat.cast_le.mpr hI

/-- Circuits of `Matroid.unif 2 4` are precisely the `3`-element subsets of `Fin 4`. -/
theorem unif_two_four_isCircuit_iff {C : Set (Fin 4)} :
    (Matroid.unif 2 4).IsCircuit C ↔ C.ncard = 3 := by
  rw [Matroid.unif_isCircuit_iff, ← (Set.toFinite C).cast_ncard_eq]
  norm_cast

end GraphsAndMatroids

/-! ### 2. Base Polytope Subdivision of `U_{2,4}` -/

section BasePolytopeSubdivision

lemma basePolytope_unif_two_four_eq :
    (Matroid.unif 2 4).basePolytope =
      {x : Fin 4 → ℝ | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ x 0 + x 1 + x 2 + x 3 = 2} := by
  rw [Matroid.basePolytope_unif_eq_hypersimplex (by omega : 2 ≤ 4), Matroid.hypersimplex_def]
  ext x
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_four, Nat.cast_ofNat]
  exact ⟨fun ⟨h0, h1, hs⟩ ↦ ⟨fun i ↦ ⟨h0 i, h1 i⟩, hs⟩,
    fun ⟨h01, hs⟩ ↦ ⟨fun i ↦ (h01 i).1, fun i ↦ (h01 i).2, hs⟩⟩

/-- Base polytope of `matroidM1`: the top pyramid of the octahedron
`(Matroid.unif 2 4).basePolytope` cut out by `x 2 + x 3 ≤ 1`. -/
theorem basePolytope_matroidM1_eq :
    matroidM1.basePolytope =
      {x : Fin 4 → ℝ | x ∈ (Matroid.unif 2 4).basePolytope ∧ x 2 + x 3 ≤ 1} := by
  ext x
  simp only [Set.mem_ofPred_eq, basePolytope_unif_two_four_eq]
  rw [Matroid.mem_basePolytope_iff, matroidM1_rank, Fin.sum_univ_four, Nat.cast_ofNat]
  constructor
  · rintro ⟨h0, hsum, hrk⟩
    refine ⟨⟨fun i ↦ ⟨h0 i, ?_⟩, hsum⟩, ?_⟩
    · have hi := hrk {i}
      have hne : ({i} : Set (Fin 4)) ≠ {2, 3} := fun h ↦ by
        have hc := congr_arg Set.ncard h
        rw [Set.ncard_singleton, Set.ncard_pair (by decide : (2 : Fin 4) ≠ 3)] at hc
        omega
      rw [Finset.sum_singleton, Finset.coe_singleton, matroidM1_rk_eq, ite_eq_right hne,
        Set.ncard_singleton] at hi
      norm_num at hi
      exact hi
    · have h23 := hrk ({2, 3} : Finset (Fin 4))
      rw [Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), Finset.coe_insert, Finset.coe_singleton,
        matroidM1_rk_eq, ite_eq_left rfl] at h23
      norm_num at h23
      exact h23
  · rintro ⟨⟨h01, hsum⟩, h23⟩
    refine ⟨fun i ↦ (h01 i).1, hsum, fun S ↦ ?_⟩
    rw [matroidM1_rk_eq]
    split_ifs with hS
    · have hSfin : S = {2, 3} := Finset.coe_injective (by simpa using hS)
      subst hSfin
      rw [Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
      norm_num
      exact h23
    · have hS1 : ∑ i ∈ S, x i ≤ (S.card : ℝ) := by
        calc ∑ i ∈ S, x i ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (h01 i).2
          _ = (S.card : ℝ) := by simp
      have hS2 : ∑ i ∈ S, x i ≤ 2 := by
        calc ∑ i ∈ S, x i ≤ ∑ i : Fin 4, x i :=
              Finset.sum_le_univ_sum_of_nonneg fun i ↦ (h01 i).1
          _ = 2 := by rw [Fin.sum_univ_four]; exact hsum
      rw [Set.ncard_coe_finset]
      rcases le_total S.card 2 with hc | hc
      · rw [min_eq_left hc]
        exact hS1
      · rw [min_eq_right hc]
        norm_num
        exact hS2

/-- Base polytope of `matroidM2`: the bottom pyramid of the octahedron
`(Matroid.unif 2 4).basePolytope` cut out by `x 0 + x 1 ≤ 1`. -/
theorem basePolytope_matroidM2_eq :
    matroidM2.basePolytope =
      {x : Fin 4 → ℝ | x ∈ (Matroid.unif 2 4).basePolytope ∧ x 0 + x 1 ≤ 1} := by
  ext x
  rw [matroidM2_def, Matroid.mem_basePolytope_mapEquiv_iff]
  simp only [Set.mem_ofPred_eq, basePolytope_matroidM1_eq, basePolytope_unif_two_four_eq,
    Function.comp_apply, swapPairsPerm_two, swapPairsPerm_three]
  constructor
  · rintro ⟨⟨h01, hsum⟩, h01le⟩
    refine ⟨⟨fun i ↦ ?_, ?_⟩, h01le⟩
    · fin_cases i
      · simpa using h01 2
      · simpa using h01 3
      · simpa using h01 0
      · simpa using h01 1
    · change x 2 + x 3 + x 0 + x 1 = 2 at hsum
      linarith
  · rintro ⟨⟨h01, hsum⟩, h01le⟩
    refine ⟨⟨fun i ↦ ?_, ?_⟩, h01le⟩
    · fin_cases i
      · simpa using h01 2
      · simpa using h01 3
      · simpa using h01 0
      · simpa using h01 1
    · change x 2 + x 3 + x 0 + x 1 = 2
      linarith

/-- Base polytope of `matroidMPrime`: the square equator slice of `(Matroid.unif 2 4).basePolytope`
cut out by `x 0 + x 1 = 1`. -/
theorem basePolytope_matroidMPrime_eq :
    matroidMPrime.basePolytope =
      {x : Fin 4 → ℝ | x ∈ (Matroid.unif 2 4).basePolytope ∧ x 0 + x 1 = 1} := by
  ext x
  have hcomp : x = (x ∘ finFourEquivSum.symm) ∘ finFourEquivSum := by
    ext i
    simp
  conv_lhs => rw [hcomp]
  rw [← Matroid.mem_basePolytope_mapEquiv_iff matroidMPrime finFourEquivSum,
    matroidMPrime_mapEquiv_finFourEquivSum, Matroid.mem_basePolytope_sum_iff,
    Matroid.basePolytope_unif_eq_hypersimplex (by omega : 1 ≤ 2), Matroid.hypersimplex_def]
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, Function.comp_apply,
    finFourEquivSum_symm_inl_zero, finFourEquivSum_symm_inl_one,
    finFourEquivSum_symm_inr_zero, finFourEquivSum_symm_inr_one, Nat.cast_one,
    basePolytope_unif_two_four_eq]
  constructor
  · rintro ⟨⟨hl0, hl1, hlsum⟩, ⟨hr0, hr1, hrsum⟩⟩
    refine ⟨⟨fun i ↦ ?_, by linarith⟩, hlsum⟩
    fin_cases i
    · exact ⟨hl0 0, hl1 0⟩
    · exact ⟨hl0 1, hl1 1⟩
    · exact ⟨hr0 0, hr1 0⟩
    · exact ⟨hr0 1, hr1 1⟩
  · rintro ⟨⟨h01, hsum⟩, hx01⟩
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_, hx01⟩, ⟨fun i ↦ ?_, fun i ↦ ?_, by linarith⟩⟩
    · fin_cases i <;> exact (h01 _).1
    · fin_cases i <;> exact (h01 _).2
    · fin_cases i <;> exact (h01 _).1
    · fin_cases i <;> exact (h01 _).2

/-- The union of the two pyramid base polytopes `matroidM1.basePolytope` and
`matroidM2.basePolytope` equals the octahedron `(Matroid.unif 2 4).basePolytope`. -/
theorem basePolytope_unif_two_four_eq_union :
    matroidM1.basePolytope ∪ matroidM2.basePolytope = (Matroid.unif 2 4).basePolytope := by
  ext x
  simp only [Set.mem_union, basePolytope_matroidM1_eq, basePolytope_matroidM2_eq,
    Set.mem_ofPred_eq]
  constructor
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · intro hx
    have hsum : x 0 + x 1 + x 2 + x 3 = 2 := by
      have hx' := hx
      rw [basePolytope_unif_two_four_eq] at hx'
      exact hx'.2
    rcases le_total (x 2 + x 3) 1 with hle | hge
    · exact Or.inl ⟨hx, hle⟩
    · exact Or.inr ⟨hx, by linarith⟩

/-- The intersection of `matroidM1.basePolytope` and `matroidM2.basePolytope` equals the equator
polytope `matroidMPrime.basePolytope`. -/
theorem basePolytope_matroidM1_inter_matroidM2 :
    matroidM1.basePolytope ∩ matroidM2.basePolytope = matroidMPrime.basePolytope := by
  ext x
  simp only [Set.mem_inter_iff, basePolytope_matroidM1_eq, basePolytope_matroidM2_eq,
    basePolytope_matroidMPrime_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hx, h23⟩, ⟨_, h01⟩⟩
    have hsum : x 0 + x 1 + x 2 + x 3 = 2 := by
      have hx' := hx
      rw [basePolytope_unif_two_four_eq] at hx'
      exact hx'.2
    exact ⟨hx, by linarith⟩
  · rintro ⟨hx, h01⟩
    have hsum : x 0 + x 1 + x 2 + x 3 = 2 := by
      have hx' := hx
      rw [basePolytope_unif_two_four_eq] at hx'
      exact hx'.2
    exact ⟨⟨hx, by linarith⟩, ⟨hx, by linarith⟩⟩

/-- Polytope subdivision indicator identity for `U_{2,4} = M_1 ∪ M_2` with `M_1 ∩ M_2 = M'`. -/
theorem indicator_basePolytope_subdivision (x : Fin 4 → ℝ) :
    Set.indicator (Matroid.unif 2 4).basePolytope (1 : (Fin 4 → ℝ) → ℤ) x =
      Set.indicator matroidM1.basePolytope 1 x + Set.indicator matroidM2.basePolytope 1 x -
        Set.indicator matroidMPrime.basePolytope 1 x := by
  rw [← basePolytope_unif_two_four_eq_union, ← basePolytope_matroidM1_inter_matroidM2]
  by_cases h1 : x ∈ matroidM1.basePolytope <;> by_cases h2 : x ∈ matroidM2.basePolytope <;>
    simp [Set.indicator, h1, h2]

/-- Witness separating the three pieces of the octahedron subdivision: `{0, 1}` lies strictly in
`matroidM1`, `{2, 3}` lies strictly in `matroidM2`, and `{0, 2}` lies in the shared slice
`matroidMPrime`. -/
theorem basePolytope_subdivision_witnesses :
    Matroid.baseIndicator ({0, 1} : Set (Fin 4)) ∈
        matroidM1.basePolytope \ matroidM2.basePolytope ∧
      Matroid.baseIndicator ({2, 3} : Set (Fin 4)) ∈
        matroidM2.basePolytope \ matroidM1.basePolytope ∧
      Matroid.baseIndicator ({0, 2} : Set (Fin 4)) ∈ matroidMPrime.basePolytope := by
  have hb01 : matroidM1.IsBase ({0, 1} : Set (Fin 4)) :=
    matroidM1_isBase_iff.mpr ⟨Set.ncard_pair (by decide), fun h ↦ by
      have hm : (0 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := h ▸ Set.mem_insert _ _
      simp at hm⟩
  have hb23 : matroidM2.IsBase ({2, 3} : Set (Fin 4)) :=
    matroidM2_isBase_iff.mpr ⟨Set.ncard_pair (by decide), fun h ↦ by
      have hm : (2 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) := h ▸ Set.mem_insert _ _
      simp at hm⟩
  have hb02 : matroidMPrime.IsBase ({0, 2} : Set (Fin 4)) :=
    matroidMPrime_isBase_iff.mpr ⟨Set.ncard_pair (by decide),
      fun h ↦ by
        have hm : (2 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) := h ▸ Set.mem_insert_of_mem _ rfl
        simp at hm,
      fun h ↦ by
        have hm : (0 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := h ▸ Set.mem_insert _ _
        simp at hm⟩
  refine ⟨⟨Matroid.baseIndicator_mem_basePolytope hb01, fun h ↦ ?_⟩,
    ⟨Matroid.baseIndicator_mem_basePolytope hb23, fun h ↦ ?_⟩,
    Matroid.baseIndicator_mem_basePolytope hb02⟩
  · rw [basePolytope_matroidM2_eq] at h
    have hle := h.2
    simp [Matroid.baseIndicator_apply_of_mem] at hle
    linarith
  · rw [basePolytope_matroidM1_eq] at h
    have hle := h.2
    simp [Matroid.baseIndicator_apply_of_mem] at hle
    linarith

end BasePolytopeSubdivision

end Papers.arxiv_2505_02822

end
