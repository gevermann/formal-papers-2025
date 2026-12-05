module

/-
Source paper attribution (adapted work):
- Title: Greedy Gossiping
- Author: Kada K. Williams (2025)
- Source: arXiv:2506.17804v1 (https://arxiv.org/abs/2506.17804v1)
- Copyright: Copyright © 2025 Kada K. Williams
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Warranty disclaimer: Licensed work is provided "as-is" without warranty of any kind
  (CC BY 4.0 §5).
- Adaptation notice: This file is an AI-generated Lean 4 formalization adapted from the source
  paper.
- Non-endorsement: The author and licensor do not endorse this adaptation or its use.
-/

public import Papers.arxiv_2506_17804.CountingBound

/-!
# Section 2.5 (Part 1) — Permutation Invariance and Tree Components of Call Graphs

This module formalizes the connected-component partition identities and tree-component splitting and
merging lemmas used in the proof of Lemma 5 and Lemma 7 (`main.tex:118-121, 141-143`) of Kada K.
Williams, *Greedy Gossiping* (`arXiv:2506.17804v1`):

1. **Permutation invariance and component counting**:
   - `Papers.arxiv_2506_17804.mem_compMap_iff_eqvGen`,
     `Papers.arxiv_2506_17804.compMap_of_perm`,
     `Papers.arxiv_2506_17804.edgesIn_of_perm`: invariance of connected components and edge counts
     under permutations of the call sequence.
   - `Papers.arxiv_2506_17804.sum_card_components_eq_card_univ`,
     `Papers.arxiv_2506_17804.sum_edgesIn_components_le_length`,
     `Papers.arxiv_2506_17804.card_univ_le_length_add_card_components`: component partition
     identities and the bound $|V| \le |E| + |\text{components}|$.
2. **Tree components (`treeComponents`, `main.tex:120`)**:
   - `Papers.arxiv_2506_17804.treeComponents`: connected components $C$ satisfying
     $\text{edgesIn calls } C + 1 = |C|$.
   - `Papers.arxiv_2506_17804.card_univ_le_length_add_card_treeComponents`,
     `Papers.arxiv_2506_17804.two_le_card_treeComponents`: a call graph with $n - 2$ edges on $n$
     vertices has at least two tree components.
   - `Papers.arxiv_2506_17804.tree_split_of_concat`,
     `Papers.arxiv_2506_17804.tree_merge_of_concat`,
     `Papers.arxiv_2506_17804.tree_unchanged_of_concat`: behavior of tree components under
     removing or adding a single call.

## Main declarations

- `Papers.arxiv_2506_17804.compMap_of_perm`,
  `Papers.arxiv_2506_17804.components_of_perm`,
  `Papers.arxiv_2506_17804.edgesIn_of_perm`
- `Papers.arxiv_2506_17804.card_univ_le_length_add_card_components`,
  `Papers.arxiv_2506_17804.treeComponents`,
  `Papers.arxiv_2506_17804.two_le_card_treeComponents`
- `Papers.arxiv_2506_17804.tree_split_of_concat`,
  `Papers.arxiv_2506_17804.tree_unchanged_of_concat`,
  `Papers.arxiv_2506_17804.tree_merge_of_concat`

## Source correspondence

- `main.tex`, Section 2.5 (lines 118--121, 141--143).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_17804

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

/-! ### Permutation Invariance of `compMap` and `edgesIn` -/

/-- Characterization of `u ∈ compMap calls v` as the equivalence closure of adjacency in `calls`. -/
lemma mem_compMap_iff_eqvGen (calls : List (Sym2 V)) (u v : V) :
    u ∈ compMap calls v ↔ Relation.EqvGen (fun x y ↦ s(x, y) ∈ calls) u v := by
  constructor
  · induction calls using List.reverseRecOn generalizing u v with
    | nil =>
      simp only [compMap_nil, mem_singleton]
      rintro rfl
      exact Relation.EqvGen.refl u
    | append_singleton prev e ih =>
      have hmono : ∀ {a b : V},
          Relation.EqvGen (fun x y ↦ s(x, y) ∈ prev) a b →
            Relation.EqvGen (fun x y ↦ s(x, y) ∈ prev ++ [e]) a b := by
        intro a b hab
        induction hab with
        | rel x y hxy => exact Relation.EqvGen.rel x y (List.mem_append_left _ hxy)
        | refl x => exact Relation.EqvGen.refl x
        | symm x y _ hxy => exact Relation.EqvGen.symm x y hxy
        | trans x y z _ _ hxy hyz => exact Relation.EqvGen.trans x y z hxy hyz
      induction e using Sym2.ind with
      | _ x y =>
        rw [compMap_concat, compStep_mk]
        have hxy_rel : Relation.EqvGen (fun a b ↦ s(a, b) ∈ prev ++ [s(x, y)]) x y :=
          Relation.EqvGen.rel x y (List.mem_append_right _ (List.mem_singleton_self _))
        split_ifs with hv
        · intro hu
          rw [mem_union] at hu hv
          have hu_x : Relation.EqvGen (fun a b ↦ s(a, b) ∈ prev ++ [s(x, y)]) u x := by
            rcases hu with hux | huy
            · exact hmono (ih u x hux)
            · exact Relation.EqvGen.trans u y x (hmono (ih u y huy))
                (Relation.EqvGen.symm x y hxy_rel)
          have hv_x : Relation.EqvGen (fun a b ↦ s(a, b) ∈ prev ++ [s(x, y)]) v x := by
            rcases hv with hvx | hvy
            · exact hmono (ih v x hvx)
            · exact Relation.EqvGen.trans v y x (hmono (ih v y hvy))
                (Relation.EqvGen.symm x y hxy_rel)
          exact Relation.EqvGen.trans u x v hu_x (Relation.EqvGen.symm v x hv_x)
        · intro hu
          exact hmono (ih u v hu)
  · intro h
    induction h with
    | rel x y hxy =>
      rw [compMap_eq_of_mem]
      exact compMap_eq_of_mem_edge hxy (Sym2.mem_mk_left x y) (Sym2.mem_mk_right x y)
    | refl x => exact self_mem_compMap calls x
    | symm x y _ ih => exact compMap_symm calls ih
    | trans x y z _ _ ih₁ ih₂ =>
      rw [compMap_eq_of_mem] at ih₁ ih₂ ⊢
      exact ih₁.trans ih₂

/-- Permuting a call sequence preserves `compMap`. -/
lemma compMap_of_perm {c₁ c₂ : List (Sym2 V)} (hp : c₁.Perm c₂) :
    compMap c₁ = compMap c₂ := by
  ext v u
  simp only [mem_compMap_iff_eqvGen, hp.mem_iff]

/-- Permuting a call sequence preserves `components`. -/
lemma components_of_perm [Fintype V] {c₁ c₂ : List (Sym2 V)} (hp : c₁.Perm c₂) :
    components c₁ = components c₂ := by
  rw [components_def, components_def, compMap_of_perm hp]

/-- Permuting a call sequence preserves `edgesIn`. -/
lemma edgesIn_of_perm {c₁ c₂ : List (Sym2 V)} (hp : c₁.Perm c₂) (S : Finset V) :
    edgesIn c₁ S = edgesIn c₂ S := by
  rw [edgesIn_def, edgesIn_def]
  exact (hp.filter _).length_eq

/-- For two distinct connected components `T₁ = compMap calls x` and `T₂ = compMap calls y`,
every edge of `calls` in `T₁ ∪ T₂` lies either in `T₁` or in `T₂`. -/
lemma edgesIn_union_compMap_eq (calls : List (Sym2 V)) {x y : V}
    (hne : compMap calls x ≠ compMap calls y) :
    edgesIn calls (compMap calls x ∪ compMap calls y) =
      edgesIn calls (compMap calls x) + edgesIn calls (compMap calls y) := by
  apply le_antisymm
  · have haux : ∀ (xs : List (Sym2 V)), (∀ e ∈ xs, e ∈ calls) →
        edgesIn xs (compMap calls x ∪ compMap calls y) ≤
          edgesIn xs (compMap calls x) + edgesIn xs (compMap calls y) := by
      intro xs hsub
      induction xs with
      | nil => simp
      | cons e rest ih =>
        have he_in : e ∈ calls := hsub e List.mem_cons_self
        have hrest : ∀ e' ∈ rest, e' ∈ calls :=
          fun e' he' ↦ hsub e' (List.mem_cons_of_mem e he')
        have ih_rest := ih hrest
        induction e using Sym2.ind with
        | _ a b =>
          have hab_eq : compMap calls a = compMap calls b :=
            compMap_eq_of_mem_edge he_in (Sym2.mem_mk_left a b) (Sym2.mem_mk_right a b)
          simp only [edgesIn_cons, edgeSub_mk]
          by_cases h12 : a ∈ compMap calls x ∪ compMap calls y ∧
              b ∈ compMap calls x ∪ compMap calls y
          · rcases mem_union.mp h12.1 with hax | hay
            · have hbx : b ∈ compMap calls x := by
                rw [compMap_eq_of_mem] at hax ⊢
                exact hab_eq.symm.trans hax
              have h1 : a ∈ compMap calls x ∧ b ∈ compMap calls x := ⟨hax, hbx⟩
              simp only [decide_eq_true h12, decide_eq_true h1, ↓reduceIte]
              omega
            · have hby : b ∈ compMap calls y := by
                rw [compMap_eq_of_mem] at hay ⊢
                exact hab_eq.symm.trans hay
              have h2 : a ∈ compMap calls y ∧ b ∈ compMap calls y := ⟨hay, hby⟩
              simp only [decide_eq_true h12, decide_eq_true h2, ↓reduceIte]
              omega
          · simp only [decide_eq_false h12, Bool.false_eq_true, ↓reduceIte]
            omega
    exact haux calls (fun _ h ↦ h)
  · exact edgesIn_disjoint_add_le calls (compMap_disjoint_of_ne calls hne)

/-! ### Component Partition Identities and Tree Components -/

section Fintype

variable [Fintype V]

/-- Distinct connected components in `components calls` are pairwise disjoint. -/
lemma pairwiseDisjoint_components (calls : List (Sym2 V)) :
    (components calls : Set (Finset V)).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  rw [Finset.mem_coe, mem_components_iff] at hC₁ hC₂
  rcases hC₁ with ⟨v₁, rfl⟩
  rcases hC₂ with ⟨v₂, rfl⟩
  exact compMap_disjoint_of_ne calls hne

/-- The connected components of `calls` partition `V`, so their cardinalities sum to `|V|`. -/
theorem sum_card_components_eq_card_univ (calls : List (Sym2 V)) :
    ∑ C ∈ components calls, C.card = Fintype.card V := by
  have hbi : (components calls).biUnion id = Finset.univ := by
    ext v
    simp only [mem_biUnion, mem_components_iff, id_eq, mem_univ, iff_true]
    exact ⟨compMap calls v, ⟨v, rfl⟩, self_mem_compMap calls v⟩
  rw [← Finset.card_univ, ← hbi, Finset.card_biUnion (pairwiseDisjoint_components calls)]
  rfl

/-- The sum of `edgesIn calls C` over all connected components `C` is at most `calls.length`. -/
theorem sum_edgesIn_components_le_length (calls : List (Sym2 V)) :
    ∑ C ∈ components calls, edgesIn calls C ≤ calls.length := by
  have hsub : ∀ S : Finset (Finset V), S ⊆ components calls →
      ∑ C ∈ S, edgesIn calls C ≤ edgesIn calls (S.biUnion id) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert C₀ S hnotMem ih =>
      intro hsub_ins
      have hC₀ : C₀ ∈ components calls := hsub_ins (mem_insert_self C₀ S)
      have hS : S ⊆ components calls :=
        (subset_insert C₀ S).trans hsub_ins
      have hdisj : Disjoint C₀ (S.biUnion id) := by
        rw [Finset.disjoint_biUnion_right]
        intro C hC
        have hne : C₀ ≠ C := fun h ↦ hnotMem (h ▸ hC)
        exact pairwiseDisjoint_components calls hC₀ (hS hC) hne
      rw [Finset.sum_insert hnotMem, Finset.biUnion_insert]
      exact (Nat.add_le_add_left (ih hS) _).trans (edgesIn_disjoint_add_le calls hdisj)
  exact (hsub (components calls) (Subset.refl _)).trans (edgesIn_le_length calls _)

/-- Any call graph `calls` on a finite vertex set `V` satisfies
`|V| ≤ calls.length + (components calls).card` (`main.tex:142`). -/
theorem card_univ_le_length_add_card_components (calls : List (Sym2 V)) :
    Fintype.card V ≤ calls.length + (components calls).card := by
  have h1 : ∀ C ∈ components calls, C.card ≤ edgesIn calls C + 1 := by
    intro C hC
    rw [mem_components_iff] at hC
    rcases hC with ⟨v, rfl⟩
    exact card_compMap_le_edgesIn_add_one calls v
  have hsum := Finset.sum_le_sum h1
  rw [sum_card_components_eq_card_univ, Finset.sum_add_distrib, Finset.sum_const,
    smul_eq_mul, mul_one] at hsum
  have h2 := sum_edgesIn_components_le_length calls
  omega

/-- The set of tree components of `calls`, defined as connected components $C$ with
$\text{edgesIn calls } C + 1 = |C|$ (`main.tex:120`). -/
def treeComponents (calls : List (Sym2 V)) : Finset (Finset V) :=
  (components calls).filter fun C ↦ edgesIn calls C + 1 = C.card

lemma treeComponents_def (calls : List (Sym2 V)) :
    treeComponents calls = (components calls).filter fun C ↦ edgesIn calls C + 1 = C.card := by
  rfl

@[simp, grind =]
lemma mem_treeComponents_iff (calls : List (Sym2 V)) (C : Finset V) :
    C ∈ treeComponents calls ↔ C ∈ components calls ∧ edgesIn calls C + 1 = C.card := by
  simp [treeComponents]

lemma treeComponents_of_perm {c₁ c₂ : List (Sym2 V)} (hp : c₁.Perm c₂) :
    treeComponents c₁ = treeComponents c₂ := by
  ext C
  simp [components_of_perm hp, edgesIn_of_perm hp]

/-- The number of tree components in `calls` is at least `|V| - calls.length`. -/
theorem card_univ_le_length_add_card_treeComponents (calls : List (Sym2 V)) :
    Fintype.card V ≤ calls.length + (treeComponents calls).card := by
  have h1 : ∀ C ∈ components calls,
      C.card ≤ edgesIn calls C + if edgesIn calls C + 1 = C.card then 1 else 0 := by
    intro C hC
    have hle : C.card ≤ edgesIn calls C + 1 := by
      rcases (mem_components_iff calls C).mp hC with ⟨v, rfl⟩
      exact card_compMap_le_edgesIn_add_one calls v
    split_ifs with htree <;> omega
  have hsum := Finset.sum_le_sum h1
  rw [sum_card_components_eq_card_univ, Finset.sum_add_distrib] at hsum
  have hfilter :
      (∑ C ∈ components calls, if edgesIn calls C + 1 = C.card then 1 else 0) =
        (treeComponents calls).card := by
    rw [treeComponents_def, ← Finset.sum_filter]
    simp
  rw [hfilter] at hsum
  have h2 := sum_edgesIn_components_le_length calls
  omega

/-- A call graph of length $n - 2$ on $n$ vertices has at least $2$ tree components
(`main.tex:120`). -/
theorem two_le_card_treeComponents {n : ℕ} (hcard : Fintype.card V = n) (hn : 2 ≤ n)
    {pre : List (Sym2 V)} (hlen : pre.length = n - 2) :
    2 ≤ (treeComponents pre).card := by
  have h := card_univ_le_length_add_card_treeComponents pre
  omega

/-! ### Tree Splitting, Merging, and Preservation -/

/-- Removing the last edge `s(x, y)` from a tree component `C` of `init ++ [s(x, y)]` splits `C`
into two disjoint tree components `compMap init x` and `compMap init y` of `init` whose sizes sum
to `C.card` (`main.tex:120`). -/
lemma tree_split_of_concat (init : List (Sym2 V)) (x y : V)
    (htree : compMap (init ++ [s(x, y)]) x ∈ treeComponents (init ++ [s(x, y)])) :
    let Ta := compMap init x
    let Tb := compMap init y
    Ta ≠ Tb ∧
      Disjoint Ta Tb ∧
      Ta ∪ Tb = compMap (init ++ [s(x, y)]) x ∧
      Ta.card + Tb.card = (compMap (init ++ [s(x, y)]) x).card ∧
      1 ≤ Ta.card ∧
      1 ≤ Tb.card ∧
      Ta ∈ treeComponents init ∧
      Tb ∈ treeComponents init := by
  intro Ta Tb
  let C := compMap (init ++ [s(x, y)]) x
  have hC_eq : C = Ta ∪ Tb := by
    dsimp [C, Ta, Tb]
    rw [compMap_concat, compStep_mk]
    simp [self_mem_compMap init x]
  have hC_tree : edgesIn (init ++ [s(x, y)]) C + 1 = C.card :=
    (mem_treeComponents_iff _ C).mp htree |>.2
  have hxC : x ∈ C := by
    rw [hC_eq]; exact mem_union_left _ (self_mem_compMap init x)
  have hyC : y ∈ C := by
    rw [hC_eq]; exact mem_union_right _ (self_mem_compMap init y)
  have hedges_C : edgesIn (init ++ [s(x, y)]) C = edgesIn init C + 1 := by
    rw [edgesIn_append]
    simp [hxC, hyC]
  have hne : Ta ≠ Tb := by
    intro heq
    have hC_Ta : C = Ta := by rw [hC_eq, ← heq, union_idempotent]
    have hle := card_compMap_le_edgesIn_add_one init x
    change Ta.card ≤ edgesIn init Ta + 1 at hle
    rw [← hC_Ta] at hle
    omega
  have hdisj : Disjoint Ta Tb := compMap_disjoint_of_ne init hne
  have hcard_sum : Ta.card + Tb.card = C.card := by
    rw [hC_eq, card_union_of_disjoint hdisj]
  have hedges_sum : edgesIn init C = edgesIn init Ta + edgesIn init Tb := by
    rw [hC_eq]
    exact edgesIn_union_compMap_eq init hne
  have hle_a : Ta.card ≤ edgesIn init Ta + 1 := card_compMap_le_edgesIn_add_one init x
  have hle_b : Tb.card ≤ edgesIn init Tb + 1 := card_compMap_le_edgesIn_add_one init y
  have hpos_a : 1 ≤ Ta.card := Finset.card_pos.mpr ⟨x, self_mem_compMap init x⟩
  have hpos_b : 1 ≤ Tb.card := Finset.card_pos.mpr ⟨y, self_mem_compMap init y⟩
  have htree_a : Ta ∈ treeComponents init := by
    rw [mem_treeComponents_iff]
    refine ⟨(mem_components_iff init Ta).mpr ⟨x, rfl⟩, by omega⟩
  have htree_b : Tb ∈ treeComponents init := by
    rw [mem_treeComponents_iff]
    refine ⟨(mem_components_iff init Tb).mpr ⟨y, rfl⟩, by omega⟩
  exact ⟨hne, hdisj, hC_eq.symm, hcard_sum, hpos_a, hpos_b, htree_a, htree_b⟩

/-- Any tree component `T` of `init` that does not contain either endpoint of `s(u, v)` remains a
tree component of `init ++ [s(u, v)]`. -/
lemma tree_unchanged_of_concat (init : List (Sym2 V)) {u v : V} {T : Finset V}
    (hT : T ∈ treeComponents init) (hu : u ∉ T) (hv : v ∉ T) :
    T ∈ treeComponents (init ++ [s(u, v)]) := by
  rw [mem_treeComponents_iff] at hT ⊢
  rcases hT with ⟨hT_comp, hT_edges⟩
  rcases (mem_components_iff init T).mp hT_comp with ⟨w, rfl⟩
  have hnot_union : w ∉ compMap init u ∪ compMap init v := by
    rw [mem_union, not_or]
    exact ⟨fun h ↦ hu (compMap_symm init h), fun h ↦ hv (compMap_symm init h)⟩
  have hcomp_eq : compMap (init ++ [s(u, v)]) w = compMap init w := by
    rw [compMap_concat, compStep_mk]
    simp [hnot_union]
  refine ⟨(mem_components_iff _ _).mpr ⟨w, hcomp_eq⟩, ?_⟩
  rw [edgesIn_append]
  have he0 : edgesIn [s(u, v)] (compMap init w) = 0 := by
    simp [hu]
  omega

/-- Adding an edge `s(u, v)` between two distinct tree components `T₁ = compMap init u` and
`T₂ = compMap init v` of `init` merges them into a single tree component `T₁ ∪ T₂` of
`init ++ [s(u, v)]` (`main.tex:120`). -/
lemma tree_merge_of_concat (init : List (Sym2 V)) {u v : V}
    (hu : compMap init u ∈ treeComponents init)
    (hv : compMap init v ∈ treeComponents init)
    (hne : compMap init u ≠ compMap init v) :
    compMap init u ∪ compMap init v ∈ treeComponents (init ++ [s(u, v)]) ∧
      (compMap init u ∪ compMap init v).card =
        (compMap init u).card + (compMap init v).card := by
  have hdisj : Disjoint (compMap init u) (compMap init v) := compMap_disjoint_of_ne init hne
  have hcard : (compMap init u ∪ compMap init v).card =
      (compMap init u).card + (compMap init v).card := card_union_of_disjoint hdisj
  have hcomp_u : compMap (init ++ [s(u, v)]) u = compMap init u ∪ compMap init v := by
    rw [compMap_concat, compStep_mk]
    simp [self_mem_compMap init u]
  have h1 : edgesIn init (compMap init u) + 1 = (compMap init u).card :=
    (mem_treeComponents_iff init _).mp hu |>.2
  have h2 : edgesIn init (compMap init v) + 1 = (compMap init v).card :=
    (mem_treeComponents_iff init _).mp hv |>.2
  have hedges_init :
      edgesIn init (compMap init u ∪ compMap init v) =
        edgesIn init (compMap init u) + edgesIn init (compMap init v) :=
    edgesIn_union_compMap_eq init hne
  have hedges_concat :
      edgesIn (init ++ [s(u, v)]) (compMap init u ∪ compMap init v) =
        edgesIn init (compMap init u ∪ compMap init v) + 1 := by
    rw [edgesIn_append]
    have hu_mem : u ∈ compMap init u ∪ compMap init v :=
      mem_union_left _ (self_mem_compMap init u)
    have hv_mem : v ∈ compMap init u ∪ compMap init v :=
      mem_union_right _ (self_mem_compMap init v)
    simp [hu_mem, hv_mem]
  refine ⟨?_, hcard⟩
  rw [mem_treeComponents_iff]
  refine ⟨(mem_components_iff _ _).mpr ⟨u, hcomp_u⟩, by omega⟩

end Fintype

end Papers.arxiv_2506_17804
