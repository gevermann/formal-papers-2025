module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Vanderkam, "A Computational Proof of
   the Highest-Scoring Boggle Board", arXiv:2507.02117, https://arxiv.org/abs/2507.02117.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02117.SumChoiceTree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sublists

/-!
# Orderly Sum/Choice Tree Construction (`build_tree` and `buildTreeDedup`)

This module formalizes Listing 4 (`build_tree`) and its de-duplicated variant (`buildTreeDedup`)
from Dan Vanderkam, *"A Computational Proof of the Highest-Scoring Boggle Board"*
(`arXiv:2507.02117`):

- `collectClassPaths`: Trie-pruned DFS enumerating valid `(cell, letter)` word paths in a board
  class.
- `buildTree` and `buildTreeDedup`: orderly tree builders preserving `OrderlyFrom order 0`.
- `forceSum_buildTree_eq_multiboggleScore` and `forceSum_buildTree_independent`:
  `F(BuildTree(C), B) = M(B)` for all `B ∈ C`.
- `boggleScore_le_upperBound_buildTree`: `S(B) ≤ U(BuildTree(C))` for all `B ∈ C`.
- `forceSum_buildTreeDedup_eq_dedupMultiboggleScore`,
  `boggleScore_le_upperBound_buildTreeDedup`, and `upperBound_buildTreeDedup_le_buildTree`:
  `F(BuildTreeDedup(C), B) = D(B)` and `S(B) ≤ D(B) ≤ U(BuildTreeDedup(C)) ≤ U(BuildTree(C))`.
-/

public section

namespace Papers.arxiv_2507_02117

/-! ### Listing 4 (`build_tree`) and De-duplicated Tree Building (`buildTreeDedup`) -/

section BuildTree

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
variable (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- List-based board class membership: `B i ∈ L i` for every cell `i`. -/
@[expose] def boardMemListClass (B : Board ι α) (L : ι → List α) : Prop :=
  ∀ i, B i ∈ L i

/-- Recursive Trie-pruned DFS step for Listing 4 (`build_tree`), enumerating all valid
`(cell, letter)` paths in board class `L` that spell words in `trie`. -/
@[expose] def collectClassStep (cells : List ι) (L : ι → List α) :
    ℕ → ι → Trie α → ChoicePath ι α → List (ChoicePath ι α)
  | 0, _, _, _ => []
  | fuel + 1, idx, trie, revChoices =>
    (L idx).flatMap fun a =>
      match trie.child a with
      | none => []
      | some sub =>
        let nextChoices := (idx, a) :: revChoices
        let here := if sub.isWord then [nextChoices.reverse] else []
        let nbrs := cells.filter fun j =>
          decide (G.Adj idx j ∧ j ∉ nextChoices.map Prod.fst)
        here ++ nbrs.flatMap fun j => collectClassStep cells L fuel j sub nextChoices

/-- Complete Trie-pruned enumeration of all valid `(cell, letter)` word paths in board class `L`.
-/
@[expose] def collectClassPaths (cells : List ι) (L : ι → List α) (trie : Trie α) :
    List (ChoicePath ι α) :=
  cells.flatMap fun i => collectClassStep G cells L (Fintype.card ι) i trie []

/-- **Listing 4 (`build_tree`):** builds an orderly Sum/Choice tree for board class `L` using
Trie-pruned DFS and canonical cell order `order`. -/
@[expose] def buildTree (cells : List ι) (L : ι → List α) (trie : Trie α)
    (wordScore : List α → ℕ) {N : ℕ} (order : Fin N ≃ ι) : SumNode ι α :=
  (collectClassPaths G cells L trie).foldl
    (fun acc P => addWord acc (sortChoicePath order P) (wordScore (P.map Prod.snd)))
    SumNode.empty

/-- **De-duplicated `build_tree` (Section "De-duplicated Multiboggle"):** deduplicates
`(word, ordered_choices)` pairs before inserting into the orderly tree so each word is scored
once per distinct unordered set of cells. -/
@[expose] def buildTreeDedup (cells : List ι) (L : ι → List α) (trie : Trie α)
    (wordScore : List α → ℕ) {N : ℕ} (order : Fin N ≃ ι) : SumNode ι α :=
  let items := (collectClassPaths G cells L trie).map fun P =>
    (P.map Prod.snd, sortChoicePath order P)
  items.dedup.foldl
    (fun acc item => addWord acc item.2 (wordScore item.1))
    SumNode.empty

private theorem mem_collectClassStep (cells : List ι) (hcells : ∀ i, i ∈ cells) (L : ι → List α) :
    ∀ (fuel : ℕ) (idx : ι) (trie : Trie α) (revChoices : ChoicePath ι α),
      (revChoices.map Prod.fst).Nodup →
      idx ∉ revChoices.map Prod.fst →
      Fintype.card ι - revChoices.length ≤ fuel →
      ∀ P : ChoicePath ι α,
        P ∈ collectClassStep G cells L fuel idx trie revChoices ↔
          ∃ tail : ChoicePath ι α,
            ∃ a ∈ L idx,
              IsValidPath G (((idx, a) :: tail).map Prod.fst) ∧
              (∀ cl ∈ (idx, a) :: tail, cl.1 ∉ revChoices.map Prod.fst ∧ cl.2 ∈ L cl.1) ∧
              trie.contains (((idx, a) :: tail).map Prod.snd) = true ∧
              P = revChoices.reverse ++ ((idx, a) :: tail)
  | 0, idx, _, revChoices, hnodup, hnot, hfuel, _ => by
    have hcard : (idx :: revChoices.map Prod.fst).length ≤ Fintype.card ι := by
      rw [← List.toFinset_card_of_nodup (List.nodup_cons.2 ⟨hnot, hnodup⟩)]
      exact Finset.card_le_univ _
    simp only [List.length_cons, List.length_map] at hcard
    omega
  | fuel + 1, idx, trie, revChoices, hnodup, hnot, hfuel, P => by
    simp only [collectClassStep, List.mem_flatMap]
    constructor
    · rintro ⟨a, ha, hmem⟩
      cases hch : trie.child a with
      | none => simp [hch] at hmem
      | some sub =>
        simp only [hch, List.mem_append] at hmem
        set nextChoices := (idx, a) :: revChoices
        have hnodup₁ : (nextChoices.map Prod.fst).Nodup := List.nodup_cons.2 ⟨hnot, hnodup⟩
        have hfuel₁ : Fintype.card ι - nextChoices.length ≤ fuel := by
          simp only [nextChoices, List.length_cons]; omega
        rcases hmem with hhere | hrec
        · by_cases hsub : sub.isWord
          · simp only [hsub, ↓reduceIte, List.mem_singleton] at hhere
            subst hhere
            refine ⟨[], a, ha,
              ⟨List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _⟩,
              fun cl hcl => by
                simp only [List.mem_singleton] at hcl
                subst hcl; exact ⟨hnot, ha⟩, ?_, ?_⟩
            · rw [List.map_cons, List.map_nil, Trie.contains_cons_eq, hch]
              simpa [Trie.contains_nil] using hsub
            · simp [nextChoices]
          · simp [hsub] at hhere
        · rw [List.mem_flatMap] at hrec
          rcases hrec with ⟨j, hj, hstep⟩
          rw [List.mem_filter, decide_eq_true_eq] at hj
          rw [mem_collectClassStep cells hcells L fuel j sub nextChoices hnodup₁
            hj.2.2 hfuel₁ P] at hstep
          rcases hstep with ⟨tail', b, hb, hval, hdisj, hcont, rfl⟩
          refine ⟨(j, b) :: tail', a, ha, ?_, ?_, ?_, ?_⟩
          · refine ⟨List.cons_ne_nil _ _, List.nodup_cons.2 ⟨?_, hval.2.1⟩,
              List.isChain_cons_cons.2 ⟨hj.2.1, hval.2.2⟩⟩
            intro hmem_idx
            obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hmem_idx
            exact (hdisj cl hcl).1 List.mem_cons_self
          · intro cl hcl
            rcases List.mem_cons.1 hcl with rfl | hcl'
            · exact ⟨hnot, ha⟩
            · exact ⟨fun h => (hdisj cl hcl').1 (List.mem_cons_of_mem idx h), (hdisj cl hcl').2⟩
          · rw [List.map_cons, Trie.contains_cons_eq, hch]
            exact hcont
          · simp [nextChoices, List.append_assoc]
    · rintro ⟨tail, a, ha, hval, hdisj, hcont, rfl⟩
      refine ⟨a, ha, ?_⟩
      rw [List.map_cons, Trie.contains_cons_eq] at hcont
      cases hch : trie.child a with
      | none => simp [hch] at hcont
      | some sub =>
        rw [hch] at hcont
        simp only [List.mem_append]
        set nextChoices := (idx, a) :: revChoices
        have hnodup₁ : (nextChoices.map Prod.fst).Nodup := List.nodup_cons.2 ⟨hnot, hnodup⟩
        have hfuel₁ : Fintype.card ι - nextChoices.length ≤ fuel := by
          simp only [nextChoices, List.length_cons]; omega
        cases tail with
        | nil =>
          left
          have hsub : sub.isWord = true := by
            simpa [Trie.contains_nil] using hcont
          simp [hsub, nextChoices]
        | cons jb tail' =>
          rcases jb with ⟨j, b⟩
          right
          rw [List.mem_flatMap]
          have hj_adj : G.Adj idx j := (List.isChain_cons_cons.1 hval.2.2).1
          have hj_not : j ∉ nextChoices.map Prod.fst := by
            intro hmem
            rcases List.mem_cons.1 hmem with rfl | hjr
            · exact (List.nodup_cons.1 hval.2.1).1 List.mem_cons_self
            · exact (hdisj (j, b) (List.mem_cons_of_mem _ List.mem_cons_self)).1 hjr
          refine ⟨j, List.mem_filter.2 ⟨hcells j, decide_eq_true ⟨hj_adj, hj_not⟩⟩, ?_⟩
          rw [mem_collectClassStep cells hcells L fuel j sub nextChoices hnodup₁ hj_not hfuel₁]
          refine ⟨tail', b, (hdisj (j, b) (List.mem_cons_of_mem _ List.mem_cons_self)).2,
            ⟨List.cons_ne_nil _ _, (List.nodup_cons.1 hval.2.1).2,
              (List.isChain_cons_cons.1 hval.2.2).2⟩, ?_, hcont, ?_⟩
          · intro cl hcl
            refine ⟨fun h => ?_, (hdisj cl (List.mem_cons_of_mem _ hcl)).2⟩
            rcases List.mem_cons.1 h with hEq | hrev
            · exact (List.nodup_cons.1 hval.2.1).1 (List.mem_map.2 ⟨cl, hcl, hEq⟩)
            · exact (hdisj cl (List.mem_cons_of_mem _ hcl)).1 hrev
          · simp [nextChoices, List.append_assoc]

/-- Exact membership characterization of `collectClassPaths`. -/
theorem mem_collectClassPaths {cells : List ι} (hcells : ∀ i, i ∈ cells)
    (L : ι → List α) (trie : Trie α) {P : ChoicePath ι α} :
    P ∈ collectClassPaths G cells L trie ↔
      IsValidPath G (P.map Prod.fst) ∧
      (∀ cl ∈ P, cl.2 ∈ L cl.1) ∧
      trie.contains (P.map Prod.snd) = true := by
  simp only [collectClassPaths, List.mem_flatMap]
  constructor
  · rintro ⟨i, _, hmem⟩
    rw [mem_collectClassStep G cells hcells L (Fintype.card ι) i trie [] List.nodup_nil
      (by simp) (by simp) P] at hmem
    rcases hmem with ⟨tail, a, _, hval, hdisj, hcont, rfl⟩
    exact ⟨hval, fun cl hcl => (hdisj cl hcl).2, hcont⟩
  · rintro ⟨hval, hL, hcont⟩
    cases P with
    | nil => exact absurd rfl hval.1
    | cons ia tail =>
      rcases ia with ⟨i, a⟩
      refine ⟨i, hcells i, ?_⟩
      rw [mem_collectClassStep G cells hcells L (Fintype.card ι) i trie [] List.nodup_nil
        (by simp) (by simp)]
      exact ⟨tail, a, hL (i, a) List.mem_cons_self, hval,
        fun cl hcl => ⟨by simp, hL cl hcl⟩, hcont, rfl⟩

private theorem nodup_collectClassStep (cells : List ι) (hcells_nd : cells.Nodup)
    (hcells : ∀ i, i ∈ cells) (L : ι → List α) (hL_nd : ∀ i, (L i).Nodup) :
    ∀ (fuel : ℕ) (idx : ι) (trie : Trie α) (revChoices : ChoicePath ι α),
      (revChoices.map Prod.fst).Nodup →
      idx ∉ revChoices.map Prod.fst →
      Fintype.card ι - revChoices.length ≤ fuel →
      (collectClassStep G cells L fuel idx trie revChoices).Nodup
  | 0, _, _, _, _, _, _ => List.nodup_nil
  | fuel + 1, idx, trie, revChoices, hnodup, hnot, hfuel => by
    simp only [collectClassStep]
    rw [List.nodup_flatMap]
    refine ⟨fun a ha => ?_, ?_⟩
    · cases hch : trie.child a with
      | none => exact List.nodup_nil
      | some sub =>
        set nextChoices := (idx, a) :: revChoices
        have hnodup₁ : (nextChoices.map Prod.fst).Nodup := List.nodup_cons.2 ⟨hnot, hnodup⟩
        have hfuel₁ : Fintype.card ι - nextChoices.length ≤ fuel := by
          simp only [nextChoices, List.length_cons]; omega
        rw [List.nodup_append]
        refine ⟨by split_ifs <;> simp, ?_, ?_⟩
        · rw [List.nodup_flatMap]
          refine ⟨fun j hj => ?_, ?_⟩
          · rw [List.mem_filter, decide_eq_true_eq] at hj
            exact nodup_collectClassStep cells hcells_nd hcells L hL_nd fuel j sub
              nextChoices hnodup₁ hj.2.2 hfuel₁
          · refine (hcells_nd.filter _).imp_of_mem fun {j₁ j₂} hj₁ hj₂ hne => ?_
            rw [List.mem_filter, decide_eq_true_eq] at hj₁ hj₂
            intro P hP₁ hP₂
            rw [mem_collectClassStep G cells hcells L fuel j₁ sub nextChoices hnodup₁
              hj₁.2.2 hfuel₁] at hP₁
            rw [mem_collectClassStep G cells hcells L fuel j₂ sub nextChoices hnodup₁
              hj₂.2.2 hfuel₁] at hP₂
            rcases hP₁ with ⟨t₁, b₁, _, _, _, _, hEq₁⟩
            rcases hP₂ with ⟨t₂, b₂, _, _, _, _, hEq₂⟩
            have hcons := List.append_cancel_left (hEq₁.symm.trans hEq₂)
            exact hne (congrArg Prod.fst (List.cons.inj hcons).1)
        · intro P hP₁ Q hQ₂ hEq
          subst hEq
          by_cases hsub : sub.isWord
          · simp only [hsub, ↓reduceIte, List.mem_singleton] at hP₁
            rw [List.mem_flatMap] at hQ₂
            rcases hQ₂ with ⟨j, hj, hstep⟩
            rw [List.mem_filter, decide_eq_true_eq] at hj
            rw [mem_collectClassStep G cells hcells L fuel j sub nextChoices hnodup₁
              hj.2.2 hfuel₁] at hstep
            rcases hstep with ⟨t, b, _, _, _, _, hEq₂⟩
            have hlen := congrArg List.length (hP₁.symm.trans hEq₂)
            simp at hlen
          · simp [hsub] at hP₁
    · refine (hL_nd idx).imp_of_mem fun {a₁ a₂} ha₁ ha₂ hne => ?_
      intro P hP₁ hP₂
      have hspec : ∀ a,
          P ∈ (match trie.child a with
            | none => []
            | some sub =>
              let nextChoices := (idx, a) :: revChoices
              let here := if sub.isWord then [nextChoices.reverse] else []
              let nbrs := cells.filter fun j =>
                decide (G.Adj idx j ∧ j ∉ nextChoices.map Prod.fst)
              here ++ nbrs.flatMap fun j =>
                collectClassStep G cells L fuel j sub nextChoices) →
          ∃ tail, P = revChoices.reverse ++ ((idx, a) :: tail) := by
        intro a hmem
        cases hch : trie.child a with
        | none => simp [hch] at hmem
        | some sub =>
          simp only [hch, List.mem_append] at hmem
          rcases hmem with hhere | hrec
          · by_cases hsub : sub.isWord
            · simp only [hsub, ↓reduceIte, List.mem_singleton] at hhere
              exact ⟨[], by simpa using hhere⟩
            · simp [hsub] at hhere
          · rw [List.mem_flatMap] at hrec
            rcases hrec with ⟨j, hj, hstep⟩
            rw [List.mem_filter, decide_eq_true_eq] at hj
            have hnodup₁ : (((idx, a) :: revChoices).map Prod.fst).Nodup :=
              List.nodup_cons.2 ⟨hnot, hnodup⟩
            have hfuel₁ : Fintype.card ι - ((idx, a) :: revChoices).length ≤ fuel := by
              simp only [List.length_cons]; omega
            rw [mem_collectClassStep G cells hcells L fuel j sub _ hnodup₁ hj.2.2 hfuel₁] at hstep
            rcases hstep with ⟨t, b, _, _, _, _, hEq⟩
            exact ⟨(j, b) :: t, by simpa [List.append_assoc] using hEq⟩
      obtain ⟨t₁, hEq₁⟩ := hspec a₁ hP₁
      obtain ⟨t₂, hEq₂⟩ := hspec a₂ hP₂
      have hcons := List.append_cancel_left (hEq₁.symm.trans hEq₂)
      exact hne (congrArg Prod.snd (List.cons.inj hcons).1)

/-- `collectClassPaths` produces a duplicate-free list when `cells` and every `L i` are
duplicate-free. -/
theorem nodup_collectClassPaths {cells : List ι} (hcells_nd : cells.Nodup)
    (hcells : ∀ i, i ∈ cells) {L : ι → List α} (hL_nd : ∀ i, (L i).Nodup) (trie : Trie α) :
    (collectClassPaths G cells L trie).Nodup := by
  rw [collectClassPaths, List.nodup_flatMap]
  refine ⟨fun i _ => nodup_collectClassStep G cells hcells_nd hcells L hL_nd (Fintype.card ι) i
    trie [] List.nodup_nil (by simp) (by simp), ?_⟩
  refine hcells_nd.imp_of_mem fun {i₁ i₂} _ _ hne => ?_
  intro P hP₁ hP₂
  rw [mem_collectClassStep G cells hcells L (Fintype.card ι) i₁ trie [] List.nodup_nil
    (by simp) (by simp)] at hP₁
  rw [mem_collectClassStep G cells hcells L (Fintype.card ι) i₂ trie [] List.nodup_nil
    (by simp) (by simp)] at hP₂
  rcases hP₁ with ⟨t₁, a₁, _, _, _, _, hEq₁⟩
  rcases hP₂ with ⟨t₂, a₂, _, _, _, _, hEq₂⟩
  simp only [List.reverse_nil, List.nil_append] at hEq₁ hEq₂
  exact hne (congrArg Prod.fst (List.cons.inj (hEq₁.symm.trans hEq₂)).1)

/-- `buildTree` produces an orderly tree (`OrderlyFrom order 0`). -/
theorem orderlyFrom_buildTree {cells : List ι} (hcells : ∀ i, i ∈ cells)
    (L : ι → List α) (trie : Trie α) (wordScore : List α → ℕ)
    {N : ℕ} (order : Fin N ≃ ι) :
    OrderlyFrom order 0 (buildTree G cells L trie wordScore order) := by
  have hfold : ∀ (l : List (ChoicePath ι α)) (init : SumNode ι α),
      OrderlyFrom order 0 init →
      (∀ P ∈ l, (P.map Prod.fst).Nodup) →
      OrderlyFrom order 0
        (l.foldl (fun acc P => addWord acc (sortChoicePath order P) (wordScore (P.map Prod.snd)))
          init) := by
    intro l
    induction l with
    | nil => intro init hinit _; exact hinit
    | cons P Ps ih =>
      intro init hinit hnd
      exact ih _
        (orderlyFrom_addWord order hinit
          (pathOrderlyFrom_sortChoicePath order (hnd P List.mem_cons_self)))
        (fun Q hQ => hnd Q (List.mem_cons_of_mem _ hQ))
  refine hfold _ SumNode.empty trivial fun P hP => ?_
  exact ((mem_collectClassPaths G hcells L trie).1 hP).1.2.1

/-- `buildTreeDedup` produces an orderly tree (`OrderlyFrom order 0`). -/
theorem orderlyFrom_buildTreeDedup {cells : List ι} (hcells : ∀ i, i ∈ cells)
    (L : ι → List α) (trie : Trie α) (wordScore : List α → ℕ)
    {N : ℕ} (order : Fin N ≃ ι) :
    OrderlyFrom order 0 (buildTreeDedup G cells L trie wordScore order) := by
  have hfold : ∀ (l : List (List α × ChoicePath ι α)) (init : SumNode ι α),
      OrderlyFrom order 0 init →
      (∀ x ∈ l, PathOrderlyFrom order 0 x.2) →
      OrderlyFrom order 0
        (l.foldl (fun acc item => addWord acc item.2 (wordScore item.1)) init) := by
    intro l
    induction l with
    | nil => intro init hinit _; exact hinit
    | cons x xs ih =>
      intro init hinit hord
      exact ih _
        (orderlyFrom_addWord order hinit (hord x List.mem_cons_self))
        (fun y hy => hord y (List.mem_cons_of_mem _ hy))
  refine hfold _ SumNode.empty trivial fun x hx => ?_
  rw [List.mem_dedup, List.mem_map] at hx
  rcases hx with ⟨P, hP, rfl⟩
  exact pathOrderlyFrom_sortChoicePath order ((mem_collectClassPaths G hcells L trie).1 hP).1.2.1

/-- **Lemma (`F(BuildTree(C), B) = M(B)`):** for every board `B` in board class `L`, forcing
`buildTree` on `B` yields the exact Multiboggle score `M(B)`. -/
theorem forceSum_buildTree_eq_multiboggleScore
    {cells : List ι} (hcells_nd : cells.Nodup) (hcells : ∀ i, i ∈ cells)
    {L : ι → List α} (hL_nd : ∀ i, (L i).Nodup)
    {dict : Finset (List α)} {trie : Trie α}
    (htrie : ∀ w, trie.contains w = true ↔ w ∈ dict)
    (wordScore : List α → ℕ) {N : ℕ} (order : Fin N ≃ ι)
    {B : Board ι α} (hB : boardMemListClass B L) :
    forceSum (buildTree G cells L trie wordScore order) B =
      multiboggleScore G dict wordScore B := by
  have hfold :
      buildTree G cells L trie wordScore order =
        ((collectClassPaths G cells L trie).map fun P =>
          (sortChoicePath order P, wordScore (P.map Prod.snd))).foldl
          (fun acc x => addWord acc x.1 x.2) SumNode.empty := by
    simp [buildTree, List.foldl_map]
  rw [hfold, forceSum_foldl_addWord, forceSum_empty, Nat.zero_add, List.map_map]
  have hcongr :
      (collectClassPaths G cells L trie).map
          ((fun x : ChoicePath ι α × ℕ => if pathCompat x.1 B then x.2 else 0) ∘
            fun P => (sortChoicePath order P, wordScore (P.map Prod.snd))) =
        (collectClassPaths G cells L trie).map
          (fun P => if pathCompat P B then wordScore (P.map Prod.snd) else 0) := by
    refine List.map_congr_left fun P _ => ?_
    simp only [Function.comp_apply, pathCompat_perm (sortChoicePath_perm order P) B]
  rw [hcongr]
  have hnd := nodup_collectClassPaths G hcells_nd hcells hL_nd trie
  rw [← List.sum_toFinset _ hnd]
  have hfilter :
      ∑ P ∈ (collectClassPaths G cells L trie).toFinset,
          (if pathCompat P B then wordScore (P.map Prod.snd) else 0) =
        ∑ P ∈ (collectClassPaths G cells L trie).toFinset.filter (fun P => pathCompat P B),
          wordScore (P.map Prod.snd) := by
    rw [Finset.sum_filter]
  rw [hfilter]
  refine sum_eq_multiboggleScore G dict wordScore (fun P _ => P.map Prod.fst) ?_ ?_ ?_ ?_
  · intro P hP
    rw [Finset.mem_filter, List.mem_toFinset, mem_collectClassPaths G hcells L trie] at hP
    rw [mem_validWordPaths]
    have hmap : (P.map Prod.fst).map B = P.map Prod.snd := by
      rw [List.map_map]
      exact List.map_congr_left fun cl hcl => hP.2 cl hcl
    exact ⟨hP.1.1, hmap ▸ (htrie _).1 hP.1.2.2⟩
  · intro P₁ hP₁ P₂ hP₂ hEq
    rw [Finset.mem_filter] at hP₁ hP₂
    refine List.ext_getElem (by
      have := congrArg List.length hEq; simpa using this) fun k hk₁ hk₂ => ?_
    have hfst : P₁[k].1 = P₂[k].1 := by
      have := congrArg (fun l => l[k]?) hEq
      simpa [hk₁, hk₂] using this
    have hsnd₁ : B P₁[k].1 = P₁[k].2 := hP₁.2 P₁[k] (List.getElem_mem hk₁)
    have hsnd₂ : B P₂[k].1 = P₂[k].2 := hP₂.2 P₂[k] (List.getElem_mem hk₂)
    exact Prod.ext hfst (hsnd₁.symm.trans (hfst ▸ hsnd₂))
  · intro p hp
    rw [mem_validWordPaths] at hp
    refine ⟨p.map fun i => (i, B i), ?_, by simp [List.map_map, Function.comp_def]⟩
    rw [Finset.mem_filter, List.mem_toFinset, mem_collectClassPaths G hcells L trie]
    refine ⟨⟨by simpa [List.map_map, Function.comp_def] using hp.1, fun cl hcl => ?_, ?_⟩,
      fun cl hcl => ?_⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hcl
      exact hB i
    · simpa [List.map_map, Function.comp_def] using (htrie _).2 hp.2
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hcl
      rfl
  · intro P hP
    rw [Finset.mem_filter] at hP
    congr 1
    rw [List.map_map]
    exact (List.map_congr_left fun cl hcl => hP.2 cl hcl).symm

/-- **Lemma (`F(BuildTree(C), B)` is independent of `C`):** for any two board classes `L₁`, `L₂`
containing `B`, forcing their orderly trees on `B` yields the same value `M(B)`. -/
theorem forceSum_buildTree_independent
    {cells : List ι} (hcells_nd : cells.Nodup) (hcells : ∀ i, i ∈ cells)
    {L₁ L₂ : ι → List α} (hL₁_nd : ∀ i, (L₁ i).Nodup) (hL₂_nd : ∀ i, (L₂ i).Nodup)
    {dict : Finset (List α)} {trie : Trie α}
    (htrie : ∀ w, trie.contains w = true ↔ w ∈ dict)
    (wordScore : List α → ℕ) {N₁ N₂ : ℕ} (order₁ : Fin N₁ ≃ ι) (order₂ : Fin N₂ ≃ ι)
    {B : Board ι α} (hB₁ : boardMemListClass B L₁) (hB₂ : boardMemListClass B L₂) :
    forceSum (buildTree G cells L₁ trie wordScore order₁) B =
      forceSum (buildTree G cells L₂ trie wordScore order₂) B := by
  rw [forceSum_buildTree_eq_multiboggleScore G hcells_nd hcells hL₁_nd htrie wordScore order₁ hB₁,
    forceSum_buildTree_eq_multiboggleScore G hcells_nd hcells hL₂_nd htrie wordScore order₂ hB₂]

/-- **Theorem (`U(T) ≥ S(B)` for `T = BuildTree(C)` and `B ∈ C`):** the upper bound `U` on an
orderly Sum/Choice tree is a valid upper bound on the true Boggle score `S(B)` of every board in
the board class. -/
theorem boggleScore_le_upperBound_buildTree
    {cells : List ι} (hcells_nd : cells.Nodup) (hcells : ∀ i, i ∈ cells)
    {L : ι → List α} (hL_nd : ∀ i, (L i).Nodup)
    {dict : Finset (List α)} {trie : Trie α}
    (htrie : ∀ w, trie.contains w = true ↔ w ∈ dict)
    (wordScore : List α → ℕ) {N : ℕ} (order : Fin N ≃ ι)
    {B : Board ι α} (hB : boardMemListClass B L) :
    boggleScore G dict wordScore B ≤
      upperBoundSum (buildTree G cells L trie wordScore order) :=
  calc boggleScore G dict wordScore B
      ≤ multiboggleScore G dict wordScore B := boggleScore_le_multiboggleScore G dict wordScore B
    _ = forceSum (buildTree G cells L trie wordScore order) B :=
        (forceSum_buildTree_eq_multiboggleScore G hcells_nd hcells hL_nd htrie wordScore
          order hB).symm
    _ ≤ upperBoundSum (buildTree G cells L trie wordScore order) :=
        forceSum_le_upperBoundSum _ B

/-- **De-duplicated Force Identity (`F(BuildTreeDedup(C), B) = D(B)`):** forcing the de-duplicated
orderly tree on any board `B ∈ L` yields the exact de-duplicated Multiboggle score `D(B)`. -/
theorem forceSum_buildTreeDedup_eq_dedupMultiboggleScore
    {cells : List ι} (hcells : ∀ i, i ∈ cells)
    (L : ι → List α)
    {dict : Finset (List α)} {trie : Trie α}
    (htrie : ∀ w, trie.contains w = true ↔ w ∈ dict)
    (wordScore : List α → ℕ) {N : ℕ} (order : Fin N ≃ ι)
    {B : Board ι α} (hB : boardMemListClass B L) :
    forceSum (buildTreeDedup G cells L trie wordScore order) B =
      dedupMultiboggleScore G dict wordScore B := by
  set items := (collectClassPaths G cells L trie).map fun P =>
    (P.map Prod.snd, sortChoicePath order P)
  have hfold :
      buildTreeDedup G cells L trie wordScore order =
        (items.dedup.map fun item => (item.2, wordScore item.1)).foldl
          (fun acc x => addWord acc x.1 x.2) SumNode.empty := by
    simp [buildTreeDedup, items, List.foldl_map]
  rw [hfold, forceSum_foldl_addWord, forceSum_empty, Nat.zero_add, List.map_map]
  rw [← List.sum_toFinset _ (List.nodup_dedup items)]
  have hfilter :
      ∑ item ∈ items.dedup.toFinset,
          ((fun x : ChoicePath ι α × ℕ => if pathCompat x.1 B then x.2 else 0) ∘
            fun item => (item.2, wordScore item.1)) item =
        ∑ item ∈ items.dedup.toFinset.filter (fun item => pathCompat item.2 B),
          wordScore item.1 := by
    simp only [Function.comp_apply, Finset.sum_filter]
  rw [hfilter]
  refine sum_eq_dedupMultiboggleScore G dict wordScore
    (fun item _ => (item.1, (item.2.map Prod.fst).toFinset)) ?_ ?_ ?_ ?_
  · intro item hitem
    rw [Finset.mem_filter, List.mem_toFinset, List.mem_dedup, List.mem_map] at hitem
    rcases hitem with ⟨⟨P, hP, rfl⟩, hcompat⟩
    rw [mem_collectClassPaths G hcells L trie] at hP
    rw [mem_dedupWords]
    have hcompatP : pathCompat P B := (pathCompat_perm (sortChoicePath_perm order P) B).1 hcompat
    have hmap : (P.map Prod.fst).map B = P.map Prod.snd := by
      rw [List.map_map]
      exact List.map_congr_left fun cl hcl => hcompatP cl hcl
    refine ⟨P.map Prod.fst, hP.1, hmap, ?_, (htrie _).1 hP.2.2⟩
    ext i
    simp only [List.mem_toFinset, ((sortChoicePath_perm order P).map Prod.fst).mem_iff]
  · intro item₁ h₁ item₂ h₂ hEq
    rw [Finset.mem_filter, List.mem_toFinset, List.mem_dedup, List.mem_map] at h₁ h₂
    rcases h₁ with ⟨⟨P₁, hP₁, rfl⟩, hc₁⟩
    rcases h₂ with ⟨⟨P₂, hP₂, rfl⟩, hc₂⟩
    simp only [Prod.mk.injEq] at hEq
    rw [mem_collectClassPaths G hcells L trie] at hP₁ hP₂
    have hord₁ := pathOrderlyFrom_sortChoicePath order hP₁.1.2.1
    have hord₂ := pathOrderlyFrom_sortChoicePath order hP₂.1.2.1
    have hnd₁ : ((sortChoicePath order P₁).map Prod.fst).Nodup :=
      ((sortChoicePath_perm order P₁).map Prod.fst).nodup_iff.2 hP₁.1.2.1
    have hnd₂ : ((sortChoicePath order P₂).map Prod.fst).Nodup :=
      ((sortChoicePath_perm order P₂).map Prod.fst).nodup_iff.2 hP₂.1.2.1
    have hperm : (sortChoicePath order P₁).Perm (sortChoicePath order P₂) := by
      rw [List.perm_ext_iff_of_nodup (hnd₁.of_map _) (hnd₂.of_map _)]
      intro cl
      constructor
      · intro hcl
        have hmem_fst : cl.1 ∈ (sortChoicePath order P₂).map Prod.fst := by
          have : cl.1 ∈ ((sortChoicePath order P₁).map Prod.fst).toFinset :=
            List.mem_toFinset.2 (List.mem_map.2 ⟨cl, hcl, rfl⟩)
          rw [hEq.2, List.mem_toFinset] at this
          exact this
        obtain ⟨cl', hcl', hfst⟩ := List.mem_map.1 hmem_fst
        have hsnd : cl'.2 = cl.2 := (hc₂ cl' hcl').symm.trans (hfst ▸ hc₁ cl hcl)
        have : cl' = cl := Prod.ext hfst hsnd
        exact this ▸ hcl'
      · intro hcl
        have hmem_fst : cl.1 ∈ (sortChoicePath order P₁).map Prod.fst := by
          have : cl.1 ∈ ((sortChoicePath order P₂).map Prod.fst).toFinset :=
            List.mem_toFinset.2 (List.mem_map.2 ⟨cl, hcl, rfl⟩)
          rw [← hEq.2, List.mem_toFinset] at this
          exact this
        obtain ⟨cl', hcl', hfst⟩ := List.mem_map.1 hmem_fst
        have hsnd : cl'.2 = cl.2 := (hc₁ cl' hcl').symm.trans (hfst ▸ hc₂ cl hcl)
        have : cl' = cl := Prod.ext hfst hsnd
        exact this ▸ hcl'
    exact Prod.ext hEq.1 (eq_of_pathOrderlyFrom_perm hord₁ hord₂ hperm)
  · intro x hx
    rcases x with ⟨w, s⟩
    rw [mem_dedupWords] at hx
    rcases hx with ⟨p, hp, rfl, rfl, hmem⟩
    let P : ChoicePath ι α := p.map fun i => (i, B i)
    refine ⟨(p.map B, sortChoicePath order P), ?_, ?_⟩
    · rw [Finset.mem_filter, List.mem_toFinset, List.mem_dedup, List.mem_map]
      refine ⟨⟨P, ?_, by simp [P, List.map_map, Function.comp_def]⟩, ?_⟩
      · rw [mem_collectClassPaths G hcells L trie]
        refine ⟨by simpa [P, List.map_map, Function.comp_def] using hp, fun cl hcl => ?_, ?_⟩
        · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hcl
          exact hB i
        · simpa [P, List.map_map, Function.comp_def] using (htrie _).2 hmem
      · rw [pathCompat_perm (sortChoicePath_perm order P) B]
        intro cl hcl
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hcl
        rfl
    · refine Prod.ext rfl ?_
      ext i
      simp only [List.mem_toFinset, ((sortChoicePath_perm order P).map Prod.fst).mem_iff,
        P, List.map_map, Function.comp_def, List.map_id']
  · intro _ _; rfl

/-- The de-duplicated orderly tree yields a valid upper bound `U(BuildTreeDedup(C)) ≥ D(B) ≥ S(B)`
for every board `B ∈ L`. -/
theorem boggleScore_le_upperBound_buildTreeDedup
    {cells : List ι} (hcells : ∀ i, i ∈ cells)
    (L : ι → List α)
    {dict : Finset (List α)} {trie : Trie α}
    (htrie : ∀ w, trie.contains w = true ↔ w ∈ dict)
    (wordScore : List α → ℕ) {N : ℕ} (order : Fin N ≃ ι)
    {B : Board ι α} (hB : boardMemListClass B L) :
    boggleScore G dict wordScore B ≤
      upperBoundSum (buildTreeDedup G cells L trie wordScore order) :=
  calc boggleScore G dict wordScore B
      ≤ dedupMultiboggleScore G dict wordScore B :=
        boggleScore_le_dedupMultiboggleScore G dict wordScore B
    _ = forceSum (buildTreeDedup G cells L trie wordScore order) B :=
        (forceSum_buildTreeDedup_eq_dedupMultiboggleScore G hcells L htrie wordScore order hB).symm
    _ ≤ upperBoundSum (buildTreeDedup G cells L trie wordScore order) :=
        forceSum_le_upperBoundSum _ B

/-- De-duplicating words in `buildTree` never increases the tree's upper bound:
`U(BuildTreeDedup(C)) ≤ U(BuildTree(C))`. -/
theorem upperBound_buildTreeDedup_le_buildTree
    (cells : List ι) (L : ι → List α) (trie : Trie α)
    (wordScore : List α → ℕ) {N : ℕ} (order : Fin N ≃ ι) :
    upperBoundSum (buildTreeDedup G cells L trie wordScore order) ≤
      upperBoundSum (buildTree G cells L trie wordScore order) := by
  set items := (collectClassPaths G cells L trie).map fun P =>
    (P.map Prod.snd, sortChoicePath order P)
  have h1 :
      buildTreeDedup G cells L trie wordScore order =
        (items.dedup.map fun item => (item.2, wordScore item.1)).foldl
          (fun acc x => addWord acc x.1 x.2) SumNode.empty := by
    simp [buildTreeDedup, items, List.foldl_map]
  have h2 :
      buildTree G cells L trie wordScore order =
        (items.map fun item => (item.2, wordScore item.1)).foldl
          (fun acc x => addWord acc x.1 x.2) SumNode.empty := by
    simp [buildTree, items, List.foldl_map, Function.comp_def]
  rw [h1, h2]
  have hwf : WellFormedTree
      ((items.dedup.map fun item => (item.2, wordScore item.1)).foldl
        (fun acc x => addWord acc x.1 x.2) SumNode.empty) := by
    have hfold : ∀ (l : List (ChoicePath ι α × ℕ)) (init : SumNode ι α),
        WellFormedTree init →
        WellFormedTree (l.foldl (fun acc x => addWord acc x.1 x.2) init) := by
      intro l
      induction l with
      | nil => intro init h; exact h
      | cons x xs ih => intro init h; exact ih _ (wellFormedTree_addWord h x.1 x.2)
    exact hfold _ _ wellFormedTree_empty
  exact upperBoundSum_le_of_sumDom hwf
    (sumDom_foldl_addWord_of_sublist ((List.dedup_sublist items).map _) (sumDom_refl _))

end BuildTree


end Papers.arxiv_2507_02117
