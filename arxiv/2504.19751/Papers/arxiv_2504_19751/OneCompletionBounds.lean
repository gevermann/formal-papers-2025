module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Koutsoutis, Kilian Krause, Chun-Hung
   Liu, Mirza Redzic, Torsten Ueckerdt, "On the Relation Between Treewidth, Tree-Independence
   Number, and Tree-Chromatic Number of Graphs", arXiv:2504.19751,
   https://arxiv.org/abs/2504.19751. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19751.OneCompletionDefs

import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Combinatorics.GraphMinor.TreeAttachment
import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth

/-!
# Treewidth and Tree-Independence Bounds for 1-Completions

This module formalizes the remaining lemmas of Section 2 of Koutsoutis, Krause, Liu, Redzic, and
Ueckerdt (`arXiv:2504.19751`), establishing exact formulas and sharp bounds for the treewidth and
tree-independence number of 1-completions `oneCompletion H` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_19751.treewidth_oneCompletion_eq_and_treeIndepNum_le`,
  `Papers.arxiv_2504_19751.treewidth_oneCompletion_eq`, and
  `Papers.arxiv_2504_19751.treeIndepNum_oneCompletion_le_indepNum`: for any finite simple graph
  `H` with `3 ≤ Nat.card V`, `(oneCompletion H).treewidth = Nat.card V - 1` and
  `(oneCompletion H).treeIndepNum ≤ H.indepNum`.
* `Papers.arxiv_2504_19751.treeIndepNum_oneCompletion_bot_fin`: for every `2 ≤ n`, the
  1-completion of the edgeless graph on `Fin n` has
  `(oneCompletion (⊥ : SimpleGraph (Fin n))).treeIndepNum = n - 1`.
* `Papers.arxiv_2504_19751.indepNum_sub_one_le_treeIndepNum_oneCompletion` and
  `Papers.arxiv_2504_19751.indepNum_sub_one_le_treeIndepNum_oneCompletion_left`: for every
  finite simple graph `H` with `3 ≤ Nat.card V`,
  `H.indepNum - 1 ≤ (oneCompletion H).treeIndepNum ∧ (oneCompletion H).treeIndepNum ≤ H.indepNum`.

## Source correspondence

* `\label{lemma:completion-tw}` (`main.tex:357-359`) —
  `treewidth_oneCompletion_eq_and_treeIndepNum_le`, `treewidth_oneCompletion_eq`,
  `treeIndepNum_oneCompletion_le_indepNum`.
* `\label{lemma:subdivision-of-Kn-tree-alpha-lower-bound}` (`main.tex:399-401`) —
  `treeIndepNum_oneCompletion_bot_fin`.
* `\label{lemma:completion-treea}` (`main.tex:459-461`) —
  `indepNum_sub_one_le_treeIndepNum_oneCompletion`,
  `indepNum_sub_one_le_treeIndepNum_oneCompletion_left`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_19751

open SimpleGraph

section Helpers

private def starGraph (L : Type*) : SimpleGraph (Option L) where
  Adj
    | none, some _ => True
    | some _, none => True
    | _, _ => False
  symm := ⟨by rintro (_ | _) (_ | _) h <;> exact h⟩
  loopless := ⟨by rintro (_ | _) h <;> exact h⟩

private lemma starGraph_adj_none_some {L : Type*} (l : L) :
    (starGraph L).Adj none (some l) := trivial

private lemma starGraph_adj_some_eq_none {L : Type*} {l : L} {z : Option L}
    (h : (starGraph L).Adj (some l) z) : z = none := by
  cases z with
  | none => rfl
  | some _ => exact False.elim h

private lemma starGraph_isTree (L : Type*) : (starGraph L).IsTree := by
  classical
  refine ⟨(connected_iff _).mpr ⟨?_, ⟨none⟩⟩, ?_⟩
  · have reach_none : ∀ x : Option L, (starGraph L).Reachable none x := by
      rintro (_ | l)
      · exact .refl _
      · exact (starGraph_adj_none_some l).reachable
    exact fun x y ↦ (reach_none x).symm.trans (reach_none y)
  · intro v c hc
    have hleaf : ∃ l : L, some l ∈ c.support := by
      cases v with
      | some l => exact ⟨l, c.start_mem_support⟩
      | none =>
        cases c with
        | nil => exact (hc.not_nil .nil).elim
        | @cons _ y _ hadj w =>
          cases y with
          | none => exact False.elim hadj
          | some l => exact ⟨l, List.mem_cons_of_mem _ w.start_mem_support⟩
    obtain ⟨l, hl⟩ := hleaf
    let c' := c.rotate (some l) hl
    have hc' : c'.IsCycle := hc.rotate hl
    have hsnd : c'.snd = none := starGraph_adj_some_eq_none (c'.adj_snd hc'.not_nil)
    have hpen : c'.penultimate = none :=
      starGraph_adj_some_eq_none (c'.adj_penultimate hc'.not_nil).symm
    exact hc'.snd_ne_penultimate (hsnd.trans hpen.symm)

private lemma preconnected_induce_starGraph_of_subsingleton_or_mem {L : Type*}
    {F : Set (Option L)} (h : F.Subsingleton ∨ none ∈ F) :
    ((starGraph L).induce F).Preconnected := by
  rcases h with hsub | hnone
  · exact @Preconnected.of_subsingleton _ _ hsub.coe_sort
  · have reach_none : ∀ x : F, ((starGraph L).induce F).Reachable ⟨none, hnone⟩ x := by
      rintro ⟨_ | l, hx⟩
      · exact .refl _
      · exact Adj.reachable (show ((starGraph L).induce F).Adj ⟨none, hnone⟩ ⟨some l, hx⟩ from
          starGraph_adj_none_some l)
    exact fun x y ↦ (reach_none x).symm.trans (reach_none y)

private lemma sym2_exists_mem {V : Type*} (s : Sym2 V) : ∃ u : V, u ∈ s := by
  induction s using Sym2.ind with
  | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩

private lemma mem_compl_edgeSet_iff {V : Type*} {H : SimpleGraph V} {u v : V} :
    s(u, v) ∈ Hᶜ.edgeSet ↔ u ≠ v ∧ ¬ H.Adj u v := by
  rw [Hᶜ.mem_edgeSet, compl_adj]

private lemma indepSetFree_mono {W : Type*} {G : SimpleGraph W} {a b : ℕ}
    (hab : a ≤ b) (h : G.IndepSetFree a) : G.IndepSetFree b := by
  intro s hs
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (hab.trans_eq hs.card_eq.symm)
  exact h t ⟨hs.isIndepSet.mono (Finset.coe_subset.mpr hts), ht⟩

private lemma card_le_of_isIndepSet_subset {V : Type*} {G : SimpleGraph V}
    {X : Set V} {k : ℕ} (hfree : (G.induce X).IndepSetFree (k + 1))
    {I : Finset V} (hIX : (I : Set V) ⊆ X) (hind : G.IsIndepSet (I : Set V)) :
    I.card ≤ k := by
  classical
  by_contra! hlt
  have hk : k + 1 ≤ I.card := hlt
  obtain ⟨J, hJI, hJ⟩ := Finset.exists_subset_card_eq hk
  have hJX : (J : Set V) ⊆ X := (Finset.coe_subset.mpr hJI).trans hIX
  let J' : Finset X := J.subtype (· ∈ X)
  have hmap : J'.map ⟨Subtype.val, Subtype.val_injective⟩ = J := by
    ext x
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_subtype, J']
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hJX hx⟩, hx, rfl⟩⟩
  have hcard : J'.card = k + 1 := by
    simpa [Finset.card_map, hJ] using congrArg Finset.card hmap
  refine hfree J' ⟨?_, hcard⟩
  intro a ha b hb hab hadj
  simp only [Finset.mem_coe, Finset.mem_subtype, J'] at ha hb
  exact hind (hJI ha) (hJI hb) (Subtype.coe_ne_coe.mpr hab) hadj

private lemma indepSetFree_three_of_edgeBag {V : Type*} (H : SimpleGraph V) (e : Hᶜ.edgeSet) :
    ((oneCompletion H).induce
      (insert (.inr e) (Sum.inl '' {u : V | u ∈ e.1}))).IndepSetFree 3 := by
  classical
  let S : Set (V ⊕ Hᶜ.edgeSet) := insert (.inr e) (Sum.inl '' {u : V | u ∈ e.1})
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b =>
    intro I hI
    have hcard : I.card = 3 := hI.card_eq
    have heS : Sum.inr (⟨s(a, b), hs⟩ : Hᶜ.edgeSet) ∈ S := Set.mem_insert _ _
    let x₀ : S := ⟨.inr ⟨s(a, b), hs⟩, heS⟩
    by_cases hx₀ : x₀ ∈ I
    · obtain ⟨y, hyI, hyne⟩ := Finset.exists_mem_ne (by omega : 1 < I.card) x₀
      rcases y.2 with hy_eq | ⟨u, hu, hy_inl⟩
      · exact hyne (Subtype.ext hy_eq)
      · have hadj : ((oneCompletion H).induce S).Adj x₀ y := by
          change (oneCompletion H).Adj (.inr ⟨s(a, b), hs⟩) y.1
          rw [← hy_inl, oneCompletion_adj_inr_inl]
          exact hu
        exact hI.isIndepSet hx₀ hyI hyne.symm hadj
    · let T : Finset (V ⊕ Hᶜ.edgeSet) := {.inl a, .inl b}
      have himg : I.image (Subtype.val : S → V ⊕ Hᶜ.edgeSet) ⊆ T := by
        intro z hz
        obtain ⟨y, hyI, rfl⟩ := Finset.mem_image.mp hz
        rcases y.2 with hy_eq | ⟨u, hu, hy_inl⟩
        · exact (hx₀ ((Subtype.ext hy_eq : y = x₀) ▸ hyI)).elim
        · simp only [Set.mem_ofPred_eq, Sym2.mem_iff] at hu
          rcases hu with rfl | rfl
          · simp [T, ← hy_inl]
          · simp [T, ← hy_inl]
      have hle : I.card ≤ T.card := by
        rw [← Finset.card_image_of_injective I Subtype.coe_injective]
        exact Finset.card_le_card himg
      have hT : T.card ≤ 2 := Finset.card_le_two
      omega

end Helpers

/-! ### 1. Treewidth and Upper Bound on Tree-Independence Number (`lemma:completion-tw`) -/

section CompletionTreewidth

/-- If `H` is a finite simple graph on `V` with `3 ≤ Nat.card V`, then
`(oneCompletion H).treewidth = Nat.card V - 1` and
`(oneCompletion H).treeIndepNum ≤ H.indepNum`. -/
theorem treewidth_oneCompletion_eq_and_treeIndepNum_le {V : Type*} [Finite V]
    (H : SimpleGraph V) (hcard : 3 ≤ Nat.card V) :
    (oneCompletion H).treewidth = Nat.card V - 1 ∧
      (oneCompletion H).treeIndepNum ≤ H.indepNum := by
  classical
  let rep : Hᶜ.edgeSet → V := fun e ↦ Classical.choose (sym2_exists_mem e.1)
  have hrep : ∀ e : Hᶜ.edgeSet, rep e ∈ e.1 := fun e ↦ Classical.choose_spec (sym2_exists_mem e.1)
  have hlow : Nat.card V - 1 ≤ (oneCompletion H).treewidth := by
    let B : V → Set (V ⊕ Hᶜ.edgeSet) :=
      fun u ↦ insert (.inl u) (Sum.inr '' {e : Hᶜ.edgeSet | rep e = u})
    have hminor : IsMinor (⊤ : SimpleGraph V) (oneCompletion H) := by
      refine (isMinor_iff _ _).mpr ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
      · exact fun u ↦ ⟨.inl u, Set.mem_insert _ _⟩
      · intro u
        refine (connected_iff _).mpr ⟨?_, ⟨⟨.inl u, Set.mem_insert _ _⟩⟩⟩
        have reach_inl : ∀ x : B u,
            ((oneCompletion H).induce (B u)).Reachable ⟨.inl u, Set.mem_insert _ _⟩ x := by
          rintro ⟨z, hz⟩
          rcases hz with rfl | ⟨e, he, rfl⟩
          · exact .refl _
          · refine Adj.reachable ?_
            change (oneCompletion H).Adj (.inl u) (.inr e)
            rw [oneCompletion_adj_inl_inr]
            exact he ▸ hrep e
        exact fun x y ↦ (reach_inl x).symm.trans (reach_inl y)
      · intro u v huv
        rw [Set.disjoint_left]
        rintro _ (rfl | ⟨e₁, he₁, rfl⟩) (hvu | ⟨e₂, he₂, heq⟩)
        · exact huv (Sum.inl.inj hvu)
        · cases heq
        · cases hvu
        · exact huv (he₁.symm.trans ((Sum.inr.inj heq).symm ▸ he₂))
      · intro u v hadj
        have hne : u ≠ v := hadj
        by_cases hH : H.Adj u v
        · refine ⟨.inl u, Set.mem_insert _ _, .inl v, Set.mem_insert _ _, ?_⟩
          exact (oneCompletion_adj_inl_inl H u v).mpr hH
        · let e : Hᶜ.edgeSet := ⟨s(u, v), mem_compl_edgeSet_iff.mpr ⟨hne, hH⟩⟩
          have hmem : rep e = u ∨ rep e = v := by
            have hr := hrep e
            simpa [e, Sym2.mem_iff] using hr
          rcases hmem with hru | hrv
          · refine ⟨.inr e, Set.mem_insert_of_mem _ ⟨e, hru, rfl⟩,
              .inl v, Set.mem_insert _ _, ?_⟩
            rw [oneCompletion_adj_inr_inl]
            exact Sym2.mem_mk_right u v
          · refine ⟨.inl u, Set.mem_insert _ _,
              .inr e, Set.mem_insert_of_mem _ ⟨e, hrv, rfl⟩, ?_⟩
            rw [oneCompletion_adj_inl_inr]
            exact Sym2.mem_mk_left u v
    simpa [treewidth_top] using hminor.treewidth_le
  let T : SimpleGraph (Option Hᶜ.edgeSet) := starGraph Hᶜ.edgeSet
  let X : Option Hᶜ.edgeSet → Set (V ⊕ Hᶜ.edgeSet)
    | none => Set.range Sum.inl
    | some e => insert (.inr e) (Sum.inl '' {u : V | u ∈ e.1})
  have hTD : (oneCompletion H).IsTreeDecomposition T X := by
    refine ⟨starGraph_isTree Hᶜ.edgeSet, ?_, ?_, ?_⟩
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      cases x with
      | inl u => exact ⟨none, ⟨u, rfl⟩⟩
      | inr e => exact ⟨some e, Set.mem_insert _ _⟩
    · rintro (u | e₁) (v | e₂) hadj
      · exact ⟨none, ⟨u, rfl⟩, ⟨v, rfl⟩⟩
      · have hu : u ∈ e₂.1 := (oneCompletion_adj_inl_inr H u e₂).mp hadj
        exact ⟨some e₂, Set.mem_insert_of_mem _ ⟨u, hu, rfl⟩, Set.mem_insert _ _⟩
      · have hv : v ∈ e₁.1 := (oneCompletion_adj_inr_inl H e₁ v).mp hadj
        exact ⟨some e₁, Set.mem_insert _ _, Set.mem_insert_of_mem _ ⟨v, hv, rfl⟩⟩
      · exact ((oneCompletion_adj_inr_inr H e₁ e₂).mp hadj).elim
    · rintro (u | e)
      · exact preconnected_induce_starGraph_of_subsingleton_or_mem (Or.inr ⟨u, rfl⟩)
      · refine preconnected_induce_starGraph_of_subsingleton_or_mem (Or.inl ?_)
        intro t₁ ht₁ t₂ ht₂
        cases t₁ with
        | none =>
          rcases ht₁ with ⟨_, h⟩
          cases h
        | some e₁ =>
          cases t₂ with
          | none =>
            rcases ht₂ with ⟨_, h⟩
            cases h
          | some e₂ =>
            have h1 : e₁ = e := by
              rcases ht₁ with h | ⟨_, _, h⟩
              · exact (Sum.inr.inj h).symm
              · cases h
            have h2 : e₂ = e := by
              rcases ht₂ with h | ⟨_, _, h⟩
              · exact (Sum.inr.inj h).symm
              · cases h
            rw [h1, h2]
  have htw_up : (oneCompletion H).treewidth ≤ Nat.card V - 1 := by
    refine treewidth_le_iff.mpr (HasTreewidthLe.of_finite ⟨hTD, fun t ↦ ⟨Set.toFinite _, ?_⟩⟩)
    cases t with
    | none =>
      change (Set.range (Sum.inl : V → V ⊕ Hᶜ.edgeSet)).ncard ≤ Nat.card V - 1 + 1
      rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ]
      omega
    | some e =>
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ a b =>
        have hsub : X (some ⟨s(a, b), hs⟩) ⊆
            {.inr ⟨s(a, b), hs⟩, .inl a, .inl b} := by
          intro x hx
          rcases hx with rfl | ⟨u, hu, rfl⟩
          · simp
          · simp only [Set.mem_ofPred_eq, Sym2.mem_iff] at hu
            rcases hu with rfl | rfl <;> simp
        have hle : (X (some ⟨s(a, b), hs⟩)).ncard ≤
            ({.inr ⟨s(a, b), hs⟩, .inl a, .inl b} : Set (V ⊕ Hᶜ.edgeSet)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
        have h3 :
            ({.inr ⟨s(a, b), hs⟩, .inl a, .inl b} : Set (V ⊕ Hᶜ.edgeSet)).ncard ≤ 3 := by
          calc ({.inr ⟨s(a, b), hs⟩, .inl a, .inl b} : Set (V ⊕ Hᶜ.edgeSet)).ncard
              ≤ ({.inl a, .inl b} : Set (V ⊕ Hᶜ.edgeSet)).ncard + 1 :=
                Set.ncard_insert_le _ _
            _ ≤ ({.inl b} : Set (V ⊕ Hᶜ.edgeSet)).ncard + 1 + 1 :=
                Nat.add_le_add_right (Set.ncard_insert_le _ _) 1
            _ = 3 := by rw [Set.ncard_singleton]
        omega
  have hind_up : (oneCompletion H).treeIndepNum ≤ H.indepNum := by
    refine treeIndepNum_le_iff.mpr (HasTreeIndepNumLe.of_finite_indepSetFree hTD fun t ↦ ?_)
    cases t with
    | none =>
      intro I hI
      let φ := oneCompletionInduceInlIso H
      let I' : Finset V := I.map ⟨φ, φ.injective⟩
      have hind' : H.IsIndepSet (I' : Set V) := by
        rw [Finset.coe_map]
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hadj
        exact hI.isIndepSet hx hy (fun hxy ↦ hne (congrArg φ hxy)) (φ.map_rel_iff.mp hadj)
      have hle := hind'.card_le_indepNum
      rw [Finset.card_map, hI.card_eq] at hle
      omega
    | some e =>
      have h2 : 2 ≤ H.indepNum := by
        rcases e with ⟨s, hs⟩
        induction s using Sym2.ind with
        | _ a b =>
          obtain ⟨hne, hnadj⟩ := mem_compl_edgeSet_iff.mp hs
          let pair : Finset V := {a, b}
          have hind_pair : H.IsIndepSet (pair : Set V) := by
            intro x hx y hy hxy hadj
            simp only [Finset.coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff, pair] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact hxy rfl
            · exact hnadj hadj
            · exact hnadj hadj.symm
            · exact hxy rfl
          have hle := hind_pair.card_le_indepNum
          rwa [Finset.card_pair hne] at hle
      exact indepSetFree_mono (by omega : 3 ≤ H.indepNum + 1) (indepSetFree_three_of_edgeBag H e)
  exact ⟨le_antisymm htw_up hlow, hind_up⟩

/-- If `H` is a finite simple graph on `V` with `3 ≤ Nat.card V`, then
`(oneCompletion H).treewidth = Nat.card V - 1`. -/
theorem treewidth_oneCompletion_eq {V : Type*} [Finite V]
    (H : SimpleGraph V) (hcard : 3 ≤ Nat.card V) :
    (oneCompletion H).treewidth = Nat.card V - 1 :=
  (treewidth_oneCompletion_eq_and_treeIndepNum_le H hcard).1

/-- If `H` is a finite simple graph on `V` with `3 ≤ Nat.card V`, then
`(oneCompletion H).treeIndepNum ≤ H.indepNum`. -/
theorem treeIndepNum_oneCompletion_le_indepNum {V : Type*} [Finite V]
    (H : SimpleGraph V) (hcard : 3 ≤ Nat.card V) :
    (oneCompletion H).treeIndepNum ≤ H.indepNum :=
  (treewidth_oneCompletion_eq_and_treeIndepNum_le H hcard).2

end CompletionTreewidth

/-! ### 2. Exact Tree-Independence Number of $C(\overline{K_n})$
(`lemma:subdivision-of-Kn-tree-alpha-lower-bound`) -/

section SubdivisionOfCompleteGraph

private lemma exists_other_of_mem_zero {n : ℕ} [NeZero n]
    (e : (⊥ : SimpleGraph (Fin n))ᶜ.edgeSet) (h0 : (0 : Fin n) ∈ e.1) :
    ∃ i : Fin n, i ≠ 0 ∧ e.1 = s(0, i) := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b =>
    have hne : a ≠ b := (mem_compl_edgeSet_iff.mp hs).1
    simp only [Sym2.mem_iff] at h0
    rcases h0 with rfl | rfl
    · exact ⟨b, hne.symm, rfl⟩
    · exact ⟨a, hne, Sym2.eq_swap⟩

private lemma treeIndepNum_oneCompletion_bot_fin_lower {n : ℕ} (hn : 2 ≤ n) :
    n - 1 ≤ (oneCompletion (⊥ : SimpleGraph (Fin n))).treeIndepNum := by
  classical
  let H : SimpleGraph (Fin n) := ⊥
  let G := oneCompletion H
  change n - 1 ≤ G.treeIndepNum
  obtain ⟨m, T, X, hTD, hfree⟩ :=
    hasTreeIndepNumLe_iff_indepSetFree.mp G.hasTreeIndepNumLe_treeIndepNum
  by_cases hbag : ∃ t : Fin m, Set.range (Sum.inl : Fin n → Fin n ⊕ Hᶜ.edgeSet) ⊆ X t
  · obtain ⟨t, ht⟩ := hbag
    let I : Finset (Fin n ⊕ Hᶜ.edgeSet) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    have hIX : (I : Set (Fin n ⊕ Hᶜ.edgeSet)) ⊆ X t := by
      simpa [I] using ht
    have hind : G.IsIndepSet (I : Set (Fin n ⊕ Hᶜ.edgeSet)) := by
      rw [Finset.coe_map]
      rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩ _ hadj
      exact (oneCompletion_adj_inl_inl H i j).mp hadj
    have hle := card_le_of_isIndepSet_subset (hfree t) hIX hind
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hle
    omega
  · let F : Fin n → Set (Fin m) := fun i ↦ {t : Fin m | .inl i ∈ X t}
    have hinter_empty : (⋂ i : Fin n, F i) = ∅ := by
      ext t
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, F, Set.mem_ofPred_eq]
      intro hall
      exact hbag ⟨t, by rintro _ ⟨i, rfl⟩; exact hall i⟩
    have hex_disj : ∃ i₀ j₀ : Fin n, ¬ (F i₀ ∩ F j₀).Nonempty := by
      by_contra! hall
      obtain ⟨t, ht⟩ := hTD.isTree.iInter_nonempty_of_preconnected
        (fun i ↦ hTD.preconnected_fiber (.inl i)) hall
      rw [hinter_empty] at ht
      exact ht
    obtain ⟨i₀, j₀, hdisj⟩ := hex_disj
    obtain ⟨u₀, hu₀⟩ := hTD.exists_mem_of_vertex (.inl i₀)
    obtain ⟨v₀, hv₀⟩ := hTD.exists_mem_of_vertex (.inl j₀)
    have hv₀_not : v₀ ∉ F i₀ := fun hv ↦ hdisj ⟨v₀, hv, hv₀⟩
    obtain ⟨p, hp, -⟩ := hTD.isTree.existsUnique_path u₀ v₀
    let S : Finset ℕ := (Finset.range (p.length + 1)).filter (fun idx ↦ p.getVert idx ∉ F i₀)
    have hp_len : p.length ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), by simpa [F] using hv₀_not⟩
    have hS : S.Nonempty := ⟨p.length, hp_len⟩
    let j : ℕ := S.min' hS
    have hj_mem : j ∈ S := S.min'_mem hS
    have hj_pos : 0 < j := by
      by_contra hj0
      have h0 : j = 0 := by omega
      have h0S : 0 ∈ S := h0 ▸ hj_mem
      have hu₀_not : p.getVert 0 ∉ F i₀ := (Finset.mem_filter.mp h0S).2
      exact hu₀_not (by simpa [F] using hu₀)
    let r : ℕ := j - 1
    have hr_succ : r + 1 = j := Nat.sub_add_cancel hj_pos
    have hr_lt : r < p.length := by
      have hj_le : j ≤ p.length :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1)
      omega
    let t₁ : Fin m := p.getVert r
    let t₂ : Fin m := p.getVert (r + 1)
    have ht₁ : t₁ ∈ F i₀ := by
      by_contra hnot
      have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnot⟩
      have hle := S.min'_le r hrS
      change j ≤ r at hle
      omega
    have ht₂ : t₂ ∉ F i₀ := by
      have := (Finset.mem_filter.mp hj_mem).2
      simpa [t₂, hr_succ] using this
    have hadj : T.Adj t₁ t₂ := p.adj_getVert_succ hr_lt
    let T₁ : Set (Fin m) := T.bridgeReachSet t₁ t₂
    have hcut : T.IsTreeCut T₁ t₁ t₂ := hTD.isTree.isTreeCut_bridgeReachSet hadj
    have hcompl : T.bridgeReachSet t₂ t₁ = T₁ᶜ :=
      hcut.bridgeReachSet_swap_eq_of_preconnected hTD.isTree.connected.preconnected
    have hv₀_T₂ : v₀ ∈ T₁ᶜ := by
      let q : T.Walk t₂ v₀ := p.drop (r + 1)
      have ht₁_not_supp : t₁ ∉ q.support := by
        intro hmem
        obtain ⟨k, hget, hkq⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
        have hqlen : q.length = p.length - (r + 1) := Walk.drop_length p (r + 1)
        have hget' : p.getVert (r + 1 + k) = p.getVert r := by
          simpa [q, t₁, Walk.drop_getVert] using hget
        have hinj := hp.getVert_injOn (by omega : r + 1 + k ≤ p.length)
          (by omega : r ≤ p.length) hget'
        omega
      have hs_not_edges : s(t₂, t₁) ∉ q.edges := by
        have hmem_of_edge : ∀ {a b : Fin m} (w : T.Walk a b),
            s(t₂, t₁) ∈ w.edges → t₁ ∈ w.support := by
          intro a b w he
          induction w with
          | nil => simp at he
          | @cons x y z hxy w' ih =>
            rw [Walk.edges_cons, List.mem_cons] at he
            rw [Walk.support_cons, List.mem_cons]
            rcases he with heq | he'
            · rcases Sym2.eq_iff.mp heq with ⟨_, hy⟩ | ⟨_, hx⟩
              · exact Or.inr (hy ▸ w'.start_mem_support)
              · exact Or.inl hx
            · exact Or.inr (ih he')
        exact fun he ↦ ht₁_not_supp (hmem_of_edge q he)
      have hreach : (T.deleteEdges {s(t₂, t₁)}).Reachable t₂ v₀ := by
        refine ⟨q.transfer (T.deleteEdges {s(t₂, t₁)}) fun e he ↦ ?_⟩
        rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨q.edges_subset_edgeSet he, fun heq ↦ hs_not_edges (heq ▸ he)⟩
      rw [← hcompl]
      exact mem_bridgeReachSet.mpr hreach
    let A₁ : Finset (Fin n) := Finset.univ.filter (fun i ↦ F i ⊆ T₁)
    let A₂ : Finset (Fin n) := Finset.univ.filter (fun i ↦ F i ⊆ T₁ᶜ)
    let A₃ : Finset (Fin n) := Finset.univ.filter (fun i ↦ t₁ ∈ F i ∧ t₂ ∈ F i)
    have hF_ne : ∀ i : Fin n, (F i).Nonempty := fun i ↦ hTD.exists_mem_of_vertex (.inl i)
    have hA₁_i₀ : i₀ ∈ A₁ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩
      by_contra hxT₁
      have hcross := (hcut.preconnected_induce_iff.mp (hTD.preconnected_fiber (.inl i₀))).2.2
        ⟨t₁, ht₁, hcut.u_mem⟩ ⟨x, hx, hxT₁⟩
      exact ht₂ hcross.2
    have hA₂_j₀ : j₀ ∈ A₂ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩
      intro hxT₁
      have hcross := (hcut.preconnected_induce_iff.mp (hTD.preconnected_fiber (.inl j₀))).2.2
        ⟨x, hx, hxT₁⟩ ⟨v₀, hv₀, hv₀_T₂⟩
      exact hdisj ⟨t₁, ht₁, hcross.1⟩
    have hdisj₁₂ : Disjoint A₁ A₂ := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      obtain ⟨t, ht⟩ := hF_ne i
      exact (Finset.mem_filter.mp hi₂).2 ht ((Finset.mem_filter.mp hi₁).2 ht)
    have hdisj₁₃ : Disjoint A₁ A₃ := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₃
      exact hcut.v_notMem ((Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₃).2.2)
    have hdisj₂₃ : Disjoint A₂ A₃ := by
      rw [Finset.disjoint_left]
      intro i hi₂ hi₃
      exact (Finset.mem_filter.mp hi₂).2 (Finset.mem_filter.mp hi₃).2.1 hcut.u_mem
    have hunion : A₁ ∪ A₂ ∪ A₃ = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases h1 : (F i ∩ T₁).Nonempty
      · by_cases h2 : (F i ∩ T₁ᶜ).Nonempty
        · right
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          exact (hcut.preconnected_induce_iff.mp (hTD.preconnected_fiber (.inl i))).2.2 h1 h2
        · left; left
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht ↦ ?_⟩
          by_contra ht1
          exact h2 ⟨t, ht, ht1⟩
      · left; right
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht ht1 ↦ h1 ⟨t, ht, ht1⟩⟩
    have hsum_card : A₁.card + A₂.card + A₃.card = n := by
      have h12 : (A₁ ∪ A₂).card = A₁.card + A₂.card := Finset.card_union_of_disjoint hdisj₁₂
      have h12_3 : Disjoint (A₁ ∪ A₂) A₃ := Finset.disjoint_union_left.mpr ⟨hdisj₁₃, hdisj₂₃⟩
      have h123 : (A₁ ∪ A₂ ∪ A₃).card = (A₁ ∪ A₂).card + A₃.card :=
        Finset.card_union_of_disjoint h12_3
      rw [hunion, Finset.card_univ, Fintype.card_fin] at h123
      omega
    let B : Finset Hᶜ.edgeSet :=
      Finset.univ.filter (fun e ↦ ∃ a ∈ A₁, ∃ b ∈ A₂, e.1 = s(a, b))
    have hB_card : B.card = A₁.card * A₂.card := by
      rw [← Finset.card_product A₁ A₂]
      symm
      refine Finset.card_bij
        (fun p hp ↦ ⟨s(p.1, p.2), mem_compl_edgeSet_iff.mpr
          ⟨fun h ↦ Finset.disjoint_left.mp hdisj₁₂ (Finset.mem_product.mp hp).1
            (h ▸ (Finset.mem_product.mp hp).2), fun h ↦ h⟩⟩)
        ?_ ?_ ?_
      · intro ⟨a, b⟩ hab
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, b, hb, rfl⟩
      · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
        have h1' := Finset.mem_product.mp h₁
        have h2' := Finset.mem_product.mp h₂
        have hs : s(a₁, b₁) = s(a₂, b₂) := congrArg Subtype.val heq
        rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (Finset.disjoint_left.mp hdisj₁₂ h1'.1 h2'.2).elim
      · intro e he
        obtain ⟨a, ha, b, hb, hab⟩ := (Finset.mem_filter.mp he).2
        refine ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, Subtype.ext hab.symm⟩
    have hB_mem : ∀ e ∈ B, Sum.inr e ∈ X t₁ := by
      intro e he
      obtain ⟨a, ha, b, hb, hab⟩ := (Finset.mem_filter.mp he).2
      have ha_adj : G.Adj (.inl a) (.inr e) := by
        rw [oneCompletion_adj_inl_inr, hab]
        exact Sym2.mem_mk_left a b
      have hb_adj : G.Adj (.inl b) (.inr e) := by
        rw [oneCompletion_adj_inl_inr, hab]
        exact Sym2.mem_mk_right a b
      obtain ⟨s₁, hs₁a, hs₁e⟩ := hTD.exists_bag_of_adj ha_adj
      obtain ⟨s₂, hs₂b, hs₂e⟩ := hTD.exists_bag_of_adj hb_adj
      have hcross := (hcut.preconnected_induce_iff.mp (hTD.preconnected_fiber (.inr e))).2.2
        ⟨s₁, hs₁e, (Finset.mem_filter.mp ha).2 hs₁a⟩
        ⟨s₂, hs₂e, (Finset.mem_filter.mp hb).2 hs₂b⟩
      exact hcross.1
    let I : Finset (Fin n ⊕ Hᶜ.edgeSet) :=
      A₃.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ B.map ⟨Sum.inr, Sum.inr_injective⟩
    have hIX : (I : Set (Fin n ⊕ Hᶜ.edgeSet)) ⊆ X t₁ := by
      rintro x hx
      simp only [Finset.coe_union, Finset.coe_map, Set.mem_union, Set.mem_image,
        Finset.mem_coe, Function.Embedding.coeFn_mk, I] at hx
      rcases hx with ⟨i, hi, rfl⟩ | ⟨e, he, rfl⟩
      · exact (Finset.mem_filter.mp hi).2.1
      · exact hB_mem e he
    have hind : G.IsIndepSet (I : Set (Fin n ⊕ Hᶜ.edgeSet)) := by
      intro x hx y hy hxy hadj
      simp only [Finset.coe_union, Finset.coe_map, Set.mem_union, Set.mem_image,
        Finset.mem_coe, Function.Embedding.coeFn_mk, I] at hx hy
      rcases hx with ⟨i, hi, rfl⟩ | ⟨e₁, he₁, rfl⟩ <;>
        rcases hy with ⟨j', hj', rfl⟩ | ⟨e₂, he₂, rfl⟩
      · exact (oneCompletion_adj_inl_inl H i j').mp hadj
      · obtain ⟨a, ha, b, hb, hab⟩ := (Finset.mem_filter.mp he₂).2
        have himem : i ∈ e₂.1 := (oneCompletion_adj_inl_inr H i e₂).mp hadj
        rw [hab, Sym2.mem_iff] at himem
        rcases himem with rfl | rfl
        · exact Finset.disjoint_left.mp hdisj₁₃ ha hi
        · exact Finset.disjoint_left.mp hdisj₂₃ hb hi
      · obtain ⟨a, ha, b, hb, hab⟩ := (Finset.mem_filter.mp he₁).2
        have hjmem : j' ∈ e₁.1 := (oneCompletion_adj_inr_inl H e₁ j').mp hadj
        rw [hab, Sym2.mem_iff] at hjmem
        rcases hjmem with rfl | rfl
        · exact Finset.disjoint_left.mp hdisj₁₃ ha hj'
        · exact Finset.disjoint_left.mp hdisj₂₃ hb hj'
      · exact (oneCompletion_adj_inr_inr H e₁ e₂).mp hadj
    have hdisj_I : Disjoint (A₃.map ⟨Sum.inl, Sum.inl_injective⟩)
        (B.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      rcases Finset.mem_map.mp hz₁ with ⟨i, _, rfl⟩
      rcases Finset.mem_map.mp hz₂ with ⟨e, _, h⟩
      cases h
    have hI_card : I.card = A₃.card + B.card := by
      rw [Finset.card_union_of_disjoint hdisj_I, Finset.card_map, Finset.card_map]
    have hA₁_pos : A₁.card ≠ 0 := Finset.card_ne_zero.mpr ⟨i₀, hA₁_i₀⟩
    have hA₂_pos : A₂.card ≠ 0 := Finset.card_ne_zero.mpr ⟨j₀, hA₂_j₀⟩
    obtain ⟨c₁, hc₁⟩ := Nat.exists_eq_succ_of_ne_zero hA₁_pos
    obtain ⟨c₂, hc₂⟩ := Nat.exists_eq_succ_of_ne_zero hA₂_pos
    have hmul : A₁.card + A₂.card - 1 ≤ A₁.card * A₂.card := by
      rw [hc₁, hc₂]
      simp only [Nat.succ_mul, Nat.mul_succ]
      omega
    have hle := card_le_of_isIndepSet_subset (hfree t₁) hIX hind
    omega

private lemma treeIndepNum_oneCompletion_bot_fin_upper {n : ℕ} (hn : 2 ≤ n) :
    (oneCompletion (⊥ : SimpleGraph (Fin n))).treeIndepNum ≤ n - 1 := by
  classical
  have : NeZero n := ⟨by omega⟩
  let H : SimpleGraph (Fin n) := ⊥
  let G := oneCompletion H
  change G.treeIndepNum ≤ n - 1
  let Pair := {p : Fin n × Fin n // (0 : Fin n) < p.1 ∧ p.1 < p.2}
  let mkE : ∀ {a b : Fin n}, a ≠ b → Hᶜ.edgeSet :=
    fun {a b} hab ↦ ⟨s(a, b), mem_compl_edgeSet_iff.mpr ⟨hab, fun h ↦ h⟩⟩
  let T : SimpleGraph (Option (Option Pair)) := starGraph (Option Pair)
  let Y : Option (Option Pair) → Set (Fin n ⊕ Hᶜ.edgeSet)
    | none => Sum.inl '' {i : Fin n | i ≠ 0} ∪ Sum.inr '' {e : Hᶜ.edgeSet | (0 : Fin n) ∈ e.1}
    | some none => insert (.inl (0 : Fin n)) (Sum.inr '' {e : Hᶜ.edgeSet | (0 : Fin n) ∈ e.1})
    | some (some p) => insert (.inr (mkE p.2.2.ne))
        (Sum.inl '' {u : Fin n | u ∈ (mkE p.2.2.ne).1})
  have hTD : G.IsTreeDecomposition T Y := by
    refine ⟨starGraph_isTree (Option Pair), ?_, ?_, ?_⟩
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      cases x with
      | inl i =>
        by_cases hi : i = 0
        · subst hi
          exact ⟨some none, Set.mem_insert _ _⟩
        · exact ⟨none, Or.inl ⟨i, hi, rfl⟩⟩
      | inr e =>
        by_cases h0 : (0 : Fin n) ∈ e.1
        · exact ⟨none, Or.inr ⟨e, h0, rfl⟩⟩
        · rcases e with ⟨s, hs⟩
          induction s using Sym2.ind with
          | _ a b =>
            have hne : a ≠ b := (mem_compl_edgeSet_iff.mp hs).1
            have ha0 : (0 : Fin n) < a := by
              rw [Fin.pos_iff_ne_zero]
              intro ha
              exact h0 (ha ▸ Sym2.mem_mk_left a b)
            have hb0 : (0 : Fin n) < b := by
              rw [Fin.pos_iff_ne_zero]
              intro hb
              exact h0 (hb ▸ Sym2.mem_mk_right a b)
            rcases lt_or_gt_of_ne hne with hab | hba
            · exact ⟨some (some ⟨(a, b), ha0, hab⟩), Set.mem_insert _ _⟩
            · refine ⟨some (some ⟨(b, a), hb0, hba⟩), ?_⟩
              rw [show (⟨s(a, b), hs⟩ : Hᶜ.edgeSet) = mkE hba.ne from Subtype.ext Sym2.eq_swap]
              exact Set.mem_insert _ _
    · have hadj_inl_inr : ∀ (u : Fin n) (e : Hᶜ.edgeSet), G.Adj (.inl u) (.inr e) →
          ∃ t, .inl u ∈ Y t ∧ .inr e ∈ Y t := by
        intro u e hadj
        have hu : u ∈ e.1 := (oneCompletion_adj_inl_inr H u e).mp hadj
        by_cases h0 : (0 : Fin n) ∈ e.1
        · by_cases hu0 : u = 0
          · subst hu0
            exact ⟨some none, Set.mem_insert _ _, Set.mem_insert_of_mem _ ⟨e, h0, rfl⟩⟩
          · exact ⟨none, Or.inl ⟨u, hu0, rfl⟩, Or.inr ⟨e, h0, rfl⟩⟩
        · rcases e with ⟨s, hs⟩
          induction s using Sym2.ind with
          | _ a b =>
            have hne : a ≠ b := (mem_compl_edgeSet_iff.mp hs).1
            have ha0 : (0 : Fin n) < a := by
              rw [Fin.pos_iff_ne_zero]
              intro ha
              exact h0 (ha ▸ Sym2.mem_mk_left a b)
            have hb0 : (0 : Fin n) < b := by
              rw [Fin.pos_iff_ne_zero]
              intro hb
              exact h0 (hb ▸ Sym2.mem_mk_right a b)
            rcases lt_or_gt_of_ne hne with hab | hba
            · exact ⟨some (some ⟨(a, b), ha0, hab⟩),
                Set.mem_insert_of_mem _ ⟨u, hu, rfl⟩, Set.mem_insert _ _⟩
            · refine ⟨some (some ⟨(b, a), hb0, hba⟩), ?_, ?_⟩
              · refine Set.mem_insert_of_mem _ ⟨u, ?_, rfl⟩
                simpa [mkE, Sym2.eq_swap] using hu
              · rw [show (⟨s(a, b), hs⟩ : Hᶜ.edgeSet) = mkE hba.ne from Subtype.ext Sym2.eq_swap]
                exact Set.mem_insert _ _
      rintro (u | e₁) (v | e₂) hadj
      · exact ((oneCompletion_adj_inl_inl H u v).mp hadj).elim
      · exact hadj_inl_inr u e₂ hadj
      · obtain ⟨t, hv, he⟩ := hadj_inl_inr v e₁ hadj.symm
        exact ⟨t, he, hv⟩
      · exact ((oneCompletion_adj_inr_inr H e₁ e₂).mp hadj).elim
    · rintro (i | e)
      · by_cases hi : i = 0
        · subst hi
          refine preconnected_induce_starGraph_of_subsingleton_or_mem (Or.inl ?_)
          have hsub : ∀ t, .inl (0 : Fin n) ∈ Y t → t = some none := by
            intro t ht
            cases t with
            | none =>
              rcases ht with ⟨j, hj, h⟩ | ⟨e, _, h⟩
              · exact (hj (Sum.inl.inj h)).elim
              · cases h
            | some x =>
              cases x with
              | none => rfl
              | some p =>
                rcases ht with h | ⟨u, hu, h⟩
                · cases h
                · have hu0 : u = 0 := Sum.inl.inj h
                  rw [hu0] at hu
                  simp only [Set.mem_ofPred_eq, Sym2.mem_iff, mkE] at hu
                  rcases hu with h01 | h02
                  · exact ((p.2.1).ne h01).elim
                  · exact ((p.2.1.trans p.2.2).ne h02).elim
          intro t₁ ht₁ t₂ ht₂
          rw [hsub t₁ ht₁, hsub t₂ ht₂]
        · exact preconnected_induce_starGraph_of_subsingleton_or_mem
            (Or.inr (Or.inl ⟨i, hi, rfl⟩))
      · by_cases h0 : (0 : Fin n) ∈ e.1
        · exact preconnected_induce_starGraph_of_subsingleton_or_mem
            (Or.inr (Or.inr ⟨e, h0, rfl⟩))
        · refine preconnected_induce_starGraph_of_subsingleton_or_mem (Or.inl ?_)
          have hpair : ∀ t, .inr e ∈ Y t →
              ∃ p : Pair, t = some (some p) ∧ e.1 = s(p.1.1, p.1.2) := by
            intro t ht
            cases t with
            | none =>
              rcases ht with ⟨i, _, h⟩ | ⟨e', he', h⟩
              · cases h
              · exact (h0 (Sum.inr.inj h ▸ he')).elim
            | some x =>
              cases x with
              | none =>
                rcases ht with h | ⟨e', he', h⟩
                · cases h
                · exact (h0 (Sum.inr.inj h ▸ he')).elim
              | some p =>
                rcases ht with h | ⟨u, _, h⟩
                · exact ⟨p, rfl, congrArg Subtype.val (Sum.inr.inj h)⟩
                · cases h
          intro t₁ ht₁ t₂ ht₂
          obtain ⟨p₁, rfl, hp₁⟩ := hpair t₁ ht₁
          obtain ⟨p₂, rfl, hp₂⟩ := hpair t₂ ht₂
          have hs : s(p₁.1.1, p₁.1.2) = s(p₂.1.1, p₂.1.2) := hp₁.symm.trans hp₂
          have hp_eq : p₁ = p₂ := by
            apply Subtype.ext
            rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Prod.ext h1 h2
            · exfalso
              have hlt : p₁.1.1 < p₁.1.1 := by
                calc p₁.1.1 < p₁.1.2 := p₁.2.2
                  _ = p₂.1.1 := h2
                  _ < p₂.1.2 := p₂.2.2
                  _ = p₁.1.1 := h1.symm
              exact lt_irrefl _ hlt
          rw [hp_eq]
  let φ : Fin n ⊕ Hᶜ.edgeSet → Fin n
    | .inl i => i
    | .inr e => if h0 : (0 : Fin n) ∈ e.1 then Classical.choose (exists_other_of_mem_zero e h0)
        else 0
  have hφ_ne : ∀ (e : Hᶜ.edgeSet) (h0 : (0 : Fin n) ∈ e.1), φ (.inr e) ≠ 0 := by
    intro e h0
    simp only [φ, h0, ↓reduceDIte]
    exact (Classical.choose_spec (exists_other_of_mem_zero e h0)).1
  have hφ_eq : ∀ (e : Hᶜ.edgeSet) (h0 : (0 : Fin n) ∈ e.1), e.1 = s(0, φ (.inr e)) := by
    intro e h0
    simp only [φ, h0, ↓reduceDIte]
    exact (Classical.choose_spec (exists_other_of_mem_zero e h0)).2
  have hφ_inj_inr : ∀ {e₁ e₂ : Hᶜ.edgeSet}, (0 : Fin n) ∈ e₁.1 → (0 : Fin n) ∈ e₂.1 →
      φ (.inr e₁) = φ (.inr e₂) → e₁ = e₂ := by
    intro e₁ e₂ h₁ h₂ heq
    apply Subtype.ext
    rw [hφ_eq e₁ h₁, hφ_eq e₂ h₂, heq]
  have hS_card : (Finset.univ.erase (0 : Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
  refine treeIndepNum_le_iff.mpr (HasTreeIndepNumLe.of_finite_indepSetFree hTD fun t ↦ ?_)
  have hsucc : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  rw [hsucc]
  cases t with
  | none =>
    intro I hI
    have hlt : (Finset.univ.erase (0 : Fin n)).card < I.card := by
      rw [hS_card, hI.card_eq]
      omega
    have hmaps : ∀ x ∈ I, φ x.1 ∈ Finset.univ.erase (0 : Fin n) := by
      intro x _
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rcases x.2 with ⟨i, hi, heq⟩ | ⟨e, he, heq⟩
      · rw [← heq]
        exact hi
      · rw [← heq]
        exact hφ_ne e he
    obtain ⟨x, hx, y, hy, hxy, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
    have hxy_val : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    have hmem_zero : ∀ {z : Y none} {e : Hᶜ.edgeSet}, z.1 = .inr e → (0 : Fin n) ∈ e.1 := by
      rintro ⟨_, ⟨i, _, hi⟩ | ⟨e', he', he_eq⟩⟩ e heq'
      · cases hi.trans heq'
      · exact (Sum.inr.inj (he_eq.trans heq')) ▸ he'
    cases hx1 : x.1 with
    | inl i =>
      cases hy1 : y.1 with
      | inl j =>
        have hij : i = j := by simpa [φ, hx1, hy1] using heq
        exact hxy_val (hx1.trans (hij ▸ hy1.symm))
      | inr e =>
        have h0e : (0 : Fin n) ∈ e.1 := hmem_zero hy1
        have hieq : i = φ (.inr e) := by simpa [φ, hx1, hy1] using heq
        have hadj : (G.induce (Y none)).Adj x y := by
          change G.Adj x.1 y.1
          rw [hx1, hy1, oneCompletion_adj_inl_inr, hφ_eq e h0e, hieq]
          exact Sym2.mem_mk_right 0 _
        exact hI.isIndepSet hx hy hxy hadj
    | inr e =>
      cases hy1 : y.1 with
      | inl j =>
        have h0e : (0 : Fin n) ∈ e.1 := hmem_zero hx1
        have hjeq : φ (.inr e) = j := by simpa [φ, hx1, hy1] using heq
        have hadj : (G.induce (Y none)).Adj x y := by
          change G.Adj x.1 y.1
          rw [hx1, hy1, oneCompletion_adj_inr_inl, hφ_eq e h0e, hjeq]
          exact Sym2.mem_mk_right 0 _
        exact hI.isIndepSet hx hy hxy hadj
      | inr e' =>
        have heq_e := hφ_inj_inr (hmem_zero hx1) (hmem_zero hy1)
          (by simpa [hx1, hy1] using heq)
        exact hxy_val (hx1.trans (heq_e ▸ hy1.symm))
  | some u =>
    cases u with
    | none =>
      intro I hI
      have hcard : I.card = n := hI.card_eq
      have h0Y : Sum.inl (0 : Fin n) ∈ Y (some none) := Set.mem_insert _ _
      let x₀ : Y (some none) := ⟨.inl 0, h0Y⟩
      have hx₀ : x₀ ∈ I := by
        by_contra hx₀_not
        have hlt : (Finset.univ.erase (0 : Fin n)).card < I.card := by
          rw [hS_card, hcard]
          omega
        have hmaps : ∀ x ∈ I, φ x.1 ∈ Finset.univ.erase (0 : Fin n) := by
          intro x hx
          rcases x.2 with h0 | ⟨e, he, heq⟩
          · exact (hx₀_not ((Subtype.ext h0 : x = x₀) ▸ hx)).elim
          · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            rw [← heq]
            exact hφ_ne e he
        obtain ⟨x, hx, y, hy, hxy, heq⟩ :=
          Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
        have hmem_zero : ∀ z ∈ I, ∃ e : Hᶜ.edgeSet, (0 : Fin n) ∈ e.1 ∧ z.1 = .inr e := by
          intro z hz
          rcases z.2 with h0 | ⟨e, he, heq'⟩
          · exact (hx₀_not ((Subtype.ext h0 : z = x₀) ▸ hz)).elim
          · exact ⟨e, he, heq'.symm⟩
        obtain ⟨e₁, h0₁, hx1⟩ := hmem_zero x hx
        obtain ⟨e₂, h0₂, hy1⟩ := hmem_zero y hy
        have heq_e := hφ_inj_inr h0₁ h0₂ (by simpa [hx1, hy1] using heq)
        exact hxy (Subtype.ext (hx1.trans (heq_e ▸ hy1.symm)))
      obtain ⟨y, hyI, hyne⟩ := Finset.exists_mem_ne (by omega : 1 < I.card) x₀
      rcases y.2 with hy0 | ⟨e, he, heq⟩
      · exact hyne (Subtype.ext hy0)
      · have hadj : (G.induce (Y (some none))).Adj x₀ y := by
          change G.Adj (.inl 0) y.1
          rw [← heq, oneCompletion_adj_inl_inr]
          exact he
        exact hI.isIndepSet hx₀ hyI hyne.symm hadj
    | some p =>
      have hn3 : 3 ≤ n := by
        have h01 : (0 : ℕ) < p.1.1.val := p.2.1
        have h12 : p.1.1.val < p.1.2.val := p.2.2
        have h2n : p.1.2.val < n := p.1.2.isLt
        omega
      exact indepSetFree_mono hn3 (indepSetFree_three_of_edgeBag H (mkE p.2.2.ne))

/-- For every `n ≥ 2`, the 1-completion of the edgeless graph on `Fin n` has tree-independence
number `n - 1`. -/
theorem treeIndepNum_oneCompletion_bot_fin {n : ℕ} (hn : 2 ≤ n) :
    (oneCompletion (⊥ : SimpleGraph (Fin n))).treeIndepNum = n - 1 :=
  le_antisymm (treeIndepNum_oneCompletion_bot_fin_upper hn)
    (treeIndepNum_oneCompletion_bot_fin_lower hn)

end SubdivisionOfCompleteGraph

/-! ### 3. Sharp Tree-Independence Bounds for General Graphs (`lemma:completion-treea`) -/

section CompletionTreeIndepNum

/-- For any finite simple graph `H`, `H.indepNum - 1 ≤ (oneCompletion H).treeIndepNum`. -/
theorem indepNum_sub_one_le_treeIndepNum_oneCompletion_left {V : Type*} [Finite V]
    (H : SimpleGraph V) : H.indepNum - 1 ≤ (oneCompletion H).treeIndepNum := by
  classical
  by_cases h1 : H.indepNum ≤ 1
  · omega
  · have h2 : 2 ≤ H.indepNum := by omega
    obtain ⟨S, hS⟩ := H.exists_isNIndepSet_indepNum
    let k := H.indepNum
    let _ : Fintype V := Fintype.ofFinite V
    let σ : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [k, hS.card_eq])).symm
    let f : Fin k → V := fun i ↦ (σ i).1
    have hf_inj : Function.Injective f := Subtype.coe_injective.comp σ.injective
    have hf_not_adj : ∀ i j : Fin k, ¬ H.Adj (f i) (f j) := by
      intro i j hadj
      have hij : i ≠ j := fun h ↦ H.loopless.irrefl (f i) (h ▸ hadj)
      exact hS.isIndepSet (σ i).2 (σ j).2 (hf_inj.ne hij) hadj
    have mapEdge_mem : ∀ e : (⊥ : SimpleGraph (Fin k))ᶜ.edgeSet,
        Sym2.map f e.1 ∈ Hᶜ.edgeSet := by
      rintro ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ i j =>
        have hne : i ≠ j := (mem_compl_edgeSet_iff.mp hs).1
        exact mem_compl_edgeSet_iff.mpr ⟨hf_inj.ne hne, hf_not_adj i j⟩
    let fV : Fin k ⊕ (⊥ : SimpleGraph (Fin k))ᶜ.edgeSet → V ⊕ Hᶜ.edgeSet
      | .inl i => .inl (f i)
      | .inr e => .inr ⟨Sym2.map f e.1, mapEdge_mem e⟩
    let φ : oneCompletion (⊥ : SimpleGraph (Fin k)) ↪g oneCompletion H :=
      { toFun := fV
        inj' := by
          rintro (i₁ | e₁) (i₂ | e₂) heq
          · exact congrArg Sum.inl (hf_inj (Sum.inl.inj heq))
          · cases heq
          · cases heq
          · exact congrArg Sum.inr
              (Subtype.ext (Sym2.map.injective hf_inj (congrArg Subtype.val (Sum.inr.inj heq))))
        map_rel_iff' := by
          rintro (i₁ | e₁) (i₂ | e₂)
          · change (oneCompletion H).Adj (.inl (f i₁)) (.inl (f i₂)) ↔
              (oneCompletion (⊥ : SimpleGraph (Fin k))).Adj (.inl i₁) (.inl i₂)
            rw [oneCompletion_adj_inl_inl, oneCompletion_adj_inl_inl, bot_adj]
            exact ⟨fun h ↦ (hf_not_adj i₁ i₂ h).elim, False.elim⟩
          · change (oneCompletion H).Adj (.inl (f i₁))
                (.inr ⟨Sym2.map f e₂.1, mapEdge_mem e₂⟩) ↔
              (oneCompletion (⊥ : SimpleGraph (Fin k))).Adj (.inl i₁) (.inr e₂)
            rw [oneCompletion_adj_inl_inr, oneCompletion_adj_inl_inr, Sym2.mem_map]
            exact ⟨fun ⟨x, hx, hfx⟩ ↦ (hf_inj hfx) ▸ hx, fun hi ↦ ⟨i₁, hi, rfl⟩⟩
          · change (oneCompletion H).Adj (.inr ⟨Sym2.map f e₁.1, mapEdge_mem e₁⟩)
                (.inl (f i₂)) ↔
              (oneCompletion (⊥ : SimpleGraph (Fin k))).Adj (.inr e₁) (.inl i₂)
            rw [oneCompletion_adj_inr_inl, oneCompletion_adj_inr_inl, Sym2.mem_map]
            exact ⟨fun ⟨x, hx, hfx⟩ ↦ (hf_inj hfx) ▸ hx, fun hi ↦ ⟨i₂, hi, rfl⟩⟩
          · change (oneCompletion H).Adj (.inr ⟨Sym2.map f e₁.1, mapEdge_mem e₁⟩)
                (.inr ⟨Sym2.map f e₂.1, mapEdge_mem e₂⟩) ↔
              (oneCompletion (⊥ : SimpleGraph (Fin k))).Adj (.inr e₁) (.inr e₂)
            rw [oneCompletion_adj_inr_inr, oneCompletion_adj_inr_inr] }
    let iso : oneCompletion (⊥ : SimpleGraph (Fin k)) ≃g
        (oneCompletion H).induce (Set.range φ) :=
      { toEquiv := Equiv.ofInjective φ φ.injective
        map_rel_iff' := φ.map_rel_iff }
    calc H.indepNum - 1
        = (oneCompletion (⊥ : SimpleGraph (Fin k))).treeIndepNum :=
          (treeIndepNum_oneCompletion_bot_fin h2).symm
      _ = ((oneCompletion H).induce (Set.range φ)).treeIndepNum :=
          iso.treeIndepNum_eq
      _ ≤ (oneCompletion H).treeIndepNum :=
          (oneCompletion H).treeIndepNum_induce_le (Set.range φ)

/-- If `H` is a finite simple graph on `V` with `3 ≤ Nat.card V`, then
`H.indepNum - 1 ≤ (oneCompletion H).treeIndepNum` and
`(oneCompletion H).treeIndepNum ≤ H.indepNum`. -/
theorem indepNum_sub_one_le_treeIndepNum_oneCompletion {V : Type*} [Finite V]
    (H : SimpleGraph V) (hcard : 3 ≤ Nat.card V) :
    H.indepNum - 1 ≤ (oneCompletion H).treeIndepNum ∧
      (oneCompletion H).treeIndepNum ≤ H.indepNum :=
  ⟨indepNum_sub_one_le_treeIndepNum_oneCompletion_left H,
    treeIndepNum_oneCompletion_le_indepNum H hcard⟩

end CompletionTreeIndepNum

end Papers.arxiv_2504_19751
