module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Searching in trees with
   $k$-up-modular cost functions", arXiv:2504.17887, https://arxiv.org/abs/2504.17887. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17887.BasicProperties

import Mathlib.Tactic.Linarith

/-!
# Partial Decision Trees, Neighbor-Query Paths, and Subtree Attachment

This module develops the theory of partial decision trees from Michał Szyfelbein,
"Searching in trees with $k$-up-modular cost functions" (`arXiv:2504.17887`, Sections 2.2, 3.3,
and 3.5):

* Recursive characterization `isPartialDecisionTree_node_iff` and completeness upgrade
  `isDecisionTree_of_isPartialDecisionTree_of_verts_eq`.
* `subtreePartialDt` (Observation `subtreePartialDt`, `main.tex:320-322`): every decision tree
  for a subtree `T'` of `T` is a partial decision tree for `T`.
* `partialCost_eq_cost`: the search-process cost of a partial decision tree `D'` in `(T, S)`
  coincides with `D'.cost c`.
* `neighborsPathObservation` (Observation `neighborsPathObservation`, `main.tex:324-335`): all
  queries in a partial decision tree `D` to vertices of `N_T(V(T'))` lie along a single
  root-to-node path in `D`, with a unique deepest query.
* `attachSubtree` and `attachSubtree_spec`: hanging a decision tree below the unique last neighbor
  query in a partial decision tree, preserving validity and exact additive path-cost decomposition.

All proofs rely strictly on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_17887

open SimpleGraph

section PartialDTCharacterization

variable {V : Type*}

/-- Every rooted subtree has the same root as its ambient tree. -/
theorem SearchTree.IsRootedSubtree.root_eq {D' D : SearchTree V} (h : D'.IsRootedSubtree D) :
    D'.root = D.root := by
  cases D'; cases D
  exact (SearchTree.isRootedSubtree_node_iff.mp h).1

/-- A rooted subtree of a `NodupVerts` decision tree that covers all of `S` is itself a full
valid decision tree for `S`. -/
theorem isDecisionTree_of_isPartialDecisionTree_of_verts_eq [DecidableEq V]
    {T : SimpleGraph V} {S : Finset V} {D' : SearchTree V}
    (hD' : IsPartialDecisionTree T S D') (hverts : D'.verts = S) :
    IsDecisionTree T S D' := by
  obtain ⟨D, hD, hsub⟩ := isPartialDecisionTree_iff_exists.mp hD'
  induction D' using SearchTree.ind generalizing S D with
  | h q' cs' ih =>
    cases D with
    | node q cs =>
      obtain ⟨rfl, hchild, hroots⟩ := SearchTree.isRootedSubtree_node_iff.mp hsub
      obtain ⟨hqS, hcs, _, hcov⟩ := isDecisionTree_node_iff.mp hD
      have hDnd := hD.nodupVerts
      have hD'nd : (SearchTree.node q' cs').NodupVerts :=
        (hsub.verts_subset_and_nodup hDnd).2
      have hmatch : ∀ c' ∈ cs', ∃ c ∈ cs, c'.IsRootedSubtree c ∧ c'.verts ⊆ c.verts := by
        intro c' hc'
        obtain ⟨c, hc, hrc⟩ := hchild c' hc'
        exact ⟨c, hc, hrc, (hrc.verts_subset_and_nodup (hcs c hc).2.nodupVerts).1⟩
      have hall : ∀ c ∈ cs, ∃ c' ∈ cs', c'.IsRootedSubtree c ∧ c'.verts = c.verts := by
        intro c hc
        have hroot_mem : c.root ∈ (SearchTree.node q' cs').verts := by
          rw [hverts, ← hD.verts_eq]
          exact SearchTree.mem_verts_node_iff.mpr (Or.inr ⟨c, hc, c.root_mem_verts⟩)
        rcases SearchTree.mem_verts_node_iff.mp hroot_mem with hqroot | ⟨c', hc', hrc'⟩
        · exfalso
          exact (SearchTree.nodupVerts_node_iff.mp hDnd).1
            (SearchTree.mem_vertsList_iff.mpr ⟨c, hc, hqroot ▸ c.root_mem_verts⟩)
        · obtain ⟨c₂, hc₂, hrc'₂, hsub₂⟩ := hmatch c' hc'
          have hc_eq : c₂ = c := by
            by_contra hne
            have hdisj : Disjoint c.verts c₂.verts := by
              have hpw := List.pairwise_iff_getElem.mp (SearchTree.nodupVerts_node_iff.mp hDnd).2.2
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc₂
              rcases lt_trichotomy i j with hlt | rfl | hgt
              · exact hpw i j hi hj hlt
              · exact absurd rfl (Ne.symm hne)
              · exact (hpw j i hj hi hgt).symm
            exact Finset.disjoint_left.mp hdisj c.root_mem_verts (hsub₂ hrc')
          subst hc_eq
          refine ⟨c', hc', hrc'₂, Finset.Subset.antisymm hsub₂ ?_⟩
          intro x hx
          have hx' : x ∈ (SearchTree.node q' cs').verts := by
            rw [hverts, ← hD.verts_eq]
            exact SearchTree.mem_verts_node_iff.mpr (Or.inr ⟨c₂, hc₂, hx⟩)
          rcases SearchTree.mem_verts_node_iff.mp hx' with rfl | ⟨d', hd', hxd'⟩
          · exfalso
            exact (SearchTree.nodupVerts_node_iff.mp hDnd).1
              (SearchTree.mem_vertsList_iff.mpr ⟨c₂, hc₂, hx⟩)
          · obtain ⟨d, hd, hrd, hsubd⟩ := hmatch d' hd'
            have hdc : d = c₂ := by
              by_contra hne
              have hdisj : Disjoint d.verts c₂.verts := by
                have hpw := List.pairwise_iff_getElem.mp
                  (SearchTree.nodupVerts_node_iff.mp hDnd).2.2
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc₂
                rcases lt_trichotomy i j with hlt | rfl | hgt
                · exact hpw i j hi hj hlt
                · exact absurd rfl hne
                · exact (hpw j i hj hi hgt).symm
              exact Finset.disjoint_left.mp hdisj (hsubd hxd') hx
            subst hdc
            have hd'eq : d' = c' := by
              by_contra hne
              have hpw := List.pairwise_iff_getElem.mp hroots
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd'
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc'
              have hreq : cs'[i].root = cs'[j].root := hrd.root_eq.trans hrc'₂.root_eq.symm
              rcases lt_trichotomy i j with hlt | rfl | hgt
              · exact hpw i j hi hj hlt hreq
              · exact absurd rfl hne
              · exact hpw j i hj hi hgt hreq.symm
            exact hd'eq ▸ hxd'
      rw [isDecisionTree_node_iff]
      refine ⟨hqS, ?_, ?_, ?_⟩
      · intro c' hc'
        obtain ⟨c, hc, hrc, _⟩ := hmatch c' hc'
        obtain ⟨c'', hc'', hrc'', hv''⟩ := hall c hc
        have hceq : c' = c'' := by
          by_contra hne
          have hpw := List.pairwise_iff_getElem.mp hroots
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc'
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc''
          have hreq : cs'[i].root = cs'[j].root := hrc.root_eq.trans hrc''.root_eq.symm
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · exact hpw i j hi hj hlt hreq
          · exact absurd rfl hne
          · exact hpw j i hj hi hgt hreq.symm
        subst hceq
        rw [hv'']
        have hc'P : IsPartialDecisionTree T c.verts c' :=
          isPartialDecisionTree_iff_exists.mpr ⟨c, (hcs c hc).2, hrc⟩
        exact ⟨(hcs c hc).1, ih c' hc' hc'P hv'' c (hcs c hc).2 hrc⟩
      · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
        exact (SearchTree.nodupVerts_node_iff.mp hD'nd).2.2.imp
          fun {c₁ c₂} hdisj (hveq : c₁.verts = c₂.verts) ↦
            Finset.disjoint_left.mp hdisj c₁.root_mem_verts (hveq ▸ c₁.root_mem_verts)
      · intro K hK
        obtain ⟨c, hc, hcEq⟩ := hcov K hK
        obtain ⟨c', hc', _, hv'⟩ := hall c hc
        exact ⟨c', hc', hv'.trans hcEq⟩

/-- Recursive characterization of `IsPartialDecisionTree T S (.node q cs)`. -/
theorem isPartialDecisionTree_node_iff [DecidableEq V] {T : SimpleGraph V} {S : Finset V}
    {q : V} {cs : List (SearchTree V)} :
    IsPartialDecisionTree T S (.node q cs) ↔
      q ∈ S ∧
      (∀ c ∈ cs, c.root ∈ S.erase q ∧ IsPartialDecisionTree T (compOf T (S.erase q) c.root) c) ∧
      (cs.map fun c ↦ compOf T (S.erase q) c.root).Nodup := by
  constructor
  · intro hP
    obtain ⟨D, hD, hsub⟩ := isPartialDecisionTree_iff_exists.mp hP
    cases D with
    | node q₀ cs₀ =>
      obtain ⟨rfl, hchild, hroots⟩ := SearchTree.isRootedSubtree_node_iff.mp hsub
      obtain ⟨hqS, hcs₀, _, _⟩ := isDecisionTree_node_iff.mp hD
      have hDnd := hD.nodupVerts
      refine ⟨hqS, ?_, ?_⟩
      · intro c hc
        obtain ⟨c₀, hc₀, hrc⟩ := hchild c hc
        have hc₀K := (hcs₀ c₀ hc₀).1
        have hroot_mem : c.root ∈ c₀.verts := hrc.root_eq ▸ c₀.root_mem_verts
        have hrootE : c.root ∈ S.erase q := subset_of_mem_compSets hc₀K hroot_mem
        have hKeq : compOf T (S.erase q) c.root = c₀.verts :=
          compOf_eq_of_mem_compSets hc₀K hroot_mem
        refine ⟨hrootE, ?_⟩
        rw [hKeq]
        exact isPartialDecisionTree_iff_exists.mpr ⟨c₀, (hcs₀ c₀ hc₀).2, hrc⟩
      · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
        have haux : ∀ l : List (SearchTree V),
            (∀ c ∈ l, ∃ c₀ ∈ cs₀, c.IsRootedSubtree c₀) →
            l.Pairwise (fun c₁ c₂ ↦ c₁.root ≠ c₂.root) →
            l.Pairwise (fun c₁ c₂ ↦
              compOf T (S.erase q) c₁.root ≠ compOf T (S.erase q) c₂.root) := by
          intro l hl hpr
          induction l with
          | nil => exact List.Pairwise.nil
          | cons a l ihL =>
            rw [List.pairwise_cons] at hpr ⊢
            refine ⟨fun b hb ↦ ?_, ihL (fun c hc ↦ hl c (List.mem_cons_of_mem _ hc)) hpr.2⟩
            obtain ⟨ca, hca, hra⟩ := hl a List.mem_cons_self
            obtain ⟨cb, hcb, hrb⟩ := hl b (List.mem_cons_of_mem _ hb)
            have hKa : compOf T (S.erase q) a.root = ca.verts :=
              compOf_eq_of_mem_compSets (hcs₀ ca hca).1 (hra.root_eq ▸ ca.root_mem_verts)
            have hKb : compOf T (S.erase q) b.root = cb.verts :=
              compOf_eq_of_mem_compSets (hcs₀ cb hcb).1 (hrb.root_eq ▸ cb.root_mem_verts)
            rw [hKa, hKb]
            intro hveq
            have hca_eq_cb : ca = cb := by
              by_contra hne
              have hpw := List.pairwise_iff_getElem.mp
                (SearchTree.nodupVerts_node_iff.mp hDnd).2.2
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hca
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcb
              have hdisj : Disjoint cs₀[i].verts cs₀[j].verts := by
                rcases lt_trichotomy i j with hlt | rfl | hgt
                · exact hpw i j hi hj hlt
                · exact absurd rfl hne
                · exact (hpw j i hj hi hgt).symm
              exact Finset.disjoint_left.mp hdisj cs₀[i].root_mem_verts
                (hveq ▸ cs₀[i].root_mem_verts)
            subst hca_eq_cb
            exact hpr.1 b hb (hra.root_eq.trans hrb.root_eq.symm)
        exact haux cs hchild hroots
  · rintro ⟨hqS, hcs, hnd⟩
    classical
    have hcomp_ext : ∀ K : Finset V, K ∈ compSets T (S.erase q) →
        ∃ D_K : SearchTree V, IsDecisionTree T K D_K ∧
          ∀ c ∈ cs, compOf T (S.erase q) c.root = K → c.IsRootedSubtree D_K := by
      intro K hK
      by_cases hex : ∃ c ∈ cs, compOf T (S.erase q) c.root = K
      · obtain ⟨c, hc, hKeq⟩ := hex
        obtain ⟨D_K, hDK, hrc⟩ := isPartialDecisionTree_iff_exists.mp (hcs c hc).2
        rw [hKeq] at hDK
        refine ⟨D_K, hDK, fun c' hc' hKeq' ↦ ?_⟩
        have hceq : c' = c := by
          have hpw := List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hnd)
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc'
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · exact absurd (hKeq'.trans hKeq.symm) (List.pairwise_iff_getElem.mp hpw i j hi hj hlt)
          · rfl
          · exact absurd (hKeq.trans hKeq'.symm) (List.pairwise_iff_getElem.mp hpw j i hj hi hgt)
        exact hceq ▸ hrc
      · obtain ⟨D_K, hDK⟩ := exists_isDecisionTree T K (isSubtreeSet_of_mem_compSets hK).nonempty
        exact ⟨D_K, hDK, fun c hc hKeq ↦ absurd ⟨c, hc, hKeq⟩ hex⟩
    let compList : List (Finset V) := (compSets T (S.erase q)).toList
    let cs₀ : List (SearchTree V) := compList.attach.map fun ⟨K, hK⟩ ↦
      (hcomp_ext K (Finset.mem_toList.mp hK)).choose
    rw [isPartialDecisionTree_iff_exists]
    refine ⟨.node q cs₀, ?_, ?_⟩
    · rw [isDecisionTree_node_iff]
      refine ⟨hqS, ?_, ?_, ?_⟩
      · intro d hd
        simp only [cs₀, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hd
        obtain ⟨K, hK, rfl⟩ := hd
        have hKm := Finset.mem_toList.mp hK
        have hspec := (hcomp_ext K hKm).choose_spec.1
        rw [hspec.verts_eq]
        exact ⟨hKm, hspec⟩
      · have hmap : cs₀.map SearchTree.verts = compList := by
          simp only [cs₀, List.map_map]
          have hEq : (fun x : { K // K ∈ compList } ↦
              ((hcomp_ext x.1 (Finset.mem_toList.mp x.2)).choose).verts) = Subtype.val := by
            funext ⟨K, hK⟩
            exact ((hcomp_ext K (Finset.mem_toList.mp hK)).choose_spec.1).verts_eq
          rw [show SearchTree.verts ∘ (fun x : { K // K ∈ compList } ↦
              (hcomp_ext x.1 (Finset.mem_toList.mp x.2)).choose) = Subtype.val from hEq]
          simp
        rw [hmap]
        exact Finset.nodup_toList _
      · intro K hK
        refine ⟨(hcomp_ext K hK).choose, ?_, ((hcomp_ext K hK).choose_spec.1).verts_eq⟩
        simp only [cs₀, List.mem_map, List.mem_attach, true_and, Subtype.exists]
        exact ⟨K, Finset.mem_toList.mpr hK, rfl⟩
    · rw [SearchTree.isRootedSubtree_node_iff]
      refine ⟨rfl, ?_, ?_⟩
      · intro c hc
        have hKm : compOf T (S.erase q) c.root ∈ compSets T (S.erase q) :=
          mem_compSets_iff.mpr ⟨c.root, (hcs c hc).1, rfl⟩
        refine ⟨(hcomp_ext _ hKm).choose, ?_, (hcomp_ext _ hKm).choose_spec.2 c hc rfl⟩
        simp only [cs₀, List.mem_map, List.mem_attach, true_and, Subtype.exists]
        exact ⟨compOf T (S.erase q) c.root, Finset.mem_toList.mpr hKm, rfl⟩
      · exact (List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hnd)).imp
          fun {c₁ c₂} hne heq ↦ hne (congrArg (compOf T (S.erase q)) heq)

/-- **Observation `subtreePartialDt` (`main.tex:320-322`)**:
Let `S'` be a subtree of a tree `S` and let `D'` be a decision tree for `S'`. Then `D'` is a
partial decision tree for `S`. -/
theorem subtreePartialDt [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S S' : Finset V} (hS : IsSubtreeSet T S) (hS' : IsSubtreeSet T S') (hsub : S' ⊆ S)
    {D' : SearchTree V} (hD' : IsDecisionTree T S' D') :
    IsPartialDecisionTree T S D' := by
  induction D' using SearchTree.ind generalizing S S' with
  | h q cs ih =>
    obtain ⟨hqS', hcs, hnd, _⟩ := isDecisionTree_node_iff.mp hD'
    rw [isPartialDecisionTree_node_iff]
    refine ⟨hsub hqS', ?_, ?_⟩
    · intro c hc
      have hcK' := (hcs c hc).1
      have hrootE' : c.root ∈ S'.erase q := subset_of_mem_compSets hcK' c.root_mem_verts
      have hrootE : c.root ∈ S.erase q :=
        Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hrootE').1, hsub (Finset.mem_of_mem_erase hrootE')⟩
      have hc_sub_comp : c.verts ⊆ compOf T (S.erase q) c.root := by
        intro v hv
        have hvE' : v ∈ S'.erase q := subset_of_mem_compSets hcK' hv
        have hvE : v ∈ S.erase q :=
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hvE').1, hsub (Finset.mem_of_mem_erase hvE')⟩
        have hnotq : q ∉ treePathVerts T hT c.root v := by
          rw [← mem_compOf_erase_iff_not_mem_path hT hS' hrootE' hvE',
            compOf_eq_of_mem_compSets hcK' c.root_mem_verts]
          exact hv
        exact (mem_compOf_erase_iff_not_mem_path hT hS hrootE hvE).mpr hnotq
      exact ⟨hrootE, ih c hc (isSubtreeSet_compOf hrootE) (isSubtreeSet_of_mem_compSets hcK')
        hc_sub_comp (hcs c hc).2⟩
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      have hpair := List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hnd)
      have haux : ∀ l : List (SearchTree V),
          (∀ c ∈ l, c.verts ∈ compSets T (S'.erase q)) →
          l.Pairwise (fun c₁ c₂ ↦ c₁.verts ≠ c₂.verts) →
          l.Pairwise (fun c₁ c₂ ↦ compOf T (S.erase q) c₁.root ≠ compOf T (S.erase q) c₂.root) := by
        intro l hl hpr
        induction l with
        | nil => exact List.Pairwise.nil
        | cons a l ihL =>
          rw [List.pairwise_cons] at hpr ⊢
          refine ⟨fun b hb hEq ↦ ?_, ihL (fun c hc ↦ hl c (List.mem_cons_of_mem _ hc)) hpr.2⟩
          have haK' := hl a List.mem_cons_self
          have hbK' := hl b (List.mem_cons_of_mem _ hb)
          have haE' : a.root ∈ S'.erase q := subset_of_mem_compSets haK' a.root_mem_verts
          have hbE' : b.root ∈ S'.erase q := subset_of_mem_compSets hbK' b.root_mem_verts
          have haE : a.root ∈ S.erase q :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp haE').1, hsub (Finset.mem_of_mem_erase haE')⟩
          have hbE : b.root ∈ S.erase q :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hbE').1, hsub (Finset.mem_of_mem_erase hbE')⟩
          have hbIn : b.root ∈ compOf T (S.erase q) a.root := hEq ▸ mem_compOf_self hbE
          have hnotq : q ∉ treePathVerts T hT a.root b.root :=
            (mem_compOf_erase_iff_not_mem_path hT hS haE hbE).mp hbIn
          have hbIn' : b.root ∈ compOf T (S'.erase q) a.root :=
            (mem_compOf_erase_iff_not_mem_path hT hS' haE' hbE').mpr hnotq
          rw [compOf_eq_of_mem_compSets haK' a.root_mem_verts] at hbIn'
          exact Finset.disjoint_left.mp (disjoint_of_mem_compSets haK' hbK' (hpr.1 b hb))
            hbIn' b.root_mem_verts
      exact haux cs (fun c hc ↦ (hcs c hc).1) hpair

/-- Every vertex `x ∈ D'.verts` follows the exact same query path under `partialQueryPath` and
`SearchTree.queryPath`. -/
theorem partialQueryPath_eq_queryPath_of_mem [DecidableEq V] {T : SimpleGraph V} {S : Finset V}
    {D' : SearchTree V} (hD' : IsPartialDecisionTree T S D') {x : V} (hx : x ∈ D'.verts) :
    partialQueryPath T S D' x = (D'.queryPath x).getD [] := by
  induction D' using SearchTree.ind generalizing S with
  | h q cs ih =>
    obtain ⟨_, hcs, hnd⟩ := isPartialDecisionTree_node_iff.mp hD'
    have hD'nd := hD'.verts_subset_and_nodup.2
    rw [partialQueryPath_node]
    by_cases hxq : x = q
    · subst hxq; simp
    · simp only [hxq, ↓reduceIte]
      rcases SearchTree.mem_verts_node_iff.mp hx with rfl | ⟨c, hc, hxc⟩
      · exact absurd rfl hxq
      have hqp := SearchTree.queryPath_node_of_mem_child hD'nd hc hxc
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((c.queryPath_isSome_iff x).mpr hxc)
      rw [hqp, hp, Option.map_some, Option.getD_some]
      congr 1
      have hlist : ∀ l : List (SearchTree V),
          (∀ d ∈ l, d ∈ cs) →
          (l.map fun d ↦ compOf T (S.erase q) d.root).Nodup →
          c ∈ l →
          partialQueryPathList T (S.erase q) l x = p := by
        intro l hl hndl hcl
        induction l with
        | nil => simp at hcl
        | cons a l ihL =>
          rw [List.map_cons, List.nodup_cons] at hndl
          have ha := hl a List.mem_cons_self
          rw [partialQueryPathList_cons]
          rcases List.mem_cons.mp hcl with rfl | hmem
          · have hxKa : x ∈ compOf T (S.erase q) c.root :=
              (hcs c hc).2.verts_subset_and_nodup.1 hxc
            simp only [hxKa, ↓reduceIte]
            rw [ih c hc (hcs c hc).2 hxc, hp, Option.getD_some]
          · have hneq : compOf T (S.erase q) a.root ≠ compOf T (S.erase q) c.root := fun h ↦
              hndl.1 (List.mem_map.mpr ⟨c, hmem, h.symm⟩)
            have hxKc : x ∈ compOf T (S.erase q) c.root :=
              (hcs c hc).2.verts_subset_and_nodup.1 hxc
            have hxa : x ∉ compOf T (S.erase q) a.root :=
              fun hxA ↦ Finset.disjoint_left.mp (disjoint_of_mem_compSets
                (mem_compSets_iff.mpr ⟨a.root, (hcs a ha).1, rfl⟩)
                (mem_compSets_iff.mpr ⟨c.root, (hcs c hc).1, rfl⟩) hneq) hxA hxKc
            simp only [hxa, ↓reduceIte]
            exact ihL (fun d hd ↦ hl d (List.mem_cons_of_mem _ hd)) hndl.2 hmem
      exact hlist cs (fun _ h ↦ h) hnd hc

/-- For every target `x ∈ S`, `partialQueryPath T S D' x` equals `(D'.queryPath v).getD []` for
some queried vertex `v ∈ D'.verts`. -/
theorem exists_mem_verts_partialQueryPath_eq [DecidableEq V] {T : SimpleGraph V} {S : Finset V}
    {D' : SearchTree V} (hD' : IsPartialDecisionTree T S D') (x : V) :
    ∃ v ∈ D'.verts, partialQueryPath T S D' x = (D'.queryPath v).getD [] := by
  induction D' using SearchTree.ind generalizing S with
  | h q cs ih =>
    obtain ⟨_, hcs, _⟩ := isPartialDecisionTree_node_iff.mp hD'
    have hD'nd := hD'.verts_subset_and_nodup.2
    rw [partialQueryPath_node]
    by_cases hxq : x = q
    · subst hxq
      exact ⟨x, SearchTree.root_mem_verts _, by simp⟩
    · simp only [hxq, ↓reduceIte]
      have hlist : ∀ l : List (SearchTree V), (∀ d ∈ l, d ∈ cs) →
          partialQueryPathList T (S.erase q) l x = [] ∨
          ∃ c ∈ l, partialQueryPathList T (S.erase q) l x =
            partialQueryPath T (compOf T (S.erase q) c.root) c x := by
        intro l hl
        induction l with
        | nil => exact Or.inl (partialQueryPathList_nil _ _ _)
        | cons a l ihL =>
          rw [partialQueryPathList_cons]
          split_ifs with hxa
          · exact Or.inr ⟨a, List.mem_cons_self, rfl⟩
          · rcases ihL (fun d hd ↦ hl d (List.mem_cons_of_mem _ hd)) with hnil | ⟨c, hc, hEq⟩
            · exact Or.inl hnil
            · exact Or.inr ⟨c, List.mem_cons_of_mem _ hc, hEq⟩
      rcases hlist cs (fun _ h ↦ h) with hnil | ⟨c, hc, hEq⟩
      · rw [hnil]
        exact ⟨q, SearchTree.root_mem_verts _, by simp⟩
      · rw [hEq]
        obtain ⟨v, hv, hvEq⟩ := ih c hc (hcs c hc).2
        have hqp := SearchTree.queryPath_node_of_mem_child hD'nd hc hv
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((c.queryPath_isSome_iff v).mpr hv)
        refine ⟨v, SearchTree.mem_verts_node_iff.mpr (Or.inr ⟨c, hc, hv⟩), ?_⟩
        rw [hvEq, hqp, hp, Option.map_some, Option.getD_some, Option.getD_some]

/-- The search-process cost `partialCost T S hS c D'` of any partial decision tree `D'` for
`(T, S)` equals `D'.cost c`. -/
theorem partialCost_eq_cost [DecidableEq V] {T : SimpleGraph V} {S : Finset V}
    (hS : S.Nonempty) (c : V → ℝ) {D' : SearchTree V} (hD' : IsPartialDecisionTree T S D') :
    partialCost T S hS c D' = D'.cost c := by
  apply le_antisymm
  · rw [partialCost_le_iff]
    intro x _
    obtain ⟨v, hv, hvEq⟩ := exists_mem_verts_partialQueryPath_eq hD' x
    rw [hvEq, ← SearchTree.pathCost_eq_foldr]
    exact D'.pathCost_le_cost hv
  · rw [SearchTree.cost_le_iff]
    intro v hv
    have hvS : v ∈ S := hD'.verts_subset_and_nodup.1 hv
    have hEq := partialQueryPath_eq_queryPath_of_mem hD' hv
    rw [SearchTree.pathCost_eq_foldr, ← hEq]
    exact le_partialCost_of_mem hS c D' hvS

end PartialDTCharacterization

section NeighborsPathAndAttachment

variable {V : Type*}

/-- If `S' ⊆ S` is a subtree set and `q ∉ S'`, then `S'` and all vertices of
`neighborsIn T S S' \ {q}` lie inside a single connected component of `T[S \ {q}]`. -/
theorem subtree_and_neighbors_in_same_comp [DecidableEq V] {T : SimpleGraph V}
    {S S' : Finset V} (hS' : IsSubtreeSet T S') (hsub : S' ⊆ S)
    {q : V} (hqnot : q ∉ S') :
    ∃ K ∈ compSets T (S.erase q), S' ⊆ K ∧ (neighborsIn T S S').erase q ⊆ K := by
  have hS'E : S' ⊆ S.erase q := fun v hv ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hqnot (h ▸ hv), hsub hv⟩
  obtain ⟨K, ⟨hKm, hS'K⟩, _⟩ := existsUnique_compSets_superset hS' hS'E
  refine ⟨K, hKm, hS'K, ?_⟩
  intro v hv
  obtain ⟨hvq, hvN⟩ := Finset.mem_erase.mp hv
  obtain ⟨hvS, _, u, huS', hadj⟩ := mem_neighborsIn_iff.mp hvN
  have huK : u ∈ K := hS'K huS'
  have huE : u ∈ S.erase q := subset_of_mem_compSets hKm huK
  have hvE : v ∈ S.erase q := Finset.mem_erase.mpr ⟨hvq, hvS⟩
  rw [← compOf_eq_of_mem_compSets hKm huK]
  exact mem_compOf_iff.mpr ⟨huE, hvE, Adj.reachable hadj⟩

/-- **Observation `neighborsPathObservation` (`main.tex:324-335`)**:
Let `S'` be a subtree of `S` in a tree `T`, and let `D` be a partial decision tree for `(T, S)`
containing no queries in `S'` and at least one query in `N_S(S')`. Let `Q = D.verts ∩ N_S(S')`.
Then all queries of `Q` lie on a single root-to-node path in `D`, and `Q` has a unique deepest
query `q_last ∈ Q` whose query path contains all of `Q`. -/
theorem neighborsPathObservation [DecidableEq V] {T : SimpleGraph V}
    {S S' : Finset V} (hS' : IsSubtreeSet T S') (hsub : S' ⊆ S)
    {D : SearchTree V} (hD : IsPartialDecisionTree T S D) (hdisj : Disjoint D.verts S')
    (hQne : (D.verts ∩ neighborsIn T S S').Nonempty) :
    ∃! q_last ∈ D.verts ∩ neighborsIn T S S',
      ∀ v ∈ D.verts ∩ neighborsIn T S S', v ∈ (D.queryPath q_last).getD [] := by
  induction D using SearchTree.ind generalizing S with
  | h q cs ih =>
    obtain ⟨_, hcs, hnd⟩ := isPartialDecisionTree_node_iff.mp hD
    have hDnd := hD.verts_subset_and_nodup.2
    have hqnot : q ∉ S' := Finset.disjoint_left.mp hdisj (SearchTree.root_mem_verts _)
    obtain ⟨K, hKm, hS'K, hNK⟩ := subtree_and_neighbors_in_same_comp hS' hsub hqnot
    have hchild_K : ∀ c ∈ cs, (c.verts ∩ neighborsIn T S S').Nonempty →
        compOf T (S.erase q) c.root = K := by
      intro c hc ⟨v, hv⟩
      have hvc := (Finset.mem_inter.mp hv).1
      have hvN := (Finset.mem_inter.mp hv).2
      have hvc_comp : v ∈ compOf T (S.erase q) c.root :=
        (hcs c hc).2.verts_subset_and_nodup.1 hvc
      have hvq : v ≠ q := (Finset.mem_erase.mp (compOf_subset c.root hvc_comp)).1
      have hvK : v ∈ K := hNK (Finset.mem_erase.mpr ⟨hvq, hvN⟩)
      exact (compOf_eq_of_mem hvc_comp).symm.trans (compOf_eq_of_mem_compSets hKm hvK)
    have huniq_child : ∀ c₁ ∈ cs, ∀ c₂ ∈ cs,
        (c₁.verts ∩ neighborsIn T S S').Nonempty → (c₂.verts ∩ neighborsIn T S S').Nonempty →
        c₁ = c₂ := by
      intro c₁ hc₁ c₂ hc₂ hne₁ hne₂
      have hK1 := hchild_K c₁ hc₁ hne₁
      have hK2 := hchild_K c₂ hc₂ hne₂
      have hpw := List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hnd)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc₁
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc₂
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd (hK1.trans hK2.symm) (List.pairwise_iff_getElem.mp hpw i j hi hj hlt)
      · rfl
      · exact absurd (hK2.trans hK1.symm) (List.pairwise_iff_getElem.mp hpw j i hj hi hgt)
    by_cases hex : ∃ c ∈ cs, (c.verts ∩ neighborsIn T S S').Nonempty
    · obtain ⟨c, hc, hcne⟩ := hex
      have hKc : compOf T (S.erase q) c.root = K := hchild_K c hc hcne
      have hcP : IsPartialDecisionTree T K c := hKc ▸ (hcs c hc).2
      have hcDisj : Disjoint c.verts S' := hdisj.mono_left (fun v hv ↦
        SearchTree.mem_verts_node_iff.mpr (Or.inr ⟨c, hc, hv⟩))
      have hNK_eq : c.verts ∩ neighborsIn T K S' = c.verts ∩ neighborsIn T S S' := by
        ext v
        simp only [Finset.mem_inter, mem_neighborsIn_iff]
        constructor
        · rintro ⟨hvc, hvK, hvnot, u, huS', hadj⟩
          exact ⟨hvc, Finset.erase_subset q S (subset_of_mem_compSets hKm hvK),
            hvnot, u, huS', hadj⟩
        · rintro ⟨hvc, _, hvnot, u, huS', hadj⟩
          exact ⟨hvc, hcP.verts_subset_and_nodup.1 hvc, hvnot, u, huS', hadj⟩
      obtain ⟨q_last, ⟨hq_mem_c, hq_all_c⟩, hq_uniq_c⟩ :=
        ih c hc hS'K hcP hcDisj (hNK_eq.symm ▸ hcne)
      rw [hNK_eq] at hq_mem_c
      have hql_in_c : q_last ∈ c.verts := (Finset.mem_inter.mp hq_mem_c).1
      have hql_mem : q_last ∈ (SearchTree.node q cs).verts ∩ neighborsIn T S S' :=
        Finset.mem_inter.mpr ⟨SearchTree.mem_verts_node_iff.mpr (Or.inr ⟨c, hc, hql_in_c⟩),
          (Finset.mem_inter.mp hq_mem_c).2⟩
      have hqp_ql : (SearchTree.node q cs).queryPath q_last = (c.queryPath q_last).map (q :: ·) :=
        SearchTree.queryPath_node_of_mem_child hDnd hc hql_in_c
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((c.queryPath_isSome_iff q_last).mpr hql_in_c)
      refine ⟨q_last, ⟨hql_mem, ?_⟩, ?_⟩
      · intro v hv
        rw [hqp_ql, hp, Option.map_some, Option.getD_some, List.mem_cons]
        have hvV := (Finset.mem_inter.mp hv).1
        have hvN := (Finset.mem_inter.mp hv).2
        rcases SearchTree.mem_verts_node_iff.mp hvV with rfl | ⟨d, hd, hvd⟩
        · exact Or.inl rfl
        · right
          have hdc : d = c := huniq_child d hd c hc ⟨v, Finset.mem_inter.mpr ⟨hvd, hvN⟩⟩ hcne
          subst hdc
          have hv' : v ∈ d.verts ∩ neighborsIn T K S' := by
            rw [hNK_eq]; exact Finset.mem_inter.mpr ⟨hvd, hvN⟩
          have hmem := hq_all_c v hv'
          rwa [hp, Option.getD_some] at hmem
      · rintro q' ⟨hq'mem, hq'all⟩
        have hq'V := (Finset.mem_inter.mp hq'mem).1
        have hq'N := (Finset.mem_inter.mp hq'mem).2
        rcases SearchTree.mem_verts_node_iff.mp hq'V with rfl | ⟨d, hd, hq'd⟩
        · have hql_in_q := hq'all q_last hql_mem
          rw [SearchTree.queryPath_self, Option.getD_some, List.mem_singleton] at hql_in_q
          exact absurd (SearchTree.mem_vertsList_iff.mpr ⟨c, hc, hql_in_q ▸ hql_in_c⟩)
            (SearchTree.nodupVerts_node_iff.mp hDnd).1
        · have hdc : d = c := huniq_child d hd c hc ⟨q', Finset.mem_inter.mpr ⟨hq'd, hq'N⟩⟩ hcne
          subst hdc
          apply hq_uniq_c q'
          refine ⟨hNK_eq.symm ▸ Finset.mem_inter.mpr ⟨hq'd, hq'N⟩, ?_⟩
          intro v hv
          rw [hNK_eq] at hv
          have hv_in : v ∈ (SearchTree.node q cs).verts ∩ neighborsIn T S S' :=
            Finset.mem_inter.mpr ⟨SearchTree.mem_verts_node_iff.mpr
              (Or.inr ⟨d, hd, (Finset.mem_inter.mp hv).1⟩), (Finset.mem_inter.mp hv).2⟩
          have hv_mem := hq'all v hv_in
          have hqp' := SearchTree.queryPath_node_of_mem_child hDnd hd hq'd
          obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.mp ((d.queryPath_isSome_iff q').mpr hq'd)
          rw [hqp', hp', Option.map_some, Option.getD_some, List.mem_cons] at hv_mem
          rw [hp', Option.getD_some]
          rcases hv_mem with rfl | hv_p'
          · exfalso
            exact (SearchTree.nodupVerts_node_iff.mp hDnd).1
              (SearchTree.mem_vertsList_iff.mpr ⟨d, hd, (Finset.mem_inter.mp hv).1⟩)
          · exact hv_p'
    · have hQ_eq : (SearchTree.node q cs).verts ∩ neighborsIn T S S' = {q} := by
        ext v
        simp only [Finset.mem_inter, SearchTree.mem_verts_node_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | ⟨c, hc, hvc⟩, hvN⟩
          · rfl
          · exact absurd ⟨c, hc, v, Finset.mem_inter.mpr ⟨hvc, hvN⟩⟩ hex
        · rintro rfl
          obtain ⟨w, hw⟩ := hQne
          rcases SearchTree.mem_verts_node_iff.mp (Finset.mem_inter.mp hw).1 with rfl | ⟨c, hc, hwc⟩
          · exact ⟨Or.inl rfl, (Finset.mem_inter.mp hw).2⟩
          · exact absurd ⟨c, hc, w, Finset.mem_inter.mpr ⟨hwc, (Finset.mem_inter.mp hw).2⟩⟩ hex
      rw [hQ_eq]
      refine ⟨q, ⟨Finset.mem_singleton_self q, fun v hv ↦ ?_⟩,
        fun q' hq' ↦ Finset.mem_singleton.mp hq'.1⟩
      rw [Finset.mem_singleton.mp hv, SearchTree.queryPath_self, Option.getD_some]
      exact List.mem_singleton_self q

mutual
/-- Hang a partial decision tree `D_new` for a connected component `S'` of `S \ D.verts` below
the unique last query to `N_S(S')` in a partial decision tree `D`. -/
noncomputable def attachSubtree [DecidableEq V] (T : SimpleGraph V) (S S' : Finset V)
    (D_new : SearchTree V) : SearchTree V → SearchTree V
  | .node q cs =>
    match attachInList T (S.erase q) S' D_new cs with
    | some cs' => .node q cs'
    | none => .node q (D_new :: cs)
termination_by D => sizeOf D

/-- Descend into the unique child whose component in `S_del` contains `S'`, if present. -/
noncomputable def attachInList [DecidableEq V] (T : SimpleGraph V) (S_del S' : Finset V)
    (D_new : SearchTree V) : List (SearchTree V) → Option (List (SearchTree V))
  | [] => none
  | c :: cs =>
    if S' ⊆ compOf T S_del c.root then
      some (attachSubtree T (compOf T S_del c.root) S' D_new c :: cs)
    else
      (attachInList T S_del S' D_new cs).map (c :: ·)
termination_by cs => sizeOf cs
end

private theorem attachInList_none_iff [DecidableEq V] (T : SimpleGraph V) (S_del S' : Finset V)
    (D_new : SearchTree V) (cs : List (SearchTree V)) :
    attachInList T S_del S' D_new cs = none ↔ ∀ c ∈ cs, ¬ (S' ⊆ compOf T S_del c.root) := by
  induction cs with
  | nil => simp [attachInList]
  | cons a cs ih =>
    rw [attachInList]
    split_ifs with hsub
    · simp only [false_iff]
      intro hall
      exact hall a List.mem_cons_self hsub
    · simp only [Option.map_eq_none_iff, ih, List.mem_cons, forall_eq_or_imp, hsub,
        not_false_eq_true, true_and]

private theorem attachInList_some_spec [DecidableEq V] {T : SimpleGraph V} {S_del S' : Finset V}
    {D_new : SearchTree V} {cs cs' : List (SearchTree V)}
    (h : attachInList T S_del S' D_new cs = some cs') :
    ∃ (pre post : List (SearchTree V)) (c : SearchTree V),
      cs = pre ++ c :: post ∧
      cs' = pre ++ attachSubtree T (compOf T S_del c.root) S' D_new c :: post ∧
      S' ⊆ compOf T S_del c.root := by
  induction cs generalizing cs' with
  | nil => simp [attachInList] at h
  | cons a cs ih =>
    rw [attachInList] at h
    split_ifs at h with hsub
    · cases h
      exact ⟨[], cs, a, rfl, rfl, hsub⟩
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨cs₁, h₁, rfl⟩ := h
      obtain ⟨pre, post, c, hcs, hcs₁, hcsub⟩ := ih h₁
      exact ⟨a :: pre, post, c, by simp [hcs], by simp [hcs₁], hcsub⟩

/-- `attachSubtree` never changes the root of `D`. -/
theorem attachSubtree_root [DecidableEq V] (T : SimpleGraph V) (S S' : Finset V)
    (D_new D : SearchTree V) : (attachSubtree T S S' D_new D).root = D.root := by
  cases D with
  | node q cs =>
    rw [attachSubtree]
    cases attachInList T (S.erase q) S' D_new cs <;> rfl

/-- If `S' ∈ compSets T (S \ D.verts)` and `D` is a partial decision tree on `S` whose root is `q`,
and no child of `q` has `S' ⊆ compOf T (S.erase q) c.root`, then the component of `S.erase q`
containing `S'` equals `S'` itself, and `q ∈ neighborsIn T S S'`. -/
private theorem comp_eq_self_of_attach_none [DecidableEq V] {T : SimpleGraph V}
    {S S' : Finset V} (hS : IsSubtreeSet T S) {q : V} {cs : List (SearchTree V)}
    (hD : IsPartialDecisionTree T S (.node q cs))
    (hS' : S' ∈ compSets T (S \ (SearchTree.node q cs).verts))
    (hnone : ∀ c ∈ cs, ¬ (S' ⊆ compOf T (S.erase q) c.root)) :
    (∀ u ∈ S', compOf T (S.erase q) u = S') ∧ q ∈ neighborsIn T S S' := by
  obtain ⟨hqS, hcs, _⟩ := isPartialDecisionTree_node_iff.mp hD
  have hS'sub : IsSubtreeSet T S' := isSubtreeSet_of_mem_compSets hS'
  have hS'sdiff : S' ⊆ S \ (SearchTree.node q cs).verts := subset_of_mem_compSets hS'
  have hS'S : S' ⊆ S := hS'sdiff.trans Finset.sdiff_subset
  have hqnot : q ∉ S' := fun h ↦ (Finset.mem_sdiff.mp (hS'sdiff h)).2 (SearchTree.root_mem_verts _)
  obtain ⟨K, hKm, hS'K, _⟩ := subtree_and_neighbors_in_same_comp hS'sub hS'S hqnot
  have hKdisj : Disjoint K (SearchTree.node q cs).verts := by
    rw [Finset.disjoint_left]
    intro v hvK hvD
    rcases SearchTree.mem_verts_node_iff.mp hvD with rfl | ⟨c, hc, hvc⟩
    · exact (Finset.mem_erase.mp (subset_of_mem_compSets hKm hvK)).1 rfl
    · have hvcomp : v ∈ compOf T (S.erase q) c.root :=
        (hcs c hc).2.verts_subset_and_nodup.1 hvc
      have hKeq : K = compOf T (S.erase q) c.root :=
        (compOf_eq_of_mem_compSets hKm hvK).symm.trans (compOf_eq_of_mem hvcomp)
      exact hnone c hc (hKeq ▸ hS'K)
  have hKsdiff : K ⊆ S \ (SearchTree.node q cs).verts := by
    intro v hvK
    exact Finset.mem_sdiff.mpr ⟨Finset.erase_subset q S (subset_of_mem_compSets hKm hvK),
      Finset.disjoint_left.mp hKdisj hvK⟩
  have hKsub : IsSubtreeSet T K := isSubtreeSet_of_mem_compSets hKm
  obtain ⟨L, ⟨hLm, hKL⟩, _⟩ := existsUnique_compSets_superset hKsub hKsdiff
  obtain ⟨u₀, hu₀⟩ := hS'sub.nonempty
  have hLS' : L = S' :=
    (compOf_eq_of_mem_compSets hLm (hKL (hS'K hu₀))).symm.trans
      (compOf_eq_of_mem_compSets hS' hu₀)
  have hKeqS' : K = S' := Finset.Subset.antisymm (hLS' ▸ hKL) hS'K
  constructor
  · intro u hu
    rw [← hKeqS']
    exact compOf_eq_of_mem_compSets hKm (hS'K hu)
  · -- Since `S` is connected and `K = S'` is a component of `S.erase q`, `q` is adjacent to `S'`.
    have hq_adj : ∃ w ∈ S', T.Adj w q := by
      obtain ⟨w₀, hw₀⟩ := hS'sub.nonempty
      obtain ⟨p⟩ := hS.connected ⟨w₀, hS'S hw₀⟩ ⟨q, hqS⟩
      -- Walk from `w₀ ∈ S'` to `q ∉ S'` in `T[S]` must have an edge leaving `S'`; any neighbor of
      -- `S'` in `S.erase q` would lie in `K = S'`, so the exit vertex must be `q`!
      have hexit : ∀ {a b : (S : Set V)} (w : (T.induce (S : Set V)).Walk a b),
          a.1 ∈ S' → b.1 ∉ S' → ∃ u ∈ S', ∃ v ∈ S, v ∉ S' ∧ T.Adj u v := by
        intro a b w ha hb
        induction w with
        | nil => exact absurd ha hb
        | @cons x y z hadj rest ihW =>
          by_cases hy : y.1 ∈ S'
          · exact ihW hy hb
          · exact ⟨x.1, ha, y.1, y.2, hy, hadj⟩
      obtain ⟨u, huS', v, hvS, hvnot, hadj⟩ := hexit p hw₀ hqnot
      by_cases hvq : v = q
      · exact ⟨u, huS', hvq ▸ hadj⟩
      · exfalso
        have huE : u ∈ S.erase q := Finset.mem_erase.mpr ⟨fun h ↦ hqnot (h ▸ huS'), hS'S huS'⟩
        have hvE : v ∈ S.erase q := Finset.mem_erase.mpr ⟨hvq, hvS⟩
        have hvK : v ∈ K := by
          rw [← compOf_eq_of_mem_compSets hKm (hS'K huS')]
          exact mem_compOf_iff.mpr ⟨huE, hvE, Adj.reachable hadj⟩
        exact hvnot (hKeqS' ▸ hvK)
    obtain ⟨w, hwS', hadj⟩ := hq_adj
    exact mem_neighborsIn_iff.mpr ⟨hqS, hqnot, w, hwS', hadj⟩

/-- **Specification of `attachSubtree`**:
Hanging a partial decision tree `D_new` for a connected component `S'` of `S \ D.verts` below
`D` produces a valid partial decision tree for `S` covering `D.verts ∪ D_new.verts`, preserves
the path cost of every vertex already in `D`, and sets the path cost of every `x ∈ D_new.verts`
to `D.pathCost c q_last + D_new.pathCost c x` for a vertex `q_last ∈ D.verts ∩ neighborsIn T S S'`.
-/
theorem attachSubtree_spec [DecidableEq V] {T : SimpleGraph V}
    {S S' : Finset V} (hS : IsSubtreeSet T S) {D D_new : SearchTree V}
    (hD : IsPartialDecisionTree T S D)
    (hS' : S' ∈ compSets T (S \ D.verts))
    (hNew : IsPartialDecisionTree T S' D_new) (c : V → ℝ) :
    let D' := attachSubtree T S S' D_new D
    IsPartialDecisionTree T S D' ∧
    D'.verts = D.verts ∪ D_new.verts ∧
    (∀ x ∈ D.verts, D'.pathCost c x = D.pathCost c x) ∧
    (∃ q_last ∈ D.verts ∩ neighborsIn T S S',
      ∀ x ∈ D_new.verts, D'.pathCost c x = D.pathCost c q_last + D_new.pathCost c x) := by
  induction D using SearchTree.ind generalizing S with
  | h q cs ih =>
    obtain ⟨hqS, hcs, hnd⟩ := isPartialDecisionTree_node_iff.mp hD
    have hDnd := hD.verts_subset_and_nodup.2
    have hNewSub := hNew.verts_subset_and_nodup.1
    have hS'sub : IsSubtreeSet T S' := isSubtreeSet_of_mem_compSets hS'
    have hS'sdiff : S' ⊆ S \ (SearchTree.node q cs).verts := subset_of_mem_compSets hS'
    have hS'S : S' ⊆ S := hS'sdiff.trans Finset.sdiff_subset
    have hqnot : q ∉ S' :=
      fun h ↦ (Finset.mem_sdiff.mp (hS'sdiff h)).2 (SearchTree.root_mem_verts _)
    have hdisj_D_S' : Disjoint (SearchTree.node q cs).verts S' :=
      Finset.disjoint_right.mpr fun v hv ↦ (Finset.mem_sdiff.mp (hS'sdiff hv)).2
    have hdisj_D_new : Disjoint (SearchTree.node q cs).verts D_new.verts :=
      hdisj_D_S'.mono_right hNewSub
    cases hattach : attachInList T (S.erase q) S' D_new cs with
    | none =>
      have hnone := (attachInList_none_iff T (S.erase q) S' D_new cs).mp hattach
      obtain ⟨hcomp_eq, hqN⟩ := comp_eq_self_of_attach_none hS hD hS' hnone
      have hD'_eq : attachSubtree T S S' D_new (.node q cs) = .node q (D_new :: cs) := by
        rw [attachSubtree, hattach]
      rw [hD'_eq]
      have hrootS' : D_new.root ∈ S' := hNewSub D_new.root_mem_verts
      have hcomp_root : compOf T (S.erase q) D_new.root = S' := hcomp_eq D_new.root hrootS'
      have hrootE : D_new.root ∈ S.erase q :=
        Finset.mem_erase.mpr ⟨fun h ↦ hqnot (h ▸ hrootS'), hS'S hrootS'⟩
      have hP' : IsPartialDecisionTree T S (.node q (D_new :: cs)) := by
        rw [isPartialDecisionTree_node_iff]
        refine ⟨hqS, ?_, ?_⟩
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hdcs
          · exact ⟨hrootE, hcomp_root.symm ▸ hNew⟩
          · exact hcs d hdcs
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, hnd⟩
          intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨d, hd, hdEq⟩ := hmem
          rw [hcomp_root] at hdEq
          exact hnone d hd (hdEq ▸ Finset.Subset.refl _)
      have hD'nd := hP'.verts_subset_and_nodup.2
      refine ⟨hP', ?_, ?_, ?_⟩
      · ext v
        simp only [SearchTree.mem_verts_node_iff, List.mem_cons, Finset.mem_union]
        constructor
        · rintro (rfl | ⟨c, rfl | hc, hvc⟩)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hvc
          · exact Or.inl (Or.inr ⟨c, hc, hvc⟩)
        · rintro ((rfl | ⟨c, hc, hvc⟩) | hvd)
          · exact Or.inl rfl
          · exact Or.inr ⟨c, Or.inr hc, hvc⟩
          · exact Or.inr ⟨D_new, Or.inl rfl, hvd⟩
      · intro x hx
        rcases SearchTree.mem_verts_node_iff.mp hx with rfl | ⟨d, hd, hxd⟩
        · simp [SearchTree.pathCost_of_queryPath]
        · have hqp1 := SearchTree.queryPath_node_of_mem_child hD'nd (List.mem_cons_of_mem _ hd) hxd
          have hqp2 := SearchTree.queryPath_node_of_mem_child hDnd hd hxd
          rw [SearchTree.pathCost_eq_foldr, SearchTree.pathCost_eq_foldr, hqp1, hqp2]
      · refine ⟨q, Finset.mem_inter.mpr ⟨SearchTree.root_mem_verts _, hqN⟩, ?_⟩
        intro x hx
        have hqp := SearchTree.queryPath_node_of_mem_child hD'nd List.mem_cons_self hx
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((D_new.queryPath_isSome_iff x).mpr hx)
        rw [SearchTree.pathCost_of_queryPath (by rw [hqp, hp]; rfl),
          SearchTree.pathCost_of_queryPath (SearchTree.queryPath_self q cs),
          SearchTree.pathCost_of_queryPath hp]
        simp
    | some cs' =>
      obtain ⟨pre, post, d, hcs_eq, hcs'_eq, hS'K⟩ := attachInList_some_spec hattach
      have hD'_eq : attachSubtree T S S' D_new (.node q cs) = .node q cs' := by
        rw [attachSubtree, hattach]
      rw [hD'_eq]
      have hd_mem : d ∈ cs := by rw [hcs_eq]; simp
      let K := compOf T (S.erase q) d.root
      have hKsub : IsSubtreeSet T K := isSubtreeSet_compOf (hcs d hd_mem).1
      have hdP : IsPartialDecisionTree T K d := (hcs d hd_mem).2
      have hS'_mem_K : S' ∈ compSets T (K \ d.verts) := by
        have hS'sdiffK : S' ⊆ K \ d.verts := by
          intro v hv
          exact Finset.mem_sdiff.mpr ⟨hS'K hv, fun hvd ↦
            Finset.disjoint_left.mp hdisj_D_S'
              (SearchTree.mem_verts_node_iff.mpr (Or.inr ⟨d, hd_mem, hvd⟩)) hv⟩
        obtain ⟨L, ⟨hLm, hS'L⟩, _⟩ := existsUnique_compSets_superset hS'sub hS'sdiffK
        have hLsdiff : L ⊆ S \ (SearchTree.node q cs).verts := by
          intro v hvL
          have hvKd : v ∈ K \ d.verts := subset_of_mem_compSets hLm hvL
          have hvK : v ∈ K := (Finset.mem_sdiff.mp hvKd).1
          have hvd : v ∉ d.verts := (Finset.mem_sdiff.mp hvKd).2
          have hvE : v ∈ S.erase q := compOf_subset d.root hvK
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hvE, ?_⟩
          intro hvD
          rcases SearchTree.mem_verts_node_iff.mp hvD with rfl | ⟨e, he, hve⟩
          · exact (Finset.mem_erase.mp hvE).1 rfl
          · have hveK : v ∈ compOf T (S.erase q) e.root :=
              (hcs e he).2.verts_subset_and_nodup.1 hve
            have hKeq : compOf T (S.erase q) e.root = compOf T (S.erase q) d.root :=
              (compOf_eq_of_mem hveK).symm.trans (compOf_eq_of_mem hvK)
            have hed : e = d := by
              have hpw := List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hnd)
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd_mem
              rcases lt_trichotomy i j with hlt | rfl | hgt
              · exact absurd hKeq (List.pairwise_iff_getElem.mp hpw i j hi hj hlt)
              · rfl
              · exact absurd hKeq.symm (List.pairwise_iff_getElem.mp hpw j i hj hi hgt)
            exact hvd (hed ▸ hve)
        obtain ⟨M, ⟨hMm, hLM⟩, _⟩ :=
          existsUnique_compSets_superset (isSubtreeSet_of_mem_compSets hLm) hLsdiff
        obtain ⟨u₀, hu₀⟩ := hS'sub.nonempty
        have hMS' : M = S' :=
          (compOf_eq_of_mem_compSets hMm (hLM (hS'L hu₀))).symm.trans
            (compOf_eq_of_mem_compSets hS' hu₀)
        have hLeq : L = S' := Finset.Subset.antisymm (hMS' ▸ hLM) hS'L
        exact hLeq ▸ hLm
      obtain ⟨hd'P, hd'verts, hd'old, ⟨q_last, hql_mem, hql_cost⟩⟩ :=
        ih d hd_mem hKsub hdP hS'_mem_K
      have hd'_root :
          (attachSubtree T (compOf T (S.erase q) d.root) S' D_new d).root = d.root :=
        attachSubtree_root T (compOf T (S.erase q) d.root) S' D_new d
      have hmap_eq : (cs'.map fun e ↦ compOf T (S.erase q) e.root) =
          (cs.map fun e ↦ compOf T (S.erase q) e.root) := by
        rw [hcs'_eq, hcs_eq]
        simp only [List.map_append, List.map_cons, hd'_root]
      have hP' : IsPartialDecisionTree T S (.node q cs') := by
        rw [isPartialDecisionTree_node_iff]
        refine ⟨hqS, ?_, hmap_eq ▸ hnd⟩
        intro e he
        rw [hcs'_eq] at he
        rcases List.mem_append.mp he with hpre | hrest
        · exact hcs e (by rw [hcs_eq]; exact List.mem_append_left _ hpre)
        · rcases List.mem_cons.mp hrest with rfl | hpost
          · refine ⟨hd'_root.symm ▸ (hcs d hd_mem).1, ?_⟩
            rw [hd'_root]
            exact hd'P
          · exact hcs e (by
              rw [hcs_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hpost))
      have hD'nd := hP'.verts_subset_and_nodup.2
      have hd'_in : attachSubtree T K S' D_new d ∈ cs' := by
        rw [hcs'_eq]
        exact List.mem_append_right _ List.mem_cons_self
      refine ⟨hP', ?_, ?_, ?_⟩
      · ext v
        simp only [SearchTree.mem_verts_node_iff, Finset.mem_union]
        constructor
        · rintro (rfl | ⟨e, he, hve⟩)
          · exact Or.inl (Or.inl rfl)
          · rw [hcs'_eq] at he
            rcases List.mem_append.mp he with hpre | hrest
            · exact Or.inl (Or.inr ⟨e, by rw [hcs_eq]; exact List.mem_append_left _ hpre, hve⟩)
            · rcases List.mem_cons.mp hrest with rfl | hpost
              · rw [hd'verts] at hve
                rcases Finset.mem_union.mp hve with hvd | hvnew
                · exact Or.inl (Or.inr ⟨d, hd_mem, hvd⟩)
                · exact Or.inr hvnew
              · exact Or.inl (Or.inr
                  ⟨e, by rw [hcs_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hpost),
                    hve⟩)
        · rintro ((rfl | ⟨e, he, hve⟩) | hvnew)
          · exact Or.inl rfl
          · right
            rw [hcs_eq] at he
            rcases List.mem_append.mp he with hpre | hrest
            · exact ⟨e, by rw [hcs'_eq]; exact List.mem_append_left _ hpre, hve⟩
            · rcases List.mem_cons.mp hrest with rfl | hpost
              · exact ⟨attachSubtree T K S' D_new e, hd'_in,
                  hd'verts ▸ Finset.mem_union_left _ hve⟩
              · exact ⟨e,
                  by rw [hcs'_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hpost),
                  hve⟩
          · exact Or.inr ⟨attachSubtree T K S' D_new d, hd'_in,
              hd'verts ▸ Finset.mem_union_right _ hvnew⟩
      · intro x hx
        rcases SearchTree.mem_verts_node_iff.mp hx with rfl | ⟨e, he, hxe⟩
        · simp [SearchTree.pathCost_of_queryPath]
        · rw [hcs_eq] at he
          rcases List.mem_append.mp he with hpre | hrest
          · have he1 : e ∈ cs' := by rw [hcs'_eq]; exact List.mem_append_left _ hpre
            have he2 : e ∈ cs := by rw [hcs_eq]; exact List.mem_append_left _ hpre
            have hqp1 := SearchTree.queryPath_node_of_mem_child hD'nd he1 hxe
            have hqp2 := SearchTree.queryPath_node_of_mem_child hDnd he2 hxe
            rw [SearchTree.pathCost_eq_foldr, SearchTree.pathCost_eq_foldr, hqp1, hqp2]
          · rcases List.mem_cons.mp hrest with rfl | hpost
            · have hxd' : x ∈ (attachSubtree T K S' D_new e).verts :=
                hd'verts ▸ Finset.mem_union_left _ hxe
              have hqp1 := SearchTree.queryPath_node_of_mem_child hD'nd hd'_in hxd'
              have hqp2 := SearchTree.queryPath_node_of_mem_child hDnd hd_mem hxe
              obtain ⟨p1, hp1⟩ := Option.isSome_iff_exists.mp
                (((attachSubtree T K S' D_new e).queryPath_isSome_iff x).mpr hxd')
              obtain ⟨p2, hp2⟩ := Option.isSome_iff_exists.mp
                ((e.queryPath_isSome_iff x).mpr hxe)
              rw [SearchTree.pathCost_of_queryPath (by rw [hqp1, hp1]; rfl),
                SearchTree.pathCost_of_queryPath (by rw [hqp2, hp2]; rfl)]
              simp only [List.foldr_cons]
              have hfold := hd'old x hxe
              rw [SearchTree.pathCost_of_queryPath hp1,
                SearchTree.pathCost_of_queryPath hp2] at hfold
              rw [hfold]
            · have he1 : e ∈ cs' := by
                rw [hcs'_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hpost)
              have he2 : e ∈ cs := by
                rw [hcs_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hpost)
              have hqp1 := SearchTree.queryPath_node_of_mem_child hD'nd he1 hxe
              have hqp2 := SearchTree.queryPath_node_of_mem_child hDnd he2 hxe
              rw [SearchTree.pathCost_eq_foldr, SearchTree.pathCost_eq_foldr, hqp1, hqp2]
      · have hql_d : q_last ∈ d.verts := (Finset.mem_inter.mp hql_mem).1
        have hql_NK : q_last ∈ neighborsIn T K S' := (Finset.mem_inter.mp hql_mem).2
        have hql_NS : q_last ∈ neighborsIn T S S' := by
          obtain ⟨hqlK, hqlnot, u, huS', hadj⟩ := mem_neighborsIn_iff.mp hql_NK
          exact mem_neighborsIn_iff.mpr ⟨Finset.erase_subset q S (compOf_subset d.root hqlK),
            hqlnot, u, huS', hadj⟩
        refine ⟨q_last, Finset.mem_inter.mpr
          ⟨SearchTree.mem_verts_node_iff.mpr (Or.inr ⟨d, hd_mem, hql_d⟩), hql_NS⟩, ?_⟩
        intro x hx
        have hxd' : x ∈ (attachSubtree T K S' D_new d).verts :=
          hd'verts ▸ Finset.mem_union_right _ hx
        have hqp1 := SearchTree.queryPath_node_of_mem_child hD'nd hd'_in hxd'
        have hqp_ql := SearchTree.queryPath_node_of_mem_child hDnd hd_mem hql_d
        obtain ⟨p1, hp1⟩ := Option.isSome_iff_exists.mp
          (((attachSubtree T K S' D_new d).queryPath_isSome_iff x).mpr hxd')
        obtain ⟨p2, hp2⟩ := Option.isSome_iff_exists.mp
          ((d.queryPath_isSome_iff q_last).mpr hql_d)
        rw [SearchTree.pathCost_of_queryPath (by rw [hqp1, hp1]; rfl),
          SearchTree.pathCost_of_queryPath (by rw [hqp_ql, hp2]; rfl)]
        simp only [List.foldr_cons]
        have hinner := hql_cost x hx
        rw [SearchTree.pathCost_of_queryPath hp1, SearchTree.pathCost_of_queryPath hp2] at hinner
        linarith

/-- Attach a list of partial decision trees `(S_i, D_i)` for pairwise disjoint components
`S_i ∈ compSets T (S \ D₀.verts)` onto `D₀`. -/
noncomputable def attachSubtreeList [DecidableEq V] (T : SimpleGraph V) (S : Finset V) :
    SearchTree V → List (Finset V × SearchTree V) → SearchTree V
  | D, [] => D
  | D, (S', D_new) :: rest =>
    attachSubtreeList T S (attachSubtree T S S' D_new D) rest

/-- **Batch attachment theorem (`attachSubtreeList_spec`)**:
Attaching partial decision trees `D_i` for a nodup list of distinct connected components
`S_i ∈ compSets T (S \ D₀.verts)` yields a valid partial decision tree on `S` covering
`D₀.verts ∪ ⋃_i D_i.verts`, with every vertex of `D₀` keeping its path cost and every vertex
`x ∈ D_i.verts` having path cost at most `D₀.cost c + D_i.cost c`. -/
theorem attachSubtreeList_spec [DecidableEq V] {T : SimpleGraph V} {S : Finset V}
    (hS : IsSubtreeSet T S) {D₀ : SearchTree V} (hD₀ : IsPartialDecisionTree T S D₀)
    (c : V → ℝ) (items : List (Finset V × SearchTree V))
    (hcomps : ∀ p ∈ items, p.1 ∈ compSets T (S \ D₀.verts))
    (hvalid : ∀ p ∈ items, IsPartialDecisionTree T p.1 p.2)
    (hnd : (items.map Prod.fst).Nodup) :
    let D := attachSubtreeList T S D₀ items
    IsPartialDecisionTree T S D ∧
    D.verts = D₀.verts ∪ items.foldr (fun p acc ↦ p.2.verts ∪ acc) ∅ ∧
    (∀ x ∈ D₀.verts, D.pathCost c x = D₀.pathCost c x) ∧
    (∀ p ∈ items, ∀ x ∈ p.2.verts, D.pathCost c x ≤ D₀.cost c + p.2.cost c) := by
  -- Generalize over an accumulator `D` that extends `D₀` inside already-attached components.
  suffices hgen : ∀ (D : SearchTree V) (attached : Finset (Finset V)),
      IsPartialDecisionTree T S D →
      D₀.verts ⊆ D.verts →
      (∀ x ∈ D₀.verts, D.pathCost c x = D₀.pathCost c x) →
      (∀ K ∈ compSets T (S \ D₀.verts), K ∉ attached → K ∈ compSets T (S \ D.verts)) →
      (∀ p ∈ items, p.1 ∉ attached) →
      let Df := attachSubtreeList T S D items
      IsPartialDecisionTree T S Df ∧
      Df.verts = D.verts ∪ items.foldr (fun p acc ↦ p.2.verts ∪ acc) ∅ ∧
      (∀ x ∈ D.verts, Df.pathCost c x = D.pathCost c x) ∧
      (∀ p ∈ items, ∀ x ∈ p.2.verts, Df.pathCost c x ≤ D₀.cost c + p.2.cost c) by
    exact hgen D₀ ∅ hD₀ (Finset.Subset.refl _) (fun _ _ ↦ rfl) (fun _ hK _ ↦ hK) (fun _ _ ↦ by simp)
  induction items with
  | nil =>
    intro D _ hD _ _ _ _
    refine ⟨hD, by simp [attachSubtreeList], fun _ _ ↦ rfl, by simp⟩
  | cons a rest ih =>
    intro D attached hD hsubD holdD hstill hnotatt
    rw [List.map_cons, List.nodup_cons] at hnd
    have ha_comp₀ : a.1 ∈ compSets T (S \ D₀.verts) := hcomps a List.mem_cons_self
    have ha_compD : a.1 ∈ compSets T (S \ D.verts) :=
      hstill a.1 ha_comp₀ (hnotatt a List.mem_cons_self)
    have ha_valid : IsPartialDecisionTree T a.1 a.2 := hvalid a List.mem_cons_self
    obtain ⟨hD1P, hD1verts, hD1old, ⟨q_last, hql_mem, hql_cost⟩⟩ :=
      attachSubtree_spec hS hD ha_compD ha_valid c
    let D₁ := attachSubtree T S a.1 a.2 D
    -- `q_last` lies in `neighborsIn T S a.1`, which is a subset of `D₀.verts`!
    have hql_D₀ : q_last ∈ D₀.verts :=
      neighborsIn_compSets_sdiff_subset ha_comp₀ (Finset.mem_inter.mp hql_mem).2
    have hD1_still : ∀ K ∈ compSets T (S \ D₀.verts), K ∉ insert a.1 attached →
        K ∈ compSets T (S \ D₁.verts) := by
      intro K hK hKnot
      have hKne : K ≠ a.1 := fun h ↦ hKnot (h ▸ Finset.mem_insert_self _ _)
      have hK_D : K ∈ compSets T (S \ D.verts) :=
        hstill K hK (fun h ↦ hKnot (Finset.mem_insert_of_mem h))
      have hdisjKa : Disjoint K a.1 := disjoint_of_mem_compSets hK ha_comp₀ hKne
      have hdisjKnew : Disjoint K a.2.verts :=
        hdisjKa.mono_right ha_valid.verts_subset_and_nodup.1
      have hKsdiff1 : K ⊆ S \ D₁.verts := by
        intro v hvK
        have hvSD := subset_of_mem_compSets hK_D hvK
        rw [hD1verts]
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hvSD).1, fun hvU ↦
          (Finset.mem_union.mp hvU).elim (Finset.mem_sdiff.mp hvSD).2
            (Finset.disjoint_left.mp hdisjKnew hvK)⟩
      obtain ⟨L, ⟨hLm, hKL⟩, _⟩ :=
        existsUnique_compSets_superset (isSubtreeSet_of_mem_compSets hK_D) hKsdiff1
      have hLsdiffD : L ⊆ S \ D.verts := by
        intro v hvL
        have hv1 := subset_of_mem_compSets hLm hvL
        rw [hD1verts] at hv1
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv1).1,
          fun hvD ↦ (Finset.mem_sdiff.mp hv1).2 (Finset.mem_union_left _ hvD)⟩
      obtain ⟨M, ⟨hMm, hLM⟩, _⟩ :=
        existsUnique_compSets_superset (isSubtreeSet_of_mem_compSets hLm) hLsdiffD
      obtain ⟨u₀, hu₀⟩ := (isSubtreeSet_of_mem_compSets hK_D).nonempty
      have hMK : M = K :=
        (compOf_eq_of_mem_compSets hMm (hLM (hKL hu₀))).symm.trans
          (compOf_eq_of_mem_compSets hK_D hu₀)
      have hLK : L = K := Finset.Subset.antisymm (hMK ▸ hLM) hKL
      exact hLK ▸ hLm
    have hnotatt1 : ∀ p ∈ rest, p.1 ∉ insert a.1 attached := by
      intro p hp hmem
      rcases Finset.mem_insert.mp hmem with heq | hatt
      · exact hnd.1 (List.mem_map.mpr ⟨p, hp, heq⟩)
      · exact hnotatt p (List.mem_cons_of_mem _ hp) hatt
    obtain ⟨hDfP, hDfverts, hDfold, hDfrest⟩ :=
      ih (fun p hp ↦ hcomps p (List.mem_cons_of_mem _ hp))
        (fun p hp ↦ hvalid p (List.mem_cons_of_mem _ hp)) hnd.2
        D₁ (insert a.1 attached) hD1P
        (hsubD.trans (hD1verts ▸ Finset.subset_union_left))
        (fun x hx ↦ (hD1old x (hsubD hx)).trans (holdD x hx))
        hD1_still hnotatt1
    refine ⟨hDfP, ?_, ?_, ?_⟩
    · change (attachSubtreeList T S D₁ rest).verts = _
      rw [hDfverts, hD1verts]
      simp only [List.foldr_cons, Finset.union_assoc]
    · intro x hx
      change (attachSubtreeList T S D₁ rest).pathCost c x = _
      rw [hDfold x (hD1verts ▸ Finset.mem_union_left _ hx), hD1old x hx]
    · intro p hp x hx
      change (attachSubtreeList T S D₁ rest).pathCost c x ≤ _
      rcases List.mem_cons.mp hp with rfl | hprest
      · rw [hDfold x (hD1verts ▸ Finset.mem_union_right _ hx), hql_cost x hx,
          holdD q_last hql_D₀]
        exact add_le_add (D₀.pathCost_le_cost hql_D₀) (p.2.pathCost_le_cost hx)
      · exact hDfrest p hprest x hx

end NeighborsPathAndAttachment

end Papers.arxiv_2504_17887
