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

public import Papers.arxiv_2504_17887.PartialDT

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Balanced 2-Boundary Tree Cluster Decomposition

This module builds a balanced 2-boundary cluster decomposition (`Rake`/`Compress` top-tree) of any
finite tree `T[S]` with logarithmic height `≤ 8 * Nat.log 2 |S| + 9` and linear node count
`≤ 4 * |S|`. It serves as the structural backbone for our self-contained QPTAS (`Theorem QPTAS`,
`main.tex:300-302`) in `QPTAS.lean`.

## Main definitions

- `Papers.arxiv_2504_17887.IsCluster1`, `IsCluster2`: 1-boundary (possibly disconnected union of
  components of `S \ {a}`) and 2-boundary (connected subtree with boundary `{a, b}`) clusters.
- `Papers.arxiv_2504_17887.Cluster1`, `Cluster2`, `RootCluster`: inductive 2-boundary cluster
  decomposition trees with `verts`, `height`, `nodeCount`, and `Valid`.

## Main results

- `Papers.arxiv_2504_17887.exists_balanced_rootCluster`: every finite subtree `T[S]` admits a
  valid `RootCluster` decomposition of height `≤ 8 * Nat.log 2 S.card + 9` and size `≤ 4 * S.card`.

All proofs rely strictly on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_17887

open SimpleGraph

section ClusterPredicates

variable {V : Type*}

/-- A 1-boundary cluster `C` of `T[S]` with boundary vertex `a ∈ S \ C`: a nonempty union of
connected components of `T[S \ {a}]`. Every edge between `C` and `S \ C` goes strictly to `a`. -/
def IsCluster1 [DecidableEq V] (T : SimpleGraph V) (S : Finset V) (a : V) (C : Finset V) : Prop :=
  a ∈ S ∧ C.Nonempty ∧ C ⊆ S.erase a ∧ ∀ x ∈ C, compOf T (S.erase a) x ⊆ C

theorem isCluster1_iff [DecidableEq V] {T : SimpleGraph V} {S : Finset V} {a : V} {C : Finset V} :
    IsCluster1 T S a C ↔
      a ∈ S ∧ C.Nonempty ∧ C ⊆ S.erase a ∧ ∀ x ∈ C, compOf T (S.erase a) x ⊆ C := by
  rfl

/-- A 2-boundary cluster `C` of `T[S]` with distinct boundary vertices `a, b ∈ S \ C`: a connected
subtree of `S \ {a, b}` adjacent to both `a` and `b` whose only neighbors in `S \ C` are `a` and
`b`. -/
def IsCluster2 [DecidableEq V] (T : SimpleGraph V) (S : Finset V) (a b : V) (C : Finset V) :
    Prop :=
  a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ IsSubtreeSet T C ∧ C ⊆ (S.erase a).erase b ∧
  (∃ u ∈ C, T.Adj a u) ∧ (∃ v ∈ C, T.Adj b v) ∧
  ∀ u ∈ C, ∀ v ∈ S, T.Adj u v → v ∈ C ∨ v = a ∨ v = b

theorem isCluster2_iff [DecidableEq V] {T : SimpleGraph V} {S : Finset V} {a b : V}
    {C : Finset V} :
    IsCluster2 T S a b C ↔
      a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ IsSubtreeSet T C ∧ C ⊆ (S.erase a).erase b ∧
      (∃ u ∈ C, T.Adj a u) ∧ (∃ v ∈ C, T.Adj b v) ∧
      ∀ u ∈ C, ∀ v ∈ S, T.Adj u v → v ∈ C ∨ v = a ∨ v = b := by
  rfl

/-- Every edge leaving a 1-boundary cluster `(C, a)` inside `S` hits `a`. -/
theorem IsCluster1.adj_boundary [DecidableEq V] {T : SimpleGraph V} {S : Finset V} {a : V}
    {C : Finset V} (hC : IsCluster1 T S a C) {u v : V} (hu : u ∈ C) (hv : v ∈ S)
    (hadj : T.Adj u v) : v ∈ C ∨ v = a := by
  by_cases hva : v = a
  · exact Or.inr hva
  · left
    have huE : u ∈ S.erase a := hC.2.2.1 hu
    have hvE : v ∈ S.erase a := Finset.mem_erase.mpr ⟨hva, hv⟩
    have hreach : v ∈ compOf T (S.erase a) u :=
      mem_compOf_iff.mpr ⟨huE, hvE, SimpleGraph.Adj.reachable hadj⟩
    exact hC.2.2.2 u hu hreach

/-- A connected 1-boundary cluster `(C, a)` is a connected component of `S.erase a`. -/
theorem IsCluster1.mem_compSets_of_isSubtreeSet [DecidableEq V] {T : SimpleGraph V} {S : Finset V}
    {a : V} {C : Finset V} (hC : IsCluster1 T S a C) (hconn : IsSubtreeSet T C) :
    C ∈ compSets T (S.erase a) := by
  obtain ⟨u, hu⟩ := hC.2.1
  obtain ⟨K, ⟨hKm, hCK⟩, _⟩ := existsUnique_compSets_superset hconn hC.2.2.1
  have hKC : K ⊆ C := by
    rw [← compOf_eq_of_mem_compSets hKm (hCK hu)]
    exact hC.2.2.2 u hu
  exact (Finset.Subset.antisymm hCK hKC) ▸ hKm

/-- In a 2-boundary cluster `(C, a, b)`, the unique neighbors `u_a, u_b ∈ C` of `a` and `b` are
unique, and `openPath T hT a b = treePathVerts T hT u_a u_b ⊆ C`. -/
theorem IsCluster2.openPath_eq [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} {a b : V} {C : Finset V} (hC : IsCluster2 T S a b C) :
    ∃ (u_a u_b : V),
      (u_a ∈ C ∧ T.Adj a u_a ∧ ∀ w ∈ C, T.Adj a w → w = u_a) ∧
      (u_b ∈ C ∧ T.Adj b u_b ∧ ∀ w ∈ C, T.Adj b w → w = u_b) ∧
      openPath T hT a b = treePathVerts T hT u_a u_b ∧
      treePathVerts T hT u_a u_b ⊆ C := by
  obtain ⟨haS, hbS, hab, hCtree, hCsub, ⟨u_a, huaC, hadj_a⟩, ⟨u_b, hubC, hadj_b⟩, _⟩ := hC
  have hanot : a ∉ C := fun h ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hCsub h))).1 rfl
  have hbnot : b ∉ C := fun h ↦ (Finset.mem_erase.mp (hCsub h)).1 rfl
  have huniq : ∀ {x u : V}, x ∉ C → u ∈ C → T.Adj x u → ∀ w ∈ C, T.Adj x w → w = u := by
    intro x u hxnot huC hadj_u w hwC hadj_w
    by_contra hne
    have hP_sub : treePathVerts T hT u w ⊆ C :=
      treePathVerts_subset_of_isSubtreeSet hT hCtree huC hwC
    have hxnotP : x ∉ treePathVerts T hT u w := fun h ↦ hxnot (hP_sub h)
    let hw : T.Walk u w := Walk.cons hadj_u.symm (Walk.cons hadj_w Walk.nil)
    have hpath : hw.IsPath := by
      rw [Walk.isPath_def]
      simp only [hw, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      exact ⟨⟨hadj_u.ne.symm, fun h ↦ hne h.symm⟩, hadj_w.ne, not_false⟩
    have hup := hT.uniquePath_eq_of_isPath hpath
    exact hxnotP ((mem_treePathVerts_iff hT).mpr (by rw [← hup]; simp [hw]))
  have hP_sub : treePathVerts T hT u_a u_b ⊆ C :=
    treePathVerts_subset_of_isSubtreeSet hT hCtree huaC hubC
  -- Build the unique path `a - u_a ~ u_b - b` in `T`.
  let p := hT.uniquePath u_a u_b
  let w : T.Walk a b := Walk.cons hadj_a (p.concat hadj_b.symm)
  have hw_path : w.IsPath := by
    rw [Walk.isPath_def]
    change (a :: (p.concat hadj_b.symm).support).Nodup
    rw [Walk.support_concat, List.nodup_cons, List.nodup_append]
    refine ⟨?_, (hT.uniquePath_isPath u_a u_b).support_nodup, List.nodup_singleton b, ?_⟩
    · intro ha_mem
      rcases List.mem_append.mp ha_mem with ha_p | ha_b
      · exact hanot (hP_sub ((mem_treePathVerts_iff hT).mpr ha_p))
      · exact hab (List.mem_singleton.mp ha_b)
    · intro x hx y hy heq
      rw [List.mem_singleton.mp hy] at heq
      subst heq
      exact hbnot (hP_sub ((mem_treePathVerts_iff hT).mpr hx))
  have hup := hT.uniquePath_eq_of_isPath hw_path
  refine ⟨u_a, u_b, ⟨huaC, hadj_a, huniq hanot huaC hadj_a⟩,
    ⟨hubC, hadj_b, huniq hbnot hubC hadj_b⟩, ?_, hP_sub⟩
  ext x
  rw [mem_openPath_iff hT, ← hup, mem_treePathVerts_iff hT]
  change (x ∈ a :: (p.concat hadj_b.symm).support ∧ x ≠ a ∧ x ≠ b) ↔ x ∈ p.support
  rw [Walk.support_concat, List.mem_cons, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨rfl | hxp | rfl, hxa, hxb⟩
    · exact absurd rfl hxa
    · exact hxp
    · exact absurd rfl hxb
  · intro hxp
    have hxC : x ∈ C := hP_sub ((mem_treePathVerts_iff hT).mpr hxp)
    exact ⟨Or.inr (Or.inl hxp), fun h ↦ hanot (h ▸ hxC), fun h ↦ hbnot (h ▸ hxC)⟩

/-- Splitting a connected 1-boundary cluster `(C, a)` at an internal vertex `b ∈ C`:
if `T.Adj a b`, then `C.erase b` is a 1-boundary cluster with boundary `b` (if nonempty);
otherwise `K_a = compOf T (C.erase b) u_a` is a 2-boundary cluster `(K_a, a, b)` and
`(C.erase b) \ K_a` is a 1-boundary cluster with boundary `b` (if nonempty). -/
theorem IsCluster1.split_at [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) {a b : V} {C : Finset V}
    (hC : IsCluster1 T S a C) (hconn : IsSubtreeSet T C) (hbC : b ∈ C) :
    let hCcomp := hC.mem_compSets_of_isSubtreeSet hconn
    let u_a := (existsUnique_adj_of_mem_compSets_erase hT hS (isCluster1_iff.mp hC).1 hCcomp).choose
    (T.Adj a b →
      (C.erase b).Nonempty → IsCluster1 T S b (C.erase b)) ∧
    (¬ T.Adj a b →
      let K_a := compOf T (C.erase b) u_a
      let C_rest := (C.erase b) \ K_a
      IsCluster2 T S a b K_a ∧
      K_a ∈ compSets T (C.erase b) ∧
      (C_rest.Nonempty → IsCluster1 T S b C_rest) ∧
      (∀ K ∈ compSets T (S.erase b), K ⊆ C_rest → K ∈ compSets T (C.erase b))) := by
  have hCcomp := hC.mem_compSets_of_isSubtreeSet hconn
  have hspec := (existsUnique_adj_of_mem_compSets_erase hT hS hC.1 hCcomp).choose_spec
  set u_a := (existsUnique_adj_of_mem_compSets_erase hT hS hC.1 hCcomp).choose
  have huaC : u_a ∈ C := hspec.1.1
  have hadj_a : T.Adj a u_a := hspec.1.2
  have huniq_a : ∀ w, w ∈ C ∧ T.Adj a w → w = u_a := hspec.2
  have hbS : b ∈ S := Finset.erase_subset a S (hC.2.2.1 hbC)
  have hba : b ≠ a := (Finset.mem_erase.mp (hC.2.2.1 hbC)).1
  -- Helper: any component `K` of `C.erase b` NOT containing `u_a` is a component of `S.erase b`.
  have hcomp_not_ua : ∀ K ∈ compSets T (C.erase b), u_a ∉ K →
      K ∈ compSets T (S.erase b) := by
    intro K hK hnotua
    have hKtree := isSubtreeSet_of_mem_compSets hK
    have hKsubE : K ⊆ S.erase b := fun x hx ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (subset_of_mem_compSets hK hx)).1,
        Finset.erase_subset a S (hC.2.2.1 (Finset.mem_of_mem_erase (subset_of_mem_compSets hK hx)))⟩
    obtain ⟨M, ⟨hMm, hKM⟩, _⟩ := existsUnique_compSets_superset hKtree hKsubE
    -- Show `M ⊆ C.erase b`: if some `y ∈ M \ C`, look at the path from `u ∈ K` to `y` in `M`.
    have hMsub : M ⊆ C.erase b := by
      intro y hyM
      have hyE := subset_of_mem_compSets hMm hyM
      refine Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyE).1, ?_⟩
      by_contra hynotC
      obtain ⟨u, huK⟩ := hKtree.nonempty
      -- Walk from `u ∈ K` to `y ∉ C` inside `M ⊆ S.erase b` must leave `C` via an edge to `a`!
      obtain ⟨_, _, ⟨w⟩⟩ := mem_compOf_iff.mp (compOf_eq_of_mem_compSets hMm (hKM huK) ▸ hyM)
      -- Find first vertex outside `C` along `w`.
      have hhit_a : ∃ z ∈ C, z ∈ M ∧ T.Adj z a := by
        have haux : ∀ {p q : (S.erase b : Finset V)}
          (w' : (T.induce ((S.erase b : Finset V) : Set V)).Walk p q),
            p.1 ∈ M → p.1 ∈ C → q.1 ∉ C → ∃ z ∈ C, z ∈ M ∧ T.Adj z a := by
          intro p q w'
          induction w' with
          | nil => intro _ hp hq; exact absurd hp hq
          | @cons x y z hxy rest ih =>
            intro hxM hxC hznotC
            have hyM' : y.1 ∈ M := by
              rw [← compOf_eq_of_mem_compSets hMm hxM]
              exact mem_compOf_iff.mpr ⟨x.2, y.2, SimpleGraph.Adj.reachable hxy⟩
            by_cases hyC : y.1 ∈ C
            · exact ih hyM' hyC hznotC
            · rcases hC.adj_boundary hxC (Finset.mem_of_mem_erase y.2) hxy with h1 | rfl
              · exact absurd h1 hyC
              · exact ⟨x.1, hxC, hxM, hxy⟩
        exact haux w (hKM huK) (Finset.mem_of_mem_erase (subset_of_mem_compSets hK huK)) hynotC
      obtain ⟨z, hzC, hzM, hadj_za⟩ := hhit_a
      have hzeq : z = u_a := huniq_a z ⟨hzC, hadj_za.symm⟩
      subst hzeq
      -- Now `u_a ∈ M`, and `u ∈ K ⊆ M`; path `P(u, u_a)` lies in `M ⊆ S.erase b` AND in `C`!
      have hP_M : treePathVerts T hT u u_a ⊆ M :=
        treePathVerts_subset_of_isSubtreeSet hT (isSubtreeSet_of_mem_compSets hMm) (hKM huK) hzM
      have hP_C : treePathVerts T hT u u_a ⊆ C :=
        treePathVerts_subset_of_isSubtreeSet hT hconn
          (Finset.mem_of_mem_erase (subset_of_mem_compSets hK huK)) huaC
      have hbnotP : b ∉ treePathVerts T hT u u_a := fun hbP ↦
        (Finset.mem_erase.mp (subset_of_mem_compSets hMm (hP_M hbP))).1 rfl
      have huaE : u_a ∈ C.erase b :=
        Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp (subset_of_mem_compSets hMm hzM)).1 h,
          huaC⟩
      have hua_in_K : u_a ∈ compOf T (C.erase b) u :=
        (mem_compOf_erase_iff_not_mem_path hT hconn (subset_of_mem_compSets hK huK) huaE).mpr hbnotP
      rw [compOf_eq_of_mem_compSets hK huK] at hua_in_K
      exact hnotua hua_in_K
    obtain ⟨u, huK⟩ := hKtree.nonempty
    obtain ⟨K', ⟨hK'm, hMK'⟩, _⟩ :=
      existsUnique_compSets_superset (isSubtreeSet_of_mem_compSets hMm) hMsub
    have hK'eq : K' = K :=
      (compOf_eq_of_mem_compSets hK'm (hMK' (hKM huK))).symm.trans
        (compOf_eq_of_mem_compSets hK huK)
    have hMeq : M = K := Finset.Subset.antisymm (hK'eq ▸ hMK') hKM
    exact hMeq ▸ hMm
  constructor
  · intro hadj_ab hne
    have hbu : b = u_a := huniq_a b ⟨hbC, hadj_ab⟩
    refine isCluster1_iff.mpr ⟨hbS, hne, fun x hx ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
        Finset.erase_subset a S (hC.2.2.1 (Finset.mem_of_mem_erase hx))⟩, ?_⟩
    intro x hx
    have hK : compOf T (C.erase b) x ∈ compSets T (C.erase b) := mem_compSets_iff.mpr ⟨x, hx, rfl⟩
    have hnot : u_a ∉ compOf T (C.erase b) x := fun h ↦
      (Finset.mem_erase.mp (compOf_subset x h)).1 hbu.symm
    have hKS := hcomp_not_ua _ hK hnot
    rw [compOf_eq_of_mem_compSets hKS (mem_compOf_self hx)]
    exact compOf_subset x
  · intro hnotadj
    have hua_ne_b : u_a ≠ b := fun h ↦ hnotadj (h ▸ hadj_a)
    have huaE : u_a ∈ C.erase b := Finset.mem_erase.mpr ⟨hua_ne_b, huaC⟩
    set K_a := compOf T (C.erase b) u_a
    set C_rest := (C.erase b) \ K_a
    have hKa_comp : K_a ∈ compSets T (C.erase b) := mem_compSets_iff.mpr ⟨u_a, huaE, rfl⟩
    have hKa_tree : IsSubtreeSet T K_a := isSubtreeSet_compOf huaE
    obtain ⟨v_b, ⟨hvb_Ka, hadj_b⟩, _⟩ :=
      existsUnique_adj_of_mem_compSets_erase hT hconn hbC hKa_comp
    have hKa_c2 : IsCluster2 T S a b K_a := by
      refine isCluster2_iff.mpr ⟨hC.1, hbS, hba.symm, hKa_tree, ?_,
        ⟨u_a, mem_compOf_self huaE, hadj_a⟩, ⟨v_b, hvb_Ka, hadj_b⟩, ?_⟩
      · intro x hx
        have hxE := compOf_subset u_a hx
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxE).1,
          hC.2.2.1 (Finset.mem_of_mem_erase hxE)⟩
      · intro u hu v hvS hadj_uv
        have huC := Finset.mem_of_mem_erase (compOf_subset u_a hu)
        rcases hC.adj_boundary huC hvS hadj_uv with hvC | rfl
        · by_cases hvb : v = b
          · exact Or.inr (Or.inr hvb)
          · left
            have hvE : v ∈ C.erase b := Finset.mem_erase.mpr ⟨hvb, hvC⟩
            have hreach : v ∈ compOf T (C.erase b) u :=
              mem_compOf_iff.mpr ⟨compOf_subset u_a hu, hvE, SimpleGraph.Adj.reachable hadj_uv⟩
            rwa [compOf_eq_of_mem_compSets hKa_comp hu] at hreach
        · exact Or.inr (Or.inl rfl)
    refine ⟨hKa_c2, hKa_comp, ?_, ?_⟩
    · intro hne
      refine isCluster1_iff.mpr ⟨hbS, hne, fun x hx ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).1,
          Finset.erase_subset a S
            (hC.2.2.1 (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hx).1))⟩, ?_⟩
      intro x hx
      have hxE := (Finset.mem_sdiff.mp hx).1
      have hxnot := (Finset.mem_sdiff.mp hx).2
      have hK : compOf T (C.erase b) x ∈ compSets T (C.erase b) :=
        mem_compSets_iff.mpr ⟨x, hxE, rfl⟩
      have hnotua : u_a ∉ compOf T (C.erase b) x := fun h ↦ by
        have hEq : compOf T (C.erase b) x = K_a := (compOf_eq_of_mem h).symm
        exact hxnot (hEq ▸ mem_compOf_self hxE)
      have hKS := hcomp_not_ua _ hK hnotua
      rw [compOf_eq_of_mem_compSets hKS (mem_compOf_self hxE)]
      intro y hy
      refine Finset.mem_sdiff.mpr ⟨compOf_subset x hy, fun hyKa ↦ ?_⟩
      have hEq : compOf T (C.erase b) x = K_a :=
        (compOf_eq_of_mem hy).symm.trans (compOf_eq_of_mem hyKa)
      exact hxnot (hEq ▸ mem_compOf_self hxE)
    · intro K hK hKsub
      obtain ⟨x, hxK⟩ := (isSubtreeSet_of_mem_compSets hK).nonempty
      have hxE := (Finset.mem_sdiff.mp (hKsub hxK)).1
      have hxnot := (Finset.mem_sdiff.mp (hKsub hxK)).2
      have hKc : compOf T (C.erase b) x ∈ compSets T (C.erase b) :=
        mem_compSets_iff.mpr ⟨x, hxE, rfl⟩
      have hnotua : u_a ∉ compOf T (C.erase b) x := fun h ↦ by
        have hEq : compOf T (C.erase b) x = K_a := (compOf_eq_of_mem h).symm
        exact hxnot (hEq ▸ mem_compOf_self hxE)
      have hKS := hcomp_not_ua _ hKc hnotua
      have hEq : K = compOf T (C.erase b) x :=
        (compOf_eq_of_mem_compSets hK hxK).symm.trans
          (compOf_eq_of_mem_compSets hKS (mem_compOf_self hxE))
      exact hEq ▸ hKc

/-- Splitting a 2-boundary cluster `(C, a, b)` at `m ∈ openPath T hT a b`:
produces optional 2-boundary clusters `K_a` on `(a, m)` and `K_b` on `(m, b)` plus optional
1-boundary side cluster `C_side` with boundary `m`, all pairwise disjoint and partitioning
`C.erase m`. Moreover, choosing `m` to be the projection of a centroid of `C` onto
`openPath T hT a b` ensures `2 * K_a.card ≤ C.card` and `2 * K_b.card ≤ C.card`! -/
theorem IsCluster2.exists_balanced_split [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} {a b : V} {C : Finset V}
    (hC : IsCluster2 T S a b C) :
    ∃ (m : V) (optA optB optSide : Finset V),
      m ∈ C ∧
      Disjoint optA optB ∧ Disjoint optA optSide ∧ Disjoint optB optSide ∧
      C.erase m = optA ∪ optB ∪ optSide ∧
      2 * optA.card ≤ C.card ∧
      2 * optB.card ≤ C.card ∧
      (optA = ∅ → T.Adj a m) ∧
      (optB = ∅ → T.Adj m b) ∧
      (optA.Nonempty → IsCluster2 T S a m optA) ∧
      (optB.Nonempty → IsCluster2 T S m b optB) ∧
      (optSide.Nonempty → IsCluster1 T S m optSide) := by
  obtain ⟨u_a, u_b, ⟨huaC, hadj_a, huniq_a⟩, ⟨hubC, hadj_b, huniq_b⟩, hopen_eq, hP_sub⟩ :=
    hC.openPath_eq hT
  obtain ⟨haS, hbS, hab, hCtree, hCsub, _, _, hbdry⟩ := hC
  obtain ⟨c₀, hc₀C, hc₀_cent⟩ := exists_tree_centroid hT hCtree
  -- Find the projection `m` of centroid `c₀` onto `P = treePathVerts T hT u_a u_b`:
  -- pick `m ∈ P` minimizing `T.dist c₀ m`!
  have hPne : (treePathVerts T hT u_a u_b).Nonempty := ⟨u_a, left_mem_treePathVerts hT u_a u_b⟩
  obtain ⟨m, hmP, hm_min⟩ := Finset.exists_min_image (treePathVerts T hT u_a u_b) (T.dist c₀) hPne
  have hmC : m ∈ C := hP_sub hmP
  have hmS : m ∈ S :=
    Finset.erase_subset a S (Finset.erase_subset b (S.erase a) (hCsub hmC))
  have hma : m ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hCsub hmC))).1
  have hmb : m ≠ b := (Finset.mem_erase.mp (hCsub hmC)).1
  -- Key projection property: `m ∈ treePathVerts T hT c₀ u_a` AND `m ∈ treePathVerts T hT c₀ u_b`!
  have hm_proj : ∀ y ∈ treePathVerts T hT u_a u_b, m ∈ treePathVerts T hT c₀ y := by
    intro y hyP
    by_contra hmnot
    -- Walk along `hT.uniquePath c₀ y`; let `z` be the FIRST vertex on this path lying in `P`!
    -- Even simpler: let `z ∈ treePathVerts T hT c₀ y ∩ treePathVerts T hT u_a u_b` minimize `T.dist
    -- c₀ z`.
    have hinter_ne : (treePathVerts T hT c₀ y ∩ treePathVerts T hT u_a u_b).Nonempty :=
      ⟨y, Finset.mem_inter.mpr ⟨right_mem_treePathVerts hT c₀ y, hyP⟩⟩
    obtain ⟨z, hzI, _⟩ :=
      Finset.exists_min_image (treePathVerts T hT c₀ y ∩ treePathVerts T hT u_a u_b)
        (T.dist c₀) hinter_ne
    have hz_cy := (Finset.mem_inter.mp hzI).1
    have hz_P := (Finset.mem_inter.mp hzI).2
    have hzm : z ≠ m := fun h ↦ hmnot (h ▸ hz_cy)
    -- Since `z ∈ P` and `m ∈ P`, `treePathVerts T hT z m ⊆ P`.
    -- Compare `treePathVerts T hT c₀ m ⊆ treePathVerts T hT c₀ z ∪ treePathVerts T hT z m`:
    -- Wait: `T.dist c₀ m ≤ T.dist c₀ z` by minimality of `m`, AND `z ∈ treePathVerts T hT c₀ m`?
    -- Actually, look at the unique vertex `w` on all three paths `P(c₀, m)`, `P(c₀, y)`, `P(m, y)`!
    -- Since `treePathVerts T hT m y ⊆ P`, EVERY vertex in `P(c₀, y) ∩ P(m, y)` lies in `P`!
    have hPmy_sub : treePathVerts T hT m y ⊆ treePathVerts T hT u_a u_b := by
      have h1 := treePathVerts_eq_union_of_mem hT hmP
      have h2 := treePathVerts_eq_union_of_mem hT hyP
      intro w hw
      have hsub := treePathVerts_subset_union hT m u_a y hw
      rw [treePathVerts_symm hT m u_a] at hsub
      rcases Finset.mem_union.mp hsub with h1' | h2'
      · rw [h1]; exact Finset.mem_union_left _ h1'
      · rw [h2]; exact Finset.mem_union_left _ h2'
    -- Take `w ∈ treePathVerts T hT c₀ m ∩ treePathVerts T hT c₀ y` maximizing `T.dist c₀ w` (the
    -- LCA)!
    -- Actually, we can just take `w ∈ treePathVerts T hT c₀ m ∩ treePathVerts T hT m y`:
    -- Wait: by `treePathVerts_subset_union hT c₀ m y` and
    -- `hT.dist_add_dist_eq_of_mem_uniquePath_support`:
    -- If `m ∉ P(c₀, y)`, then `P(c₀, m)` and `P(c₀, y)` diverge at some `w ∈ P(c₀, m) ∩ P(c₀, y) ∩
    -- P(m, y)`!
    -- Proof: let `w ∈ P(c₀, m) ∩ P(c₀, y)` maximize `T.dist c₀ w`. Then `w ∈ P(m, y) ⊆ P` and `w ≠
    -- m`!
    have hcm_cy_ne : (treePathVerts T hT c₀ m ∩ treePathVerts T hT c₀ y).Nonempty :=
      ⟨c₀, Finset.mem_inter.mpr ⟨left_mem_treePathVerts hT c₀ m, left_mem_treePathVerts hT c₀ y⟩⟩
    obtain ⟨w, hwI, hw_max⟩ :=
      Finset.exists_max_image (treePathVerts T hT c₀ m ∩ treePathVerts T hT c₀ y)
        (T.dist c₀) hcm_cy_ne
    have hw_cm := (Finset.mem_inter.mp hwI).1
    have hw_cy := (Finset.mem_inter.mp hwI).2
    have hwm : w ≠ m := fun h ↦ hmnot (h ▸ hw_cy)
    -- Show `w ∈ P(m, y)` by noting `P(w, m)` and `P(w, y)` only meet at `w`!
    have hw_my : w ∈ treePathVerts T hT m y := by
      have hdisj : treePathVerts T hT w m ∩ treePathVerts T hT w y = {w} := by
        ext q
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hqm, hqy⟩
          have hq_cm : q ∈ treePathVerts T hT c₀ m := by
            rw [treePathVerts_eq_union_of_mem hT hw_cm]; exact Finset.mem_union_right _ hqm
          have hq_cy : q ∈ treePathVerts T hT c₀ y := by
            rw [treePathVerts_eq_union_of_mem hT hw_cy]; exact Finset.mem_union_right _ hqy
          have hq_le := hw_max q (Finset.mem_inter.mpr ⟨hq_cm, hq_cy⟩)
          have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support
            ((mem_treePathVerts_iff hT).mp hw_cm)
          -- `w ∈ P(c₀, q)` because `q ∈ P(w, m)` and `P(c₀, m) = P(c₀, w) ∪ P(w, m)`.
          have hw_cq : w ∈ treePathVerts T hT c₀ q := by
            have h1 := treePathVerts_eq_union_of_mem hT hw_cm
            have h2 := treePathVerts_eq_union_of_mem hT hq_cm
            by_contra hwnot
            have hq_cw : q ∈ treePathVerts T hT c₀ w := by
              have := treePathVerts_subset_union hT c₀ q m ((mem_treePathVerts_iff hT).mpr
                ((mem_treePathVerts_iff hT).mp hw_cm))
              rcases Finset.mem_union.mp this with h' | h'
              · exact absurd h' hwnot
              · -- `w ∈ P(q, m)`, so `q ∈ P(c₀, w)`!
                have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support
                  ((mem_treePathVerts_iff hT).mp hq_cm)
                have h4 := hT.dist_add_dist_eq_of_mem_uniquePath_support
                  ((mem_treePathVerts_iff hT).mp hqm)
                have h5 := hT.dist_add_dist_eq_of_mem_uniquePath_support
                  ((mem_treePathVerts_iff hT).mp h')
                have hzero : T.dist w q = 0 := by omega
                have hqw : w = q :=
                  (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hzero).resolve_right
                    (not_not.mpr (hT.connected.preconnected w q))
                exact False.elim (hwnot (hqw ▸ right_mem_treePathVerts hT c₀ q))
            have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support
              ((mem_treePathVerts_iff hT).mp hq_cm)
            have h4 := hT.dist_add_dist_eq_of_mem_uniquePath_support
              ((mem_treePathVerts_iff hT).mp hqm)
            have h5 := hT.dist_add_dist_eq_of_mem_uniquePath_support
              ((mem_treePathVerts_iff hT).mp hq_cw)
            have hzero : T.dist q w = 0 := by omega
            have hqw : q = w :=
              (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hzero).resolve_right
                (not_not.mpr (hT.connected.preconnected q w))
            exact hwnot (hqw ▸ right_mem_treePathVerts hT c₀ q)
          have h6 := hT.dist_add_dist_eq_of_mem_uniquePath_support
            ((mem_treePathVerts_iff hT).mp hw_cq)
          have hzero : T.dist w q = 0 := by omega
          exact ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hzero).resolve_right
            (not_not.mpr (hT.connected.preconnected w q))).symm
        · rintro rfl
          exact ⟨left_mem_treePathVerts hT _ m, left_mem_treePathVerts hT _ y⟩
      -- Concatenate `hT.uniquePath m w` and `hT.uniquePath w y` — they meet only at `w`, so it's a
      -- path!
      let p1 := hT.uniquePath m w
      let p2 := hT.uniquePath w y
      have hp12 : (p1.append p2).IsPath := by
        rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
        refine ⟨(hT.uniquePath_isPath m w).support_nodup,
          (hT.uniquePath_isPath w y).support_nodup.tail, ?_⟩
        intro q₁ hq₁ q₂ hq₂ heq
        subst heq
        have hq₁_wm : q₁ ∈ treePathVerts T hT w m := by
          rw [treePathVerts_symm hT]; exact (mem_treePathVerts_iff hT).mpr hq₁
        have hq₁_wy : q₁ ∈ treePathVerts T hT w y :=
          (mem_treePathVerts_iff hT).mpr (List.mem_of_mem_tail hq₂)
        have hq₁_eq : q₁ = w := Finset.mem_singleton.mp
          (hdisj ▸ Finset.mem_inter.mpr ⟨hq₁_wm, hq₁_wy⟩)
        rw [hq₁_eq] at hq₂
        have hnd := (hT.uniquePath_isPath w y).support_nodup
        cases hp2 : p2 with
        | nil => rw [hp2] at hq₂; simp at hq₂
        | cons hadj rest =>
          have hnd' : (Walk.cons hadj rest).support.Nodup := hp2 ▸ hnd
          rw [Walk.support_cons, List.nodup_cons] at hnd'
          rw [hp2, Walk.support_cons, List.tail_cons] at hq₂
          exact hnd'.1 hq₂
      have hup := hT.uniquePath_eq_of_isPath hp12
      rw [mem_treePathVerts_iff hT, ← hup, Walk.support_append]
      exact List.mem_append_left _ p1.end_mem_support
    have hwP : w ∈ treePathVerts T hT u_a u_b := hPmy_sub hw_my
    have hdist_add := hT.dist_add_dist_eq_of_mem_uniquePath_support
      ((mem_treePathVerts_iff hT).mp hw_cm)
    have hdist_pos : 0 < T.dist w m := by
      by_contra h0
      have hzero : T.dist w m = 0 := by omega
      exact hwm ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hzero).resolve_right
        (not_not.mpr (hT.connected.preconnected w m)))
    have hle := hm_min w hwP
    omega
  -- Now define `optA`, `optB`, `optSide`!
  let optA : Finset V := if m = u_a then ∅ else compOf T (C.erase m) u_a
  let optB : Finset V := if m = u_b then ∅ else compOf T (C.erase m) u_b
  let optSide : Finset V := (C.erase m) \ (optA ∪ optB)
  have hoptA_sub : optA ⊆ C.erase m := by
    dsimp only [optA]; split_ifs with h
    · exact Finset.empty_subset _
    · exact compOf_subset u_a
  have hoptB_sub : optB ⊆ C.erase m := by
    dsimp only [optB]; split_ifs with h
    · exact Finset.empty_subset _
    · exact compOf_subset u_b
  have hdisj_AB : Disjoint optA optB := by
    dsimp only [optA, optB]
    by_cases ha_eq : m = u_a <;> by_cases hb_eq : m = u_b
    · simp [ha_eq]
    · simp [ha_eq]
    · simp [hb_eq]
    · simp only [ha_eq, hb_eq, ↓reduceIte]
      have huaE : u_a ∈ C.erase m := Finset.mem_erase.mpr ⟨Ne.symm ha_eq, huaC⟩
      have hubE : u_b ∈ C.erase m := Finset.mem_erase.mpr ⟨Ne.symm hb_eq, hubC⟩
      have hne : compOf T (C.erase m) u_a ≠ compOf T (C.erase m) u_b := by
        intro heq
        have hub_in : u_b ∈ compOf T (C.erase m) u_a := heq ▸ mem_compOf_self hubE
        exact (mem_compOf_erase_iff_not_mem_path hT hCtree huaE hubE).mp hub_in hmP
      exact disjoint_of_mem_compSets (mem_compSets_iff.mpr ⟨u_a, huaE, rfl⟩)
        (mem_compSets_iff.mpr ⟨u_b, hubE, rfl⟩) hne
  -- Both `optA` and `optB` have size `≤ C.card / 2`!
  have hcent_bound : ∀ {K : Finset V}, K ⊆ C.erase m → IsSubtreeSet T K →
      (∀ y ∈ K, m ∈ treePathVerts T hT c₀ y) → 2 * K.card ≤ C.card := by
    intro K hKsub hKtree hm_sep
    have hc₀notK : c₀ ∉ K := fun hc₀K ↦ by
      have hm_in := hm_sep c₀ hc₀K
      rw [treePathVerts_self hT] at hm_in
      have hmc : m = c₀ := Finset.mem_singleton.mp hm_in
      rw [← hmc] at hc₀K
      exact (Finset.mem_erase.mp (hKsub hc₀K)).1 rfl
    have hKsub_c0 : K ⊆ C.erase c₀ := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hc₀notK (h ▸ hx), Finset.mem_of_mem_erase (hKsub hx)⟩
    obtain ⟨M, ⟨hMm, hKM⟩, _⟩ := existsUnique_compSets_superset hKtree hKsub_c0
    exact le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hKM)) (hc₀_cent M hMm)
  have hcardA : 2 * optA.card ≤ C.card := by
    dsimp only [optA]
    split_ifs with h
    · simp
    · have huaE : u_a ∈ C.erase m := Finset.mem_erase.mpr ⟨Ne.symm h, huaC⟩
      apply hcent_bound (compOf_subset u_a) (isSubtreeSet_compOf huaE)
      intro y hy
      have hyE := compOf_subset u_a hy
      have hmnot_uy : m ∉ treePathVerts T hT u_a y :=
        (mem_compOf_erase_iff_not_mem_path hT hCtree huaE hyE).mp hy
      have hm_c0ua : m ∈ treePathVerts T hT c₀ u_a :=
        hm_proj u_a (left_mem_treePathVerts hT u_a u_b)
      rcases Finset.mem_union.mp (treePathVerts_subset_union hT c₀ y u_a hm_c0ua) with h1 | h2
      · exact h1
      · rw [treePathVerts_symm hT] at h2; exact absurd h2 hmnot_uy
  have hcardB : 2 * optB.card ≤ C.card := by
    dsimp only [optB]
    split_ifs with h
    · simp
    · have hubE : u_b ∈ C.erase m := Finset.mem_erase.mpr ⟨Ne.symm h, hubC⟩
      apply hcent_bound (compOf_subset u_b) (isSubtreeSet_compOf hubE)
      intro y hy
      have hyE := compOf_subset u_b hy
      have hmnot_uy : m ∉ treePathVerts T hT u_b y :=
        (mem_compOf_erase_iff_not_mem_path hT hCtree hubE hyE).mp hy
      have hm_c0ub : m ∈ treePathVerts T hT c₀ u_b :=
        hm_proj u_b (right_mem_treePathVerts hT u_a u_b)
      rcases Finset.mem_union.mp (treePathVerts_subset_union hT c₀ y u_b hm_c0ub) with h1 | h2
      · exact h1
      · rw [treePathVerts_symm hT] at h2; exact absurd h2 hmnot_uy
  refine ⟨m, optA, optB, optSide, hmC, hdisj_AB,
    Finset.disjoint_sdiff.mono_left Finset.subset_union_left,
    Finset.disjoint_sdiff.mono_left Finset.subset_union_right, ?_, hcardA, hcardB, ?_, ?_, ?_, ?_,
      ?_⟩
  · exact (Finset.union_sdiff_of_subset (Finset.union_subset hoptA_sub hoptB_sub)).symm
  · intro hemp
    by_cases hma' : m = u_a
    · exact hma' ▸ hadj_a
    · exfalso
      have huaE : u_a ∈ C.erase m := Finset.mem_erase.mpr ⟨Ne.symm hma', huaC⟩
      have hin : u_a ∈ optA := by simp [optA, hma', mem_compOf_self huaE]
      rw [hemp] at hin; simp at hin
  · intro hemp
    by_cases hmb' : m = u_b
    · exact hmb' ▸ hadj_b.symm
    · exfalso
      have hubE : u_b ∈ C.erase m := Finset.mem_erase.mpr ⟨Ne.symm hmb', hubC⟩
      have hin : u_b ∈ optB := by simp [optB, hmb', mem_compOf_self hubE]
      rw [hemp] at hin; simp at hin
  · intro hne
    have hneq : m ≠ u_a := by rintro rfl; simp [optA] at hne
    have hEq : optA = compOf T (C.erase m) u_a := by simp [optA, hneq]
    rw [hEq]
    have huaE : u_a ∈ C.erase m := Finset.mem_erase.mpr ⟨Ne.symm hneq, huaC⟩
    have hKcomp : compOf T (C.erase m) u_a ∈ compSets T (C.erase m) :=
      mem_compSets_iff.mpr ⟨u_a, huaE, rfl⟩
    obtain ⟨v_m, ⟨hvm, hadj_m⟩, _⟩ :=
      existsUnique_adj_of_mem_compSets_erase hT hCtree hmC hKcomp
    refine isCluster2_iff.mpr ⟨haS, hmS, hma.symm, isSubtreeSet_compOf huaE, ?_,
      ⟨u_a, mem_compOf_self huaE, hadj_a⟩, ⟨v_m, hvm, hadj_m⟩, ?_⟩
    · intro x hx
      have hxE := compOf_subset u_a hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxE).1,
        Finset.mem_of_mem_erase (hCsub (Finset.mem_of_mem_erase hxE))⟩
    · intro u hu v hvS hadj_uv
      have huC := Finset.mem_of_mem_erase (compOf_subset u_a hu)
      rcases hbdry u huC v hvS hadj_uv with hvC | rfl | rfl
      · by_cases hvm' : v = m
        · exact Or.inr (Or.inr hvm')
        · left
          have hvE : v ∈ C.erase m := Finset.mem_erase.mpr ⟨hvm', hvC⟩
          have hr : v ∈ compOf T (C.erase m) u :=
            mem_compOf_iff.mpr ⟨compOf_subset u_a hu, hvE, SimpleGraph.Adj.reachable hadj_uv⟩
          rwa [compOf_eq_of_mem_compSets hKcomp hu] at hr
      · exact Or.inr (Or.inl rfl)
      · -- `v = b` is impossible since `u ∈ optA` and `u_b` is the unique neighbor of `b` in `C`!
        exfalso
        have hueq : u = u_b := huniq_b u huC hadj_uv.symm
        rw [hueq] at hu
        by_cases hmb' : m = u_b
        · exact (Finset.mem_erase.mp (compOf_subset u_a hu)).1 hmb'.symm
        · have hubE : u_b ∈ C.erase m := Finset.mem_erase.mpr ⟨Ne.symm hmb', hubC⟩
          have hdisj' := hdisj_AB
          simp only [optA, optB, hneq, hmb', ↓reduceIte] at hdisj'
          exact Finset.disjoint_left.mp hdisj' hu (mem_compOf_self hubE)
  · intro hne
    have hneq : m ≠ u_b := by rintro rfl; simp [optB] at hne
    have hEq : optB = compOf T (C.erase m) u_b := by simp [optB, hneq]
    rw [hEq]
    have hubE : u_b ∈ C.erase m := Finset.mem_erase.mpr ⟨Ne.symm hneq, hubC⟩
    have hKcomp : compOf T (C.erase m) u_b ∈ compSets T (C.erase m) :=
      mem_compSets_iff.mpr ⟨u_b, hubE, rfl⟩
    obtain ⟨v_m, ⟨hvm, hadj_m⟩, _⟩ :=
      existsUnique_adj_of_mem_compSets_erase hT hCtree hmC hKcomp
    refine isCluster2_iff.mpr ⟨hmS, hbS, hmb, isSubtreeSet_compOf hubE, ?_,
      ⟨v_m, hvm, hadj_m⟩, ⟨u_b, mem_compOf_self hubE, hadj_b⟩, ?_⟩
    · intro x hx
      have hxE := compOf_subset u_b hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hCsub (Finset.mem_of_mem_erase hxE))).1,
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxE).1,
          Finset.erase_subset a S (Finset.erase_subset b (S.erase a)
            (hCsub (Finset.mem_of_mem_erase hxE)))⟩⟩
    · intro u hu v hvS hadj_uv
      have huC := Finset.mem_of_mem_erase (compOf_subset u_b hu)
      rcases hbdry u huC v hvS hadj_uv with hvC | rfl | rfl
      · by_cases hvm' : v = m
        · exact Or.inr (Or.inl hvm')
        · left
          have hvE : v ∈ C.erase m := Finset.mem_erase.mpr ⟨hvm', hvC⟩
          have hr : v ∈ compOf T (C.erase m) u :=
            mem_compOf_iff.mpr ⟨compOf_subset u_b hu, hvE, SimpleGraph.Adj.reachable hadj_uv⟩
          rwa [compOf_eq_of_mem_compSets hKcomp hu] at hr
      · exfalso
        have hueq : u = u_a := huniq_a u huC hadj_uv.symm
        rw [hueq] at hu
        by_cases hma' : m = u_a
        · exact (Finset.mem_erase.mp (compOf_subset u_b hu)).1 hma'.symm
        · have huaE : u_a ∈ C.erase m := Finset.mem_erase.mpr ⟨Ne.symm hma', huaC⟩
          have hdisj' := hdisj_AB
          simp only [optA, optB, hma', hneq, ↓reduceIte] at hdisj'
          exact Finset.disjoint_left.mp hdisj' (mem_compOf_self huaE) hu
      · exact Or.inr (Or.inr rfl)
  · intro hne
    refine isCluster1_iff.mpr ⟨hmS, hne, fun x hx ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).1,
        Finset.erase_subset a S (Finset.erase_subset b (S.erase a)
          (hCsub (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hx).1)))⟩, ?_⟩
    intro x hx
    have hxE := (Finset.mem_sdiff.mp hx).1
    have hxnotAB := (Finset.mem_sdiff.mp hx).2
    -- Every vertex reachable from `x` in `S.erase m` stays inside `compOf T (C.erase m) x ⊆
    -- optSide`!
    have hKc_sub : compOf T (C.erase m) x ⊆ optSide := by
      intro y hy
      refine Finset.mem_sdiff.mpr ⟨compOf_subset x hy, fun hyU ↦ ?_⟩
      rcases Finset.mem_union.mp hyU with hyA | hyB
      · have hneq : m ≠ u_a := by rintro rfl; simp [optA] at hyA
        simp only [optA, hneq, ↓reduceIte] at hyA
        have hEq : compOf T (C.erase m) x = compOf T (C.erase m) u_a :=
          (compOf_eq_of_mem hy).symm.trans (compOf_eq_of_mem hyA)
        exact hxnotAB (Finset.mem_union_left _ (by simp [optA, hneq, ← hEq, mem_compOf_self hxE]))
      · have hneq : m ≠ u_b := by rintro rfl; simp [optB] at hyB
        simp only [optB, hneq, ↓reduceIte] at hyB
        have hEq : compOf T (C.erase m) x = compOf T (C.erase m) u_b :=
          (compOf_eq_of_mem hy).symm.trans (compOf_eq_of_mem hyB)
        exact hxnotAB (Finset.mem_union_right _ (by simp [optB, hneq, ← hEq, mem_compOf_self hxE]))
    have hstay : ∀ {p q : (S.erase m : Finset V)},
        (T.induce ((S.erase m : Finset V) : Set V)).Walk p q →
        p.1 ∈ compOf T (C.erase m) x → q.1 ∈ compOf T (C.erase m) x := by
      intro p q w
      induction w with
      | nil => intro h; exact h
      | @cons u v z huv rest ih =>
        intro huK
        have huC := Finset.mem_of_mem_erase (compOf_subset x huK)
        have huSide := hKc_sub huK
        have hvK : v.1 ∈ compOf T (C.erase m) x := by
          rcases hbdry u.1 huC v.1 (Finset.mem_of_mem_erase v.2) huv with hvC | rfl | rfl
          · have hvE : v.1 ∈ C.erase m := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp v.2).1, hvC⟩
            have hr : v.1 ∈ compOf T (C.erase m) u.1 :=
              mem_compOf_iff.mpr ⟨compOf_subset x huK, hvE, SimpleGraph.Adj.reachable huv⟩
            rwa [compOf_eq_of_mem huK] at hr
          · exfalso
            have hueq : u.1 = u_a := huniq_a u.1 huC huv.symm
            have hneq : m ≠ u_a := hueq ▸ (Finset.mem_erase.mp u.2).1.symm
            exact (Finset.mem_sdiff.mp huSide).2
              (Finset.mem_union_left _ (by
                rw [hueq]; simp [optA, hneq, mem_compOf_self
                  (Finset.mem_erase.mpr ⟨Ne.symm hneq, huaC⟩)]))
          · exfalso
            have hueq : u.1 = u_b := huniq_b u.1 huC huv.symm
            have hneq : m ≠ u_b := hueq ▸ (Finset.mem_erase.mp u.2).1.symm
            exact (Finset.mem_sdiff.mp huSide).2
              (Finset.mem_union_right _ (by
                rw [hueq]; simp [optB, hneq, mem_compOf_self
                  (Finset.mem_erase.mpr ⟨Ne.symm hneq, hubC⟩)]))
        exact ih hvK
    intro y hy
    obtain ⟨_, _, ⟨w⟩⟩ := mem_compOf_iff.mp hy
    exact hKc_sub (hstay w (mem_compOf_self hxE))

end ClusterPredicates

section BalancedClusterTree

universe u

variable {V : Type u}

mutual
/-- 1-boundary cluster tree (`C`, boundary `{a}` excluded). -/
inductive Cluster1 (V : Type u) where
  | leaf (u a : V)
  | merge (a : V) (t₁ t₂ : Cluster1 V)
  | split (a b : V) (mid : Option (Cluster2 V)) (rest : Option (Cluster1 V))

/-- 2-boundary cluster tree (`C`, boundary `{a, b}` excluded). -/
inductive Cluster2 (V : Type u) where
  | leaf (u a b : V)
  | split (a b m : V) (left right : Option (Cluster2 V)) (side : Option (Cluster1 V))
end

/-- Rooted 2-boundary cluster decomposition of an entire tree `T[S]`. -/
structure RootCluster (V : Type u) where
  /-- Chosen root vertex of the tree. -/
  root : V
  /-- Optional 1-boundary cluster tree covering `S \ {root}` with boundary `root`. -/
  rest : Option (Cluster1 V)

mutual
/-- Vertex set covered by a `Cluster1`. -/
@[expose] def Cluster1.verts [DecidableEq V] : Cluster1 V → Finset V
  | .leaf u _ => {u}
  | .merge _ t₁ t₂ => t₁.verts ∪ t₂.verts
  | .split _ b mid rest =>
    insert b ((match mid with | none => ∅ | some tM => tM.verts) ∪
      (match rest with | none => ∅ | some tR => tR.verts))

/-- Vertex set covered by a `Cluster2`. -/
@[expose] def Cluster2.verts [DecidableEq V] : Cluster2 V → Finset V
  | .leaf u _ _ => {u}
  | .split _ _ m left right side =>
    insert m ((match left with | none => ∅ | some tL => tL.verts) ∪
      (match right with | none => ∅ | some tR => tR.verts) ∪
      (match side with | none => ∅ | some tS => tS.verts))
end

/-- Vertex set covered by a `RootCluster`. -/
@[expose] def RootCluster.verts [DecidableEq V] (CT : RootCluster V) : Finset V :=
  insert CT.root (match CT.rest with | none => ∅ | some tR => tR.verts)

mutual
/-- Height of a `Cluster1` decomposition tree. -/
@[expose] def Cluster1.height : Cluster1 V → ℕ
  | .leaf _ _ => 0
  | .merge _ t₁ t₂ => max t₁.height t₂.height + 1
  | .split _ _ mid rest =>
    max (match mid with | none => 0 | some tM => tM.height)
      (match rest with | none => 0 | some tR => tR.height) + 1

/-- Height of a `Cluster2` decomposition tree. -/
@[expose] def Cluster2.height : Cluster2 V → ℕ
  | .leaf _ _ _ => 0
  | .split _ _ _ left right side =>
    max (max (match left with | none => 0 | some tL => tL.height)
        (match right with | none => 0 | some tR => tR.height))
      (match side with | none => 0 | some tS => tS.height) + 1
end

/-- Height of a `RootCluster`. -/
@[expose] def RootCluster.height (CT : RootCluster V) : ℕ :=
  (match CT.rest with | none => 0 | some tR => tR.height) + 1

mutual
/-- Number of nodes in a `Cluster1` decomposition tree. -/
@[expose] def Cluster1.nodeCount : Cluster1 V → ℕ
  | .leaf _ _ => 1
  | .merge _ t₁ t₂ => t₁.nodeCount + t₂.nodeCount + 1
  | .split _ _ mid rest =>
    (match mid with | none => 0 | some tM => tM.nodeCount) +
      (match rest with | none => 0 | some tR => tR.nodeCount) + 1

/-- Number of nodes in a `Cluster2` decomposition tree. -/
@[expose] def Cluster2.nodeCount : Cluster2 V → ℕ
  | .leaf _ _ _ => 1
  | .split _ _ _ left right side =>
    (match left with | none => 0 | some tL => tL.nodeCount) +
      (match right with | none => 0 | some tR => tR.nodeCount) +
      (match side with | none => 0 | some tS => tS.nodeCount) + 1
end

/-- Number of nodes in a `RootCluster`. -/
@[expose] def RootCluster.nodeCount (CT : RootCluster V) : ℕ :=
  (match CT.rest with | none => 0 | some tR => tR.nodeCount) + 1

mutual
/-- Structural validity of a `Cluster1` for `(T, S, a, C)`. -/
@[expose] def Cluster1.Valid [DecidableEq V] (T : SimpleGraph V) (S : Finset V) (a : V) :
    Cluster1 V → Prop
  | .leaf u a' => a' = a ∧ IsCluster1 T S a {u}
  | .merge a' t₁ t₂ =>
    a' = a ∧ t₁.Valid T S a ∧ t₂.Valid T S a ∧ Disjoint t₁.verts t₂.verts ∧
    IsCluster1 T S a (t₁.verts ∪ t₂.verts)
  | .split a' b mid rest =>
    a' = a ∧
    IsCluster1 T S a (Cluster1.verts (.split a' b mid rest)) ∧
    b ∈ S.erase a ∧
    (match mid with
      | none => T.Adj a b
      | some tM => tM.Valid T S a b ∧ b ∉ tM.verts) ∧
    (match rest with
      | none => True
      | some tR => tR.Valid T S b ∧ b ∉ tR.verts) ∧
    Disjoint (match mid with | none => ∅ | some tM => tM.verts)
      (match rest with | none => ∅ | some tR => tR.verts)

/-- Structural validity of a `Cluster2` for `(T, S, a, b, C)`. -/
@[expose] def Cluster2.Valid [DecidableEq V] (T : SimpleGraph V) (S : Finset V) (a b : V) :
    Cluster2 V → Prop
  | .leaf u a' b' => a' = a ∧ b' = b ∧ IsCluster2 T S a b {u}
  | .split a' b' m left right side =>
    a' = a ∧ b' = b ∧
    IsCluster2 T S a b (Cluster2.verts (.split a' b' m left right side)) ∧
    m ∈ (S.erase a).erase b ∧
    (match left with
      | none => T.Adj a m
      | some tL => tL.Valid T S a m ∧ m ∉ tL.verts) ∧
    (match right with
      | none => T.Adj m b
      | some tR => tR.Valid T S m b ∧ m ∉ tR.verts) ∧
    (match side with
      | none => True
      | some tS => tS.Valid T S m ∧ m ∉ tS.verts) ∧
    Disjoint (match left with | none => ∅ | some tL => tL.verts)
      (match right with | none => ∅ | some tR => tR.verts) ∧
    Disjoint (match left with | none => ∅ | some tL => tL.verts)
      (match side with | none => ∅ | some tS => tS.verts) ∧
    Disjoint (match right with | none => ∅ | some tR => tR.verts)
      (match side with | none => ∅ | some tS => tS.verts)
end

/-- Structural validity of a `RootCluster` for `(T, S)`. -/
@[expose] def RootCluster.Valid [DecidableEq V] (T : SimpleGraph V) (S : Finset V)
    (CT : RootCluster V) : Prop :=
  CT.root ∈ S ∧
  CT.verts = S ∧
  match CT.rest with
  | none => S = {CT.root}
  | some tR => tR.Valid T S CT.root ∧ tR.verts = S.erase CT.root

theorem Cluster1.verts_leaf [DecidableEq V] (u a : V) : (Cluster1.leaf u a).verts = {u} := rfl
theorem Cluster1.verts_merge [DecidableEq V] (a : V) (t₁ t₂ : Cluster1 V) :
    (Cluster1.merge a t₁ t₂).verts = t₁.verts ∪ t₂.verts := rfl
theorem Cluster1.verts_split [DecidableEq V] (a b : V) (mid : Option (Cluster2 V))
    (rest : Option (Cluster1 V)) : (Cluster1.split a b mid rest).verts =
    insert b ((match mid with | none => ∅ | some tM => tM.verts) ∪
      (match rest with | none => ∅ | some tR => tR.verts)) := by rw [Cluster1.verts.eq_def]
theorem Cluster2.verts_leaf [DecidableEq V] (u a b : V) : (Cluster2.leaf u a b).verts = {u} := rfl
theorem Cluster2.verts_split [DecidableEq V] (a b m : V) (left right : Option (Cluster2 V))
    (side : Option (Cluster1 V)) : (Cluster2.split a b m left right side).verts =
    insert m ((match left with | none => ∅ | some tL => tL.verts) ∪
      (match right with | none => ∅ | some tR => tR.verts) ∪
      (match side with | none => ∅ | some tS => tS.verts)) := by rw [Cluster2.verts.eq_def]
theorem Cluster1.height_leaf (u a : V) : (Cluster1.leaf u a).height = 0 := rfl
theorem Cluster1.height_merge (a : V) (t₁ t₂ : Cluster1 V) :
    (Cluster1.merge a t₁ t₂).height = max t₁.height t₂.height + 1 := rfl
theorem Cluster1.height_split (a b : V) (mid : Option (Cluster2 V)) (rest : Option (Cluster1 V)) :
    (Cluster1.split a b mid rest).height = max (match mid with | none => 0 | some tM => tM.height)
      (match rest with | none => 0 | some tR => tR.height) + 1 := by rw [Cluster1.height.eq_def]
theorem Cluster2.height_leaf (u a b : V) : (Cluster2.leaf u a b).height = 0 := rfl
theorem Cluster2.height_split (a b m : V) (left right : Option (Cluster2 V))
    (side : Option (Cluster1 V)) : (Cluster2.split a b m left right side).height =
    max (max (match left with | none => 0 | some tL => tL.height)
        (match right with | none => 0 | some tR => tR.height))
      (match side with | none => 0 | some tS => tS.height) + 1 := by rw [Cluster2.height.eq_def]
theorem RootCluster.height_eq (CT : RootCluster V) :
    CT.height = (match CT.rest with | none => 0 | some tR => tR.height) + 1 := rfl
theorem Cluster1.nodeCount_leaf (u a : V) : (Cluster1.leaf u a).nodeCount = 1 := rfl
theorem Cluster1.nodeCount_merge (a : V) (t₁ t₂ : Cluster1 V) :
    (Cluster1.merge a t₁ t₂).nodeCount = t₁.nodeCount + t₂.nodeCount + 1 := rfl
theorem Cluster1.nodeCount_split (a b : V) (m : Option (Cluster2 V)) (r : Option (Cluster1 V)) :
    (Cluster1.split a b m r).nodeCount = (match m with | none => 0 | some tM => tM.nodeCount)
      + (match r with | none => 0 | some t => t.nodeCount) + 1 := by rw [Cluster1.nodeCount.eq_def]
theorem Cluster2.nodeCount_leaf (u a b : V) : (Cluster2.leaf u a b).nodeCount = 1 := rfl
theorem Cluster2.nodeCount_split (a b m : V) (left right : Option (Cluster2 V))
    (side : Option (Cluster1 V)) : (Cluster2.split a b m left right side).nodeCount =
    (match left with | none => 0 | some tL => tL.nodeCount) +
      (match right with | none => 0 | some tR => tR.nodeCount) +
    (match side with | none => 0 | some t => t.nodeCount) + 1 := by rw [Cluster2.nodeCount.eq_def]
theorem RootCluster.nodeCount_eq (CT : RootCluster V) :
    CT.nodeCount = (match CT.rest with | none => 0 | some tR => tR.nodeCount) + 1 := rfl
theorem Cluster1.valid_leaf_iff [DecidableEq V] (T : SimpleGraph V) (S : Finset V) (a u a' : V) :
    (Cluster1.leaf u a').Valid T S a ↔ a' = a ∧ IsCluster1 T S a {u} := Iff.rfl
theorem Cluster1.valid_merge_iff [DecidableEq V] (T : SimpleGraph V) (S : Finset V) (a a' : V)
    (t₁ t₂ : Cluster1 V) : (Cluster1.merge a' t₁ t₂).Valid T S a ↔ a' = a ∧ t₁.Valid T S a ∧
    t₂.Valid T S a ∧ Disjoint t₁.verts t₂.verts ∧ IsCluster1 T S a (t₁.verts ∪ t₂.verts) := Iff.rfl
theorem Cluster1.valid_split_iff [DecidableEq V] (T : SimpleGraph V) (S : Finset V) (a a' b : V)
    (mid : Option (Cluster2 V)) (rest : Option (Cluster1 V)) :
    (Cluster1.split a' b mid rest).Valid T S a ↔ a' = a ∧
    IsCluster1 T S a (Cluster1.verts (.split a' b mid rest)) ∧ b ∈ S.erase a ∧
    (match mid with | none => T.Adj a b | some tM => tM.Valid T S a b ∧ b ∉ tM.verts) ∧
    (match rest with | none => True | some tR => tR.Valid T S b ∧ b ∉ tR.verts) ∧
    Disjoint (match mid with | none => ∅ | some tM => tM.verts)
      (match rest with | none => ∅ | some tR => tR.verts) := by rw [Cluster1.Valid.eq_def]
theorem Cluster2.valid_leaf_iff [DecidableEq V] (T : SimpleGraph V) (S : Finset V)
    (a b u a' b' : V) :
    (Cluster2.leaf u a' b').Valid T S a b ↔ a' = a ∧ b' = b ∧ IsCluster2 T S a b {u} := Iff.rfl
theorem Cluster2.valid_split_iff [DecidableEq V] (T : SimpleGraph V) (S : Finset V)
    (a b a' b' m : V) (left right : Option (Cluster2 V)) (side : Option (Cluster1 V)) :
    (Cluster2.split a' b' m left right side).Valid T S a b ↔ a' = a ∧ b' = b ∧
    IsCluster2 T S a b (Cluster2.verts (.split a' b' m left right side)) ∧ m ∈ (S.erase a).erase b ∧
    (match left with | none => T.Adj a m | some tL => tL.Valid T S a m ∧ m ∉ tL.verts) ∧
    (match right with | none => T.Adj m b | some tR => tR.Valid T S m b ∧ m ∉ tR.verts) ∧
    (match side with | none => True | some tS => tS.Valid T S m ∧ m ∉ tS.verts) ∧
    Disjoint (match left with | none => ∅ | some tL => tL.verts)
      (match right with | none => ∅ | some tR => tR.verts) ∧
    Disjoint (match left with | none => ∅ | some tL => tL.verts)
      (match side with | none => ∅ | some tS => tS.verts) ∧
    Disjoint (match right with | none => ∅ | some tR => tR.verts)
      (match side with | none => ∅ | some tS => tS.verts) := by rw [Cluster2.Valid.eq_def]

/-- Greedy 2-partition of a nonempty finite set of disjoint components each of size `≤ N / 2`
(whose total size is `N ≥ 2`) into two nonempty disjoint subsets each of size `≤ 2 * N / 3`. -/
private theorem exists_balanced_component_partition [DecidableEq V]
    (comps : Finset (Finset V)) (hpw : (comps : Set (Finset V)).PairwiseDisjoint id)
    (hsum : (comps.biUnion id).card ≥ 2)
    (hhalf : ∀ K ∈ comps, 2 * K.card ≤ (comps.biUnion id).card) :
    ∃ A B : Finset (Finset V),
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = comps ∧
      3 * (A.biUnion id).card ≤ 2 * (comps.biUnion id).card ∧
      3 * (B.biUnion id).card ≤ 2 * (comps.biUnion id).card := by
  set N := (comps.biUnion id).card
  have hcard_bi : ∀ X : Finset (Finset V), X ⊆ comps →
      (X.biUnion id).card = ∑ K ∈ X, K.card := fun X hX ↦
    Finset.card_biUnion (hpw.subset hX)
  by_cases hbig : ∃ K ∈ comps, 3 * K.card > N
  · obtain ⟨K, hK, hKbig⟩ := hbig
    refine ⟨{K}, comps.erase K, Finset.singleton_nonempty K, ?_,
      Finset.disjoint_singleton_left.mpr (Finset.notMem_erase K comps),
      by rw [Finset.singleton_union, Finset.insert_erase hK], ?_, ?_⟩
    · by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hce : comps = {K} := by
        rw [← Finset.insert_erase hK, hemp]; simp
      have hKe : K.card = N := by simp [N, hce]
      have := hhalf K hK
      omega
    · have := hhalf K hK
      simp only [Finset.singleton_biUnion, id_eq]
      omega
    · rw [hcard_bi (comps.erase K) (Finset.erase_subset K comps)]
      have htot : ∑ X ∈ comps, X.card = N := (hcard_bi comps Finset.Subset.rfl).symm
      have hadd := Finset.add_sum_erase comps (fun X ↦ X.card) hK
      omega
  · push Not at hbig
    -- Every component has `3 * K.card ≤ N`. Greedily place each component into the smaller bin!
    have hgreed : ∀ (X : Finset (Finset V)), X ⊆ comps →
        ∃ A B : Finset (Finset V),
          Disjoint A B ∧ A ∪ B = X ∧
          (∑ K ∈ A, K.card) ≤ (∑ K ∈ B, K.card) + N / 3 ∧
          (∑ K ∈ B, K.card) ≤ (∑ K ∈ A, K.card) + N / 3 := by
      intro X
      induction X using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨∅, ∅, Finset.disjoint_empty_left _, by simp, by simp, by simp⟩
      | @insert K X hKnot ih =>
        intro hsub
        have hK : K ∈ comps := hsub (Finset.mem_insert_self K X)
        have hK3 : K.card ≤ N / 3 := Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by
          have := hbig K hK; omega)
        obtain ⟨A, B, hdisj, hunion, h1, h2⟩ := ih ((Finset.subset_insert K X).trans hsub)
        have hKA : K ∉ A := fun h ↦ hKnot (hunion ▸ Finset.mem_union_left _ h)
        have hKB : K ∉ B := fun h ↦ hKnot (hunion ▸ Finset.mem_union_right _ h)
        by_cases hle : ∑ Y ∈ A, Y.card ≤ ∑ Y ∈ B, Y.card
        · refine ⟨insert K A, B, Finset.disjoint_insert_left.mpr ⟨hKB, hdisj⟩,
            by rw [Finset.insert_union, hunion], ?_, ?_⟩
          · rw [Finset.sum_insert hKA]; omega
          · rw [Finset.sum_insert hKA]; omega
        · refine ⟨A, insert K B, Finset.disjoint_insert_right.mpr ⟨hKA, hdisj⟩,
            by rw [Finset.union_insert, hunion], ?_, ?_⟩
          · rw [Finset.sum_insert hKB]; omega
          · rw [Finset.sum_insert hKB]; omega
    obtain ⟨A, B, hdisj, hunion, h1, h2⟩ := hgreed comps Finset.Subset.rfl
    have hAsub : A ⊆ comps := hunion ▸ Finset.subset_union_left
    have hBsub : B ⊆ comps := hunion ▸ Finset.subset_union_right
    have hsumAB : (∑ K ∈ A, K.card) + (∑ K ∈ B, K.card) = N := by
      rw [← Finset.sum_union hdisj, hunion, ← hcard_bi comps Finset.Subset.rfl]
    have hA_le : 3 * (A.biUnion id).card ≤ 2 * N := by
      rw [hcard_bi A hAsub]
      have : 3 * (N / 3) ≤ N := Nat.mul_div_le N 3
      omega
    have hB_le : 3 * (B.biUnion id).card ≤ 2 * N := by
      rw [hcard_bi B hBsub]
      have : 3 * (N / 3) ≤ N := Nat.mul_div_le N 3
      omega
    have hAne : A.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      subst hemp
      simp only [Finset.empty_union] at hunion
      rw [hunion] at hB_le
      omega
    have hBne : B.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      subst hemp
      simp only [Finset.union_empty] at hunion
      rw [hunion] at hA_le
      omega
    exact ⟨A, B, hAne, hBne, hdisj, hunion, hA_le, hB_le⟩

/-- Key square-log drop lemma: `3 * k ≤ 2 * n` (`k ≥ 1`) implies
`Nat.log 2 (k * k) + 1 ≤ Nat.log 2 (n * n)`. -/
private theorem nat_log_sq_drop_two_thirds {k n : ℕ} (hk : 1 ≤ k) (hle : 3 * k ≤ 2 * n) :
    Nat.log 2 (k * k) + 1 ≤ Nat.log 2 (n * n) := by
  have hsq : 2 * (k * k) ≤ n * n := by nlinarith
  have h1 : 2 ^ (Nat.log 2 (k * k) + 1) ≤ n * n := by
    rw [pow_succ']
    have := Nat.pow_log_le_self 2 (by nlinarith : k * k ≠ 0)
    omega
  exact Nat.le_log_of_pow_le (by norm_num) h1

/-- Half-size square-log drop lemma: `2 * k ≤ n` (`k ≥ 1`) implies
`Nat.log 2 (k * k) + 2 ≤ Nat.log 2 (n * n)`. -/
private theorem nat_log_sq_drop_half {k n : ℕ} (hk : 1 ≤ k) (hle : 2 * k ≤ n) :
    Nat.log 2 (k * k) + 2 ≤ Nat.log 2 (n * n) := by
  have hsq : 4 * (k * k) ≤ n * n := by nlinarith
  have h1 : 2 ^ (Nat.log 2 (k * k) + 2) ≤ n * n := by
    rw [pow_add]
    have := Nat.pow_log_le_self 2 (by nlinarith : k * k ≠ 0)
    nlinarith
  exact Nat.le_log_of_pow_le (by norm_num) h1

/-- Helper: removing a single component `K₀` from a 1-boundary cluster `C` leaves a 1-boundary
cluster `C \ K₀` whenever `C \ K₀` is nonempty. -/
private theorem isCluster1_sdiff_comp [DecidableEq V] {T : SimpleGraph V} {S : Finset V}
    {a : V} {C K₀ : Finset V} (hC : IsCluster1 T S a C)
    (hK₀ : K₀ ∈ compSets T (S.erase a)) (hne : (C \ K₀).Nonempty) :
    IsCluster1 T S a (C \ K₀) := by
  refine isCluster1_iff.mpr ⟨hC.1, hne,
    (Finset.sdiff_subset.trans hC.2.2.1), fun x hx ↦ ?_⟩
  have hxC := (Finset.mem_sdiff.mp hx).1
  have hxnot := (Finset.mem_sdiff.mp hx).2
  have hcomp_sub : compOf T (S.erase a) x ⊆ C := hC.2.2.2 x hxC
  intro y hy
  refine Finset.mem_sdiff.mpr ⟨hcomp_sub hy, fun hyK₀ ↦ ?_⟩
  have hEq : compOf T (S.erase a) x = K₀ :=
    (compOf_eq_of_mem hy).symm.trans (compOf_eq_of_mem_compSets hK₀ hyK₀)
  exact hxnot (hEq ▸ mem_compOf_self (hC.2.2.1 hxC))

/-- Helper: a single component `K₀ ∈ compSets T (S.erase a)` is a 1-boundary cluster at `a`. -/
private theorem isCluster1_of_mem_compSets [DecidableEq V] {T : SimpleGraph V} {S : Finset V}
    {a : V} {K₀ : Finset V} (ha : a ∈ S) (hK₀ : K₀ ∈ compSets T (S.erase a)) :
    IsCluster1 T S a K₀ := by
  refine isCluster1_iff.mpr ⟨ha, (isSubtreeSet_of_mem_compSets hK₀).nonempty,
    subset_of_mem_compSets hK₀, fun x hx ↦ ?_⟩
  rw [compOf_eq_of_mem_compSets hK₀ hx]

/-- Joint strong induction on potential `P = 4 * Nat.log 2 (C.card * C.card) + bonus` proving
existence of balanced `Cluster1` and `Cluster2` decompositions with `height ≤ P` and
`nodeCount ≤ 3 * C.card - 1`. -/
private theorem exists_balanced_clusters_aux [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) :
    ∀ (P : ℕ),
      (∀ (a : V) (C : Finset V), IsCluster1 T S a C →
        (∀ K ∈ compSets T (S.erase a), K ⊆ C → 2 * K.card ≤ C.card) →
        4 * Nat.log 2 (C.card * C.card) ≤ P →
        ∃ t : Cluster1 V, t.Valid T S a ∧ t.verts = C ∧
          t.height ≤ 4 * Nat.log 2 (C.card * C.card) ∧ t.nodeCount ≤ 3 * C.card - 1) ∧
      (∀ (a : V) (C : Finset V), IsCluster1 T S a C → IsSubtreeSet T C →
        4 * Nat.log 2 (C.card * C.card) + 1 ≤ P →
        ∃ t : Cluster1 V, t.Valid T S a ∧ t.verts = C ∧
          t.height ≤ 4 * Nat.log 2 (C.card * C.card) + 1 ∧ t.nodeCount ≤ 3 * C.card - 1) ∧
      (∀ (a : V) (C : Finset V), IsCluster1 T S a C →
        4 * Nat.log 2 (C.card * C.card) + 2 ≤ P →
        ∃ t : Cluster1 V, t.Valid T S a ∧ t.verts = C ∧
          t.height ≤ 4 * Nat.log 2 (C.card * C.card) + 2 ∧ t.nodeCount ≤ 3 * C.card - 1) ∧
      (∀ (a b : V) (C : Finset V), IsCluster2 T S a b C →
        4 * Nat.log 2 (C.card * C.card) + 3 ≤ P →
        ∃ t : Cluster2 V, t.Valid T S a b ∧ t.verts = C ∧
          t.height ≤ 4 * Nat.log 2 (C.card * C.card) + 3 ∧ t.nodeCount ≤ 3 * C.card - 1) := by
  intro P
  induction P using Nat.strongRecOn with
  | ind P ih =>
    -- Component decomposition helper for any `IsCluster1 T S a C`:
    have hcomps_of_c1 : ∀ {a : V} {C : Finset V}, IsCluster1 T S a C →
        let comps := (compSets T (S.erase a)).filter (· ⊆ C)
        comps.biUnion id = C ∧
        (comps : Set (Finset V)).PairwiseDisjoint id ∧
        ∀ K ∈ comps, K.Nonempty := by
      intro a C hC
      refine ⟨?_, ?_, ?_⟩
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
        constructor
        · rintro ⟨K, ⟨_, hKC⟩, hxK⟩; exact hKC hxK
        · intro hxC
          exact ⟨compOf T (S.erase a) x,
            ⟨mem_compSets_iff.mpr ⟨x, hC.2.2.1 hxC, rfl⟩, hC.2.2.2 x hxC⟩,
            mem_compOf_self (hC.2.2.1 hxC)⟩
      · intro K₁ hK₁ K₂ hK₂ hne
        exact disjoint_of_mem_compSets (Finset.mem_filter.mp hK₁).1 (Finset.mem_filter.mp hK₂).1 hne
      · intro K hK
        exact (isSubtreeSet_of_mem_compSets (Finset.mem_filter.mp hK).1).nonempty
    -- Part 1: Type 1 balanced (`bonus = 0`).
    have hPart1 : ∀ (a : V) (C : Finset V), IsCluster1 T S a C →
        (∀ K ∈ compSets T (S.erase a), K ⊆ C → 2 * K.card ≤ C.card) →
        4 * Nat.log 2 (C.card * C.card) ≤ P →
        ∃ t : Cluster1 V, t.Valid T S a ∧ t.verts = C ∧
          t.height ≤ 4 * Nat.log 2 (C.card * C.card) ∧ t.nodeCount ≤ 3 * C.card - 1 := by
      intro a C hC hhalf hP
      by_cases hcard1 : C.card = 1
      · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hcard1
        exact ⟨.leaf u a, ⟨rfl, hC⟩, rfl, by simp [Cluster1.height], by simp [Cluster1.nodeCount]⟩
      · have hge2 : 2 ≤ C.card := by have := hC.2.1.card_pos; omega
        obtain ⟨hbi, hpw, hne⟩ := hcomps_of_c1 hC
        set comps := (compSets T (S.erase a)).filter (· ⊆ C)
        obtain ⟨A, B, hAne, hBne, hdisjAB, hunion, h3A, h3B⟩ :=
          exists_balanced_component_partition comps hpw (hbi.symm ▸ hge2)
            (fun K hK ↦ hbi.symm ▸ hhalf K (Finset.mem_filter.mp hK).1 (Finset.mem_filter.mp hK).2)
        set C₁ := A.biUnion id
        set C₂ := B.biUnion id
        have hAsub : A ⊆ comps := hunion ▸ Finset.subset_union_left
        have hBsub : B ⊆ comps := hunion ▸ Finset.subset_union_right
        have hmkC1 : ∀ {X : Finset (Finset V)}, X.Nonempty → X ⊆ comps →
            IsCluster1 T S a (X.biUnion id) := by
          intro X hXne hXsub
          obtain ⟨K₀, hK₀⟩ := hXne
          obtain ⟨u₀, hu₀⟩ := hne K₀ (hXsub hK₀)
          refine isCluster1_iff.mpr ⟨hC.1, ⟨u₀, Finset.mem_biUnion.mpr ⟨K₀, hK₀, hu₀⟩⟩, ?_, ?_⟩
          · intro x hx
            obtain ⟨K, hKX, hxK⟩ := Finset.mem_biUnion.mp hx
            exact subset_of_mem_compSets (Finset.mem_filter.mp (hXsub hKX)).1 hxK
          · intro x hx
            obtain ⟨K, hKX, hxK⟩ := Finset.mem_biUnion.mp hx
            rw [compOf_eq_of_mem_compSets (Finset.mem_filter.mp (hXsub hKX)).1 hxK]
            intro y hy
            exact Finset.mem_biUnion.mpr ⟨K, hKX, hy⟩
        have hC₁ : IsCluster1 T S a C₁ := hmkC1 hAne hAsub
        have hC₂ : IsCluster1 T S a C₂ := hmkC1 hBne hBsub
        have hdisjC : Disjoint C₁ C₂ := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          obtain ⟨K₁, hK₁, hxK₁⟩ := Finset.mem_biUnion.mp hx1
          obtain ⟨K₂, hK₂, hxK₂⟩ := Finset.mem_biUnion.mp hx2
          have hneK : K₁ ≠ K₂ := fun h ↦ Finset.disjoint_left.mp hdisjAB hK₁ (h ▸ hK₂)
          exact Finset.disjoint_left.mp (hpw (hAsub hK₁) (hBsub hK₂) hneK) hxK₁ hxK₂
        have hunionC : C₁ ∪ C₂ = C := by
          dsimp only [C₁, C₂]
          rw [← Finset.union_biUnion, hunion, hbi]
        have hdrop1 : Nat.log 2 (C₁.card * C₁.card) + 1 ≤ Nat.log 2 (C.card * C.card) :=
          nat_log_sq_drop_two_thirds hC₁.2.1.card_pos (by rw [hbi] at h3A; exact h3A)
        have hdrop2 : Nat.log 2 (C₂.card * C₂.card) + 1 ≤ Nat.log 2 (C.card * C.card) :=
          nat_log_sq_drop_two_thirds hC₂.2.1.card_pos (by rw [hbi] at h3B; exact h3B)
        obtain ⟨t₁, ht₁V, ht₁v, ht₁h, ht₁n⟩ :=
          (ih (4 * Nat.log 2 (C₁.card * C₁.card) + 2) (by omega)).2.2.1 a C₁ hC₁ le_rfl
        obtain ⟨t₂, ht₂V, ht₂v, ht₂h, ht₂n⟩ :=
          (ih (4 * Nat.log 2 (C₂.card * C₂.card) + 2) (by omega)).2.2.1 a C₂ hC₂ le_rfl
        refine ⟨.merge a t₁ t₂, ⟨rfl, ht₁V, ht₂V, ht₁v.symm ▸ ht₂v.symm ▸ hdisjC,
          ht₁v.symm ▸ ht₂v.symm ▸ hunionC.symm ▸ hC⟩, by simp [Cluster1.verts, ht₁v, ht₂v, hunionC],
          ?_, ?_⟩
        · simp only [Cluster1.height]; omega
        · have hcardU : C₁.card + C₂.card = C.card := by
            rw [← Finset.card_union_of_disjoint hdisjC, hunionC]
          have h1pos := hC₁.2.1.card_pos
          have h2pos := hC₂.2.1.card_pos
          simp only [Cluster1.nodeCount]; omega
    -- Helper for Part 2: given `IsCluster1 T S b D` with `D.card < N` and every comp `K ⊆ D`
    -- satisfying `2 * K.card ≤ N` (where `4 * Nat.log 2 (N * N) + 1 ≤ P`), build a `Cluster1`
    -- for `D` of height `≤ 4 * Nat.log 2 (N * N)` and `nodeCount ≤ 3 * D.card - 1`.
    have hHalfOfParent : ∀ (N : ℕ) (b : V) (D : Finset V), IsCluster1 T S b D →
        D.card < N →
        (∀ K ∈ compSets T (S.erase b), K ⊆ D → 2 * K.card ≤ N) →
        4 * Nat.log 2 (N * N) + 1 ≤ P →
        ∃ t : Cluster1 V, t.Valid T S b ∧ t.verts = D ∧
          t.height ≤ 4 * Nat.log 2 (N * N) ∧ t.nodeCount ≤ 3 * D.card - 1 := by
      intro N b D hD hDlt hK_le hPN
      set LN := Nat.log 2 (N * N)
      by_cases hD_bal : ∀ K ∈ compSets T (S.erase b), K ⊆ D → 2 * K.card ≤ D.card
      · have hlogD : Nat.log 2 (D.card * D.card) ≤ LN :=
          Nat.log_mono_right (Nat.mul_le_mul (le_of_lt hDlt) (le_of_lt hDlt))
        obtain ⟨t, htV, htv, hth, htn⟩ := hPart1 b D hD hD_bal (by omega)
        exact ⟨t, htV, htv, by omega, htn⟩
      · push Not at hD_bal
        obtain ⟨K₀, hK₀, hK₀sub, hK₀big⟩ := hD_bal
        have hK₀_c1 : IsCluster1 T S b K₀ := isCluster1_of_mem_compSets hD.1 hK₀
        have hK₀_drop : Nat.log 2 (K₀.card * K₀.card) + 2 ≤ LN :=
          nat_log_sq_drop_half hK₀_c1.2.1.card_pos (hK_le K₀ hK₀ hK₀sub)
        by_cases hrem : (D \ K₀).Nonempty
        · set D' := D \ K₀
          have hD'_c1 : IsCluster1 T S b D' := isCluster1_sdiff_comp hD hK₀ hrem
          have hcard_sum : K₀.card + D'.card = D.card := by
            have h1 : D'.card + K₀.card = D.card := Finset.card_sdiff_add_card_eq_card hK₀sub
            omega
          have hD'_drop : Nat.log 2 (D'.card * D'.card) + 2 ≤ LN :=
            nat_log_sq_drop_half hD'_c1.2.1.card_pos (by omega)
          obtain ⟨t₁, ht₁V, ht₁v, ht₁h, ht₁n⟩ :=
            (ih (4 * Nat.log 2 (K₀.card * K₀.card) + 2) (by omega)).2.2.1 b K₀ hK₀_c1 le_rfl
          obtain ⟨t₂, ht₂V, ht₂v, ht₂h, ht₂n⟩ :=
            (ih (4 * Nat.log 2 (D'.card * D'.card) + 2) (by omega)).2.2.1 b D' hD'_c1 le_rfl
          have hunion : K₀ ∪ D' = D := Finset.union_sdiff_of_subset hK₀sub
          have hdisj : Disjoint K₀ D' := Finset.disjoint_sdiff
          refine ⟨.merge b t₁ t₂, ⟨rfl, ht₁V, ht₂V, ht₁v.symm ▸ ht₂v.symm ▸ hdisj,
            ht₁v.symm ▸ ht₂v.symm ▸ hunion.symm ▸ hD⟩,
            by simp [Cluster1.verts, ht₁v, ht₂v, hunion], ?_, ?_⟩
          · simp only [Cluster1.height]; omega
          · have h1p := hK₀_c1.2.1.card_pos
            have h2p := hD'_c1.2.1.card_pos
            simp only [Cluster1.nodeCount]; omega
        · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hrem
          have hDeq : D = K₀ := Finset.Subset.antisymm hrem hK₀sub
          subst hDeq
          obtain ⟨t, htV, htv, hth, htn⟩ :=
            (ih (4 * Nat.log 2 (D.card * D.card) + 2) (by omega)).2.2.1 b D hD le_rfl
          exact ⟨t, htV, htv, by omega, htn⟩
    -- Part 2: Type 1 connected (`bonus = 1`).
    have hPart2 : ∀ (a : V) (C : Finset V), IsCluster1 T S a C → IsSubtreeSet T C →
        4 * Nat.log 2 (C.card * C.card) + 1 ≤ P →
        ∃ t : Cluster1 V, t.Valid T S a ∧ t.verts = C ∧
          t.height ≤ 4 * Nat.log 2 (C.card * C.card) + 1 ∧ t.nodeCount ≤ 3 * C.card - 1 := by
      intro a C hC hconn hP
      by_cases hcard1 : C.card = 1
      · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hcard1
        exact ⟨.leaf u a, ⟨rfl, hC⟩, rfl, by simp [Cluster1.height], by simp [Cluster1.nodeCount]⟩
      · have hge2 : 2 ≤ C.card := by have := hC.2.1.card_pos; omega
        obtain ⟨b, hbC, hb_cent⟩ := exists_tree_centroid hT hconn
        have hsplit := hC.split_at hT hS hconn hbC
        have hbE : b ∈ S.erase a := hC.2.2.1 hbC
        by_cases hadj_ab : T.Adj a b
        · have hne : (C.erase b).Nonempty := by
            have := Finset.card_erase_of_mem hbC
            exact Finset.card_pos.mp (by omega)
          have hCb := hsplit.1 hadj_ab hne
          have hCb_bound : ∀ K ∈ compSets T (S.erase b), K ⊆ C.erase b → 2 * K.card ≤ C.card := by
            intro K hK hKsub
            obtain ⟨M, ⟨hMm, hKM⟩, _⟩ :=
              existsUnique_compSets_superset (isSubtreeSet_of_mem_compSets hK) hKsub
            exact le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hKM)) (hb_cent M hMm)
          have hcard_lt : (C.erase b).card < C.card := by
            rw [Finset.card_erase_of_mem hbC]; omega
          obtain ⟨tR, htRV, htRv, htRh, htRn⟩ :=
            hHalfOfParent C.card b (C.erase b) hCb hcard_lt hCb_bound hP
          have hverts_eq : Cluster1.verts (.split a b none (some tR)) = C := by
            simp [Cluster1.verts, htRv, Finset.insert_erase hbC]
          refine ⟨.split a b none (some tR),
            ⟨rfl, hverts_eq.symm ▸ hC, hbE, hadj_ab,
              ⟨htRV, htRv.symm ▸ Finset.notMem_erase b C⟩, Finset.disjoint_empty_left _⟩,
            hverts_eq, ?_, ?_⟩
          · simp only [Cluster1.height]
            omega
          · have hce := Finset.card_erase_of_mem hbC
            simp only [Cluster1.nodeCount]
            omega
        · obtain ⟨hKa_c2, hKa_comp, hCrest_c1, hCrest_comps⟩ := hsplit.2 hadj_ab
          set u_a := (existsUnique_adj_of_mem_compSets_erase hT hS hC.1
            (hC.mem_compSets_of_isSubtreeSet hconn)).choose
          set K_a := compOf T (C.erase b) u_a
          set C_rest := (C.erase b) \ K_a
          have hKa_sub : K_a ⊆ C.erase b := subset_of_mem_compSets hKa_comp
          have hKa_pos : 1 ≤ K_a.card := (isSubtreeSet_of_mem_compSets hKa_comp).nonempty.card_pos
          have hKa_drop : Nat.log 2 (K_a.card * K_a.card) + 2 ≤ Nat.log 2 (C.card * C.card) :=
            nat_log_sq_drop_half hKa_pos (hb_cent K_a hKa_comp)
          obtain ⟨tM, htMV, htMv, htMh, htMn⟩ :=
            (ih (4 * Nat.log 2 (K_a.card * K_a.card) + 3) (by omega)).2.2.2 a b K_a hKa_c2 le_rfl
          by_cases hrem : C_rest.Nonempty
          · have hCr_c1 := hCrest_c1 hrem
            have hCr_card : K_a.card + C_rest.card = C.card - 1 := by
              have h1 : C_rest.card + K_a.card = (C.erase b).card :=
                Finset.card_sdiff_add_card_eq_card hKa_sub
              have h2 := Finset.card_erase_of_mem hbC
              omega
            have hCr_bound : ∀ K ∈ compSets T (S.erase b), K ⊆ C_rest → 2 * K.card ≤ C.card :=
              fun K hK hKsub ↦ hb_cent K (hCrest_comps K hK hKsub)
            obtain ⟨tR, htRV, htRv, htRh, htRn⟩ :=
              hHalfOfParent C.card b C_rest hCr_c1 (by omega) hCr_bound hP
            have hverts_eq : Cluster1.verts (.split a b (some tM) (some tR)) = C := by
              simp only [Cluster1.verts, htMv, htRv]
              rw [Finset.union_sdiff_of_subset hKa_sub, Finset.insert_erase hbC]
            refine ⟨.split a b (some tM) (some tR),
              ⟨rfl, hverts_eq.symm ▸ hC, hbE,
                ⟨htMV, fun h ↦ Finset.notMem_erase b C (hKa_sub (htMv ▸ h))⟩,
                ⟨htRV, fun h ↦ Finset.notMem_erase b C (Finset.sdiff_subset (htRv ▸ h))⟩,
                by simpa [htMv, htRv] using Finset.disjoint_sdiff⟩,
              hverts_eq, ?_, ?_⟩
            · simp only [Cluster1.height]; omega
            · have hCrp := hrem.card_pos
              simp only [Cluster1.nodeCount]; omega
          · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hrem
            have hKa_eq : K_a = C.erase b := Finset.Subset.antisymm hKa_sub hrem
            have hverts_eq : Cluster1.verts (.split a b (some tM) none) = C := by
              simp [Cluster1.verts, htMv, hKa_eq, Finset.insert_erase hbC]
            refine ⟨.split a b (some tM) none,
              ⟨rfl, hverts_eq.symm ▸ hC, hbE,
                ⟨htMV, fun h ↦ Finset.notMem_erase b C (hKa_sub (htMv ▸ h))⟩,
                trivial, Finset.disjoint_empty_right _⟩,
              hverts_eq, ?_, ?_⟩
            · simp only [Cluster1.height]
              omega
            · have hce := Finset.card_erase_of_mem hbC
              have hKcard : K_a.card = C.card - 1 := by rw [hKa_eq, hce]
              simp only [Cluster1.nodeCount]
              omega
    -- Part 3: Type 1 general (`bonus = 2`).
    have hPart3 : ∀ (a : V) (C : Finset V), IsCluster1 T S a C →
        4 * Nat.log 2 (C.card * C.card) + 2 ≤ P →
        ∃ t : Cluster1 V, t.Valid T S a ∧ t.verts = C ∧
          t.height ≤ 4 * Nat.log 2 (C.card * C.card) + 2 ∧ t.nodeCount ≤ 3 * C.card - 1 := by
      intro a C hC hP
      by_cases hbal : ∀ K ∈ compSets T (S.erase a), K ⊆ C → 2 * K.card ≤ C.card
      · obtain ⟨t, htV, htv, hth, htn⟩ := hPart1 a C hC hbal (by omega)
        exact ⟨t, htV, htv, by omega, htn⟩
      · push Not at hbal
        obtain ⟨K₀, hK₀, hK₀sub, hK₀big⟩ := hbal
        have hK₀_tree : IsSubtreeSet T K₀ := isSubtreeSet_of_mem_compSets hK₀
        have hK₀_c1 : IsCluster1 T S a K₀ := isCluster1_of_mem_compSets hC.1 hK₀
        by_cases hrem : (C \ K₀).Nonempty
        · set C' := C \ K₀
          have hC'_c1 : IsCluster1 T S a C' := isCluster1_sdiff_comp hC hK₀ hrem
          have hcard_sum : K₀.card + C'.card = C.card := by
            have h1 : C'.card + K₀.card = C.card := Finset.card_sdiff_add_card_eq_card hK₀sub
            omega
          have hlogK₀ : Nat.log 2 (K₀.card * K₀.card) ≤ Nat.log 2 (C.card * C.card) :=
            Nat.log_mono_right (Nat.mul_le_mul (by omega) (by omega))
          have hC'_drop : Nat.log 2 (C'.card * C'.card) + 2 ≤ Nat.log 2 (C.card * C.card) :=
            nat_log_sq_drop_half hC'_c1.2.1.card_pos (by omega)
          obtain ⟨t₁, ht₁V, ht₁v, ht₁h, ht₁n⟩ :=
            hPart2 a K₀ hK₀_c1 hK₀_tree (by omega)
          obtain ⟨t₂, ht₂V, ht₂v, ht₂h, ht₂n⟩ :=
            (ih (4 * Nat.log 2 (C'.card * C'.card) + 2) (by omega)).2.2.1 a C' hC'_c1 le_rfl
          have hunion : K₀ ∪ C' = C := Finset.union_sdiff_of_subset hK₀sub
          have hdisj : Disjoint K₀ C' := Finset.disjoint_sdiff
          refine ⟨.merge a t₁ t₂, ⟨rfl, ht₁V, ht₂V, ht₁v.symm ▸ ht₂v.symm ▸ hdisj,
            ht₁v.symm ▸ ht₂v.symm ▸ hunion.symm ▸ hC⟩,
            by simp [Cluster1.verts, ht₁v, ht₂v, hunion], ?_, ?_⟩
          · simp only [Cluster1.height]; omega
          · have h1p := hK₀_tree.nonempty.card_pos
            have h2p := hC'_c1.2.1.card_pos
            simp only [Cluster1.nodeCount]; omega
        · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hrem
          have hCeq : C = K₀ := Finset.Subset.antisymm hrem hK₀sub
          obtain ⟨t, htV, htv, hth, htn⟩ := hPart2 a C hC (hCeq ▸ hK₀_tree) (by omega)
          exact ⟨t, htV, htv, by omega, htn⟩
    -- Part 4: Type 2 (`bonus = 3`).
    have hPart4 : ∀ (a b : V) (C : Finset V), IsCluster2 T S a b C →
        4 * Nat.log 2 (C.card * C.card) + 3 ≤ P →
        ∃ t : Cluster2 V, t.Valid T S a b ∧ t.verts = C ∧
          t.height ≤ 4 * Nat.log 2 (C.card * C.card) + 3 ∧ t.nodeCount ≤ 3 * C.card - 1 := by
      intro a b C hC hP
      by_cases hcard1 : C.card = 1
      · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hcard1
        exact ⟨.leaf u a b, ⟨rfl, rfl, hC⟩, rfl, by simp [Cluster2.height],
          by simp [Cluster2.nodeCount]⟩
      · have hge2 : 2 ≤ C.card := by have := hC.2.2.2.1.nonempty.card_pos; omega
        obtain ⟨m, optA, optB, optSide, hmC, hdisjAB, hdisjAS, hdisjBS, hpart,
          hcardA, hcardB, hadjA, hadjB, hA_c2, hB_c2, hS_c1⟩ :=
          hC.exists_balanced_split hT
        have hmE : m ∈ (S.erase a).erase b := hC.2.2.2.2.1 hmC
        -- Build optional left `Cluster2` for `optA`.
        have hLeft : ∃ left : Option (Cluster2 V),
            (match left with | none => ∅ | some tL => tL.verts) = optA ∧
            (match left with
              | none => T.Adj a m
              | some tL => tL.Valid T S a m ∧ m ∉ tL.verts) ∧
            (match left with | none => 0 | some tL => tL.height) ≤
              4 * Nat.log 2 (C.card * C.card) + 2 ∧
            (match left with | none => 0 | some tL => tL.nodeCount) ≤ 3 * optA.card := by
          by_cases hne : optA.Nonempty
          · have hdrop := nat_log_sq_drop_half hne.card_pos hcardA
            obtain ⟨tL, htLV, htLv, htLh, htLn⟩ :=
              (ih (4 * Nat.log 2 (optA.card * optA.card) + 3) (by omega)).2.2.2 a m optA
                (hA_c2 hne) le_rfl
            have hmnot : m ∉ optA := fun h ↦ by
              have : m ∈ C.erase m := hpart ▸ Finset.mem_union_left _ (Finset.mem_union_left _ h)
              exact Finset.notMem_erase m C this
            exact ⟨some tL, htLv, ⟨htLV, htLv.symm ▸ hmnot⟩, by dsimp; omega, by dsimp; omega⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            exact ⟨none, hne.symm, hadjA hne, by dsimp; omega, by dsimp; omega⟩
        -- Build optional right `Cluster2` for `optB`.
        have hRight : ∃ right : Option (Cluster2 V),
            (match right with | none => ∅ | some tR => tR.verts) = optB ∧
            (match right with
              | none => T.Adj m b
              | some tR => tR.Valid T S m b ∧ m ∉ tR.verts) ∧
            (match right with | none => 0 | some tR => tR.height) ≤
              4 * Nat.log 2 (C.card * C.card) + 2 ∧
            (match right with | none => 0 | some tR => tR.nodeCount) ≤ 3 * optB.card := by
          by_cases hne : optB.Nonempty
          · have hdrop := nat_log_sq_drop_half hne.card_pos hcardB
            obtain ⟨tR, htRV, htRv, htRh, htRn⟩ :=
              (ih (4 * Nat.log 2 (optB.card * optB.card) + 3) (by omega)).2.2.2 m b optB
                (hB_c2 hne) le_rfl
            have hmnot : m ∉ optB := fun h ↦ by
              have : m ∈ C.erase m := hpart ▸ Finset.mem_union_left _ (Finset.mem_union_right _ h)
              exact Finset.notMem_erase m C this
            exact ⟨some tR, htRv, ⟨htRV, htRv.symm ▸ hmnot⟩, by dsimp; omega, by dsimp; omega⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            exact ⟨none, hne.symm, hadjB hne, by dsimp; omega, by dsimp; omega⟩
        -- Build optional side `Cluster1` for `optSide`.
        have hcard_tot : optA.card + optB.card + optSide.card = C.card - 1 := by
          have h1 : (optA ∪ optB ∪ optSide).card = optA.card + optB.card + optSide.card := by
            rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisjAS, hdisjBS⟩),
              Finset.card_union_of_disjoint hdisjAB]
          rw [← h1, ← hpart, Finset.card_erase_of_mem hmC]
        have hSide : ∃ side : Option (Cluster1 V),
            (match side with | none => ∅ | some tS => tS.verts) = optSide ∧
            (match side with
              | none => True
              | some tS => tS.Valid T S m ∧ m ∉ tS.verts) ∧
            (match side with | none => 0 | some tS => tS.height) ≤
              4 * Nat.log 2 (C.card * C.card) + 2 ∧
            (match side with | none => 0 | some tS => tS.nodeCount) ≤ 3 * optSide.card := by
          by_cases hne : optSide.Nonempty
          · have hlogS : Nat.log 2 (optSide.card * optSide.card) ≤ Nat.log 2 (C.card * C.card) :=
              Nat.log_mono_right (Nat.mul_le_mul (by omega) (by omega))
            obtain ⟨tS, htSV, htSv, htSh, htSn⟩ := hPart3 m optSide (hS_c1 hne) (by omega)
            have hmnot : m ∉ optSide := fun h ↦ by
              have : m ∈ C.erase m := hpart ▸ Finset.mem_union_right _ h
              exact Finset.notMem_erase m C this
            exact ⟨some tS, htSv, ⟨htSV, htSv.symm ▸ hmnot⟩, by dsimp; omega, by dsimp; omega⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            exact ⟨none, hne.symm, trivial, by dsimp; omega, by dsimp; omega⟩
        obtain ⟨left, hLv, hLV, hLh, hLn⟩ := hLeft
        obtain ⟨right, hRv, hRV, hRh, hRn⟩ := hRight
        obtain ⟨side, hSv, hSV, hSh, hSn⟩ := hSide
        have hverts_eq : Cluster2.verts (.split a b m left right side) = C := by
          rw [Cluster2.verts.eq_def]
          dsimp only
          rw [hLv, hRv, hSv, ← hpart, Finset.insert_erase hmC]
        refine ⟨.split a b m left right side, ?_, hverts_eq, ?_, ?_⟩
        · rw [Cluster2.Valid.eq_def]
          dsimp only
          exact ⟨rfl, rfl, hverts_eq.symm ▸ hC, hmE, hLV, hRV, hSV,
            by simpa [hLv, hRv] using hdisjAB,
            by simpa [hLv, hSv] using hdisjAS,
            by simpa [hRv, hSv] using hdisjBS⟩
        · rw [Cluster2.height.eq_def]; dsimp only; omega
        · rw [Cluster2.nodeCount.eq_def]; dsimp only; omega
    exact ⟨hPart1, hPart2, hPart3, hPart4⟩

/-- **Balanced 2-boundary cluster decomposition theorem**:
Every nonempty subtree `T[S]` admits a valid `RootCluster` decomposition of height
`≤ 8 * Nat.log 2 S.card + 9` and node count `≤ 3 * S.card`. -/
theorem exists_balanced_rootCluster [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) :
    ∃ CT : RootCluster V,
      CT.Valid T S ∧
      CT.height ≤ 8 * Nat.log 2 S.card + 9 ∧
      CT.nodeCount ≤ 3 * S.card := by
  obtain ⟨r, hrS⟩ := hS.nonempty
  by_cases hcard1 : S.card = 1
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hcard1
    refine ⟨⟨u, none⟩, ⟨Finset.mem_singleton_self u, by simp [RootCluster.verts], rfl⟩,
      by simp [RootCluster.height], by simp [RootCluster.nodeCount]⟩
  · have hge2 : 2 ≤ S.card := by have := hS.nonempty.card_pos; omega
    have hne : (S.erase r).Nonempty := by
      have := Finset.card_erase_of_mem hrS
      exact Finset.card_pos.mp (by omega)
    have hC1 : IsCluster1 T S r (S.erase r) :=
      isCluster1_iff.mpr ⟨hrS, hne, Finset.Subset.rfl, fun x _ ↦ compOf_subset x⟩
    obtain ⟨tR, htRV, htRv, htRh, htRn⟩ :=
      (exists_balanced_clusters_aux hT hS
        (4 * Nat.log 2 ((S.erase r).card * (S.erase r).card) + 2)).2.2.1 r (S.erase r) hC1 le_rfl
    have hlog_sq : Nat.log 2 ((S.erase r).card * (S.erase r).card) ≤ 2 * Nat.log 2 S.card + 1 := by
      have hle : (S.erase r).card ≤ S.card := Finset.card_le_card (Finset.erase_subset r S)
      have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) S.card
      have hpow : 2 ^ (2 * Nat.log 2 S.card + 2) =
          2 ^ (Nat.log 2 S.card + 1) * 2 ^ (Nat.log 2 S.card + 1) := by
        rw [← pow_add]; congr 1; omega
      have h1 : (S.erase r).card * (S.erase r).card < 2 ^ (2 * Nat.log 2 S.card + 2) :=
        hpow ▸ Nat.mul_lt_mul_of_lt_of_lt (lt_of_le_of_lt hle hlt) (lt_of_le_of_lt hle hlt)
      exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by have := hne.card_pos; positivity) h1)
    refine ⟨⟨r, some tR⟩, ⟨hrS, by simp [RootCluster.verts, htRv, Finset.insert_erase hrS],
      ⟨htRV, htRv⟩⟩, by simp only [RootCluster.height]; omega,
      by have hce := Finset.card_erase_of_mem hrS; simp only [RootCluster.nodeCount]; omega⟩

end BalancedClusterTree

end Papers.arxiv_2504_17887
