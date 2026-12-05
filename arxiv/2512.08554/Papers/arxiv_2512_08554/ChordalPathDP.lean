module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Dupont-Bouillard, "Extended
   formulations for induced tree and path polytopes of chordal graphs", arXiv:2512.08554,
   https://arxiv.org/abs/2512.08554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08554.ChordalPathFold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Exact Elimination-Tree Dynamic Program for Maximum Weighted Induced Paths

This module completes the optimality and entry-magnitude proof for the bottom-up elimination-tree
dynamic program for maximum vertex- and edge-weighted induced paths in chordal graphs
(Corollary 2.18, `main.tex:910-912`).
-/

public section

namespace Papers.arxiv_2512_08554

open Finset SimpleGraph Cslib.Complexity

private theorem list_map_range_getD {α : Type*} (f : ℕ → α) (n a : ℕ) (d : α) (ha : a < n) :
    ((List.range n).map f).getD a d = f a := by
  rw [List.getD_eq_getElem _ _ (by simp [ha]), List.getElem_map, List.getElem_range]

private theorem not_isInducedTree_of_triangle {V : Type*} {G : SimpleGraph V} {W : Finset V}
    {x y z : V} (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) : ¬ IsInducedTree G W := by
  intro htree
  have ha1 : (G.induce (W : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
  have ha2 : (G.induce (W : Set V)).Adj ⟨y, hy⟩ ⟨z, hz⟩ := hyz
  have ha3 : (G.induce (W : Set V)).Adj ⟨z, hz⟩ ⟨x, hx⟩ := hzx
  let w : (G.induce (W : Set V)).Walk ⟨x, hx⟩ ⟨x, hx⟩ :=
    SimpleGraph.Walk.cons ha1 (SimpleGraph.Walk.cons ha2 (SimpleGraph.Walk.cons ha3 .nil))
  have hne1 : x ≠ y := hxy.ne
  have hne2 : y ≠ z := hyz.ne
  have hne3 : z ≠ x := hzx.ne
  have hcyc : w.IsCycle :=
    { edges_nodup := by
        simp only [w, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
          Sym2.eq_iff, Subtype.mk.injEq]
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> tauto
      ne_nil := by simp [w]
      support_nodup := by
        simp only [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
          and_true, Subtype.mk.injEq, not_false_eq_true]
        exact ⟨⟨hne2, hne1.symm⟩, hne3⟩ }
  exact (isInducedTree_iff.mp htree).isAcyclic w hcyc

/-- Core inductive step proving `PathDPInv` is preserved by `pathDPStep`. -/
theorem pathDPStep_preserves (inst : WeightedGraphInstance)
    (hpeo : IsIdentityPEO inst.g.graph) {k : ℕ} (hk : k < inst.g.n)
    {st : PathDPState} (hinv : PathDPInv inst k st) :
    PathDPInv inst (k + 1)
      (pathDPStep inst.adjBits inst.g.n inst.vWeightList inst.eWeightTable st k) := by
  classical
  have ⟨hl0, hl11, hl12, hl21, hl22, hr11, hr12, hm21, hm22,
    hb0, hb11, hb12, hb21, hb22, hspec⟩ := hinv
  let j : Fin inst.g.n := ⟨k, hk⟩
  set d2_10Row := optTabulate inst.g.n inst.g.n fun a b ↦
    if decide (k < a ∧ k < b ∧ a ≠ b) && adjAt inst.adjBits inst.g.n k a &&
        adjAt inst.adjBits inst.g.n k b then
      (pathFoldPair inst.adjBits inst.g.n st.1.1.2 st.2.1 st.2.2 k a b).1.1
    else none
  set d2_11Row := optTabulate inst.g.n inst.g.n fun a b ↦
    if decide (k < a ∧ k < b ∧ a ≠ b) && adjAt inst.adjBits inst.g.n k a &&
        adjAt inst.adjBits inst.g.n k b then
      (pathFoldPair inst.adjBits inst.g.n st.1.1.2 st.2.1 st.2.2 k a b).2
    else none
  set d1_1Row := (List.range inst.g.n).map fun a ↦
    if decide (k < a) && adjAt inst.adjBits inst.g.n k a then
      let fs := pathFoldSingle inst.adjBits inst.g.n st.1.1.2 st.1.2 k a
      let fp := pathFoldPair inst.adjBits inst.g.n st.1.1.2 st.2.1 st.2.2 k k a
      let optJ := optAddInt (inst.vWeightList.getD k 0 + Cslib.rowEntry inst.eWeightTable k a)
        (optMax (some 0) fp.1.1)
      optMax fs.1 optJ
    else none
  set d1_2Row := (List.range inst.g.n).map fun a ↦
    if decide (k < a) && adjAt inst.adjBits inst.g.n k a then
      let fs := pathFoldSingle inst.adjBits inst.g.n st.1.1.2 st.1.2 k a
      let fp := pathFoldPair inst.adjBits inst.g.n st.1.1.2 st.2.1 st.2.2 k k a
      let optJ := optAddInt (inst.vWeightList.getD k 0 + Cslib.rowEntry inst.eWeightTable k a)
        (optMax fp.1.2 fp.2)
      optMax fs.2 optJ
    else none
  set fsj := pathFoldSingle inst.adjBits inst.g.n st.1.1.2 st.1.2 k k
  set bestWithJ := inst.vWeightList.getD k 0 + (optMax (some 0) (optMax fsj.1 fsj.2)).getD 0
  set d0Val := (childrenList inst.adjBits inst.g.n k).foldl
    (fun acc c ↦ max acc (st.1.1.1.getD c 0)) bestWithJ
  -- Helper: weight of `{j, a} ∪ S'` vs `netWeight (insert j S') {a}`.
  have hnet_ins_j : ∀ a ∈ rightN inst.g.graph j, ∀ S' : Finset (Fin inst.g.n),
      S' ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) →
      netWeight inst (insert j S') {a} =
        inst.vWeightList.getD k 0 + Cslib.rowEntry inst.eWeightTable k a.val +
          netWeight inst S' {j, a} := by
    intro a haR S' hS'sub
    obtain ⟨hja, hadj_ja⟩ := (mem_rightN_iff inst.g.graph).mp haR
    have hlt_a : ∀ u ∈ insert j S', ∀ x ∈ ({a} : Finset (Fin inst.g.n)), u < x := by
      intro u hu x hx; rw [Finset.mem_singleton.mp hx]
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hja
      · obtain ⟨c, hc, huc⟩ := Finset.mem_biUnion.mp (hS'sub hu')
        exact lt_trans (lt_of_le_of_lt (mem_elimSub_le inst.g.graph huc)
          (mem_elimChildren_lt inst.g.graph hc)) hja
    have hlt_ja : ∀ u ∈ S', ∀ x ∈ ({j, a} : Finset (Fin inst.g.n)), u < x := by
      intro u hu x hx
      obtain ⟨c, hc, huc⟩ := Finset.mem_biUnion.mp (hS'sub hu)
      have huj : u < j := lt_of_le_of_lt (mem_elimSub_le inst.g.graph huc)
        (mem_elimChildren_lt inst.g.graph hc)
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact huj
      · rw [Finset.mem_singleton.mp hx']; exact lt_trans huj hja
    have h1 := inducedSubgraphWeight_union_of_lt inst hlt_a
    have h2 := inducedSubgraphWeight_union_of_lt inst hlt_ja
    have heqU : ({a} : Finset (Fin inst.g.n)) ∪ insert j S' = {j, a} ∪ S' := by
      ext u; simp [or_left_comm]
    rw [heqU] at h1
    have hpairW : inducedSubgraphWeight inst {j, a} =
        inst.vWeight j + inst.vWeight a + inst.eWeight j a :=
      inducedSubgraphWeight_pair_of_lt_adj inst hja hadj_ja
    have hsingW : inducedSubgraphWeight inst {a} = inst.vWeight a :=
      inducedSubgraphWeight_singleton inst a
    rw [inst.getD_vWeightList j, inst.rowEntry_eWeightTable j a]
    linarith
  -- Helper: `degIn (insert j S') a = 1 + degIn S' a` for `a ∈ rightN j`.
  have hdeg_ins_j : ∀ a ∈ rightN inst.g.graph j, ∀ S' : Finset (Fin inst.g.n),
      S' ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) →
      degIn inst.g.graph (insert j S') a = 1 + degIn inst.g.graph S' a := by
    intro a haR S' hS'sub
    have hj_notS' : j ∉ S' := fun h ↦ self_notMem_biUnion_children inst.g.graph j (hS'sub h)
    have hadj_ja : inst.g.graph.Adj a j := ((mem_rightN_iff inst.g.graph).mp haR).2.symm
    rw [← Finset.singleton_union, degIn_union_disjoint inst.g.graph
      (Finset.disjoint_singleton_left.mpr hj_notS'), degIn_singleton_of_adj inst.g.graph hadj_ja]
  -- 1. Specification of `d0Val` at `j`.
  have hbestJ_spec :
      OptSpec (fun S' : Finset (Fin inst.g.n) ↦
          S' ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) ∧
          IsInducedPath inst.g.graph (insert j S'))
        (fun S' ↦ inducedSubgraphWeight inst (insert j S'))
        (optAddInt (inst.vWeightList.getD k 0) (optMax (some 0) (optMax fsj.1 fsj.2))) := by
    obtain ⟨hfs1, hfs2⟩ := pathFoldSingle_spec inst hpeo hk hinv j (Finset.mem_insert_self _ _)
    have h0 : OptSpec (fun S' : Finset (Fin inst.g.n) ↦ S' = ∅)
        (fun S' ↦ netWeight inst S' {j}) (some 0) :=
      ⟨⟨∅, rfl, netWeight_empty_left inst _⟩,
        fun S' h ↦ by subst h; exact le_of_eq (netWeight_empty_left inst _)⟩
    have hcomb := optSpec_optAddInt (inst.vWeightList.getD k 0)
      (optSpec_optMax h0 (optSpec_optMax hfs1 hfs2))
    refine optSpec_congr (fun S' ↦ ?_) (fun S' hS' ↦ ?_) hcomb
    · constructor
      · rintro (rfl | (⟨h1, hP, _⟩ | ⟨h1, hP, _⟩))
        · exact ⟨Finset.empty_subset _, isInducedPath_singleton _ _⟩
        · exact ⟨h1, hP⟩
        · exact ⟨h1, hP⟩
      · rintro ⟨hS'sub, hP⟩
        have hdisj : Disjoint ({j} : Finset (Fin inst.g.n)) S' :=
          Finset.disjoint_singleton_left.mpr (fun h ↦
            self_notMem_biUnion_children inst.g.graph j (hS'sub h))
        have hdx := ((isInducedPath_iff_isInducedTree_and_deg_le_two).mp hP).2 j (by simp)
        have hdj_eq : degIn inst.g.graph (insert j S') j = degIn inst.g.graph S' j := by
          rw [← Finset.singleton_union, degIn_union_disjoint inst.g.graph hdisj,
            degIn_singleton_of_not_adj inst.g.graph (inst.g.graph.loopless.irrefl j), zero_add]
        rw [← degIn_eq_card_filter, hdj_eq] at hdx
        have h012 : degIn inst.g.graph S' j = 0 ∨ degIn inst.g.graph S' j = 1 ∨
            degIn inst.g.graph S' j = 2 := by omega
        rcases h012 with hd0 | hd1 | hd2
        · left
          exact eq_empty_of_isInducedTree_of_degIn_zero inst.g.graph
            (by simpa [Finset.singleton_union] using hP.isInducedTree)
            ⟨j, by simp⟩ hdisj (fun z hz ↦ by rw [Finset.mem_singleton.mp hz]; exact hd0)
        · right; left; exact ⟨hS'sub, hP, hd1⟩
        · right; right; exact ⟨hS'sub, hP, hd2⟩
    · have hS'sub : S' ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) := by
        rcases hS' with rfl | (⟨h1, _, _⟩ | ⟨h1, _, _⟩)
        · exact Finset.empty_subset _
        · exact h1
        · exact h1
      have hlt : ∀ u ∈ S', ∀ x ∈ ({j} : Finset (Fin inst.g.n)), u < x := by
        intro u hu x hx; rw [Finset.mem_singleton.mp hx]
        obtain ⟨c, hc, huc⟩ := Finset.mem_biUnion.mp (hS'sub hu)
        exact lt_of_le_of_lt (mem_elimSub_le inst.g.graph huc) (mem_elimChildren_lt inst.g.graph hc)
      rw [← Finset.singleton_union, inducedSubgraphWeight_union_of_lt inst hlt,
        inducedSubgraphWeight_singleton, inst.getD_vWeightList j]
  have hbestJ_some : optAddInt (inst.vWeightList.getD k 0)
      (optMax (some 0) (optMax fsj.1 fsj.2)) = some bestWithJ := by
    dsimp only [bestWithJ]
    cases optMax fsj.1 fsj.2 with
    | none => simp [optMax_none_right, optAddInt_some]
    | some v => simp [optMax_some, optAddInt_some]
  rw [hbestJ_some] at hbestJ_spec
  have hd0_ach : ∃ S : Finset (Fin inst.g.n), S ⊆ elimSub inst.g.graph j ∧
      IsInducedPath inst.g.graph S ∧ inducedSubgraphWeight inst S = d0Val := by
    rcases list_foldl_max_mem (childrenList inst.adjBits inst.g.n k)
        (fun c ↦ st.1.1.1.getD c 0) bestWithJ with heq | ⟨c, hcL, heq⟩
    · obtain ⟨S', ⟨hS'sub, hS'p⟩, hS'w⟩ := hbestJ_spec.1
      refine ⟨insert j S', ?_, hS'p, hS'w.trans heq.symm⟩
      intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact mem_elimSub_self _ _
      · rw [elimSub_eq]; exact Finset.mem_insert_of_mem (hS'sub hu')
    · obtain ⟨hcn, hc⟩ := (mem_childrenList_iff inst j c).mp hcL
      obtain ⟨S, hSsub, hSp, hSw⟩ := (hspec ⟨c, hcn⟩ (mem_elimChildren_lt inst.g.graph hc)).1
      exact ⟨S, fun u hu ↦ mem_elimSub_of_mem_child inst.g.graph hc (hSsub hu), hSp,
        hSw.trans heq.symm⟩
  have hd0_ub : ∀ S : Finset (Fin inst.g.n), S ⊆ elimSub inst.g.graph j →
      IsInducedPath inst.g.graph S → inducedSubgraphWeight inst S ≤ d0Val := by
    intro S hSsub hSp
    have hmax := list_foldl_max_ge (childrenList inst.adjBits inst.g.n k)
      (fun c ↦ st.1.1.1.getD c 0) bestWithJ
    by_cases hjS : j ∈ S
    · let S' := S.erase j
      have hS'sub : S' ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) := by
        intro u hu; obtain ⟨huj, huS⟩ := Finset.mem_erase.mp hu
        have huSub := hSsub huS; rw [elimSub_eq, Finset.mem_insert] at huSub
        exact huSub.resolve_left huj
      have hS_eq : S = insert j S' := (Finset.insert_erase hjS).symm
      rw [hS_eq]
      exact le_trans (hbestJ_spec.2 S' ⟨hS'sub, hS_eq ▸ hSp⟩) hmax.1
    · obtain ⟨c, hc, hSc⟩ := exists_child_subset_elimSub inst.g.graph hpeo
        (isInducedTree_iff.mp hSp.isInducedTree).connected hSsub hjS
      have hle := (hspec c (mem_elimChildren_lt inst.g.graph hc)).2.1 S hSc hSp
      have hcL : c.val ∈ childrenList inst.adjBits inst.g.n k :=
        (mem_childrenList_iff inst j c.val).mpr ⟨c.isLt, hc⟩
      exact le_trans hle (hmax.2 c.val hcL)
  -- 2. Specifications of `d1_1Row` and `d1_2Row` at `j`.
  have hd1_spec : ∀ a ∈ rightN inst.g.graph j,
      OptSpec (fun S : Finset (Fin inst.g.n) ↦ S ⊆ elimSub inst.g.graph j ∧
          IsInducedPath inst.g.graph (insert a S) ∧ degIn inst.g.graph S a = 1)
        (fun S ↦ netWeight inst S {a}) (d1_1Row.getD a.val none) ∧
      OptSpec (fun S : Finset (Fin inst.g.n) ↦ S ⊆ elimSub inst.g.graph j ∧
          IsInducedPath inst.g.graph (insert a S) ∧ degIn inst.g.graph S a = 2)
        (fun S ↦ netWeight inst S {a}) (d1_2Row.getD a.val none) := by
    intro a haR
    obtain ⟨hja, hadj_ja⟩ := (mem_rightN_iff inst.g.graph).mp haR
    have haB : adjAt inst.adjBits inst.g.n k a.val = true := by
      change adjAt inst.adjBits inst.g.n j.val a.val = true
      rw [adjAt_fin]; exact hadj_ja
    have ha_in : a ∈ insert j (rightN inst.g.graph j) := Finset.mem_insert_of_mem haR
    obtain ⟨hfs1, hfs2⟩ := pathFoldSingle_spec inst hpeo hk hinv a ha_in
    obtain ⟨hfp10, hfp01, hfp11⟩ :=
      pathFoldPair_spec inst hpeo hk hinv j a (Finset.mem_insert_self _ _) ha_in (ne_of_lt hja)
    have h0_ja : OptSpec (fun S' : Finset (Fin inst.g.n) ↦ S' = ∅)
        (fun S' ↦ netWeight inst S' {j, a}) (some 0) :=
      ⟨⟨∅, rfl, netWeight_empty_left inst _⟩,
        fun S' h ↦ by subst h; exact le_of_eq (netWeight_empty_left inst _)⟩
    have hpair_ins_eq : ∀ S' : Finset (Fin inst.g.n), insert a (insert j S') = {j, a} ∪ S' := by
      intro S'; ext u; simp [or_left_comm]
    have hdisj_ja : ∀ S' : Finset (Fin inst.g.n),
        S' ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) →
        Disjoint ({j, a} : Finset (Fin inst.g.n)) S' := by
      intro S' hS'sub; rw [Finset.disjoint_left]
      intro z hzJ hzS
      obtain ⟨c, hc, hzc⟩ := Finset.mem_biUnion.mp (hS'sub hzS)
      have hlt : z < j := lt_of_le_of_lt (mem_elimSub_le inst.g.graph hzc)
        (mem_elimChildren_lt inst.g.graph hc)
      rcases Finset.mem_insert.mp hzJ with rfl | hza
      · exact lt_irrefl _ hlt
      · rw [Finset.mem_singleton.mp hza] at hlt; exact lt_asymm hlt hja
    constructor
    · have hval : d1_1Row.getD a.val none =
          optMax (pathFoldSingle inst.adjBits inst.g.n st.1.1.2 st.1.2 k a.val).1
            (optAddInt (inst.vWeightList.getD k 0 + Cslib.rowEntry inst.eWeightTable k a.val)
              (optMax (some 0)
                (pathFoldPair inst.adjBits inst.g.n st.1.1.2 st.2.1 st.2.2 k k a.val).1.1)) := by
        have hja' : k < a.val := hja
        rw [list_map_range_getD _ inst.g.n a.val none a.isLt]
        simp [hja', haB]
      rw [hval]
      have hoptJ := optSpec_image (fun S' : Finset (Fin inst.g.n) ↦ insert j S')
        (Q := fun S ↦ S ⊆ elimSub inst.g.graph j ∧ j ∈ S ∧
          IsInducedPath inst.g.graph (insert a S) ∧ degIn inst.g.graph S a = 1)
        (g := fun S ↦ netWeight inst S {a})
        (fun S ↦ by
          constructor
          · rintro ⟨hSsub, hjS, hP, hda⟩
            let S' := S.erase j
            have hS'sub : S' ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) := by
              intro u hu; obtain ⟨huj, huS⟩ := Finset.mem_erase.mp hu
              have huSub := hSsub huS; rw [elimSub_eq, Finset.mem_insert] at huSub
              exact huSub.resolve_left huj
            have hSeq : insert j S' = S := Finset.insert_erase hjS
            have hP' : IsInducedPath inst.g.graph ({j, a} ∪ S') := by
              rw [← hpair_ins_eq, hSeq]; exact hP
            have hda' : degIn inst.g.graph S' a = 0 := by
              have := hdeg_ins_j a haR S' hS'sub; rw [hSeq] at this; omega
            have hdj' : degIn inst.g.graph S' j ≤ 1 := by
              have hd := ((isInducedPath_iff_isInducedTree_and_deg_le_two).mp hP').2 j (by simp)
              rw [← degIn_eq_card_filter,
                degIn_union_disjoint inst.g.graph (hdisj_ja S' hS'sub)] at hd
              have hdj_pair : degIn inst.g.graph ({j, a} : Finset (Fin inst.g.n)) j = 1 := by
                rw [degIn_eq_card_filter]
                have hf : ({j, a} : Finset (Fin inst.g.n)).filter (inst.g.graph.Adj j) = {a} := by
                  ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun ⟨hv, ha'⟩ ↦ hv.resolve_left (fun h ↦
                    inst.g.graph.loopless.irrefl j (h ▸ ha')), fun h ↦ ⟨Or.inr h, h ▸ hadj_ja⟩⟩
                rw [hf, Finset.card_singleton]
              omega
            refine ⟨S', ?_, hSeq⟩
            by_cases hd0 : degIn inst.g.graph S' j = 0
            · left
              exact eq_empty_of_isInducedTree_of_degIn_zero inst.g.graph hP'.isInducedTree
                ⟨j, by simp⟩ (hdisj_ja S' hS'sub) (fun z hz ↦ by
                  rcases Finset.mem_insert.mp hz with rfl | hza
                  · exact hd0
                  · rw [Finset.mem_singleton.mp hza]; exact hda')
            · right; exact ⟨hS'sub, hP', by omega, hda'⟩
          · rintro ⟨S', hS', rfl⟩
            rcases hS' with rfl | ⟨hS'sub, hP', _, hda'⟩
            · refine ⟨Finset.singleton_subset_iff.mpr (mem_elimSub_self _ _), by simp,
                by rw [hpair_ins_eq, Finset.union_empty]; exact isInducedPath_pair hadj_ja, ?_⟩
              rw [hdeg_ins_j a haR ∅ (Finset.empty_subset _), degIn_empty]
            · refine ⟨fun u hu ↦ by
                rcases Finset.mem_insert.mp hu with rfl | hu'
                · exact mem_elimSub_self _ _
                · rw [elimSub_eq]; exact Finset.mem_insert_of_mem (hS'sub hu'),
                by simp, by rw [hpair_ins_eq]; exact hP', ?_⟩
              rw [hdeg_ins_j a haR S' hS'sub, hda'])
        (fun S' hS' ↦ by
          have hS'sub : S' ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) :=
            hS'.elim (fun h ↦ h ▸ Finset.empty_subset _) (fun h ↦ h.1)
          exact hnet_ins_j a haR S' hS'sub)
        (optSpec_optAddInt _ (optSpec_optMax h0_ja hfp10))
      refine optSpec_congr (fun S ↦ ?_) (fun _ _ ↦ rfl) (optSpec_optMax hfs1 hoptJ)
      constructor
      · rintro (⟨h1, hP, hda⟩ | ⟨h1, _, hP, hda⟩)
        · exact ⟨fun u hu ↦ by rw [elimSub_eq]; exact Finset.mem_insert_of_mem (h1 hu), hP, hda⟩
        · exact ⟨h1, hP, hda⟩
      · rintro ⟨hSsub, hP, hda⟩
        by_cases hjS : j ∈ S
        · right; exact ⟨hSsub, hjS, hP, hda⟩
        · left
          refine ⟨fun u hu ↦ ?_, hP, hda⟩
          have huSub := hSsub hu; rw [elimSub_eq, Finset.mem_insert] at huSub
          exact huSub.resolve_left (fun h ↦ hjS (h ▸ hu))
    · have hval : d1_2Row.getD a.val none =
          optMax (pathFoldSingle inst.adjBits inst.g.n st.1.1.2 st.1.2 k a.val).2
            (optAddInt (inst.vWeightList.getD k 0 + Cslib.rowEntry inst.eWeightTable k a.val)
              (optMax
                (pathFoldPair inst.adjBits inst.g.n st.1.1.2 st.2.1 st.2.2 k k a.val).1.2
                (pathFoldPair inst.adjBits inst.g.n st.1.1.2 st.2.1 st.2.2 k k a.val).2)) := by
        have hja' : k < a.val := hja
        rw [list_map_range_getD _ inst.g.n a.val none a.isLt]
        simp [hja', haB]
      rw [hval]
      have hoptJ := optSpec_image (fun S' : Finset (Fin inst.g.n) ↦ insert j S')
        (Q := fun S ↦ S ⊆ elimSub inst.g.graph j ∧ j ∈ S ∧
          IsInducedPath inst.g.graph (insert a S) ∧ degIn inst.g.graph S a = 2)
        (g := fun S ↦ netWeight inst S {a})
        (fun S ↦ by
          constructor
          · rintro ⟨hSsub, hjS, hP, hda⟩
            let S' := S.erase j
            have hS'sub : S' ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) := by
              intro u hu; obtain ⟨huj, huS⟩ := Finset.mem_erase.mp hu
              have huSub := hSsub huS; rw [elimSub_eq, Finset.mem_insert] at huSub
              exact huSub.resolve_left huj
            have hSeq : insert j S' = S := Finset.insert_erase hjS
            have hP' : IsInducedPath inst.g.graph ({j, a} ∪ S') := by
              rw [← hpair_ins_eq, hSeq]; exact hP
            have hda' : degIn inst.g.graph S' a = 1 := by
              have := hdeg_ins_j a haR S' hS'sub; rw [hSeq] at this; omega
            have hdj' : degIn inst.g.graph S' j ≤ 1 := by
              have hd := ((isInducedPath_iff_isInducedTree_and_deg_le_two).mp hP').2 j (by simp)
              rw [← degIn_eq_card_filter,
                degIn_union_disjoint inst.g.graph (hdisj_ja S' hS'sub)] at hd
              have hdj_pair : degIn inst.g.graph ({j, a} : Finset (Fin inst.g.n)) j = 1 := by
                rw [degIn_eq_card_filter]
                have hf : ({j, a} : Finset (Fin inst.g.n)).filter (inst.g.graph.Adj j) = {a} := by
                  ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun ⟨hv, ha'⟩ ↦ hv.resolve_left (fun h ↦
                    inst.g.graph.loopless.irrefl j (h ▸ ha')), fun h ↦ ⟨Or.inr h, h ▸ hadj_ja⟩⟩
                rw [hf, Finset.card_singleton]
              omega
            refine ⟨S', ?_, hSeq⟩
            by_cases hd0 : degIn inst.g.graph S' j = 0
            · left; exact ⟨hS'sub, hP', hd0, hda'⟩
            · right; exact ⟨hS'sub, hP', by omega, hda'⟩
          · rintro ⟨S', hS', rfl⟩
            have hS'sub : S' ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) :=
              hS'.elim (fun h ↦ h.1) (fun h ↦ h.1)
            have hP' : IsInducedPath inst.g.graph ({j, a} ∪ S') :=
              hS'.elim (fun h ↦ h.2.1) (fun h ↦ h.2.1)
            have hda' : degIn inst.g.graph S' a = 1 :=
              hS'.elim (fun h ↦ h.2.2.2) (fun h ↦ h.2.2.2)
            refine ⟨fun u hu ↦ by
              rcases Finset.mem_insert.mp hu with rfl | hu'
              · exact mem_elimSub_self _ _
              · rw [elimSub_eq]; exact Finset.mem_insert_of_mem (hS'sub hu'),
              by simp, by rw [hpair_ins_eq]; exact hP', ?_⟩
            rw [hdeg_ins_j a haR S' hS'sub, hda'])
        (fun S' hS' ↦ hnet_ins_j a haR S' (hS'.elim (fun h ↦ h.1) (fun h ↦ h.1)))
        (optSpec_optAddInt _ (optSpec_optMax hfp01 hfp11))
      refine optSpec_congr (fun S ↦ ?_) (fun _ _ ↦ rfl) (optSpec_optMax hfs2 hoptJ)
      constructor
      · rintro (⟨h1, hP, hda⟩ | ⟨h1, _, hP, hda⟩)
        · exact ⟨fun u hu ↦ by rw [elimSub_eq]; exact Finset.mem_insert_of_mem (h1 hu), hP, hda⟩
        · exact ⟨h1, hP, hda⟩
      · rintro ⟨hSsub, hP, hda⟩
        by_cases hjS : j ∈ S
        · right; exact ⟨hSsub, hjS, hP, hda⟩
        · left
          refine ⟨fun u hu ↦ ?_, hP, hda⟩
          have huSub := hSsub hu; rw [elimSub_eq, Finset.mem_insert] at huSub
          exact huSub.resolve_left (fun h ↦ hjS (h ▸ hu))
  -- 3. Specifications of `d2_10Row` and `d2_11Row` at `j`.
  have hd2_spec : ∀ a ∈ rightN inst.g.graph j, ∀ b ∈ rightN inst.g.graph j, a ≠ b →
      OptSpec (fun S : Finset (Fin inst.g.n) ↦ S ⊆ elimSub inst.g.graph j ∧
          IsInducedPath inst.g.graph ({a, b} ∪ S) ∧
          degIn inst.g.graph S a = 1 ∧ degIn inst.g.graph S b = 0)
        (fun S ↦ netWeight inst S {a, b}) (optRowEntry d2_10Row a.val b.val) ∧
      OptSpec (fun S : Finset (Fin inst.g.n) ↦ S ⊆ elimSub inst.g.graph j ∧
          IsInducedPath inst.g.graph ({a, b} ∪ S) ∧
          degIn inst.g.graph S a = 1 ∧ degIn inst.g.graph S b = 1)
        (fun S ↦ netWeight inst S {a, b}) (optRowEntry d2_11Row a.val b.val) := by
    intro a haR b hbR hab
    obtain ⟨hja, hadj_ja⟩ := (mem_rightN_iff inst.g.graph).mp haR
    obtain ⟨hjb, hadj_jb⟩ := (mem_rightN_iff inst.g.graph).mp hbR
    have haB : adjAt inst.adjBits inst.g.n k a.val = true := by
      change adjAt inst.adjBits inst.g.n j.val a.val = true
      rw [adjAt_fin]; exact hadj_ja
    have hbB : adjAt inst.adjBits inst.g.n k b.val = true := by
      change adjAt inst.adjBits inst.g.n j.val b.val = true
      rw [adjAt_fin]; exact hadj_jb
    have hab' : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
    have hja' : k < a.val := hja
    have hjb' : k < b.val := hjb
    have h10e : optRowEntry d2_10Row a.val b.val =
        (pathFoldPair inst.adjBits inst.g.n st.1.1.2 st.2.1 st.2.2 k a.val b.val).1.1 := by
      rw [optRowEntry_optTabulate_of_lt _ a.isLt b.isLt]; simp [hja', hjb', hab', haB, hbB]
    have h11e : optRowEntry d2_11Row a.val b.val =
        (pathFoldPair inst.adjBits inst.g.n st.1.1.2 st.2.1 st.2.2 k a.val b.val).2 := by
      rw [optRowEntry_optTabulate_of_lt _ a.isLt b.isLt]; simp [hja', hjb', hab', haB, hbB]
    rw [h10e, h11e]
    obtain ⟨hfp10, _, hfp11⟩ := pathFoldPair_spec inst hpeo hk hinv a b
      (Finset.mem_insert_of_mem haR) (Finset.mem_insert_of_mem hbR) hab
    have hnot_j : ∀ S : Finset (Fin inst.g.n), S ⊆ elimSub inst.g.graph j →
        IsInducedPath inst.g.graph ({a, b} ∪ S) →
        S ⊆ (elimChildren inst.g.graph j).biUnion (elimSub inst.g.graph) := by
      intro S hSsub hSp
      have hj_notS : j ∉ S := by
        intro hjS
        have hab_adj := rightN_isClique inst.g.graph hpeo j haR hbR hab
        exact not_isInducedTree_of_triangle (Finset.mem_union_right _ hjS)
          (Finset.mem_union_left _ (by simp)) (Finset.mem_union_left _ (by simp))
          hadj_ja hab_adj hadj_jb.symm hSp.isInducedTree
      intro u hu
      have huSub := hSsub hu; rw [elimSub_eq, Finset.mem_insert] at huSub
      exact huSub.resolve_left (fun h ↦ hj_notS (h ▸ hu))
    constructor
    · refine optSpec_congr (fun S ↦ ?_) (fun _ _ ↦ rfl) hfp10
      exact ⟨fun ⟨h1, hP, hd1, hd2⟩ ↦ ⟨fun u hu ↦ by
        rw [elimSub_eq]; exact Finset.mem_insert_of_mem (h1 hu), hP, hd1, hd2⟩,
        fun ⟨h1, hP, hd1, hd2⟩ ↦ ⟨hnot_j S h1 hP, hP, hd1, hd2⟩⟩
    · refine optSpec_congr (fun S ↦ ?_) (fun _ _ ↦ rfl) hfp11
      exact ⟨fun ⟨h1, hP, hd1, hd2⟩ ↦ ⟨fun u hu ↦ by
        rw [elimSub_eq]; exact Finset.mem_insert_of_mem (h1 hu), hP, hd1, hd2⟩,
        fun ⟨h1, hP, hd1, hd2⟩ ↦ ⟨hnot_j S h1 hP, hP, hd1, hd2⟩⟩
  -- Assemble all components of `PathDPInv inst (k + 1)`.
  have hstep_eq : pathDPStep inst.adjBits inst.g.n inst.vWeightList inst.eWeightTable st k =
      (((st.1.1.1 ++ [d0Val], st.1.1.2 ++ [d1_1Row]), st.1.2 ++ [d1_2Row]),
        (st.2.1 ++ [d2_10Row], st.2.2 ++ [d2_11Row])) := rfl
  rw [hstep_eq]
  refine ⟨by simp [hl0], by simp [hl11], by simp [hl12],
    by simp [hl21], by simp [hl22], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro row hrow; simp only [List.mem_append, List.mem_singleton] at hrow
    rcases hrow with h | rfl
    · exact hr11 row h
    · simp [d1_1Row]
  · intro row hrow; simp only [List.mem_append, List.mem_singleton] at hrow
    rcases hrow with h | rfl
    · exact hr12 row h
    · simp [d1_2Row]
  · intro mat hmat; simp only [List.mem_append, List.mem_singleton] at hmat
    rcases hmat with h | rfl
    · exact hm21 mat h
    · exact ⟨length_optTabulate _ _ _, fun _ hr ↦ length_of_mem_optTabulate hr⟩
  · intro mat hmat; simp only [List.mem_append, List.mem_singleton] at hmat
    rcases hmat with h | rfl
    · exact hm22 mat h
    · exact ⟨length_optTabulate _ _ _, fun _ hr ↦ length_of_mem_optTabulate hr⟩
  · intro z hz; simp only [List.mem_append, List.mem_singleton] at hz
    rcases hz with h | rfl
    · exact hb0 z h
    · obtain ⟨S, _, _, hSw⟩ := hd0_ach
      rw [← hSw]; exact inducedSubgraphWeight_natAbs_le inst S
  · intro row hrow o ho z hz; simp only [List.mem_append, List.mem_singleton] at hrow
    rcases hrow with h | rfl
    · exact hb11 row h o ho z hz
    · dsimp only [d1_1Row] at ho
      obtain ⟨a, ha_rng, rfl⟩ := List.mem_map.mp ho
      have ha_lt : a < inst.g.n := List.mem_range.mp ha_rng
      by_cases hcond : k < a ∧ adjAt inst.adjBits inst.g.n k a = true
      · have haR : ⟨a, ha_lt⟩ ∈ rightN inst.g.graph j := by
          rw [mem_rightN_iff]; refine ⟨hcond.1, ?_⟩
          have := hcond.2; change adjAt inst.adjBits inst.g.n j.val a = true at this
          rwa [adjAt_fin inst j ⟨a, ha_lt⟩] at this
        have hspec1 := (hd1_spec ⟨a, ha_lt⟩ haR).1
        have hget : d1_1Row.getD a none = some z :=
          (list_map_range_getD _ inst.g.n a none ha_lt).trans hz
        change OptSpec _ _ (d1_1Row.getD a none) at hspec1
        rw [hget] at hspec1
        obtain ⟨S, ⟨hSsub, _, _⟩, hSw⟩ := hspec1.1
        have hdisj : Disjoint S {⟨a, ha_lt⟩} := Finset.disjoint_singleton_right.mpr fun h ↦
          not_lt_of_ge (mem_elimSub_le inst.g.graph (hSsub h)) hcond.1
        have hbound := netWeight_natAbs_le inst S {⟨a, ha_lt⟩} hdisj
        dsimp only at hSw; rw [hSw] at hbound; exact hbound
      · rw [ite_eq_right] at hz
        · cases hz
        · intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hcond h
  · intro row hrow o ho z hz; simp only [List.mem_append, List.mem_singleton] at hrow
    rcases hrow with h | rfl
    · exact hb12 row h o ho z hz
    · dsimp only [d1_2Row] at ho
      obtain ⟨a, ha_rng, rfl⟩ := List.mem_map.mp ho
      have ha_lt : a < inst.g.n := List.mem_range.mp ha_rng
      by_cases hcond : k < a ∧ adjAt inst.adjBits inst.g.n k a = true
      · have haR : ⟨a, ha_lt⟩ ∈ rightN inst.g.graph j := by
          rw [mem_rightN_iff]; refine ⟨hcond.1, ?_⟩
          have := hcond.2; change adjAt inst.adjBits inst.g.n j.val a = true at this
          rwa [adjAt_fin inst j ⟨a, ha_lt⟩] at this
        have hspec2 := (hd1_spec ⟨a, ha_lt⟩ haR).2
        have hget : d1_2Row.getD a none = some z :=
          (list_map_range_getD _ inst.g.n a none ha_lt).trans hz
        change OptSpec _ _ (d1_2Row.getD a none) at hspec2
        rw [hget] at hspec2
        obtain ⟨S, ⟨hSsub, _, _⟩, hSw⟩ := hspec2.1
        have hdisj : Disjoint S {⟨a, ha_lt⟩} := Finset.disjoint_singleton_right.mpr fun h ↦
          not_lt_of_ge (mem_elimSub_le inst.g.graph (hSsub h)) hcond.1
        have hbound := netWeight_natAbs_le inst S {⟨a, ha_lt⟩} hdisj
        dsimp only at hSw; rw [hSw] at hbound; exact hbound
      · rw [ite_eq_right] at hz
        · cases hz
        · intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hcond h
  · intro mat hmat row hrow o ho z hz
    simp only [List.mem_append, List.mem_singleton] at hmat
    rcases hmat with h | rfl
    · exact hb21 mat h row hrow o ho z hz
    · dsimp only [d2_10Row] at hrow
      rw [optTabulate_formula] at hrow
      obtain ⟨a, ha_rng, rfl⟩ := List.mem_map.mp hrow
      obtain ⟨b, hb_rng, rfl⟩ := List.mem_map.mp ho
      have ha : a < inst.g.n := List.mem_range.mp ha_rng
      have hb : b < inst.g.n := List.mem_range.mp hb_rng
      by_cases hcond : (k < a ∧ k < b ∧ a ≠ b) ∧
          adjAt inst.adjBits inst.g.n k a = true ∧ adjAt inst.adjBits inst.g.n k b = true
      · have haR : ⟨a, ha⟩ ∈ rightN inst.g.graph j := by
          rw [mem_rightN_iff]; refine ⟨hcond.1.1, ?_⟩
          have := hcond.2.1; change adjAt inst.adjBits inst.g.n j.val a = true at this
          rwa [adjAt_fin inst j ⟨a, ha⟩] at this
        have hbR : ⟨b, hb⟩ ∈ rightN inst.g.graph j := by
          rw [mem_rightN_iff]; refine ⟨hcond.1.2.1, ?_⟩
          have := hcond.2.2; change adjAt inst.adjBits inst.g.n j.val b = true at this
          rwa [adjAt_fin inst j ⟨b, hb⟩] at this
        have hab : (⟨a, ha⟩ : Fin inst.g.n) ≠ ⟨b, hb⟩ := fun h ↦ hcond.1.2.2 (congrArg Fin.val h)
        have hsp := (hd2_spec ⟨a, ha⟩ haR ⟨b, hb⟩ hbR hab).1
        have hget : optRowEntry d2_10Row a b = some z :=
          (optRowEntry_optTabulate_of_lt _ ha hb).trans hz
        change OptSpec _ _ (optRowEntry d2_10Row a b) at hsp
        rw [hget] at hsp
        obtain ⟨S, ⟨hSsub, _, _, _⟩, hSw⟩ := hsp.1
        have hdisj : Disjoint S {⟨a, ha⟩, ⟨b, hb⟩} := by
          rw [Finset.disjoint_right]; intro x hx hxS
          have hle := mem_elimSub_le inst.g.graph (hSsub hxS)
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact not_lt_of_ge hle hcond.1.1
          · rw [Finset.mem_singleton.mp hx'] at hle; exact not_lt_of_ge hle hcond.1.2.1
        have hbound := netWeight_natAbs_le inst S {⟨a, ha⟩, ⟨b, hb⟩} hdisj
        dsimp only at hSw; rw [hSw] at hbound; exact hbound
      · rw [ite_eq_right] at hz
        · cases hz
        · intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact hcond ⟨h.1.1, h.1.2, h.2⟩
  · intro mat hmat row hrow o ho z hz
    simp only [List.mem_append, List.mem_singleton] at hmat
    rcases hmat with h | rfl
    · exact hb22 mat h row hrow o ho z hz
    · dsimp only [d2_11Row] at hrow
      rw [optTabulate_formula] at hrow
      obtain ⟨a, ha_rng, rfl⟩ := List.mem_map.mp hrow
      obtain ⟨b, hb_rng, rfl⟩ := List.mem_map.mp ho
      have ha : a < inst.g.n := List.mem_range.mp ha_rng
      have hb : b < inst.g.n := List.mem_range.mp hb_rng
      by_cases hcond : (k < a ∧ k < b ∧ a ≠ b) ∧
          adjAt inst.adjBits inst.g.n k a = true ∧ adjAt inst.adjBits inst.g.n k b = true
      · have haR : ⟨a, ha⟩ ∈ rightN inst.g.graph j := by
          rw [mem_rightN_iff]; refine ⟨hcond.1.1, ?_⟩
          have := hcond.2.1; change adjAt inst.adjBits inst.g.n j.val a = true at this
          rwa [adjAt_fin inst j ⟨a, ha⟩] at this
        have hbR : ⟨b, hb⟩ ∈ rightN inst.g.graph j := by
          rw [mem_rightN_iff]; refine ⟨hcond.1.2.1, ?_⟩
          have := hcond.2.2; change adjAt inst.adjBits inst.g.n j.val b = true at this
          rwa [adjAt_fin inst j ⟨b, hb⟩] at this
        have hab : (⟨a, ha⟩ : Fin inst.g.n) ≠ ⟨b, hb⟩ := fun h ↦ hcond.1.2.2 (congrArg Fin.val h)
        have hsp := (hd2_spec ⟨a, ha⟩ haR ⟨b, hb⟩ hbR hab).2
        have hget : optRowEntry d2_11Row a b = some z :=
          (optRowEntry_optTabulate_of_lt _ ha hb).trans hz
        change OptSpec _ _ (optRowEntry d2_11Row a b) at hsp
        rw [hget] at hsp
        obtain ⟨S, ⟨hSsub, _, _, _⟩, hSw⟩ := hsp.1
        have hdisj : Disjoint S {⟨a, ha⟩, ⟨b, hb⟩} := by
          rw [Finset.disjoint_right]; intro x hx hxS
          have hle := mem_elimSub_le inst.g.graph (hSsub hxS)
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact not_lt_of_ge hle hcond.1.1
          · rw [Finset.mem_singleton.mp hx'] at hle; exact not_lt_of_ge hle hcond.1.2.1
        have hbound := netWeight_natAbs_le inst S {⟨a, ha⟩, ⟨b, hb⟩} hdisj
        dsimp only at hSw; rw [hSw] at hbound; exact hbound
      · rw [ite_eq_right] at hz
        · cases hz
        · intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact hcond ⟨h.1.1, h.1.2, h.2⟩
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hieq
    · have h0 : (st.1.1.1 ++ [d0Val]).getD i.val 0 = st.1.1.1.getD i.val 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [hl0]; omega),
          List.getElem_append_left (by omega), ← List.getD_eq_getElem _ _ (by omega)]
      have h11 : ∀ a : ℕ, optRowEntry (st.1.1.2 ++ [d1_1Row]) i.val a =
          optRowEntry st.1.1.2 i.val a := by
        intro a
        have hrow_eq : (st.1.1.2 ++ [d1_1Row]).getD i.val [] = st.1.1.2.getD i.val [] := by
          rw [List.getD_eq_getElem _ _ (by simp [hl11]; omega),
            List.getElem_append_left (by omega), ← List.getD_eq_getElem _ _ (by omega)]
        rw [optRowEntry_apply, optRowEntry_apply, hrow_eq]
      have h12 : ∀ a : ℕ, optRowEntry (st.1.2 ++ [d1_2Row]) i.val a =
          optRowEntry st.1.2 i.val a := by
        intro a
        have hrow_eq : (st.1.2 ++ [d1_2Row]).getD i.val [] = st.1.2.getD i.val [] := by
          rw [List.getD_eq_getElem _ _ (by simp [hl12]; omega),
            List.getElem_append_left (by omega), ← List.getD_eq_getElem _ _ (by omega)]
        rw [optRowEntry_apply, optRowEntry_apply, hrow_eq]
      have h21 : ∀ a b : ℕ, optRowEntry ((st.2.1 ++ [d2_10Row]).getD i.val []) a b =
          optRowEntry (st.2.1.getD i.val []) a b := by
        intro a b
        have hmat_eq : (st.2.1 ++ [d2_10Row]).getD i.val [] = st.2.1.getD i.val [] := by
          rw [List.getD_eq_getElem _ _ (by simp [hl21]; omega),
            List.getElem_append_left (by omega), ← List.getD_eq_getElem _ _ (by omega)]
        rw [hmat_eq]
      have h22 : ∀ a b : ℕ, optRowEntry ((st.2.2 ++ [d2_11Row]).getD i.val []) a b =
          optRowEntry (st.2.2.getD i.val []) a b := by
        intro a b
        have hmat_eq : (st.2.2 ++ [d2_11Row]).getD i.val [] = st.2.2.getD i.val [] := by
          rw [List.getD_eq_getElem _ _ (by simp [hl22]; omega),
            List.getElem_append_left (by omega), ← List.getD_eq_getElem _ _ (by omega)]
        rw [hmat_eq]
      simpa only [h0, h11, h12, h21, h22] using hspec i hilt
    · have hij : i = j := Fin.ext hieq
      subst hij
      have h0 : (st.1.1.1 ++ [d0Val]).getD j.val 0 = d0Val := by
        rw [hieq, List.getD_eq_getElem _ _ (by simp [hl0]), List.getElem_append_right (by omega)]
        simp [hl0]
      have h11 : ∀ a : ℕ, optRowEntry (st.1.1.2 ++ [d1_1Row]) j.val a = d1_1Row.getD a none := by
        intro a
        have hrow_eq : (st.1.1.2 ++ [d1_1Row]).getD j.val [] = d1_1Row := by
          rw [hieq, List.getD_eq_getElem _ _ (by simp [hl11]), List.getElem_append_right (by omega)]
          simp [hl11]
        rw [optRowEntry_apply, hrow_eq]
      have h12 : ∀ a : ℕ, optRowEntry (st.1.2 ++ [d1_2Row]) j.val a = d1_2Row.getD a none := by
        intro a
        have hrow_eq : (st.1.2 ++ [d1_2Row]).getD j.val [] = d1_2Row := by
          rw [hieq, List.getD_eq_getElem _ _ (by simp [hl12]), List.getElem_append_right (by omega)]
          simp [hl12]
        rw [optRowEntry_apply, hrow_eq]
      have h21 : ∀ a b : ℕ, optRowEntry ((st.2.1 ++ [d2_10Row]).getD j.val []) a b =
          optRowEntry d2_10Row a b := by
        intro a b
        have hmat_eq : (st.2.1 ++ [d2_10Row]).getD j.val [] = d2_10Row := by
          rw [hieq, List.getD_eq_getElem _ _ (by simp [hl21]), List.getElem_append_right (by omega)]
          simp [hl21]
        rw [hmat_eq]
      have h22 : ∀ a b : ℕ, optRowEntry ((st.2.2 ++ [d2_11Row]).getD j.val []) a b =
          optRowEntry d2_11Row a b := by
        intro a b
        have hmat_eq : (st.2.2 ++ [d2_11Row]).getD j.val [] = d2_11Row := by
          rw [hieq, List.getD_eq_getElem _ _ (by simp [hl22]), List.getElem_append_right (by omega)]
          simp [hl22]
        rw [hmat_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [h0] using hd0_ach
      · simpa only [h0] using hd0_ub
      · intro a haR; simpa only [h11, h12] using hd1_spec a haR
      · intro a haR b hbR hab; simpa only [h21, h22] using hd2_spec a haR b hbR hab

/-- Prefix invariant holds for every prefix `take k (List.range n)` of `pathDP`. -/
theorem pathDPInv_take (inst : WeightedGraphInstance) (hpeo : IsIdentityPEO inst.g.graph)
    (k : ℕ) (hk : k ≤ inst.g.n) :
    PathDPInv inst k
      (((List.range inst.g.n).take k).foldl
        (pathDPStep inst.adjBits inst.g.n inst.vWeightList inst.eWeightTable)
        ((([], []), []), ([], []))) := by
  induction k with
  | zero =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      by simp, by simp, fun _ h ↦ by omega⟩
  | succ k ih =>
    have hlt : k < inst.g.n := hk
    have htake : (List.range inst.g.n).take (k + 1) = (List.range inst.g.n).take k ++ [k] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp [List.getElem_range]
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact pathDPStep_preserves inst hpeo hlt (ih (Nat.le_of_succ_le hk))

/-- **Exact optimality of `pathDPMax` on identity-PEO weighted graphs**. -/
theorem pathDPMax_spec (inst : WeightedGraphInstance) (hpeo : IsIdentityPEO inst.g.graph) :
    match pathDPMax inst.adjBits inst.g.n inst.vWeightList inst.eWeightTable with
    | none => inst.g.n = 0
    | some M =>
      0 < inst.g.n ∧
      (∃ W : Finset (Fin inst.g.n), IsInducedPath inst.g.graph W ∧
        inducedSubgraphWeight inst W = M) ∧
      (∀ W : Finset (Fin inst.g.n), IsInducedPath inst.g.graph W →
        inducedSubgraphWeight inst W ≤ M) := by
  rw [pathDPMax_formula]
  by_cases hn0 : inst.g.n = 0
  · rw [ite_eq_left hn0]; exact hn0
  · rw [ite_eq_right hn0]
    have hpos : 0 < inst.g.n := Nat.pos_of_ne_zero hn0
    have hinv : PathDPInv inst inst.g.n
        (pathDP inst.adjBits inst.g.n inst.vWeightList inst.eWeightTable) := by
      simpa [pathDP_formula] using pathDPInv_take inst hpeo inst.g.n le_rfl
    set st := pathDP inst.adjBits inst.g.n inst.vWeightList inst.eWeightTable
    have hspec := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨hpos, ?_, ?_⟩
    · rcases list_foldl_max_mem (rootsList inst.adjBits inst.g.n)
          (fun r ↦ st.1.1.1.getD r 0) (st.1.1.1.getD (inst.g.n - 1) 0) with heq | ⟨r, hrL, heq⟩
      · obtain ⟨W, _, hWp, hWw⟩ := (hspec ⟨inst.g.n - 1, by omega⟩ (by omega)).1
        exact ⟨W, hWp, hWw.trans heq.symm⟩
      · obtain ⟨hrn, _⟩ := (mem_rootsList_iff inst r).mp hrL
        obtain ⟨W, _, hWp, hWw⟩ := (hspec ⟨r, hrn⟩ hrn).1
        exact ⟨W, hWp, hWw.trans heq.symm⟩
    · intro W hWp
      obtain ⟨r, hr, hWr⟩ := exists_unique_root_subset_elimSub inst.g.graph hpeo
        (isInducedTree_iff.mp hWp.isInducedTree).connected
      have hle := (hspec r r.isLt).2.1 W hWr hWp
      have hrL : r.val ∈ rootsList inst.adjBits inst.g.n :=
        (mem_rootsList_iff inst r.val).mpr ⟨r.isLt, hr⟩
      exact le_trans hle (list_foldl_max_ge (rootsList inst.adjBits inst.g.n)
        (fun r ↦ st.1.1.1.getD r 0) (st.1.1.1.getD (inst.g.n - 1) 0) |>.2 r.val hrL)

/-- **Exact specification of `maxWeightInducedPathOpt`** for every finite weighted graph `inst`:
returns `some M` iff `inst.g.graph.IsChordal ∧ 0 < inst.g.n`, in which case `M` is the exact
maximum vertex-plus-edge weight of a nonempty induced path in `inst`. -/
theorem maxWeightInducedPathOpt_spec (inst : WeightedGraphInstance) :
    match maxWeightInducedPathOpt inst with
    | none => ¬ (inst.g.graph.IsChordal ∧ 0 < inst.g.n)
    | some M =>
      inst.g.graph.IsChordal ∧ 0 < inst.g.n ∧
      (∃ W : Finset (Fin inst.g.n), IsInducedPath inst.g.graph W ∧
        inducedSubgraphWeight inst W = M) ∧
      (∀ W : Finset (Fin inst.g.n), IsInducedPath inst.g.graph W →
        inducedSubgraphWeight inst W ≤ M) := by
  rw [maxWeightInducedPathOpt_formula]
  dsimp only
  set ord := findPEO inst.adjBits inst.g.n
  by_cases hlen : ord.length = inst.g.n
  · rw [ite_eq_left hlen]
    have hch : inst.g.graph.IsChordal := (findPEO_length_eq_iff_isChordal inst.g).mp hlen
    obtain ⟨_, _, σ0, hσ0, hpeo0⟩ := findPEO_isPerfectElimination inst.g hlen
    let σ : Fin inst.g.n ≃ Fin inst.g.n :=
      (finCongr (Fintype.card_fin inst.g.n).symm).trans σ0
    have hσ : ∀ i : Fin inst.g.n, (σ i).val = ord.getD i.val 0 := fun i ↦ hσ0 i
    let inst' := reindexInstance inst σ
    have hpeo : IsIdentityPEO inst'.g.graph := by
      intro i j k hij hik hjk hadj1 hadj2
      exact SimpleGraph.isPerfectElimination_iff.mp hpeo0
        (i := i.cast (Fintype.card_fin inst.g.n).symm)
        (j := j.cast (Fintype.card_fin inst.g.n).symm)
        (k := k.cast (Fintype.card_fin inst.g.n).symm)
        hij hik
        (fun h' ↦ hjk (Fin.ext (congrArg (fun x : Fin (Fintype.card (Fin inst.g.n)) ↦ x.val) h')))
        hadj1 hadj2
    rw [reindexAdjBits_eq_adjBits inst ord σ hσ, reindexVWeight_eq inst ord σ hσ,
      reindexEWeight_eq inst ord σ hσ]
    have hspec := pathDPMax_spec inst' hpeo
    have hres_eq : pathDPMax (reindexInstance inst σ).adjBits inst.g.n
        (reindexInstance inst σ).vWeightList (reindexInstance inst σ).eWeightTable =
        pathDPMax inst'.adjBits inst'.g.n inst'.vWeightList inst'.eWeightTable := rfl
    rw [hres_eq]
    cases hres : pathDPMax inst'.adjBits inst'.g.n inst'.vWeightList inst'.eWeightTable with
    | none =>
      rw [hres] at hspec
      intro ⟨_, hpos⟩
      exact absurd hspec (Nat.ne_of_gt hpos)
    | some M =>
      rw [hres] at hspec
      obtain ⟨hpos, ⟨W', hW'p, hW'w⟩, hmax'⟩ := hspec
      refine ⟨hch, hpos, ?_, ?_⟩
      · refine ⟨W'.map σ.toEmbedding, ?_, ?_⟩
        · obtain ⟨m, hm, ⟨e⟩⟩ := isInducedPath_iff.mp hW'p
          have hiso : inst'.g.graph.induce (W' : Set (Fin inst'.g.n)) ≃g
              inst.g.graph.induce ((W'.map σ.toEmbedding : Finset (Fin inst.g.n)) :
                Set (Fin inst.g.n)) :=
            { toFun := fun x ↦ ⟨σ x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
              invFun := fun y ↦ ⟨σ.symm y.1, by
                obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp y.2
                have : σ.symm y.1 = a := by rw [← hae]; exact σ.symm_apply_apply a
                exact this ▸ ha⟩
              left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
              right_inv := fun y ↦ Subtype.ext (σ.apply_symm_apply y.1)
              map_rel_iff' := Iff.rfl }
          exact isInducedPath_iff.mpr ⟨m, hm, ⟨e.trans hiso⟩⟩
        · rw [← inducedSubgraphWeight_reindex inst σ W']; exact hW'w
      · intro W hWp
        let W' : Finset (Fin inst.g.n) := W.map σ.symm.toEmbedding
        have hW_eq : W'.map σ.toEmbedding = W := by
          ext x
          rw [Finset.mem_map]
          constructor
          · rintro ⟨y, hy, rfl⟩
            obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp hy
            rw [← hzy]; simpa using hz
          · intro hx
            exact ⟨σ.symm x, Finset.mem_map.mpr ⟨x, hx, rfl⟩, σ.apply_symm_apply x⟩
        have hW'p : IsInducedPath inst'.g.graph W' := by
          obtain ⟨m, hm, ⟨e⟩⟩ := isInducedPath_iff.mp hWp
          have hiso : inst.g.graph.induce (W : Set (Fin inst.g.n)) ≃g
              inst'.g.graph.induce (W' : Set (Fin inst.g.n)) :=
            { toFun := fun x ↦ ⟨σ.symm x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
              invFun := fun y ↦ ⟨σ y.1, by
                obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp y.2
                have : σ y.1 = a := by rw [← hae]; exact σ.apply_symm_apply a
                exact this ▸ ha⟩
              left_inv := fun x ↦ Subtype.ext (σ.apply_symm_apply x.1)
              right_inv := fun y ↦ Subtype.ext (σ.symm_apply_apply y.1)
              map_rel_iff' := by
                intro a b
                change inst.g.adj (σ (σ.symm a.1)) (σ (σ.symm b.1)) = true ↔
                  inst.g.adj a.1 b.1 = true
                simp }
          exact isInducedPath_iff.mpr ⟨m, hm, ⟨e.trans hiso⟩⟩
        rw [← hW_eq, ← inducedSubgraphWeight_reindex inst σ W']
        exact hmax' W' hW'p
  · rw [ite_eq_right hlen]
    intro ⟨hch, _⟩
    exact hlen ((findPEO_length_eq_iff_isChordal inst.g).mpr hch)

end Papers.arxiv_2512_08554
