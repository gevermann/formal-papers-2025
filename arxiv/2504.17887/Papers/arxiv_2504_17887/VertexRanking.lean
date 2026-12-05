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

public import Papers.arxiv_2504_17887.VertexRankingSpine

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Linear-Time Optimal Vertex Ranking and Recursion Base

This module formalizes Section 3.2 (`Corollary vertexRankingCorollary`) and Section 3.4
(`Lemma baseOfRecursion`) of Michał Szyfelbein, *"Searching in trees with $k$-up-modular cost
functions"* (arXiv:2504.17887), unconditionally under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2504_17887.rankingBasedDT`: wrapper on `(T, S)` invoking `rankingBasedDTOnRooted`
  on a spanning rooted tree of `T[S]`.

## Main results

- `Papers.arxiv_2504_17887.vertexRankingCorollary`: `Corollary vertexRankingCorollary`
  (`main.tex:274-276`): `rankingBasedDTOnRooted` constructs an optimal uniform-cost decision tree
  of depth at most `⌊log₂ |S|⌋ + 1` in `≤ 30 * |S|` operations (`O(n)` time).
- `Papers.arxiv_2504_17887.baseOfRecursion`: `Lemma baseOfRecursion` (`main.tex:340-363`):
  in the recursion base (`b ≤ 1 / log₂ n` or all vertices heavy), `COST_D(𝒯) ≤ 2 · OPT(T)`.

All proofs rely strictly on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_17887

open SimpleGraph Cslib.Algorithms.Lean

section BuildSpineAndCorollary

variable {V : Type*}

/-- Main invariant and linear-time theorem for `buildSpineM`:
for any spanning rooted tree `R` of `T[S]`, `buildSpineM R` computes `(greedyMask R, sp, S.card)`
satisfying `SpineInv T hT R (greedyLabel · R) sp` and the amortized linear-time bound
`(buildSpineM R).time + 2 * sp.length + 2 * (Nat.log 2 S.card + 2) ≤ 30 * S.card - 14`. -/
theorem buildSpineM_spec [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} {R : SearchTree V} (hR : IsSpanningRootedTree T S R) :
    let res := buildSpineM R
    res.ret.1 = greedyMask R ∧
    res.ret.2.2 = S.card ∧
    SpineInv T hT R (fun x ↦ greedyLabel x R) res.ret.2.1 ∧
    res.time + 2 * res.ret.2.1.length + 2 * (Nat.log 2 S.card + 2) + 14 ≤ 30 * S.card := by
  induction R using SearchTree.ind generalizing S with
  | h v cs ih =>
    obtain ⟨hvS, hcs, hnd_v, _⟩ := hR.node_spec hT
    have hverts := (isSpanningRootedTree_iff.mp hR).1
    have hnd := (isSpanningRootedTree_iff.mp hR).2.1
    obtain ⟨hvnot, hcs_nd, hpw_disj⟩ := SearchTree.nodupVerts_node_iff.mp hnd
    have hS := hR.isSubtreeSet
    obtain ⟨hzr, hmask_R, _⟩ := greedyLabel_spec hT hR
    -- Step 1: Collect IH over `cs` and characterize `buildSpineListM cs`.
    have hlist : ∀ l : List (SearchTree V), (∀ c ∈ l, c ∈ cs) →
        (buildSpineListM l).ret = l.map (fun c ↦ (buildSpineM c).ret) ∧
        (buildSpineListM l).time = (l.map fun c ↦ (buildSpineM c).time).sum + 1 := by
      intro l hl
      induction l with
      | nil =>
        simp [buildSpineListM_nil]
      | cons a l ihL =>
        obtain ⟨hretL, htmL⟩ := ihL (fun c hc ↦ hl c (List.mem_cons_of_mem _ hc))
        obtain ⟨hretC, htmC⟩ := buildSpineListM_cons a l
        rw [hretC, htmC, hretL, htmL]
        refine ⟨rfl, ?_⟩
        simp only [List.map_cons, List.sum_cons]
        omega
    obtain ⟨hbl_ret, hbl_time⟩ := hlist cs (fun _ h ↦ h)
    have hih : ∀ c ∈ cs,
        (buildSpineM c).ret.1 = greedyMask c ∧
        (buildSpineM c).ret.2.2 = c.verts.card ∧
        SpineInv T hT c (fun x ↦ greedyLabel x c) (buildSpineM c).ret.2.1 ∧
        (buildSpineM c).time + 2 * (buildSpineM c).ret.2.1.length +
          2 * (Nat.log 2 c.verts.card + 2) + 14 ≤ 30 * c.verts.card :=
      fun c hc ↦ ih c hc (hcs c hc).2.2
    -- Relate `foldChildInfoM (buildSpineListM cs).ret` to `greedyChildMasks cs` and `S.card`.
    have hfold_info : ∀ l : List (SearchTree V), (∀ c ∈ l, c ∈ cs) →
        (foldChildInfoM (l.map fun c ↦ (buildSpineM c).ret)).ret =
          ((greedyChildMasks l).1, (greedyChildMasks l).2, (l.map fun c ↦ c.verts.card).sum) := by
      intro l hl
      induction l with
      | nil =>
        simp [foldChildInfoM_nil, greedyChildMasks_nil]
      | cons a l ihL =>
        have ha := hl a List.mem_cons_self
        have hrest := ihL (fun c hc ↦ hl c (List.mem_cons_of_mem _ hc))
        rw [List.map_cons, show (buildSpineM a).ret =
            ((buildSpineM a).ret.1, (buildSpineM a).ret.2.1, (buildSpineM a).ret.2.2) from rfl,
          foldChildInfoM_cons, greedyChildMasks_cons, hrest, (hih a ha).1, (hih a ha).2.1]
        simp only [List.map_cons, List.sum_cons]
    have hcard_S : S.card = (cs.map fun c ↦ c.verts.card).sum + 1 := by
      rw [← hverts]
      have hmem_foldr : ∀ (l : List (SearchTree V)) (x : V),
          x ∈ l.foldr (fun c acc ↦ c.verts ∪ acc) (∅ : Finset V) ↔ ∃ c ∈ l, x ∈ c.verts := by
        intro l x
        induction l with
        | nil => simp
        | cons b l'' ih'' =>
          simp only [List.foldr_cons, Finset.mem_union, ih'', List.mem_cons]
          exact ⟨fun h ↦ h.elim (fun hb ↦ ⟨b, Or.inl rfl, hb⟩)
              (fun ⟨c, hc, hxc⟩ ↦ ⟨c, Or.inr hc, hxc⟩),
            fun ⟨c, hc, hxc⟩ ↦ hc.elim (fun h ↦ Or.inl (h ▸ hxc))
              (fun h ↦ Or.inr ⟨c, h, hxc⟩)⟩
      have hdisj_sum : ∀ l : List (SearchTree V),
          l.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.verts c₂.verts) →
          (l.foldr (fun c acc ↦ c.verts ∪ acc) (∅ : Finset V)).card =
            (l.map fun c ↦ c.verts.card).sum := by
        intro l hpwL
        induction l with
        | nil => simp
        | cons a l ihL =>
          rw [List.pairwise_cons] at hpwL
          simp only [List.foldr_cons, List.map_cons, List.sum_cons]
          have hdisj : Disjoint a.verts (l.foldr (fun c acc ↦ c.verts ∪ acc) (∅ : Finset V)) := by
            rw [Finset.disjoint_left]
            intro x hxa hxU
            obtain ⟨c, hc, hxc⟩ := (hmem_foldr l x).mp hxU
            exact Finset.disjoint_left.mp (hpwL.1 c hc) hxa hxc
          rw [Finset.card_union_of_disjoint hdisj, ihL hpwL.2]
      have hverts_eq : (SearchTree.node v cs).verts =
          insert v (cs.foldr (fun c acc ↦ c.verts ∪ acc) (∅ : Finset V)) := by
        ext x
        rw [SearchTree.mem_verts_node_iff, Finset.mem_insert, hmem_foldr]
      have hv_not_U : v ∉ cs.foldr (fun c acc ↦ c.verts ∪ acc) (∅ : Finset V) := by
        intro hvU
        obtain ⟨c, hc, hvc⟩ := (hmem_foldr cs v).mp hvU
        exact hvnot (SearchTree.mem_vertsList_iff.mpr ⟨c, hc, hvc⟩)
      rw [hverts_eq, Finset.card_insert_of_notMem hv_not_U, hdisj_sum cs hpw_disj]
    set u := (greedyChildMasks cs).1
    set col := (greedyChildMasks cs).2
    set r := chooseGreedyLabel u col
    have hv_lbl : greedyLabel v (.node v cs) = r := greedyLabel_root v cs
    have hinfo := hfold_info cs (fun _ h ↦ h)
    -- Analyze `splitAndFoldChildrenM r (buildSpineListM cs).ret`.
    set childRes := (buildSpineListM cs).ret
    have hsf_spec : ∀ l : List (SearchTree V), (∀ c ∈ l, c ∈ cs) →
        l.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.verts c₂.verts) →
        let res := splitAndFoldChildrenM r (l.map fun c ↦ (buildSpineM c).ret)
        let fR := fun x ↦ greedyLabel x (.node v cs)
        (res.ret.1.map SearchTree.verts).Nodup ∧
        (∀ d ∈ res.ret.1, IsDecisionTree T d.verts d ∧ d.depth ≤ r) ∧
        (∀ K : Finset V,
          (∃ c ∈ l, K = compOf T ((belowComp T S fR r v).erase v) c.root ∧
            c.root ∈ (belowComp T S fR r v).erase v) ↔
          ∃ d ∈ res.ret.1, d.verts = K) ∧
        (res.ret.2 = l.map fun c ↦
          ((splitSpineM r (buildSpineM c).ret.2.1).ret.2, c.verts.card)) ∧
        res.time = 2 * (l.map fun c ↦ (splitSpineM r (buildSpineM c).ret.2.1).ret.1.length).sum +
          2 * l.length + 1 := by
      intro l hl hpwL
      induction l with
      | nil =>
        simp [splitAndFoldChildrenM_nil]
      | cons a l ihL =>
        rw [List.pairwise_cons] at hpwL
        have ha := hl a List.mem_cons_self
        have hihL := ihL (fun c hc ↦ hl c (List.mem_cons_of_mem _ hc)) hpwL.2
        set spA := (buildSpineM a).ret.2.1
        have hspA_inv_raw := (hih a ha).2.2.1
        have hspA_inv := spineInv_iff.mp hspA_inv_raw
        have hsp_split := splitSpineM_spec r spA
        set belA := (splitSpineM r spA).ret.1
        set abA := (splitSpineM r spA).ret.2
        have hfa_zr := (greedyLabel_spec hT (hcs a ha).2.2).1
        have ha_tree := (hcs a ha).2.2.isSubtreeSet
        have hfold_pref := foldSpineAuxM_prefix_spec ha_tree hfa_zr hspA_inv_raw hsp_split.1
        -- Check the relation between `belA` being empty/nonempty and `a.root ∈ belowComp T S fR r
        -- v`.
        set fR := fun x ↦ greedyLabel x (.node v cs)
        set Wv := belowComp T S fR r v
        have hroot_lbl : fR a.root = greedyLabel a.root a :=
          greedyLabel_eq_on_child hnd ha a.root_mem_verts
        have hroot_ne_r : greedyLabel a.root a ≠ r := by
          have hmem : greedyLabel a.root a ∈ visLabels T hT a (fun x ↦ greedyLabel x a) :=
            mem_visLabels_iff.mpr ⟨a.root, root_isVisibleAt T hT a _, rfl⟩
          intro heq
          have hbit : u.testBit r = true := by
            rw [(greedyChildMasks_testBit cs r).1]
            exact ⟨a, ha, (by
              rw [(greedyLabel_spec hT (hcs a ha).2.2).2.1, maskVal_testBit_iff, ← heq]
              exact hmem)⟩
          rw [(chooseGreedyLabel_spec u col).2.1] at hbit
          exact Bool.false_ne_true hbit
        have hfold_time := foldSpineAuxM_time none belA
        -- Unfold `splitAndFoldChildrenM` on `(buildSpineM a).ret :: ...`
        have hsf_cons := splitAndFoldChildrenM_cons r (buildSpineM a).ret.1 spA
          (buildSpineM a).ret.2.2 (l.map fun c ↦ (buildSpineM c).ret)
        dsimp only at hsf_cons ⊢
        rw [List.map_cons, show (buildSpineM a).ret =
          ((buildSpineM a).ret.1, spA, (buildSpineM a).ret.2.2) from rfl, hsf_cons.1, hsf_cons.2]
        have hszA : (buildSpineM a).ret.2.2 = a.verts.card := (hih a ha).2.1
        have hsp_app : belA ++ abA = spA := hsp_split.1
        cases hbel_eq : belA with
        | nil =>
          -- `belA = []` means `a.root` has label `> r`, so `a.root ∉ Wv.erase v`!
          have hopt_none : (foldSpineAuxM none belA).ret = none := by
            rw [hbel_eq]; exact foldSpineAuxM_nil
          have har_gt : r < greedyLabel a.root a := by
            have hroot_vis : greedyLabel a.root a ∈ visLabels T hT a (fun x ↦ greedyLabel x a) :=
              mem_visLabels_iff.mpr ⟨a.root, root_isVisibleAt T hT a _, rfl⟩
            obtain ⟨eR, heR_sp, heR_eq⟩ := (hspA_inv.2.1 _).mp hroot_vis
            change eR ∈ spA at heR_sp
            rw [← hsp_app, hbel_eq, List.nil_append] at heR_sp
            cases hab_eq : abA with
            | nil => rw [hab_eq] at heR_sp; simp at heR_sp
            | cons e0 ab' =>
              have h0_ge : r ≤ e0.1 := hsp_split.2.2.1 e0 (by
                change e0 ∈ abA.head?; rw [hab_eq]; simp)
              have heR_ge : e0.1 ≤ eR.1 := by
                rw [hab_eq] at heR_sp
                rcases List.mem_cons.mp heR_sp with rfl | hmem'
                · exact le_rfl
                · have hpwA : spA.Pairwise (fun x y ↦ x.1 < y.1) := hspA_inv.1
                  rw [← hsp_app, hbel_eq, List.nil_append, hab_eq, List.pairwise_cons] at hpwA
                  exact le_of_lt (hpwA.1 eR hmem')
              omega
          have har_not_Wv : a.root ∉ Wv.erase v := by
            intro hmem
            have hmemW := Finset.mem_of_mem_erase hmem
            rw [show Wv = compOf T (S.filter fun x ↦ fR x ≤ r) v from belowComp_eq _ _ _ _ _]
              at hmemW
            have hflt := (Finset.mem_filter.mp (compOf_subset v hmemW)).2
            rw [hroot_lbl] at hflt
            omega
          rw [show (foldSpineAuxM none (splitSpineM r spA).ret.1).ret = none from hopt_none]
          refine ⟨hihL.1, hihL.2.1, ?_, ?_, ?_⟩
          · intro K
            rw [← hihL.2.2.1 K]
            constructor
            · rintro ⟨c, hc, hKeq, hcWv⟩
              rcases List.mem_cons.mp hc with rfl | hc'
              · exact absurd hcWv har_not_Wv
              · exact ⟨c, hc', hKeq, hcWv⟩
            · rintro ⟨c, hc, hKeq, hcWv⟩
              exact ⟨c, List.mem_cons_of_mem _ hc, hKeq, hcWv⟩
          · simp only [hihL.2.2.2.1, hszA]; rfl
          · simp only [List.map_cons, List.sum_cons, List.length_cons, hihL.2.2.2.2]
            have ht1 : (splitSpineM r spA).time = belA.length + 1 := hsp_split.2.2.2
            have ht2 : (foldSpineAuxM none (splitSpineM r spA).ret.1).time =
                belA.length + 1 := hfold_time
            rw [ht1, ht2]
            dsimp only [belA, spA]
            omega
        | cons e0 bel' =>
          have hfold_pref' :=
            foldSpineAuxM_prefix_spec ha_tree hfa_zr hspA_inv_raw (hbel_eq ▸ hsp_app)
          obtain ⟨dA, hdA_ret, hdA_dt, hdA_dep⟩ := hfold_pref'
          set eLast := (e0 :: bel').getLast (by simp)
          have heL_mem : eLast ∈ belA := hbel_eq ▸ List.getLast_mem _
          have heL_lt : eLast.1 < r := hsp_split.2.1 eLast heL_mem
          have heL_sp : eLast ∈ spA := hsp_split.1 ▸ List.mem_append_left _ heL_mem
          obtain ⟨huL_vis, hfuL, _, _, _⟩ := hspA_inv.2.2 eLast heL_sp
          -- Prove `belowComp T a.verts (greedyLabel · a) eLast.1 eLast.2.1 = compOf T (Wv.erase v)
          -- a.root`!
          have har_lt : greedyLabel a.root a < r := by
            have he0_bel : e0 ∈ belA := hbel_eq ▸ List.mem_cons_self
            have h0_lt : e0.1 < r := hsp_split.2.1 e0 he0_bel
            have he0_sp : e0 ∈ spA := hsp_app ▸ List.mem_append_left _ he0_bel
            have hroot_in := (hspA_inv.2.1 (greedyLabel a.root a)).mp
              (mem_visLabels_iff.mpr ⟨a.root, root_isVisibleAt T hT a _, rfl⟩)
            obtain ⟨eR, heR_sp, heR_eq⟩ := hroot_in
            have he0_vis := (hspA_inv.2.2 e0 he0_sp).1
            have hfe0 := (hspA_inv.2.2 e0 he0_sp).2.1
            by_cases hrt : e0.2.1 = a.root
            · rw [← hrt, hfe0]; exact h0_lt
            · have := he0_vis.lt_of_mem_path
                (right_mem_treePathVerts hT e0.2.1 a.root) (Ne.symm hrt)
              omega
          have har_Wv : a.root ∈ Wv.erase v := by
            have harS : a.root ∈ S :=
              (subset_of_mem_compSets (hcs a ha).2.1 a.root_mem_verts) |> Finset.erase_subset v S
            have hflt_v : v ∈ S.filter (fun x ↦ fR x ≤ r) :=
              Finset.mem_filter.mpr ⟨hvS, by simp [fR, hv_lbl]⟩
            have hflt_a : a.root ∈ S.filter (fun x ↦ fR x ≤ r) :=
              Finset.mem_filter.mpr ⟨harS, by rw [hroot_lbl]; exact le_of_lt har_lt⟩
            have hadj := (hcs a ha).1
            have har_ne : a.root ≠ v := hadj.ne.symm
            refine Finset.mem_erase.mpr ⟨har_ne, ?_⟩
            rw [show Wv = compOf T (S.filter fun x ↦ fR x ≤ r) v from belowComp_eq _ _ _ _ _]
            exact mem_compOf_iff.mpr ⟨hflt_v, hflt_a, SimpleGraph.Adj.reachable hadj⟩
          have hdA_verts_eq : dA.verts = compOf T (Wv.erase v) a.root := by
            rw [hdA_dt.verts_eq]
            set Wa := belowComp T a.verts (fun x ↦ greedyLabel x a) eLast.1 eLast.2.1
            have hWa_def : Wa = compOf T (a.verts.filter fun x ↦ greedyLabel x a ≤ eLast.1)
                eLast.2.1 := belowComp_eq _ _ _ _ _
            have hWv_def : Wv = compOf T (S.filter fun x ↦ fR x ≤ r) v := belowComp_eq _ _ _ _ _
            have har_Wa : a.root ∈ Wa := by
              change a.root ∈ belowComp T a.verts (fun x ↦ greedyLabel x a) eLast.1 eLast.2.1
              rw [← hfuL]; exact root_mem_belowComp ha_tree huL_vis
            have hWa_tree : IsSubtreeSet T Wa := by
              rw [hWa_def]
              exact isSubtreeSet_compOf (Finset.mem_filter.mpr ⟨huL_vis.mem_verts, by rw [hfuL]⟩)
            have hWa_sub : Wa ⊆ Wv.erase v := by
              have hWa_flt : Wa ⊆ S.filter (fun x ↦ fR x ≤ r) := by
                intro x hx
                rw [hWa_def] at hx
                have hxF := Finset.mem_filter.mp (compOf_subset eLast.2.1 hx)
                have hxS : x ∈ S := Finset.erase_subset v S
                  (subset_of_mem_compSets (hcs a ha).2.1 hxF.1)
                refine Finset.mem_filter.mpr ⟨hxS, ?_⟩
                change greedyLabel x (.node v cs) ≤ r
                rw [greedyLabel_eq_on_child hnd ha hxF.1]
                exact le_of_lt (lt_of_le_of_lt hxF.2 heL_lt)
              obtain ⟨M, ⟨hMm, hWaM⟩, _⟩ := existsUnique_compSets_superset hWa_tree hWa_flt
              have hWv_mem : Wv ∈ compSets T (S.filter fun x ↦ fR x ≤ r) := by
                rw [hWv_def]
                exact mem_compSets_iff.mpr
                  ⟨v, Finset.mem_filter.mpr ⟨hvS, by simp [fR, hv_lbl]⟩, rfl⟩
              have hMeq : M = Wv :=
                (compOf_eq_of_mem_compSets hMm (hWaM har_Wa)).symm.trans
                  (compOf_eq_of_mem_compSets hWv_mem (Finset.mem_of_mem_erase har_Wv))
              intro x hx
              have hx_a : x ∈ a.verts :=
                (Finset.mem_filter.mp (compOf_subset eLast.2.1 (hWa_def ▸ hx))).1
              exact Finset.mem_erase.mpr
                ⟨(Finset.mem_erase.mp (subset_of_mem_compSets (hcs a ha).2.1 hx_a)).1,
                  hMeq ▸ hWaM hx⟩
            set Ka := compOf T (Wv.erase v) a.root
            have hKa_tree : IsSubtreeSet T Ka := isSubtreeSet_compOf har_Wv
            have hKa_sub_a : Ka ⊆ a.verts := by
              have hKa_E : Ka ⊆ S.erase v := fun x hx ↦
                Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (compOf_subset a.root hx)).1,
                  (Finset.mem_filter.mp (compOf_subset v
                    (hWv_def ▸ Finset.mem_of_mem_erase (compOf_subset a.root hx)))).1⟩
              obtain ⟨M, ⟨hMm, hKaM⟩, _⟩ := existsUnique_compSets_superset hKa_tree hKa_E
              have hMeq : M = a.verts :=
                (compOf_eq_of_mem_compSets hMm (hKaM (mem_compOf_self har_Wv))).symm.trans
                  (compOf_eq_of_mem_compSets (hcs a ha).2.1 a.root_mem_verts)
              exact hMeq ▸ hKaM
            apply Finset.Subset.antisymm
            · obtain ⟨M, ⟨hMm, hWaM⟩, _⟩ := existsUnique_compSets_superset hWa_tree hWa_sub
              have hKa_mem : Ka ∈ compSets T (Wv.erase v) :=
                mem_compSets_iff.mpr ⟨a.root, har_Wv, rfl⟩
              have hMeq : M = Ka :=
                (compOf_eq_of_mem_compSets hMm (hWaM har_Wa)).symm.trans
                  (compOf_eq_of_mem_compSets hKa_mem (mem_compOf_self har_Wv))
              exact hMeq ▸ hWaM
            · have hKa_le : ∀ x ∈ Ka, greedyLabel x a ≤ eLast.1 := by
                by_contra hnot
                push Not at hnot
                obtain ⟨y, hyKa, hy_max⟩ := Finset.exists_max_image Ka (fun x ↦ greedyLabel x a)
                  hKa_tree.nonempty
                obtain ⟨x₀, hx₀Ka, hx₀_gt⟩ := hnot
                have hy_gt : eLast.1 < greedyLabel y a := lt_of_lt_of_le hx₀_gt (hy_max x₀ hx₀Ka)
                have hy_a : y ∈ a.verts := hKa_sub_a hyKa
                have hy_le_r : greedyLabel y a ≤ r := by
                  have := (Finset.mem_filter.mp (compOf_subset v
                    (hWv_def ▸ Finset.mem_of_mem_erase (compOf_subset a.root hyKa)))).2
                  rwa [show fR y = greedyLabel y a from greedyLabel_eq_on_child hnd ha hy_a] at this
                have hy_lt_r : greedyLabel y a < r := by
                  rcases lt_or_eq_of_le hy_le_r with hlt' | heq
                  · exact hlt'
                  · exfalso
                    have hyS : y ∈ S :=
                      Finset.erase_subset v S (subset_of_mem_compSets (hcs a ha).2.1 hy_a)
                    have hyv : y ≠ v := (Finset.mem_erase.mp (compOf_subset a.root hyKa)).1
                    obtain ⟨z, hz, hzlt⟩ := (isZeroRanking_iff.mp hzr) y hyS v hvS hyv (by
                      dsimp only [fR]; rw [hv_lbl, greedyLabel_eq_on_child hnd ha hy_a]; exact heq)
                    have hWv_tree : IsSubtreeSet T Wv := by
                      rw [hWv_def]
                      exact isSubtreeSet_compOf
                        (Finset.mem_filter.mpr ⟨hvS, by simp [fR, hv_lbl]⟩)
                    have hv_Wv : v ∈ Wv := by
                      rw [hWv_def]
                      exact mem_compOf_self (Finset.mem_filter.mpr ⟨hvS, by simp [fR, hv_lbl]⟩)
                    have hzWv : z ∈ Wv := treePathVerts_subset_of_isSubtreeSet hT hWv_tree
                      (Finset.mem_of_mem_erase (compOf_subset a.root hyKa)) hv_Wv
                      ((mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hz).1)
                    have := (Finset.mem_filter.mp (compOf_subset v (hWv_def ▸ hzWv))).2
                    dsimp only [fR] at hzlt this
                    rw [hv_lbl] at hzlt
                    omega
                have hy_vis : IsVisibleAt T hT a (fun x ↦ greedyLabel x a) y := by
                  rw [isVisibleAt_iff]
                  refine ⟨hy_a, fun z hz hzy ↦ ?_⟩
                  have hzKa : z ∈ Ka := treePathVerts_subset_of_isSubtreeSet hT hKa_tree hyKa
                    (mem_compOf_self har_Wv) hz
                  rcases lt_or_eq_of_le (hy_max z hzKa) with hlt' | heq
                  · exact hlt'
                  · exfalso
                    obtain ⟨w, hw, hwlt⟩ :=
                      (isZeroRanking_iff.mp hfa_zr) z (hKa_sub_a hzKa) y hy_a hzy heq
                    have hwKa : w ∈ Ka := treePathVerts_subset_of_isSubtreeSet hT hKa_tree hzKa hyKa
                      ((mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hw).1)
                    have := hy_max w hwKa
                    omega
                obtain ⟨eY, heY_sp, heY_eq⟩ := (hspA_inv.2.1 _).mp
                  (mem_visLabels_iff.mpr ⟨y, hy_vis, rfl⟩)
                change eY ∈ spA at heY_sp
                rw [← hsp_app] at heY_sp
                rcases List.mem_append.mp heY_sp with heY_bel | heY_ab
                · have hpw_bel : belA.Pairwise (fun x y ↦ x.1 < y.1) := by
                    have hpwA : spA.Pairwise (fun x y ↦ x.1 < y.1) := hspA_inv.1
                    rw [← hsp_app, List.pairwise_append] at hpwA
                    exact hpwA.1
                  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem heY_bel
                  have hlast_eq : eLast = belA[belA.length - 1]'(by rw [hbel_eq]; simp) := by
                    simp [eLast, hbel_eq, List.getLast_eq_getElem]
                  have hle : eY.1 ≤ eLast.1 := by
                    rw [hlast_eq, ← hkeq]
                    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hk) with heq | hlt'
                    · simp [heq]
                    · exact le_of_lt (List.pairwise_iff_getElem.mp hpw_bel k (belA.length - 1)
                        hk (by rw [hbel_eq]; simp) hlt')
                  omega
                · cases hab_eq : abA with
                  | nil => rw [hab_eq] at heY_ab; simp at heY_ab
                  | cons e1 ab' =>
                    have h1_ge : r ≤ e1.1 := hsp_split.2.2.1 e1 (by
                      change e1 ∈ abA.head?; rw [hab_eq]; simp)
                    have hpw_ab : abA.Pairwise (fun x y ↦ x.1 < y.1) := by
                      have hpwA : spA.Pairwise (fun x y ↦ x.1 < y.1) := hspA_inv.1
                      rw [← hsp_app, List.pairwise_append] at hpwA
                      exact hpwA.2.1
                    rw [hab_eq] at heY_ab hpw_ab
                    have heY_ge : e1.1 ≤ eY.1 := by
                      rcases List.mem_cons.mp heY_ab with rfl | hmem'
                      · exact le_rfl
                      · exact le_of_lt ((List.pairwise_cons.mp hpw_ab).1 eY hmem')
                    omega
              have hKa_flt : Ka ⊆ a.verts.filter (fun x ↦ greedyLabel x a ≤ eLast.1) :=
                fun x hx ↦ Finset.mem_filter.mpr ⟨hKa_sub_a hx, hKa_le x hx⟩
              obtain ⟨M, ⟨hMm, hKaM⟩, _⟩ := existsUnique_compSets_superset hKa_tree hKa_flt
              have hWa_mem : Wa ∈ compSets T (a.verts.filter fun x ↦ greedyLabel x a ≤
                eLast.1) := by
                rw [hWa_def]
                exact mem_compSets_iff.mpr
                  ⟨eLast.2.1, Finset.mem_filter.mpr ⟨huL_vis.mem_verts, by rw [hfuL]⟩, rfl⟩
              have hMeq : M = Wa :=
                (compOf_eq_of_mem_compSets hMm (hKaM (mem_compOf_self har_Wv))).symm.trans
                  (compOf_eq_of_mem_compSets hWa_mem har_Wa)
              exact hMeq ▸ hKaM
          have hopt_some : (foldSpineAuxM none (splitSpineM r spA).ret.1).ret =
              some dA := by
            simpa [belA, hbel_eq] using hdA_ret
          rw [hopt_some]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, hihL.1⟩
            intro hmem
            obtain ⟨d', hd', hd'eq⟩ := List.mem_map.mp hmem
            obtain ⟨c', hc', hc'eq, hc'Wv⟩ := (hihL.2.2.1 d'.verts).mpr ⟨d', hd', rfl⟩
            have hdA_sub_a : dA.verts ⊆ a.verts := by
              rw [hdA_dt.verts_eq, belowComp_eq]
              intro x hx
              exact (Finset.mem_filter.mp (compOf_subset eLast.2.1 hx)).1
            have hcr_in_dA : c'.root ∈ dA.verts := by
              rw [← hd'eq, hc'eq]
              exact mem_compOf_self hc'Wv
            exact Finset.disjoint_left.mp (hpwL.1 c' hc') (hdA_sub_a hcr_in_dA) c'.root_mem_verts
          · intro d hd
            rcases List.mem_cons.mp hd with rfl | hd'
            · exact ⟨hdA_dt.verts_eq ▸ hdA_dt, by omega⟩
            · exact hihL.2.1 d hd'
          · intro K
            constructor
            · rintro ⟨c, hc, hKeq, hcWv⟩
              rcases List.mem_cons.mp hc with rfl | hc'
              · exact ⟨dA, List.mem_cons_self, hdA_verts_eq.trans hKeq.symm⟩
              · obtain ⟨d, hd, hdeq⟩ := (hihL.2.2.1 K).mp ⟨c, hc', hKeq, hcWv⟩
                exact ⟨d, List.mem_cons_of_mem _ hd, hdeq⟩
            · rintro ⟨d, hd, hdeq⟩
              rcases List.mem_cons.mp hd with rfl | hd'
              · exact ⟨a, List.mem_cons_self, hdeq.symm.trans hdA_verts_eq, har_Wv⟩
              · obtain ⟨c, hc, hKeq, hcWv⟩ := (hihL.2.2.1 K).mpr ⟨d, hd', hdeq⟩
                exact ⟨c, List.mem_cons_of_mem _ hc, hKeq, hcWv⟩
          · simp only [hihL.2.2.2.1, hszA]; rfl
          · simp only [List.map_cons, List.sum_cons, List.length_cons, hihL.2.2.2.2]
            have ht1 : (splitSpineM r spA).time = belA.length + 1 := hsp_split.2.2.2
            have ht2 : (foldSpineAuxM none (splitSpineM r spA).ret.1).time =
                belA.length + 1 := hfold_time
            rw [ht1, ht2]
            dsimp only [belA, spA]
            omega
    -- Instantiate `hsf_spec` on `cs` and unpack the remaining steps of `buildSpineM (.node v cs)`.
    obtain ⟨hchV_nd, hchV_dt, hchV_cov, habove_eq, hsf_time⟩ := hsf_spec cs (fun _ h ↦ h) hpw_disj
    set fR := fun x ↦ greedyLabel x (.node v cs)
    set Wv := belowComp T S fR r v
    set sfRes := splitAndFoldChildrenM r (cs.map fun c ↦ (buildSpineM c).ret)
    set chV := sfRes.ret.1
    set aboveList := sfRes.ret.2
    -- Properties of each child's `above` spine in `aboveList`.
    have hab_props : ∀ c ∈ cs,
        let ab := (splitSpineM r (buildSpineM c).ret.2.1).ret.2
        ab.Pairwise (fun a b ↦ a.1 < b.1) ∧
        (∀ e ∈ ab, r < e.1) ∧
        (∀ e ∈ ab, e.1 ≤ Nat.log 2 c.verts.card) ∧
        (∀ e ∈ ab, e ∈ (buildSpineM c).ret.2.1) ∧
        (∀ a, r < a → a ∈ visLabels T hT c (fun x ↦ greedyLabel x c) →
          ∃ e ∈ ab, e.1 = a) := by
      intro c hc
      set spC := (buildSpineM c).ret.2.1
      have hspC := spineInv_iff.mp (hih c hc).2.2.1
      have hspl := splitSpineM_spec r spC
      set belC := (splitSpineM r spC).ret.1
      set abC := (splitSpineM r spC).ret.2
      have hpw_ab : abC.Pairwise (fun a b ↦ a.1 < b.1) := by
        have h1 : spC.Pairwise (fun a b ↦ a.1 < b.1) := hspC.1
        rw [← hspl.1, List.pairwise_append] at h1; exact h1.2.1
      have hmem_ab : ∀ e ∈ abC, e ∈ spC := fun e he ↦ hspl.1 ▸ List.mem_append_right _ he
      have hgt_r : ∀ e ∈ abC, r < e.1 := by
        intro e he
        have hge : r ≤ e.1 := by
          cases hab_eq : abC with
          | nil => rw [hab_eq] at he; simp at he
          | cons e0 ab' =>
            have h0 := hspl.2.2.1 e0 (by change e0 ∈ abC.head?; rw [hab_eq]; simp)
            rw [hab_eq] at he hpw_ab
            rcases List.mem_cons.mp he with rfl | he'
            · exact h0
            · exact le_trans h0 (le_of_lt ((List.pairwise_cons.mp hpw_ab).1 e he'))
        have hne : e.1 ≠ r := by
          intro hreq
          have hvis : e.1 ∈ visLabels T hT c (fun x ↦ greedyLabel x c) :=
            (hspC.2.1 e.1).mpr ⟨e, hmem_ab e he, rfl⟩
          have hbit : u.testBit r = true := by
            rw [(greedyChildMasks_testBit cs r).1]
            exact ⟨c, hc, (by
              rw [(greedyLabel_spec hT (hcs c hc).2.2).2.1, maskVal_testBit_iff, ← hreq]
              exact hvis)⟩
          rw [(chooseGreedyLabel_spec u col).2.1] at hbit
          exact Bool.false_ne_true hbit
        omega
      refine ⟨hpw_ab, hgt_r, ?_, hmem_ab, ?_⟩
      · intro e he
        obtain ⟨hu_vis, hfu, _, _, _⟩ := hspC.2.2 e (hmem_ab e he)
        rw [← hfu]
        exact greedyLabel_le_log hT (hcs c hc).2.2 e.2.1 hu_vis.mem_verts
      · intro a ha_gt ha_vis
        obtain ⟨e, he_sp, he_eq⟩ := (hspC.2.1 a).mp ha_vis
        change e ∈ spC at he_sp
        rw [← hspl.1] at he_sp
        rcases List.mem_append.mp he_sp with he_bel | he_ab
        · have := hspl.2.1 e he_bel; omega
        · exact ⟨e, he_ab, he_eq⟩
    have hab_disj : ∀ c₁ ∈ cs, ∀ c₂ ∈ cs, c₁ ≠ c₂ →
        ∀ a ∈ (splitSpineM r (buildSpineM c₁).ret.2.1).ret.2,
        ∀ b ∈ (splitSpineM r (buildSpineM c₂).ret.2.1).ret.2, a.1 ≠ b.1 := by
      intro c₁ hc₁ c₂ hc₂ hne a ha b hb heq
      have hgt := (hab_props c₁ hc₁).2.1 a ha
      have ha_vis : a.1 ∈ visLabels T hT c₁ (fun x ↦ greedyLabel x c₁) :=
        ((spineInv_iff.mp (hih c₁ hc₁).2.2.1).2.1 a.1).mpr
          ⟨a, (hab_props c₁ hc₁).2.2.2.1 a ha, rfl⟩
      have hb_vis : a.1 ∈ visLabels T hT c₂ (fun x ↦ greedyLabel x c₂) :=
        ((spineInv_iff.mp (hih c₂ hc₂).2.2.1).2.1 a.1).mpr
          ⟨b, (hab_props c₂ hc₂).2.2.2.1 b hb, heq.symm⟩
      have hcol : col.testBit a.1 = true := by
        rw [(greedyChildMasks_testBit cs a.1).2]
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc₁
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc₂
        refine ⟨⟨i, hi⟩, ⟨j, hj⟩, fun h ↦ hne (by cases h; rfl), ?_, ?_⟩
        · change (greedyMask cs[i]).testBit a.1 = true
          rw [(greedyLabel_spec hT (hcs _ hc₁).2.2).2.1, maskVal_testBit_iff]; exact ha_vis
        · change (greedyMask cs[j]).testBit a.1 = true
          rw [(greedyLabel_spec hT (hcs _ hc₂).2.2).2.1, maskVal_testBit_iff]; exact hb_vis
      have hlt := (chooseGreedyLabel_spec u col).1 a.1 hcol
      omega
    -- Analyze `extractMaxBySizeM aboveList` and `mergeListSpinesM`.
    have hext := extractMaxBySizeM_spec aboveList
    have hfold_time := foldChildInfoM_time (cs.map fun c ↦ (buildSpineM c).ret)
    rw [List.length_map] at hfold_time
    have habove_len : aboveList.length = cs.length := by rw [habove_eq, List.length_map]
    -- Establish `mergedAbove` properties uniformly across `cs = []` and `cs ≠ []`.
    let mergeM : TimeM ℕ (List (SpineEntry V)) := match (extractMaxBySizeM aboveList).ret with
      | none => pure []
      | some ((heavyAb, _), others) => mergeListSpinesM heavyAb others
    have hmerge_spec :
        mergeM.ret.Pairwise (fun a b ↦ a.1 < b.1) ∧
        (∀ e, e ∈ mergeM.ret ↔ ∃ c ∈ cs, e ∈ (splitSpineM r (buildSpineM c).ret.2.1).ret.2) ∧
        mergeM.ret.length =
          (cs.map fun c ↦ (splitSpineM r (buildSpineM c).ret.2.1).ret.2.length).sum ∧
        (cs = [] → mergeM.time = 0) ∧
        (cs ≠ [] → ∃ szMax : ℕ, ∃ others : List (List (SpineEntry V) × ℕ),
          1 ≤ szMax ∧
          (∀ p ∈ others, p.2 ≤ szMax) ∧
          (cs.map fun c ↦ c.verts.card).Perm (szMax :: others.map Prod.snd) ∧
          mergeM.time ≤ (others.map fun p ↦ 2 * (Nat.log 2 p.2 + 1) + 1).sum + 1) := by
      cases hext_ret : (extractMaxBySizeM aboveList).ret with
      | none =>
        have hab_nil : aboveList = [] := by
          have := hext.2; rw [hext_ret] at this; exact this
        have hcs_nil : cs = [] := by
          rw [habove_eq, List.map_eq_nil_iff] at hab_nil; exact hab_nil
        subst hcs_nil
        simp [mergeM, hext_ret, TimeM.ret_pure, TimeM.time_pure]
      | some pair =>
        rcases pair with ⟨⟨heavyAb, szMax⟩, others⟩
        have hperm_ab : aboveList.Perm ((heavyAb, szMax) :: others) := by
          have := hext.2; rw [hext_ret] at this; exact this.1
        have hmax_others : ∀ p ∈ others, p.2 ≤ szMax := by
          have := hext.2; rw [hext_ret] at this; exact this.2
        have hcs_ne : cs ≠ [] := by
          rintro rfl
          rw [habove_eq] at hperm_ab
          simpa using hperm_ab.length_eq
        -- Lift the permutation on `aboveList` back to a permutation on `cs`!
        rw [habove_eq] at hperm_ab
        have hpw_ab_cs : (cs.map fun c ↦
            ((splitSpineM r (buildSpineM c).ret.2.1).ret.2, c.verts.card)).Pairwise
            (fun p₁ p₂ ↦ ∀ a ∈ p₁.1, ∀ b ∈ p₂.1, a.1 ≠ b.1) := by
          rw [List.pairwise_map]
          have hcs_nodup : cs.Nodup := List.Nodup.of_map SearchTree.verts hnd_v
          exact (List.nodup_iff_pairwise_ne.mp hcs_nodup).imp_of_mem fun hc₁ hc₂ hne ↦
            hab_disj _ hc₁ _ hc₂ hne
        have hpw_perm : ((heavyAb, szMax) :: others).Pairwise
            (fun p₁ p₂ ↦ ∀ a ∈ p₁.1, ∀ b ∈ p₂.1, a.1 ≠ b.1) :=
          (hperm_ab.pairwise_iff (fun h a ha b hb heq ↦ h b hb a ha heq.symm)).mp hpw_ab_cs
        rw [List.pairwise_cons] at hpw_perm
        have hmem_back : ∀ p ∈ (heavyAb, szMax) :: others,
            ∃ c ∈ cs, p = ((splitSpineM r (buildSpineM c).ret.2.1).ret.2, c.verts.card) := by
          intro p hp
          have hp' : p ∈ cs.map (fun c ↦
              ((splitSpineM r (buildSpineM c).ret.2.1).ret.2, c.verts.card)) :=
            hperm_ab.symm.subset hp
          obtain ⟨c, hc, hpeq⟩ := List.mem_map.mp hp'
          exact ⟨c, hc, hpeq.symm⟩
        obtain ⟨cH, hcH, hcHeq⟩ := hmem_back (heavyAb, szMax) List.mem_cons_self
        have hheavy_pw : heavyAb.Pairwise (fun a b ↦ a.1 < b.1) := by
          cases hcHeq; exact (hab_props cH hcH).1
        have hothers_pw : ∀ p ∈ others, p.1.Pairwise (fun a b ↦ a.1 < b.1) := by
          intro p hp
          obtain ⟨c, hc, rfl⟩ := hmem_back p (List.mem_cons_of_mem _ hp)
          exact (hab_props c hc).1
        have hothers_le : ∀ p ∈ others, ∀ e ∈ p.1, e.1 ≤ Nat.log 2 p.2 := by
          intro p hp
          obtain ⟨c, hc, rfl⟩ := hmem_back p (List.mem_cons_of_mem _ hp)
          exact (hab_props c hc).2.2.1
        have hml := mergeListSpinesM_spec heavyAb others hheavy_pw hothers_pw hothers_le
          hpw_perm.1 hpw_perm.2
        have hm_eq : mergeM = mergeListSpinesM heavyAb others := by simp [mergeM, hext_ret]
        rw [hm_eq]
        refine ⟨hml.1, ?_, ?_, fun h ↦ absurd h hcs_ne, ?_⟩
        · intro e
          rw [hml.2.1 e]
          constructor
          · rintro (heH | ⟨p, hp, hep⟩)
            · exact ⟨cH, hcH, by cases hcHeq; exact heH⟩
            · obtain ⟨c, hc, rfl⟩ := hmem_back p (List.mem_cons_of_mem _ hp)
              exact ⟨c, hc, hep⟩
          · rintro ⟨c, hc, hec⟩
            have hpin : ((splitSpineM r (buildSpineM c).ret.2.1).ret.2, c.verts.card) ∈
                (heavyAb, szMax) :: others :=
              hperm_ab.subset (List.mem_map.mpr ⟨c, hc, rfl⟩)
            rcases List.mem_cons.mp hpin with heq | hp'
            · left; cases heq; exact hec
            · exact Or.inr ⟨_, hp', hec⟩
        · rw [hml.2.2.1]
          have hsum_perm : ((cs.map fun c ↦
              ((splitSpineM r (buildSpineM c).ret.2.1).ret.2, c.verts.card)).map
              fun p ↦ p.1.length).sum =
              (((heavyAb, szMax) :: others).map fun p ↦ p.1.length).sum :=
            (hperm_ab.map _).sum_eq
          simp only [List.map_map, Function.comp_def, List.map_cons, List.sum_cons] at hsum_perm
          omega
        · intro _
          refine ⟨szMax, others, ?_, hmax_others, ?_, hml.2.2.2⟩
          · cases hcHeq
            exact (hcs cH hcH).2.2.isSubtreeSet.nonempty.card_pos
          · have hp2 := hperm_ab.map Prod.snd
            simpa [List.map_map, Function.comp_def] using hp2
    -- Assemble all four conclusions of `buildSpineM (.node v cs)`.
    have hbn := buildSpineM_node v cs
    have hbn' :
        (buildSpineM (.node v cs)).ret =
          ((((foldChildInfoM (buildSpineListM cs).ret).ret.1 >>>
              chooseGreedyLabel (foldChildInfoM (buildSpineListM cs).ret).ret.1
                (foldChildInfoM (buildSpineListM cs).ret).ret.2.1) ||| 1) <<<
            chooseGreedyLabel (foldChildInfoM (buildSpineListM cs).ret).ret.1
              (foldChildInfoM (buildSpineListM cs).ret).ret.2.1,
            (chooseGreedyLabel (foldChildInfoM (buildSpineListM cs).ret).ret.1
                (foldChildInfoM (buildSpineListM cs).ret).ret.2.1, v,
              (splitAndFoldChildrenM
                (chooseGreedyLabel (foldChildInfoM (buildSpineListM cs).ret).ret.1
                  (foldChildInfoM (buildSpineListM cs).ret).ret.2.1)
                (buildSpineListM cs).ret).ret.1) ::
            (match (extractMaxBySizeM (splitAndFoldChildrenM
                (chooseGreedyLabel (foldChildInfoM (buildSpineListM cs).ret).ret.1
                  (foldChildInfoM (buildSpineListM cs).ret).ret.2.1)
                (buildSpineListM cs).ret).ret.2).ret with
              | none => pure []
              | some ((heavyAb, _), others) => mergeListSpinesM heavyAb others).ret,
            (foldChildInfoM (buildSpineListM cs).ret).ret.2.2 + 1) ∧
        (buildSpineM (.node v cs)).time =
          1 + (buildSpineListM cs).time + (foldChildInfoM (buildSpineListM cs).ret).time +
          (splitAndFoldChildrenM
            (chooseGreedyLabel (foldChildInfoM (buildSpineListM cs).ret).ret.1
              (foldChildInfoM (buildSpineListM cs).ret).ret.2.1)
            (buildSpineListM cs).ret).time +
          (extractMaxBySizeM (splitAndFoldChildrenM
            (chooseGreedyLabel (foldChildInfoM (buildSpineListM cs).ret).ret.1
              (foldChildInfoM (buildSpineListM cs).ret).ret.2.1)
            (buildSpineListM cs).ret).ret.2).time +
          (match (extractMaxBySizeM (splitAndFoldChildrenM
            (chooseGreedyLabel (foldChildInfoM (buildSpineListM cs).ret).ret.1
              (foldChildInfoM (buildSpineListM cs).ret).ret.2.1)
            (buildSpineListM cs).ret).ret.2).ret with
            | none => pure []
            | some ((heavyAb, _), others) => mergeListSpinesM heavyAb others).time := hbn
    have hbl_ret' : (buildSpineListM cs).ret = cs.map (fun c ↦ (buildSpineM c).ret) := hbl_ret
    have hret_eq : (buildSpineM (.node v cs)).ret =
        (((u >>> r) ||| 1) <<< r, (r, v, chV) :: mergeM.ret,
          (cs.map fun c ↦ c.verts.card).sum + 1) := by
      have h1 := hbn'.1
      rw [hbl_ret', hinfo] at h1
      exact h1
    have htime_eq : (buildSpineM (.node v cs)).time =
        1 + (buildSpineListM cs).time + (foldChildInfoM (cs.map fun c ↦ (buildSpineM c).ret)).time +
        sfRes.time + (extractMaxBySizeM aboveList).time + mergeM.time := by
      have h2 := hbn'.2
      rw [hbl_ret', hinfo] at h2
      exact h2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hret_eq, greedyMask_node]
    · rw [hret_eq]; exact hcard_S.symm
    · rw [hret_eq, spineInv_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨fun e he ↦ ?_, hmerge_spec.1⟩
        obtain ⟨c, hc, hec⟩ := (hmerge_spec.2.1 e).mp he
        exact (hab_props c hc).2.1 e hec
      · intro a
        rw [(visLabels_node_spec hR hzr).2.2]
        dsimp only [fR]
        rw [hv_lbl]
        simp only [List.mem_cons, exists_eq_or_imp]
        constructor
        · rintro (rfl | ⟨hra, c, hc, ha_c⟩)
          · exact Or.inl rfl
          · right
            have ha_c' : a ∈ visLabels T hT c (fun x ↦ greedyLabel x c) := by
              obtain ⟨x, hx, rfl⟩ := mem_visLabels_iff.mp ha_c
              refine mem_visLabels_iff.mpr ⟨x, isVisibleAt_iff.mpr ⟨hx.mem_verts,
                fun z hz hzx ↦ ?_⟩,
                (greedyLabel_eq_on_child hnd hc hx.mem_verts).symm⟩
              have hz_c := treePathVerts_subset_of_isSubtreeSet hT (hcs c hc).2.2.isSubtreeSet
                hx.mem_verts c.root_mem_verts hz
              have := hx.lt_of_mem_path hz hzx
              rwa [greedyLabel_eq_on_child hnd hc hz_c,
                greedyLabel_eq_on_child hnd hc hx.mem_verts] at this
            obtain ⟨e, he, rfl⟩ := (hab_props c hc).2.2.2.2 a hra ha_c'
            exact ⟨e, (hmerge_spec.2.1 e).mpr ⟨c, hc, he⟩, rfl⟩
        · rintro (rfl | ⟨e, he, rfl⟩)
          · exact Or.inl rfl
          · right
            obtain ⟨c, hc, hec⟩ := (hmerge_spec.2.1 e).mp he
            refine ⟨(hab_props c hc).2.1 e hec, c, hc, ?_⟩
            have he_vis := ((spineInv_iff.mp (hih c hc).2.2.1).2.1 e.1).mpr
              ⟨e, (hab_props c hc).2.2.2.1 e hec, rfl⟩
            obtain ⟨x, hx, hxe⟩ := mem_visLabels_iff.mp he_vis
            refine mem_visLabels_iff.mpr ⟨x, isVisibleAt_iff.mpr ⟨hx.mem_verts, fun z hz hzx ↦ ?_⟩,
              (greedyLabel_eq_on_child hnd hc hx.mem_verts).trans hxe⟩
            have hz_c := treePathVerts_subset_of_isSubtreeSet hT (hcs c hc).2.2.isSubtreeSet
              hx.mem_verts c.root_mem_verts hz
            change greedyLabel z (.node v cs) < greedyLabel x (.node v cs)
            rw [greedyLabel_eq_on_child hnd hc hz_c, greedyLabel_eq_on_child hnd hc hx.mem_verts]
            exact hx.lt_of_mem_path hz hzx
      · intro e he
        rcases List.mem_cons.mp he with rfl | he_m
        · -- Entry `(r, v, chV)`:
          refine ⟨root_isVisibleAt T hT (.node v cs) fR, hv_lbl, hchV_nd, hchV_dt, ?_⟩
          intro K
          rw [← hchV_cov K, hverts]
          have hWv_def : Wv = compOf T (S.filter fun x ↦ fR x ≤ r) v := belowComp_eq _ _ _ _ _
          constructor
          · rintro ⟨hK, _⟩
            have hWv_tree : IsSubtreeSet T Wv := by
              rw [hWv_def]
              exact isSubtreeSet_compOf (Finset.mem_filter.mpr ⟨hvS, by simp [fR, hv_lbl]⟩)
            have hv_Wv : v ∈ Wv := by
              rw [hWv_def]
              exact mem_compOf_self (Finset.mem_filter.mpr ⟨hvS, by simp [fR, hv_lbl]⟩)
            obtain ⟨w, ⟨hwK, hadj_vw⟩, _⟩ :=
              existsUnique_adj_of_mem_compSets_erase hT hWv_tree hv_Wv hK
            have hwE : w ∈ S.erase v := by
              have hwWvE := subset_of_mem_compSets hK hwK
              have hwWv : w ∈ Wv := Finset.mem_of_mem_erase hwWvE
              rw [hWv_def] at hwWv
              exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hwWvE).1,
                (Finset.mem_filter.mp (compOf_subset v hwWv)).1⟩
            have hwS : w ∈ (SearchTree.node v cs).verts :=
              hverts.symm ▸ Finset.mem_of_mem_erase hwE
            rcases SearchTree.mem_verts_node_iff.mp hwS with rfl | ⟨c, hc, hwc⟩
            · exact absurd rfl (Finset.mem_erase.mp hwE).1
            · obtain ⟨_, _, huniq⟩ :=
                existsUnique_adj_of_mem_compSets_erase hT hS hvS (hcs c hc).2.1
              have hweq : w = c.root :=
                (huniq w ⟨hwc, hadj_vw⟩).trans (huniq c.root ⟨c.root_mem_verts, (hcs c hc).1⟩).symm
              subst hweq
              exact ⟨c, hc, (compOf_eq_of_mem_compSets hK hwK).symm, subset_of_mem_compSets hK hwK⟩
          · rintro ⟨c, hc, rfl, hcrWv⟩
            refine ⟨mem_compSets_iff.mpr ⟨c.root, hcrWv, rfl⟩, ?_⟩
            intro hvK
            exact (Finset.mem_erase.mp (compOf_subset c.root hvK)).1 rfl
        · -- Entry `e ∈ mergeM.ret`: comes from child `c ∈ cs` with `e.1 > r`.
          obtain ⟨c, hc, hec⟩ := (hmerge_spec.2.1 e).mp he_m
          have he_sp := (hab_props c hc).2.2.2.1 e hec
          have he_gt := (hab_props c hc).2.1 e hec
          obtain ⟨hu_vis, hfu, hch_nd, hch_dt, hch_cov⟩ :=
            (spineInv_iff.mp (hih c hc).2.2.1).2.2 e he_sp
          have hfuR : fR e.2.1 = e.1 := (greedyLabel_eq_on_child hnd hc hu_vis.mem_verts).trans hfu
          refine ⟨?_, hfuR, hch_nd, hch_dt, ?_⟩
          · rw [isVisibleAt_iff]
            refine ⟨SearchTree.mem_verts_node_iff.mpr (Or.inr ⟨c, hc, hu_vis.mem_verts⟩), ?_⟩
            intro z hz hzu
            rw [SearchTree.root_node, treePathVerts_child_to_root hT hR hc hu_vis.mem_verts] at hz
            rcases Finset.mem_insert.mp hz with rfl | hz1
            · rw [hfuR]; exact lt_of_eq_of_lt hv_lbl he_gt
            · have hz_c := treePathVerts_subset_of_isSubtreeSet hT (hcs c hc).2.2.isSubtreeSet
                hu_vis.mem_verts c.root_mem_verts hz1
              change greedyLabel z (.node v cs) < greedyLabel e.2.1 (.node v cs)
              rw [greedyLabel_eq_on_child hnd hc hz_c,
                greedyLabel_eq_on_child hnd hc hu_vis.mem_verts]
              exact hu_vis.lt_of_mem_path hz1 hzu
          · intro K
            rw [hverts, SearchTree.root_node]
            have hbc_eq : belowComp T c.verts fR e.1 e.2.1 =
                belowComp T c.verts (fun x ↦ greedyLabel x c) e.1 e.2.1 := by
              rw [belowComp_eq, belowComp_eq]
              congr 1
              ext x
              simp only [Finset.mem_filter]
              exact ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, by rwa [← greedyLabel_eq_on_child hnd hc hx]⟩,
                fun ⟨hx, hle⟩ ↦ ⟨hx, (by
                  change greedyLabel x (.node v cs) ≤ e.1
                  rw [greedyLabel_eq_on_child hnd hc hx]
                  exact hle)⟩⟩
            have hiff := belowComp_above_closed_iff (f := fR) hT hR hc hu_vis.mem_verts
              (by rw [show fR v = r from hv_lbl, hfuR]; exact he_gt)
              (fun _ _ ↦ rfl) K
            rw [hfuR, hbc_eq] at hiff
            exact hiff.trans (hch_cov K)
    · -- Amortized `O(n)` time bound!
      rw [hret_eq, htime_eq, hbl_time, hfold_time, hsf_time, hext.1, habove_len]
      simp only [List.length_cons, hmerge_spec.2.2.1]
      by_cases hcs_eq : cs = []
      · have hmt0 : mergeM.time = 0 := hmerge_spec.2.2.2.1 hcs_eq
        have hS1 : S.card = 1 := by rw [hcard_S, hcs_eq]; simp
        simp [hcs_eq, hmt0, hS1]
      · obtain ⟨szMax, others, hszMax_pos, hmax_oth, hperm_sz, hmt_le⟩ :=
          hmerge_spec.2.2.2.2 hcs_eq
        -- Relate `2 * ∑ belLen + 2 * ∑ abLen = 2 * ∑ spLen`.
        have hspl_len : (cs.map fun c ↦ (buildSpineM c).ret.2.1.length).sum =
            (cs.map fun c ↦ (splitSpineM r (buildSpineM c).ret.2.1).ret.1.length).sum +
            (cs.map fun c ↦ (splitSpineM r (buildSpineM c).ret.2.1).ret.2.length).sum := by
          have hgen : ∀ l : List (SearchTree V),
              (l.map fun c ↦ (buildSpineM c).ret.2.1.length).sum =
              (l.map fun c ↦ (splitSpineM r (buildSpineM c).ret.2.1).ret.1.length).sum +
              (l.map fun c ↦ (splitSpineM r (buildSpineM c).ret.2.1).ret.2.length).sum := by
            intro l
            induction l with
            | nil => simp
            | cons a l ihL =>
              have hs := (splitSpineM_spec r (buildSpineM a).ret.2.1).1
              have hlen : (splitSpineM r (buildSpineM a).ret.2.1).ret.1.length +
                  (splitSpineM r (buildSpineM a).ret.2.1).ret.2.length =
                  (buildSpineM a).ret.2.1.length := by
                rw [← List.length_append, hs]
              simp only [List.map_cons, List.sum_cons, ihL]
              omega
          exact hgen cs
        -- Sum IH over all `c ∈ cs`.
        have hIH_sum :
            (cs.map fun c ↦ (buildSpineM c).time).sum +
            2 * (cs.map fun c ↦ (buildSpineM c).ret.2.1.length).sum +
            2 * (cs.map fun c ↦ Nat.log 2 c.verts.card + 2).sum +
            14 * cs.length ≤ 30 * (cs.map fun c ↦ c.verts.card).sum := by
          have hgen : ∀ l : List (SearchTree V), (∀ c ∈ l, c ∈ cs) →
              (l.map fun c ↦ (buildSpineM c).time).sum +
              2 * (l.map fun c ↦ (buildSpineM c).ret.2.1.length).sum +
              2 * (l.map fun c ↦ Nat.log 2 c.verts.card + 2).sum +
              14 * l.length ≤ 30 * (l.map fun c ↦ c.verts.card).sum := by
            intro l hl
            induction l with
            | nil => simp
            | cons a l ihL =>
              have ha := (hih a (hl a List.mem_cons_self)).2.2.2
              have hrest := ihL (fun c hc ↦ hl c (List.mem_cons_of_mem _ hc))
              simp only [List.map_cons, List.sum_cons, List.length_cons]
              omega
          exact hgen cs (fun _ h ↦ h)
        -- Rewrite `∑ (log c.verts.card + 2)` via `hperm_sz`.
        have hlog_perm : (cs.map fun c ↦ Nat.log 2 c.verts.card + 2).sum =
            (Nat.log 2 szMax + 2) + (others.map fun p ↦ Nat.log 2 p.2 + 2).sum := by
          have hp := (hperm_sz.map (fun n ↦ Nat.log 2 n + 2)).sum_eq
          simpa [List.map_map, Function.comp_def] using hp
        have hoth_len : others.length + 1 = cs.length := by
          have := hperm_sz.length_eq
          simp only [List.length_map, List.length_cons] at this
          omega
        have hoth_sum_rel :
            (others.map fun p ↦ 2 * (Nat.log 2 p.2 + 1) + 1).sum + others.length =
            2 * (others.map fun p ↦ Nat.log 2 p.2 + 2).sum := by
          have hgen : ∀ l : List (List (SpineEntry V) × ℕ),
              (l.map fun p ↦ 2 * (Nat.log 2 p.2 + 1) + 1).sum + l.length =
              2 * (l.map fun p ↦ Nat.log 2 p.2 + 2).sum := by
            intro l
            induction l with
            | nil => simp
            | cons p rest ihO =>
              simp only [List.map_cons, List.sum_cons, List.length_cons]
              omega
          exact hgen others
        -- Apply `nat_log_le_add_deg`: `S.card ≤ 1 + cs.length * szMax`.
        have hS_le : S.card ≤ 1 + cs.length * szMax := by
          rw [hcard_S, hperm_sz.sum_eq]
          simp only [List.sum_cons]
          have hoth_le : (others.map Prod.snd).sum ≤ others.length * szMax := by
            have hgen : ∀ l : List (List (SpineEntry V) × ℕ), (∀ p ∈ l, p.2 ≤ szMax) →
                (l.map Prod.snd).sum ≤ l.length * szMax := by
              intro l hl
              induction l with
              | nil => simp
              | cons p rest ihO =>
                have hp := hl p List.mem_cons_self
                have hr := ihO (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq))
                simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
                omega
            exact hgen others hmax_oth
          rw [← hoth_len, Nat.add_mul, one_mul]
          omega
        have hlog_bound : Nat.log 2 S.card ≤ Nat.log 2 szMax + cs.length :=
          nat_log_le_add_deg (List.length_pos_of_ne_nil hcs_eq) hszMax_pos hS_le
        omega

/-- **Algorithm `RankingBasedDT` on `(T, S)`** (`main.tex:272-276`):
picks a spanning rooted tree of `T[S]` and executes `rankingBasedDTOnRooted`. -/
noncomputable def rankingBasedDT [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    (S : Finset V) (hS : IsSubtreeSet T S) : TimeM ℕ (SearchTree V) :=
  rankingBasedDTOnRooted (exists_spanningRootedTree hT hS).choose

/-- **Corollary `vertexRankingCorollary` (`main.tex:274-276`)**:
`rankingBasedDTOnRooted` runs in `O(n)` operations (`≤ 30 * |S|` ticks in `TimeM ℕ`), produces a
valid decision tree for `T[S]` that is exact-optimal for any uniform cost function `w ≥ 0`, and
has depth at most `⌊log₂ |S|⌋ + 1`. -/
theorem vertexRankingCorollary [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} {R : SearchTree V} (hR : IsSpanningRootedTree T S R)
    {w : ℝ} (hw : 0 ≤ w) :
    let res := rankingBasedDTOnRooted R
    IsDecisionTree T S res.ret ∧
    res.ret.cost (fun _ ↦ w) = optCost T S (fun _ ↦ w) ∧
    res.ret.depth ≤ Nat.log 2 S.card + 1 ∧
    res.time ≤ 30 * S.card := by
  have hS := hR.isSubtreeSet
  have hverts := (isSpanningRootedTree_iff.mp hR).1
  obtain ⟨_, hsz, hsp, htm⟩ := buildSpineM_spec hT hR
  obtain ⟨hzr, _, _⟩ := greedyLabel_spec hT hR
  set sp := (buildSpineM R).ret.2.1
  obtain ⟨D, hD_ret, hD_dt, hD_dep⟩ :=
    foldSpineAuxM_full_spec (hverts.symm ▸ hS) (hverts.symm ▸ hzr) hsp
  have hres_ret : (rankingBasedDTOnRooted R).ret = D := by
    rw [(rankingBasedDTOnRooted_eq R).1, show (buildSpineM R).ret.2.1 = sp from rfl, hD_ret]
    rfl
  have hres_time : (rankingBasedDTOnRooted R).time = (buildSpineM R).time + sp.length + 1 := by
    rw [(rankingBasedDTOnRooted_eq R).2, show (buildSpineM R).ret.2.1 = sp from rfl,
      foldSpineAuxM_time]
    omega
  rw [hverts] at hD_dt
  have hsp_inv := spineInv_iff.mp hsp
  have hsp_ne : sp ≠ [] := by
    intro hnil
    obtain ⟨e₀, he₀, _⟩ := (hsp_inv.2.1 (greedyLabel R.root R)).mp
      (mem_visLabels_iff.mpr ⟨R.root, root_isVisibleAt T hT R _, rfl⟩)
    rw [hnil] at he₀; simp at he₀
  set eLast := sp.getLast hsp_ne
  have heLast_mem : eLast ∈ sp := List.getLast_mem hsp_ne
  obtain ⟨huL_vis, hfuL, _, _, _⟩ := hsp_inv.2.2 eLast heLast_mem
  have hD_depth_le : D.depth ≤ greedyLabel eLast.2.1 R + 1 := by
    simpa [eLast, hfuL] using hD_dep
  -- Compare `D.depth` against every valid decision tree `D'` for `T[S]`.
  have hD_min_depth : ∀ D' : SearchTree V, IsDecisionTree T S D' → D.depth ≤ D'.depth := by
    intro D' hD'
    exact le_trans hD_depth_le
      (greedyLabel_le_of_isDecisionTree hT hR hD' eLast.2.1 (hverts ▸ huL_vis.mem_verts))
  -- Uniform-cost formula: `D'.cost (fun _ ↦ w) = (D'.depth : ℝ) * w`.
  have hcost_unif : ∀ D' : SearchTree V, D'.NodupVerts →
      D'.cost (fun _ ↦ w) = (D'.depth : ℝ) * w := by
    intro D' hnd'
    induction D' using SearchTree.ind with
    | h q cs ih =>
      rw [SearchTree.cost_node hnd', SearchTree.depth_node]
      obtain ⟨_, hcs_nd, _⟩ := SearchTree.nodupVerts_node_iff.mp hnd'
      have hfold : cs.foldr (fun c acc ↦ max (c.cost fun _ ↦ w) acc) 0 =
          (SearchTree.depthList cs : ℝ) * w := by
        have hgen : ∀ l : List (SearchTree V), (∀ c ∈ l, c ∈ cs) →
            l.foldr (fun c acc ↦ max (c.cost fun _ ↦ w) acc) 0 =
              (SearchTree.depthList l : ℝ) * w := by
          intro l hl
          induction l with
          | nil => simp [SearchTree.depthList_nil]
          | cons a l ihL =>
            have ha := hl a List.mem_cons_self
            rw [List.foldr_cons, SearchTree.depthList_cons, ih a ha (hcs_nd a ha),
              ihL (fun c hc ↦ hl c (List.mem_cons_of_mem _ hc))]
            push_cast
            rw [max_mul_of_nonneg _ _ hw]
        exact hgen cs (fun _ h ↦ h)
      rw [hfold]
      push_cast
      ring
  refine ⟨hres_ret.symm ▸ hD_dt, ?_, ?_, ?_⟩
  · rw [hres_ret]
    apply le_antisymm
    · obtain ⟨Dopt, hDopt, hoptEq⟩ := exists_optimal_decisionTree T S hS.nonempty (fun _ ↦ w)
      rw [← hoptEq, hcost_unif D hD_dt.nodupVerts, hcost_unif Dopt hDopt.nodupVerts]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD_min_depth Dopt hDopt) hw
    · exact optCost_le_cost hD_dt
  · rw [hres_ret]
    exact le_trans hD_depth_le
      (Nat.add_le_add_right (greedyLabel_le_log hT hR eLast.2.1 (hverts ▸ huL_vis.mem_verts)) 1)
  · rw [hres_time]
    omega

/-- Specification of `rankingBasedDT T hT S hS` directly on `(T, S)`. -/
theorem rankingBasedDT_spec [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) {w : ℝ} (hw : 0 ≤ w) :
    let res := rankingBasedDT T hT S hS
    IsDecisionTree T S res.ret ∧
    res.ret.cost (fun _ ↦ w) = optCost T S (fun _ ↦ w) ∧
    res.ret.depth ≤ Nat.log 2 S.card + 1 ∧
    res.time ≤ 30 * S.card :=
  vertexRankingCorollary hT (exists_spanningRootedTree hT hS).choose_spec hw

/-- **Lemma `baseOfRecursion` (`main.tex:340-363`)**:
Let `T[S_T]` be a tree on `n = |S_T| ≥ 2` vertices with normalized positive costs `c`
(`0 < c v ≤ 1`, `max c = 1`), let `S ⊆ S_T` be a subtree with `∀ v ∈ S, c v ≤ b`, and let
`(a, b]` satisfy `0 < a` and `b ≤ 2 * a`. If either `b ≤ 1 / Real.logb 2 n` or every vertex of
`S` is heavy (`∀ v ∈ S, a < c v`), then the decision tree `D = (rankingBasedDT T hT S hS).ret`
satisfies `D.cost c ≤ 2 * optCost T S_T c`. -/
theorem baseOfRecursion [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S_T S : Finset V} (hS_T : IsSubtreeSet T S_T) (hS : IsSubtreeSet T S) (hsub : S ⊆ S_T)
    (hn : 2 ≤ S_T.card) {c : V → ℝ}
    (hc_pos : ∀ v ∈ S_T, 0 < c v) (hc_le1 : ∀ v ∈ S_T, c v ≤ 1) (hc_max : ∃ v ∈ S_T, c v = 1)
    {a b : ℝ} (ha : 0 < a) (h2a : b ≤ 2 * a) (hcb : ∀ v ∈ S, c v ≤ b)
    (hbase : b ≤ 1 / Real.logb 2 (S_T.card : ℝ) ∨ ∀ v ∈ S, a < c v) :
    (rankingBasedDT T hT S hS).ret.cost c ≤ 2 * optCost T S_T c := by
  set D := (rankingBasedDT T hT S hS).ret
  obtain ⟨hD_dt, hD_opt, hD_dep, _⟩ := rankingBasedDT_spec hT hS (le_of_lt ha)
  rcases hbase with hb_small | hall_heavy
  · -- Case 1: `b ≤ 1 / log₂ n`.
    have hb_nonneg : 0 ≤ b := by
      obtain ⟨v₀, hv₀⟩ := hS.nonempty
      exact le_trans (le_of_lt (hc_pos v₀ (hsub hv₀))) (hcb v₀ hv₀)
    have hcost_le : D.cost c ≤ (D.depth : ℝ) * b :=
      D.cost_le_depth_mul_max hD_dt.nodupVerts (fun v hv ↦ hcb v (hD_dt.verts_eq ▸ hv)) hb_nonneg
    have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (S_T.card : ℝ) := by
      have h2le : (2 : ℝ) ≤ (S_T.card : ℝ) := by exact_mod_cast hn
      have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h2le
      rwa [Real.logb_self_eq_one (by norm_num)] at hle
    have hlog_pos : (0 : ℝ) < Real.logb 2 (S_T.card : ℝ) := by linarith
    have hnat_le : (Nat.log 2 S.card : ℝ) ≤ Real.logb 2 (S_T.card : ℝ) := by
      have h1 : Nat.log 2 S.card ≤ Nat.log 2 S_T.card :=
        Nat.log_mono_right (Finset.card_le_card hsub)
      have h2 : (Nat.log 2 S_T.card : ℤ) = ⌊Real.logb 2 (S_T.card : ℝ)⌋ :=
        (floor_logb_two_eq_nat_log (by omega)).symm
      have h3 : (⌊Real.logb 2 (S_T.card : ℝ)⌋ : ℝ) ≤ Real.logb 2 (S_T.card : ℝ) := Int.floor_le _
      have h1r : (Nat.log 2 S.card : ℝ) ≤ (Nat.log 2 S_T.card : ℝ) := by exact_mod_cast h1
      have h2r : (Nat.log 2 S_T.card : ℝ) = (⌊Real.logb 2 (S_T.card : ℝ)⌋ : ℝ) := by
        exact_mod_cast h2
      linarith
    have hdep_le : (D.depth : ℝ) ≤ Real.logb 2 (S_T.card : ℝ) + 1 := by
      have h1 : (D.depth : ℝ) ≤ (Nat.log 2 S.card : ℝ) + 1 := by exact_mod_cast hD_dep
      linarith
    have hmul : (D.depth : ℝ) * b ≤ 2 := by
      calc (D.depth : ℝ) * b
          ≤ (Real.logb 2 (S_T.card : ℝ) + 1) * (1 / Real.logb 2 (S_T.card : ℝ)) :=
            mul_le_mul hdep_le hb_small hb_nonneg (by linarith)
        _ = 1 + 1 / Real.logb 2 (S_T.card : ℝ) := by field_simp
        _ ≤ 1 + 1 := by
            have : 1 / Real.logb 2 (S_T.card : ℝ) ≤ 1 := (div_le_one hlog_pos).mpr hlog_ge1
            linarith
        _ = 2 := by norm_num
    have hopt_ge1 : 1 ≤ optCost T S_T c :=
      (basicBoundsOnCost hT hS_T hc_pos hc_le1 hc_max).1
    linarith
  · -- Case 2: every vertex of `S` has `a < c v ≤ b ≤ 2a`.
    have hcost_le_2a : D.cost c ≤ 2 * D.cost (fun _ ↦ a) := by
      have hscale : 2 * D.cost (fun _ ↦ a) = D.cost (fun _ ↦ 2 * a) := by
        simpa using (SearchTree.cost_scale (c := fun _ ↦ a) (α := 2) (by norm_num) D).symm
      rw [hscale]
      exact SearchTree.cost_mono hD_dt.nodupVerts fun v hv ↦
        le_trans (hcb v (hD_dt.verts_eq ▸ hv)) h2a
    have hopt_mono : optCost T S (fun _ ↦ a) ≤ optCost T S c :=
      optCost_mono hS.nonempty fun v hv ↦ le_of_lt (hall_heavy v hv)
    have hopt_sub : optCost T S c ≤ optCost T S_T c :=
      subtreeOptLemma hT hS_T hS hsub (fun v hv ↦ le_of_lt (hc_pos v hv))
    linarith

end BuildSpineAndCorollary

end Papers.arxiv_2504_17887
