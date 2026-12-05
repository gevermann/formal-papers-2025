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

public import Papers.arxiv_2504_17887.AuxTreeSize
public import Papers.arxiv_2504_17887.VertexRanking
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith

/-!
# Auxiliary Tree Cost Bound and Heavy-Module Separation (Sections 3.3–3.4 of arXiv:2504.17887)

Proves `auxTreeCostLemma` (`OPT(𝒯_𝒵) ≤ OPT(𝒯)`), `auxTree_comp_atMostOneHeavy`, and
`heavyGroupCostLemma` (`COST_{D_H}(𝒯'⟨H⟩) ≤ 2 · OPT(𝒯)`).
-/

public section

namespace Papers.arxiv_2504_17887

open SimpleGraph

section AuxTreeCostAndHeavyGroup

variable {V : Type*}


/-- General connected-fiber contraction lemma: if `φ : V → Z` maps `S_Z` onto `Z` with
cost-decreasing connected fibers whose edges lift along `G = auxTreeGraph T hT Z`, then
`optCost G Finset.univ (c ∘ val) ≤ optCost T S_Z c`. -/
private theorem optCost_le_of_contraction [DecidableEq V] {T : SimpleGraph V}
    {S_Z Z : Finset V} (hSZ : IsSubtreeSet T S_Z) {G : SimpleGraph Z} (hG : G.IsTree)
    {c : V → ℝ} (hc_nonneg : ∀ v ∈ S_Z, 0 ≤ c v) (φ : V → Z)
    (hφ_id : ∀ z : Z, φ z.1 = z)
    (hφ_le : ∀ x ∈ S_Z, c (φ x).1 ≤ c x)
    (hφ_sub : ∀ z : Z, z.1 ∈ S_Z)
    (hφ_fiber : ∀ z : Z, IsSubtreeSet T (S_Z.filter fun x ↦ φ x = z))
    (hφ_lift : ∀ z₁ z₂ : Z, G.Adj z₁ z₂ →
      ∃ x ∈ S_Z, ∃ y ∈ S_Z, φ x = z₁ ∧ φ y = z₂ ∧ T.Adj x y) :
    optCost G Finset.univ (fun z ↦ c z.1) ≤ optCost T S_Z c := by
  classical
  -- Claim 1: for any subtree `A` of `G`, `pre A` is a subtree of `T`.
  have hpre_tree : ∀ {A : Finset Z}, IsSubtreeSet G A →
      IsSubtreeSet T (S_Z.filter fun x ↦ φ x ∈ A) := by
    intro A hA
    obtain ⟨z₀, hz₀⟩ := hA.nonempty
    have hne : (S_Z.filter fun x ↦ φ x ∈ A).Nonempty :=
      ⟨z₀.1, Finset.mem_filter.mpr ⟨hφ_sub z₀, by rw [hφ_id]; exact hz₀⟩⟩
    have : Nonempty (S_Z.filter fun x ↦ φ x ∈ A : Set V) := ⟨⟨hne.choose, hne.choose_spec⟩⟩
    refine isSubtreeSet_iff.mpr ⟨hne, Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
    have hxSZ := (Finset.mem_filter.mp hx).1
    have hxA := (Finset.mem_filter.mp hx).2
    have hySZ := (Finset.mem_filter.mp hy).1
    have hyA := (Finset.mem_filter.mp hy).2
    have hfib_reach : ∀ {z : Z} (hz : z ∈ A) {u v : V}
        (hu : u ∈ S_Z) (hfu : φ u = z) (hv : v ∈ S_Z) (hfv : φ v = z),
        (T.induce (S_Z.filter (fun x ↦ φ x ∈ A) : Set V)).Reachable
          ⟨u, Finset.mem_filter.mpr ⟨hu, hfu ▸ hz⟩⟩
          ⟨v, Finset.mem_filter.mpr ⟨hv, hfv ▸ hz⟩⟩ := by
      intro z hz u v hu hfu hv hfv
      obtain ⟨w⟩ := (hφ_fiber z).connected ⟨u, Finset.mem_filter.mpr ⟨hu, hfu⟩⟩
        ⟨v, Finset.mem_filter.mpr ⟨hv, hfv⟩⟩
      let f : T.induce (S_Z.filter (fun x ↦ φ x = z) : Set V) →g
          T.induce (S_Z.filter (fun x ↦ φ x ∈ A) : Set V) :=
        ⟨fun p ↦ ⟨p.1, Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp p.2).1, by rw [(Finset.mem_filter.mp p.2).2]; exact hz⟩⟩,
          fun h ↦ h⟩
      exact ⟨w.map f⟩
    obtain ⟨p⟩ := hA.connected ⟨φ x, hxA⟩ ⟨φ y, hyA⟩
    -- Induct on the walk `p` in `G[A]`!
    have hwalk : ∀ {a b : (A : Set Z)} (w : (G.induce (A : Set Z)).Walk a b)
        {u v : V} (hu : u ∈ S_Z) (hfu : φ u = a.1) (hv : v ∈ S_Z) (hfv : φ v = b.1),
        (T.induce (S_Z.filter (fun x ↦ φ x ∈ A) : Set V)).Reachable
          ⟨u, Finset.mem_filter.mpr ⟨hu, hfu ▸ a.2⟩⟩
          ⟨v, Finset.mem_filter.mpr ⟨hv, hfv ▸ b.2⟩⟩ := by
      intro a b w
      induction w with
      | @nil a => intro u v hu hfu hv hfv; exact hfib_reach a.2 hu hfu hv hfv
      | @cons a b d hab rest ih =>
        intro u v hu hfu hv hfv
        obtain ⟨u', hu'SZ, v', hv'SZ, hfu', hfv', hadj⟩ := hφ_lift a.1 b.1 hab
        have hr1 := hfib_reach a.2 hu hfu hu'SZ hfu'
        have hr2 : (T.induce (S_Z.filter (fun x ↦ φ x ∈ A) : Set V)).Reachable
            ⟨u', Finset.mem_filter.mpr ⟨hu'SZ, hfu' ▸ a.2⟩⟩
            ⟨v', Finset.mem_filter.mpr ⟨hv'SZ, hfv' ▸ b.2⟩⟩ := Adj.reachable hadj
        exact (hr1.trans hr2).trans (ih hv'SZ hfv' hv hfv)
    exact hwalk p hxSZ rfl hySZ rfl
  -- Claim 2 (`projectDT`): any DT `D` on `M ⊆ S_Z` projects onto any subtree `A` with `pre A ⊆ M`.
  have hproj : ∀ (D : SearchTree V) (M : Finset V) (A : Finset Z),
      M ⊆ S_Z → IsDecisionTree T M D → IsSubtreeSet G A →
      (S_Z.filter fun x ↦ φ x ∈ A) ⊆ M →
      ∃ D_A : SearchTree Z, IsDecisionTree G A D_A ∧ D_A.cost (fun z ↦ c z.1) ≤ D.cost c := by
    intro D
    induction D using SearchTree.ind with
    | h q cs ih =>
      intro M A hMSZ hDM hA hpreM
      obtain ⟨hqM, hcs, _, hcov⟩ := isDecisionTree_node_iff.mp hDM
      have hqSZ : q ∈ S_Z := hMSZ hqM
      have hDnd := hDM.nodupVerts
      by_cases hφq : φ q ∈ A
      · -- Query `φ q` at root, project each component `K` of `A.erase (φ q)` into its child of `D`!
        have hchild : ∀ K ∈ compSets G (A.erase (φ q)),
            ∃ D_K : SearchTree Z, IsDecisionTree G K D_K ∧
              D_K.cost (fun z ↦ c z.1) ≤ cs.foldr (fun d acc ↦ max (d.cost c) acc) 0 := by
          intro K hK
          have hKtree := isSubtreeSet_of_mem_compSets hK
          have hKsubA : K ⊆ A := (subset_of_mem_compSets hK).trans (Finset.erase_subset _ _)
          have hpreK_sub : (S_Z.filter fun x ↦ φ x ∈ K) ⊆ M.erase q := by
            intro x hx
            have hxSZ := (Finset.mem_filter.mp hx).1
            have hxK := (Finset.mem_filter.mp hx).2
            refine Finset.mem_erase.mpr ⟨?_, hpreM (Finset.mem_filter.mpr ⟨hxSZ, hKsubA hxK⟩)⟩
            intro hxq
            rw [hxq] at hxK
            exact Finset.notMem_erase (φ q) A (subset_of_mem_compSets hK hxK)
          obtain ⟨M_K, ⟨hMKm, hpreMK⟩, _⟩ :=
            existsUnique_compSets_superset (hpre_tree hKtree) hpreK_sub
          obtain ⟨d, hd_cs, hd_verts⟩ := hcov M_K hMKm
          have hMK_sub : M_K ⊆ S_Z :=
            (subset_of_mem_compSets hMKm).trans ((Finset.erase_subset q M).trans hMSZ)
          obtain ⟨D_K, hDK_dt, hDK_cost⟩ :=
            ih d hd_cs M_K K hMK_sub (hd_verts ▸ (hcs d hd_cs).2) hKtree hpreMK
          refine ⟨D_K, hDK_dt, le_trans hDK_cost ?_⟩
          -- `d.cost c ≤ cs.foldr (fun d acc ↦ max (d.cost c) acc) 0`.
          have hfold_le : ∀ l : List (SearchTree V), d ∈ l →
              d.cost c ≤ l.foldr (fun e acc ↦ max (e.cost c) acc) 0 := by
            intro l hl
            induction l with
            | nil => simp at hl
            | cons a l ihL =>
              rcases List.mem_cons.mp hl with rfl | hl'
              · exact le_max_left _ _
              · exact le_trans (ihL hl') (le_max_right _ _)
          exact hfold_le cs hd_cs
        let compList := (compSets G (A.erase (φ q))).toList
        let csA : List (SearchTree Z) := compList.attach.map fun ⟨K, hK⟩ ↦
          (hchild K (Finset.mem_toList.mp hK)).choose
        refine ⟨.node (φ q) csA, ?_, ?_⟩
        · rw [isDecisionTree_node_iff]
          refine ⟨hφq, ?_, ?_, ?_⟩
          · intro d hd
            simp only [csA, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hd
            obtain ⟨K, hK, rfl⟩ := hd
            have hKm := Finset.mem_toList.mp hK
            have hsp := (hchild K hKm).choose_spec.1
            rw [hsp.verts_eq]
            exact ⟨hKm, hsp⟩
          · have hmap : csA.map SearchTree.verts = compList := by
              simp only [csA, List.map_map]
              have hEq : (fun x : { K // K ∈ compList } ↦
                  ((hchild x.1 (Finset.mem_toList.mp x.2)).choose).verts) = Subtype.val := by
                funext ⟨K, hK⟩
                exact (hchild K (Finset.mem_toList.mp hK)).choose_spec.1.verts_eq
              rw [show SearchTree.verts ∘ (fun x : { K // K ∈ compList } ↦
                  (hchild x.1 (Finset.mem_toList.mp x.2)).choose) = Subtype.val from hEq]
              simp
            rw [hmap]
            exact Finset.nodup_toList _
          · intro K hK
            refine ⟨(hchild K hK).choose, ?_, (hchild K hK).choose_spec.1.verts_eq⟩
            simp only [csA, List.mem_map, List.mem_attach, true_and, Subtype.exists]
            exact ⟨K, Finset.mem_toList.mpr hK, rfl⟩
        · have hDA_dt : IsDecisionTree G A (.node (φ q) csA) := by
            rw [isDecisionTree_node_iff]
            refine ⟨hφq, ?_, ?_, ?_⟩
            · intro d hd
              simp only [csA, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hd
              obtain ⟨K, hK, rfl⟩ := hd
              have hKm := Finset.mem_toList.mp hK
              have hsp := (hchild K hKm).choose_spec.1
              rw [hsp.verts_eq]; exact ⟨hKm, hsp⟩
            · have hmap : csA.map SearchTree.verts = compList := by
                simp only [csA, List.map_map]
                have hEq : (fun x : { K // K ∈ compList } ↦
                    ((hchild x.1 (Finset.mem_toList.mp x.2)).choose).verts) = Subtype.val := by
                  funext ⟨K, hK⟩
                  exact (hchild K (Finset.mem_toList.mp hK)).choose_spec.1.verts_eq
                rw [show SearchTree.verts ∘ (fun x : { K // K ∈ compList } ↦
                    (hchild x.1 (Finset.mem_toList.mp x.2)).choose) = Subtype.val from hEq]
                simp
              rw [hmap]; exact Finset.nodup_toList _
            · intro K hK
              refine ⟨(hchild K hK).choose, ?_, (hchild K hK).choose_spec.1.verts_eq⟩
              simp only [csA, List.mem_map, List.mem_attach, true_and, Subtype.exists]
              exact ⟨K, Finset.mem_toList.mpr hK, rfl⟩
          rw [SearchTree.cost_node hDA_dt.nodupVerts, SearchTree.cost_node hDnd]
          have hmax_le : csA.foldr (fun d acc ↦ max (d.cost fun z ↦ c z.1) acc) 0 ≤
              cs.foldr (fun d acc ↦ max (d.cost c) acc) 0 := by
            have h0le : ∀ l : List (SearchTree V),
                0 ≤ l.foldr (fun d acc ↦ max (d.cost c) acc) 0 := by
              intro l
              induction l with
              | nil => simp
              | cons _ _ ihL => exact le_trans ihL (le_max_right _ _)
            have hall : ∀ d ∈ csA,
                d.cost (fun z ↦ c z.1) ≤ cs.foldr (fun e acc ↦ max (e.cost c) acc) 0 := by
              intro d hd
              simp only [csA, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hd
              obtain ⟨K, hK, rfl⟩ := hd
              exact (hchild K (Finset.mem_toList.mp hK)).choose_spec.2
            have hfold : ∀ l : List (SearchTree Z),
                (∀ d ∈ l, d.cost (fun z ↦ c z.1) ≤
                  cs.foldr (fun e acc ↦ max (e.cost c) acc) 0) →
                l.foldr (fun d acc ↦ max (d.cost fun z ↦ c z.1) acc) 0 ≤
                  cs.foldr (fun e acc ↦ max (e.cost c) acc) 0 := by
              intro l hl
              induction l with
              | nil => exact h0le cs
              | cons a l ihL =>
                exact max_le (hl a List.mem_cons_self)
                  (ihL fun d hd ↦ hl d (List.mem_cons_of_mem _ hd))
            exact hfold csA hall
          have hcle := hφ_le q hqSZ
          linarith
      · -- Skip `q`: `pre A ⊆ M.erase q`, so recurse on the unique child covering `pre A`!
        have hpreA_sub : (S_Z.filter fun x ↦ φ x ∈ A) ⊆ M.erase q := fun x hx ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hφq (h ▸ (Finset.mem_filter.mp hx).2), hpreM hx⟩
        obtain ⟨M_A, ⟨hMAm, hpreMA⟩, _⟩ :=
          existsUnique_compSets_superset (hpre_tree hA) hpreA_sub
        obtain ⟨d, hd_cs, hd_verts⟩ := hcov M_A hMAm
        have hMA_sub : M_A ⊆ S_Z :=
          (subset_of_mem_compSets hMAm).trans ((Finset.erase_subset q M).trans hMSZ)
        obtain ⟨D_A, hDA_dt, hDA_cost⟩ :=
          ih d hd_cs M_A A hMA_sub (hd_verts ▸ (hcs d hd_cs).2) hA hpreMA
        refine ⟨D_A, hDA_dt, le_trans hDA_cost ?_⟩
        rw [SearchTree.cost_node hDnd]
        have hfold_le : ∀ l : List (SearchTree V), d ∈ l →
            d.cost c ≤ l.foldr (fun e acc ↦ max (e.cost c) acc) 0 := by
          intro l hl
          induction l with
          | nil => simp at hl
          | cons a l ihL =>
            rcases List.mem_cons.mp hl with rfl | hl'
            · exact le_max_left _ _
            · exact le_trans (ihL hl') (le_max_right _ _)
        have hcq := hc_nonneg q hqSZ
        have := hfold_le cs hd_cs
        linarith
  obtain ⟨Dopt, hDopt_dt, hDopt_eq⟩ := exists_optimal_decisionTree T S_Z hSZ.nonempty c
  have hpre_univ : (S_Z.filter fun x ↦ φ x ∈ (Finset.univ : Finset Z)) ⊆ S_Z :=
    Finset.filter_subset _ _
  obtain ⟨D_Z, hDZ_dt, hDZ_cost⟩ :=
    hproj Dopt S_Z Finset.univ Finset.Subset.rfl hDopt_dt (isSubtreeSet_univ hG) hpre_univ
  exact le_trans (optCost_le_cost hDZ_dt) (hDopt_eq ▸ hDZ_cost)

/-- **Lemma `auxTreeCostLemma` (`main.tex:402-420`)**:
For any subtree `S` with nonnegative costs `c` and nonempty `heavyModules T S c a`,
`optCost (auxTreeGraph T hT Z) Finset.univ (c ∘ val) ≤ optCost T S c`. -/
theorem auxTreeCostLemma [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) {c : V → ℝ} (hc_nonneg : ∀ v ∈ S, 0 ≤ c v) {a : ℝ}
    (hH : (heavyModules T S c a).Nonempty) :
    optCost (auxTreeGraph T hT (auxSetZ T hT S c a)) Finset.univ (fun z ↦ c z.1) ≤
      optCost T S c := by
  classical
  set X := auxSetX T S c a
  set SX := subtreeSpan T X
  set Y := auxSetY T S c a
  set Z := auxSetZ T hT S c a
  have hXne : X.Nonempty := auxSetX_nonempty_iff.mpr hH
  have hSX : IsSubtreeSet T SX := isSubtreeSet_subtreeSpan hT hXne
  have hSX_sub_S : SX ⊆ S := subtreeSpan_subset_of_isSubtreeSet hT hS (auxSetX_subset T S c a)
  have hZne : Z.Nonempty :=
    hXne.mono ((auxSetX_subset_auxSetY T S c a).trans (auxSetY_subset_auxSetZ T hT S c a))
  have hGZ : (auxTreeGraph T hT Z).IsTree :=
    isTree_auxTreeGraph hT hZne (isMedianClosed_auxSetZ hT hH)
  -- Helper: every `K ∈ compSets T (SX \ Y)` meets `Z` in the UNIQUE vertex `minCostVert c K`!
  have hK_bare : ∀ {K : Finset V}, K ∈ compSets T (SX \ Y) →
      K ∈ bareOpenPaths T hT Y ∧ K.Nonempty := fun hK ↦ by
    obtain ⟨_, _, _, _, _, _, hbare, _⟩ := comp_sdiff_auxSetY_eq_bareOpenPath hT hH hK
    exact ⟨hbare, (isSubtreeSet_of_mem_compSets hK).nonempty⟩
  have hmin_in_Z : ∀ {K : Finset V} (hK : K ∈ compSets T (SX \ Y)),
      minCostVert c K (hK_bare hK).2 ∈ Z := fun hK ↦
    mem_auxSetZ_iff.mpr (Or.inr ⟨_, (hK_bare hK).1, (hK_bare hK).2, rfl⟩)
  -- Distinct bare open paths in `bareOpenPaths T hT Y` are components of `SX \ Y`, hence disjoint!
  have hbare_mem_comp : ∀ {P : Finset V}, P ∈ bareOpenPaths T hT Y → P ∈ compSets T (SX \ Y) := by
    intro P hP
    obtain ⟨u, huY, v, hvY, huv_ne, hne, hdisj, rfl⟩ := mem_bareOpenPaths_iff.mp hP
    obtain ⟨w, hwP⟩ := hne
    have hwSX : w ∈ SX := treePathVerts_subset_of_isSubtreeSet hT hSX
      (auxSetY_subset_subtreeSpanX T S c a huY) (auxSetY_subset_subtreeSpanX T S c a hvY)
      ((mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hwP).1)
    have hwDiff : w ∈ SX \ Y := Finset.mem_sdiff.mpr ⟨hwSX, Finset.disjoint_left.mp hdisj hwP⟩
    set K := compOf T (SX \ Y) w
    have hKm : K ∈ compSets T (SX \ Y) := mem_compSets_iff.mpr ⟨w, hwDiff, rfl⟩
    obtain ⟨u', hu'Y, v', hv'Y, huv', hKeq, _, hNeq⟩ := comp_sdiff_auxSetY_eq_bareOpenPath hT hH hKm
    -- Since `openPath u v ⊆ SX \ Y` is connected and contains `w`, `openPath u v ⊆ K`!
    have hPsubD : openPath T hT u v ⊆ SX \ Y := fun z hz ↦
      Finset.mem_sdiff.mpr ⟨treePathVerts_subset_of_isSubtreeSet hT hSX
        (auxSetY_subset_subtreeSpanX T S c a huY) (auxSetY_subset_subtreeSpanX T S c a hvY)
        ((mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hz).1),
        Finset.disjoint_left.mp hdisj hz⟩
    have hPtree : IsSubtreeSet T (openPath T hT u v) := by
      refine isSubtreeSet_of_path_convex hT ⟨w, hwP⟩ ?_
      intro x hx y hy z hz
      have hxP := (mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hx).1
      have hyP := (mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hy).1
      have hzP : z ∈ treePathVerts T hT u v := by
        have h1 := treePathVerts_eq_union_of_mem hT hxP
        have h2 := treePathVerts_eq_union_of_mem hT hyP
        have hsub := treePathVerts_subset_union hT x u y hz
        rw [treePathVerts_symm hT x u] at hsub
        rcases Finset.mem_union.mp hsub with h | h
        · rw [h1]; exact Finset.mem_union_left _ h
        · rw [h2]; exact Finset.mem_union_left _ h
      have hzu : z ≠ u := by
        intro hzu_eq
        rw [hzu_eq] at hz
        have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support ((mem_treePathVerts_iff hT).mp hxP)
        have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support ((mem_treePathVerts_iff hT).mp hyP)
        have hu_not : u ∉ treePathVerts T hT x y := by
          have hxE : x ∈ SX.erase u :=
            Finset.mem_erase.mpr
              ⟨((mem_openPath_iff hT).mp hx).2.1, (Finset.mem_sdiff.mp (hPsubD hx)).1⟩
          have hyE : y ∈ SX.erase u :=
            Finset.mem_erase.mpr
              ⟨((mem_openPath_iff hT).mp hy).2.1, (Finset.mem_sdiff.mp (hPsubD hy)).1⟩
          rw [← mem_compOf_erase_iff_not_mem_path hT hSX hxE hyE]
          have hvE : v ∈ SX.erase u :=
            Finset.mem_erase.mpr
              ⟨huv_ne.symm, auxSetY_subset_subtreeSpanX T S c a hvY⟩
          have hxv : u ∉ treePathVerts T hT x v := fun h ↦ by
            have h4 :=
              hT.dist_add_dist_eq_of_mem_uniquePath_support ((mem_treePathVerts_iff hT).mp h)
            have hsym := SimpleGraph.dist_comm (G := T) (u := u) (v := x)
            have hzero : T.dist u x = 0 := by omega
            exact ((mem_openPath_iff hT).mp hx).2.1
              ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hzero).resolve_right
                (not_not.mpr (hT.connected.preconnected u x))).symm
          have hyv : u ∉ treePathVerts T hT y v := fun h ↦ by
            have h4 :=
              hT.dist_add_dist_eq_of_mem_uniquePath_support ((mem_treePathVerts_iff hT).mp h)
            have hsym := SimpleGraph.dist_comm (G := T) (u := u) (v := y)
            have hzero : T.dist u y = 0 := by omega
            exact ((mem_openPath_iff hT).mp hy).2.1
              ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hzero).resolve_right
                (not_not.mpr (hT.connected.preconnected u y))).symm
          have h1' := (mem_compOf_erase_iff_not_mem_path hT hSX hxE hvE).mpr hxv
          have h2' := (mem_compOf_erase_iff_not_mem_path hT hSX hyE hvE).mpr hyv
          rw [← compOf_eq_of_mem h1']
          exact mem_compOf_symm h2'
        exact hu_not hz
      have hzv : z ≠ v := by
        intro hzv_eq
        rw [hzv_eq] at hz
        have hv_not : v ∉ treePathVerts T hT x y := by
          have hxE : x ∈ SX.erase v :=
            Finset.mem_erase.mpr
              ⟨((mem_openPath_iff hT).mp hx).2.2, (Finset.mem_sdiff.mp (hPsubD hx)).1⟩
          have hyE : y ∈ SX.erase v :=
            Finset.mem_erase.mpr
              ⟨((mem_openPath_iff hT).mp hy).2.2, (Finset.mem_sdiff.mp (hPsubD hy)).1⟩
          rw [← mem_compOf_erase_iff_not_mem_path hT hSX hxE hyE]
          have huE : u ∈ SX.erase v :=
            Finset.mem_erase.mpr
              ⟨huv_ne, auxSetY_subset_subtreeSpanX T S c a huY⟩
          have h1 :=
            hT.dist_add_dist_eq_of_mem_uniquePath_support ((mem_treePathVerts_iff hT).mp hxP)
          have h2 :=
            hT.dist_add_dist_eq_of_mem_uniquePath_support ((mem_treePathVerts_iff hT).mp hyP)
          have hxu : v ∉ treePathVerts T hT x u := fun h ↦ by
            have h4 :=
              hT.dist_add_dist_eq_of_mem_uniquePath_support ((mem_treePathVerts_iff hT).mp h)
            have hsym := SimpleGraph.dist_comm (G := T) (u := v) (v := x)
            have hsym2 := SimpleGraph.dist_comm (G := T) (u := u) (v := x)
            have hsym3 := SimpleGraph.dist_comm (G := T) (u := u) (v := v)
            have hzero : T.dist x v = 0 := by omega
            exact ((mem_openPath_iff hT).mp hx).2.2
              ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hzero).resolve_right
                (not_not.mpr (hT.connected.preconnected x v)))
          have hyu : v ∉ treePathVerts T hT y u := fun h ↦ by
            have h4 :=
              hT.dist_add_dist_eq_of_mem_uniquePath_support ((mem_treePathVerts_iff hT).mp h)
            have hsym := SimpleGraph.dist_comm (G := T) (u := v) (v := y)
            have hsym2 := SimpleGraph.dist_comm (G := T) (u := u) (v := y)
            have hsym3 := SimpleGraph.dist_comm (G := T) (u := u) (v := v)
            have hzero : T.dist y v = 0 := by omega
            exact ((mem_openPath_iff hT).mp hy).2.2
              ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hzero).resolve_right
                (not_not.mpr (hT.connected.preconnected y v)))
          have h1' := (mem_compOf_erase_iff_not_mem_path hT hSX hxE huE).mpr hxu
          have h2' := (mem_compOf_erase_iff_not_mem_path hT hSX hyE huE).mpr hyu
          rw [← compOf_eq_of_mem h1']
          exact mem_compOf_symm h2'
        exact hv_not hz
      exact (mem_openPath_iff hT).mpr ⟨(mem_treePathVerts_iff hT).mp hzP, hzu, hzv⟩
    obtain ⟨M, ⟨hMm, hPM⟩, _⟩ := existsUnique_compSets_superset hPtree hPsubD
    have hMeq : M = K := (compOf_eq_of_mem_compSets hMm (hPM hwP)).symm
    have hPsubK : openPath T hT u v ⊆ K := hMeq ▸ hPM
    -- Moreover `u, v ∈ neighborsIn T SX K = {u', v'}`, so `openPath u v = K`.
    have hu_in_N : u ∈ neighborsIn T SX K := by
      -- First step from `u` toward `v` lies in `openPath u v ⊆ K`!
      cases hpath : hT.uniquePath u v with
      | nil => exact absurd rfl huv_ne
      | @cons _ n _ hadj rest =>
        have hn_ne_v : n ≠ v := by
          rintro rfl
          have h0 : openPath T hT u n = ∅ := openPath_of_adj hT hadj
          rw [h0] at hwP; simp at hwP
        have hnP : n ∈ openPath T hT u v := (mem_openPath_iff hT).mpr
          ⟨by rw [hpath, Walk.support_cons]; exact List.mem_cons_of_mem _ rest.start_mem_support,
            hadj.ne.symm, hn_ne_v⟩
        exact mem_neighborsIn_iff.mpr ⟨auxSetY_subset_subtreeSpanX T S c a huY,
          fun h ↦ (Finset.mem_sdiff.mp (subset_of_mem_compSets hKm h)).2 huY,
          n, hPsubK hnP, hadj.symm⟩
    have hv_in_N : v ∈ neighborsIn T SX K := by
      cases hpath : hT.uniquePath v u with
      | nil => exact absurd rfl huv_ne.symm
      | @cons _ n _ hadj rest =>
        have hn_ne_u : n ≠ u := by
          rintro rfl
          have h0 : openPath T hT n v = ∅ := openPath_of_adj hT hadj.symm
          rw [h0] at hwP; simp at hwP
        have hnP : n ∈ openPath T hT u v := by
          rw [openPath_symm hT]
          exact (mem_openPath_iff hT).mpr
            ⟨by rw [hpath, Walk.support_cons]; exact List.mem_cons_of_mem _ rest.start_mem_support,
              hadj.ne.symm, hn_ne_u⟩
        exact mem_neighborsIn_iff.mpr ⟨auxSetY_subset_subtreeSpanX T S c a hvY,
          fun h ↦ (Finset.mem_sdiff.mp (subset_of_mem_compSets hKm h)).2 hvY,
          n, hPsubK hnP, hadj.symm⟩
    rw [hNeq, Finset.mem_insert, Finset.mem_singleton] at hu_in_N hv_in_N
    rcases hu_in_N with rfl | rfl <;> rcases hv_in_N with rfl | rfl
    · exact absurd rfl huv_ne
    · exact hKeq ▸ hKm
    · rw [openPath_symm hT]; exact hKeq ▸ hKm
    · exact absurd rfl huv_ne
  -- Define the contraction map `φ : V → Z`!
  let z₀ : Z := ⟨hZne.choose, hZne.choose_spec⟩
  let φ : V → Z := fun x ↦
    if hxY : x ∈ Y then ⟨x, auxSetY_subset_auxSetZ T hT S c a hxY⟩
    else if hxSX : x ∈ SX then
      have hK : compOf T (SX \ Y) x ∈ compSets T (SX \ Y) :=
        mem_compSets_iff.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxSX, hxY⟩, rfl⟩
      ⟨minCostVert c (compOf T (SX \ Y) x) (hK_bare hK).2, hmin_in_Z hK⟩
    else z₀
  -- Verify properties (1), (2), (3), (5) of `φ` and invoke `optCost_le_of_contraction`!
  have hφ_id : ∀ z : Z, φ z.1 = z := by
    intro z
    by_cases hzY : z.1 ∈ Y
    · simp only [φ, hzY, ↓reduceDIte]
    · have hzSX : z.1 ∈ SX := auxSetZ_subset_subtreeSpanX hT hH z.2
      simp only [φ, hzY, hzSX, ↓reduceDIte]
      obtain ⟨P, hP, hPne, hPeq⟩ := (mem_auxSetZ_iff.mp z.2).resolve_left hzY
      have hPcomp : P ∈ compSets T (SX \ Y) := hbare_mem_comp hP
      have hzP : z.1 ∈ P := hPeq ▸ minCostVert_mem c P hPne
      have hKeq : compOf T (SX \ Y) z.1 = P := compOf_eq_of_mem_compSets hPcomp hzP
      apply Subtype.ext
      dsimp only
      simp_rw [hKeq]
      exact hPeq
  have hφ_le : ∀ x ∈ SX, c (φ x).1 ≤ c x := by
    intro x hxSX
    by_cases hxY : x ∈ Y
    · simp only [φ, hxY, ↓reduceDIte, le_rfl]
    · simp only [φ, hxY, hxSX, ↓reduceDIte]
      exact minCostVert_le c _ _ (mem_compOf_self (Finset.mem_sdiff.mpr ⟨hxSX, hxY⟩))
  have hφ_fiber : ∀ z : Z, IsSubtreeSet T (SX.filter fun x ↦ φ x = z) := by
    intro z
    by_cases hzY : z.1 ∈ Y
    · have hflt : (SX.filter fun x ↦ φ x = z) = {z.1} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hxSX, hfx⟩
          by_cases hxY : x ∈ Y
          · simp only [φ, hxY, ↓reduceDIte] at hfx
            exact congrArg Subtype.val hfx
          · exfalso
            simp only [φ, hxY, hxSX, ↓reduceDIte] at hfx
            have hK : compOf T (SX \ Y) x ∈ compSets T (SX \ Y) :=
              mem_compSets_iff.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxSX, hxY⟩, rfl⟩
            have hmem : z.1 ∈ compOf T (SX \ Y) x :=
              (congrArg Subtype.val hfx) ▸ minCostVert_mem c _ _
            exact (Finset.mem_sdiff.mp (compOf_subset x hmem)).2 hzY
        · rintro rfl
          exact ⟨auxSetZ_subset_subtreeSpanX hT hH z.2, hφ_id z⟩
      rw [hflt]
      exact isSubtreeSet_singleton T z.1
    · have hzSX : z.1 ∈ SX := auxSetZ_subset_subtreeSpanX hT hH z.2
      have hK : compOf T (SX \ Y) z.1 ∈ compSets T (SX \ Y) :=
        mem_compSets_iff.mpr ⟨z.1, Finset.mem_sdiff.mpr ⟨hzSX, hzY⟩, rfl⟩
      have hflt : (SX.filter fun x ↦ φ x = z) = compOf T (SX \ Y) z.1 := by
        ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hxSX, hfx⟩
          by_cases hxY : x ∈ Y
          · simp only [φ, hxY, ↓reduceDIte] at hfx
            exact absurd ((congrArg Subtype.val hfx) ▸ hxY) hzY
          · simp only [φ, hxY, hxSX, ↓reduceDIte] at hfx
            have hz_in : z.1 ∈ compOf T (SX \ Y) x :=
              (congrArg Subtype.val hfx) ▸ minCostVert_mem c _ _
            exact mem_compOf_symm hz_in
        · intro hxK
          have hxD := compOf_subset z.1 hxK
          have hxSX := (Finset.mem_sdiff.mp hxD).1
          have hxnotY := (Finset.mem_sdiff.mp hxD).2
          refine ⟨hxSX, ?_⟩
          have hEq : compOf T (SX \ Y) x = compOf T (SX \ Y) z.1 := compOf_eq_of_mem hxK
          have hid := hφ_id z
          simp only [φ, hzY, hzSX, ↓reduceDIte] at hid
          simp only [φ, hxnotY, hxSX, ↓reduceDIte]
          apply Subtype.ext
          dsimp only
          simp_rw [hEq]
          exact congrArg Subtype.val hid
      rw [hflt]
      exact isSubtreeSet_compOf (Finset.mem_sdiff.mpr ⟨hzSX, hzY⟩)
  have hφ_lift : ∀ z₁ z₂ : Z, (auxTreeGraph T hT Z).Adj z₁ z₂ →
      ∃ x ∈ SX, ∃ y ∈ SX, φ x = z₁ ∧ φ y = z₂ ∧ T.Adj x y := by
    rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ hadj
    obtain ⟨hne12, hdisj12⟩ := auxTreeGraph_adj_iff.mp hadj
    have ha12 : a₁ ≠ a₂ := fun h ↦ hne12 (Subtype.ext h)
    by_cases hemp : openPath T hT a₁ a₂ = ∅
    · -- `openPath a₁ a₂ = ∅` and `a₁ ≠ a₂` implies `T.Adj a₁ a₂` directly!
      have hadjT : T.Adj a₁ a₂ := by
        cases hp : hT.uniquePath a₁ a₂ with
        | nil => exact absurd rfl ha12
        | @cons _ w _ h1 rest =>
          cases rest with
          | nil => exact h1
          | @cons _ w' _ h2 rest' =>
            have hw_ne_a2 : w ≠ a₂ := by
              intro h
              have hnd := (hT.uniquePath_isPath a₁ a₂).support_nodup
              rw [hp, Walk.support_cons, Walk.support_cons,
                List.nodup_cons, List.nodup_cons] at hnd
              exact hnd.2.1 (h ▸ rest'.end_mem_support)
            have hwO : w ∈ openPath T hT a₁ a₂ := (mem_openPath_iff hT).mpr
              ⟨by rw [hp, Walk.support_cons, Walk.support_cons]; simp, h1.ne.symm, hw_ne_a2⟩
            rw [hemp] at hwO; simp at hwO
      exact ⟨a₁, auxSetZ_subset_subtreeSpanX hT hH ha₁,
        a₂, auxSetZ_subset_subtreeSpanX hT hH ha₂, hφ_id ⟨a₁, ha₁⟩, hφ_id ⟨a₂, ha₂⟩, hadjT⟩
    · -- `openPath a₁ a₂` is nonempty and disjoint from `Z` (hence disjoint from `Y`!).
      have hneO : (openPath T hT a₁ a₂).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      have hdisjY : Disjoint (openPath T hT a₁ a₂) Y :=
        hdisj12.mono_right (auxSetY_subset_auxSetZ T hT S c a)
      have hnot_both_Y : ¬ (a₁ ∈ Y ∧ a₂ ∈ Y) := by
        rintro ⟨h1, h2⟩
        have hbare : openPath T hT a₁ a₂ ∈ bareOpenPaths T hT Y :=
          mem_bareOpenPaths_iff.mpr ⟨a₁, h1, a₂, h2, ha12, hneO, hdisjY, rfl⟩
        have hmZ : minCostVert c (openPath T hT a₁ a₂) hneO ∈ Z :=
          mem_auxSetZ_iff.mpr (Or.inr ⟨_, hbare, hneO, rfl⟩)
        exact Finset.disjoint_left.mp hdisj12 (minCostVert_mem c _ hneO) hmZ
      have hO_sub_D : openPath T hT a₁ a₂ ⊆ SX \ Y := fun w hw ↦
        Finset.mem_sdiff.mpr ⟨treePathVerts_subset_of_isSubtreeSet hT hSX
          (auxSetZ_subset_subtreeSpanX hT hH ha₁) (auxSetZ_subset_subtreeSpanX hT hH ha₂)
          ((mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hw).1),
          Finset.disjoint_left.mp hdisjY hw⟩
      by_cases h1Y : a₁ ∈ Y
      · have h2notY : a₂ ∉ Y := fun h2 ↦ hnot_both_Y ⟨h1Y, h2⟩
        cases hp : hT.uniquePath a₁ a₂ with
        | nil => exact absurd rfl ha12
        | @cons _ w _ h1 rest =>
          have hw_ne_a2 : w ≠ a₂ := by
            intro hwa2
            rw [hwa2] at h1
            exact hemp (openPath_of_adj hT h1)
          have hwO : w ∈ openPath T hT a₁ a₂ := (mem_openPath_iff hT).mpr
            ⟨by rw [hp, Walk.support_cons]; exact List.mem_cons_of_mem _ rest.start_mem_support,
              h1.ne.symm, hw_ne_a2⟩
          have hrest_in : ∀ q ∈ rest.support, q ∈ SX \ Y := by
            intro q hq
            by_cases hqa2 : q = a₂
            · exact hqa2 ▸ Finset.mem_sdiff.mpr ⟨auxSetZ_subset_subtreeSpanX hT hH ha₂, h2notY⟩
            · have hq_ne_a1 : q ≠ a₁ := by
                intro h
                have hnd := (hT.uniquePath_isPath a₁ a₂).support_nodup
                rw [hp, Walk.support_cons, List.nodup_cons] at hnd
                exact hnd.1 (h ▸ hq)
              exact hO_sub_D ((mem_openPath_iff hT).mpr
                ⟨by rw [hp, Walk.support_cons]; exact List.mem_cons_of_mem _ hq, hq_ne_a1, hqa2⟩)
          have hw_reach : w ∈ compOf T (SX \ Y) a₂ :=
            mem_compOf_symm (mem_compOf_iff.mpr ⟨hrest_in w rest.start_mem_support,
              hrest_in a₂ rest.end_mem_support, ⟨rest.induce _ hrest_in⟩⟩)
          have hφw : φ w = ⟨a₂, ha₂⟩ := by
            have hEq : compOf T (SX \ Y) w = compOf T (SX \ Y) a₂ := compOf_eq_of_mem hw_reach
            have hid := hφ_id ⟨a₂, ha₂⟩
            have hwD := hO_sub_D hwO
            have ha₂SX : a₂ ∈ SX := auxSetZ_subset_subtreeSpanX hT hH ha₂
            simp only [φ, h2notY, ha₂SX, ↓reduceDIte] at hid
            simp only [φ, (Finset.mem_sdiff.mp hwD).2, (Finset.mem_sdiff.mp hwD).1, ↓reduceDIte]
            apply Subtype.ext; dsimp only; simp_rw [hEq]; exact congrArg Subtype.val hid
          exact ⟨a₁, auxSetZ_subset_subtreeSpanX hT hH ha₁, w,
            (Finset.mem_sdiff.mp (hO_sub_D hwO)).1, hφ_id ⟨a₁, ha₁⟩, hφw, h1⟩
      · cases hp : hT.uniquePath a₂ a₁ with
        | nil => exact absurd rfl ha12.symm
        | @cons _ w _ h1 rest =>
          have hw_ne_a1 : w ≠ a₁ := by
            intro hwa1
            rw [hwa1] at h1
            exact hemp (openPath_of_adj hT h1.symm)
          have hwO : w ∈ openPath T hT a₁ a₂ := by
            rw [openPath_symm hT]
            exact (mem_openPath_iff hT).mpr
              ⟨by rw [hp, Walk.support_cons]; exact List.mem_cons_of_mem _ rest.start_mem_support,
                h1.ne.symm, hw_ne_a1⟩
          have hrest_in : ∀ q ∈ rest.support, q ∈ SX \ Y := by
            intro q hq
            by_cases hqa1 : q = a₁
            · exact hqa1 ▸ Finset.mem_sdiff.mpr ⟨auxSetZ_subset_subtreeSpanX hT hH ha₁, h1Y⟩
            · have hq_ne_a2 : q ≠ a₂ := by
                intro h
                have hnd := (hT.uniquePath_isPath a₂ a₁).support_nodup
                rw [hp, Walk.support_cons, List.nodup_cons] at hnd
                exact hnd.1 (h ▸ hq)
              exact hO_sub_D (by
                rw [openPath_symm hT]
                exact (mem_openPath_iff hT).mpr
                  ⟨by rw [hp, Walk.support_cons]; exact List.mem_cons_of_mem _ hq, hq_ne_a2, hqa1⟩)
          have hw_reach : w ∈ compOf T (SX \ Y) a₁ :=
            mem_compOf_symm (mem_compOf_iff.mpr ⟨hrest_in w rest.start_mem_support,
              hrest_in a₁ rest.end_mem_support, ⟨rest.induce _ hrest_in⟩⟩)
          have hφw : φ w = ⟨a₁, ha₁⟩ := by
            have hEq : compOf T (SX \ Y) w = compOf T (SX \ Y) a₁ := compOf_eq_of_mem hw_reach
            have hid := hφ_id ⟨a₁, ha₁⟩
            have hwD := hO_sub_D hwO
            have ha₁SX : a₁ ∈ SX := auxSetZ_subset_subtreeSpanX hT hH ha₁
            simp only [φ, h1Y, ha₁SX, ↓reduceDIte] at hid
            simp only [φ, (Finset.mem_sdiff.mp hwD).2, (Finset.mem_sdiff.mp hwD).1, ↓reduceDIte]
            apply Subtype.ext; dsimp only; simp_rw [hEq]; exact congrArg Subtype.val hid
          exact ⟨w, (Finset.mem_sdiff.mp (hO_sub_D hwO)).1,
            a₂, auxSetZ_subset_subtreeSpanX hT hH ha₂, hφw, hφ_id ⟨a₂, ha₂⟩, h1.symm⟩
  have h1 := optCost_le_of_contraction hSX hGZ (fun v hv ↦ hc_nonneg v (hSX_sub_S hv)) φ
    hφ_id hφ_le (fun z ↦ auxSetZ_subset_subtreeSpanX hT hH z.2) hφ_fiber hφ_lift
  exact le_trans h1 (subtreeOptLemma hT hS hSX hSX_sub_S hc_nonneg)

/-- **Structural separation property (`main.tex:383`)**:
For every connected component `S' ∈ compSets T (S \ auxSetZ T hT S c a)`:
1. All heavy vertices of `S'` (`H' := S'.filter fun v ↦ a < c v`) form at most one connected
   heavy module (`H' = ∅ ∨ IsSubtreeSet T H'`).
2. `neighborsIn T S S' ⊆ auxSetZ T hT S c a`.
3. Every `L ∈ compSets T (S' \ H')` consists purely of light vertices (`∀ v ∈ L, c v ≤ a`). -/
theorem auxTree_comp_atMostOneHeavy [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) {c : V → ℝ} {a : ℝ}
    (hH : (heavyModules T S c a).Nonempty) {S' : Finset V}
    (hS' : S' ∈ compSets T (S \ auxSetZ T hT S c a)) :
    let H' := S'.filter fun v ↦ a < c v
    (H' = ∅ ∨ IsSubtreeSet T H') ∧
    neighborsIn T S S' ⊆ auxSetZ T hT S c a ∧
    ∀ L ∈ compSets T (S' \ H'), ∀ v ∈ L, c v ≤ a := by
  classical
  set Z := auxSetZ T hT S c a
  set Y := auxSetY T S c a
  set X := auxSetX T S c a
  set SX := subtreeSpan T X
  set H' := S'.filter fun v ↦ a < c v
  have hS'tree : IsSubtreeSet T S' := isSubtreeSet_of_mem_compSets hS'
  have hS'subD : S' ⊆ S \ Z := subset_of_mem_compSets hS'
  have hS'subS : S' ⊆ S := hS'subD.trans Finset.sdiff_subset
  have hS'disjZ : Disjoint S' Z :=
    Finset.disjoint_left.mpr fun x hx ↦ (Finset.mem_sdiff.mp (hS'subD hx)).2
  have hNsubZ : neighborsIn T S S' ⊆ Z := neighborsIn_compSets_sdiff_subset hS'
  refine ⟨?_, hNsubZ, ?_⟩
  · by_cases hH'emp : H' = ∅
    · exact Or.inl hH'emp
    · right
      have hH'ne : H'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hH'emp
      obtain ⟨v₀, hv₀⟩ := hH'ne
      have hv₀S' := (Finset.mem_filter.mp hv₀).1
      have hv₀_gt := (Finset.mem_filter.mp hv₀).2
      set M₀ := compOf T (S.filter fun v ↦ a < c v) v₀
      have hM₀c : M₀ ∈ compSets T (S.filter fun v ↦ a < c v) :=
        mem_compSets_iff.mpr ⟨v₀, Finset.mem_filter.mpr ⟨hS'subS hv₀S', hv₀_gt⟩, rfl⟩
      have hM₀m : M₀ ∈ heavyModules T S c a := mem_heavyModules_iff.mpr hM₀c
      -- Show EVERY `v ∈ H'` belongs to `M₀`!
      have hH'_sub_M₀ : ∀ v ∈ H', v ∈ M₀ := by
        intro v hv
        have hvS' := (Finset.mem_filter.mp hv).1
        have hv_gt := (Finset.mem_filter.mp hv).2
        set M₁ := compOf T (S.filter fun u ↦ a < c u) v
        have hM₁c : M₁ ∈ compSets T (S.filter fun u ↦ a < c u) :=
          mem_compSets_iff.mpr ⟨v, Finset.mem_filter.mpr ⟨hS'subS hvS', hv_gt⟩, rfl⟩
        have hM₁m : M₁ ∈ heavyModules T S c a := mem_heavyModules_iff.mpr hM₁c
        by_contra hvnotM₀
        have hMne : M₀ ≠ M₁ := fun h ↦ hvnotM₀ (h ▸ mem_compOf_self
          (Finset.mem_filter.mpr ⟨hS'subS hvS', hv_gt⟩))
        have hMdisj : Disjoint M₀ M₁ := disjoint_of_mem_compSets hM₀c hM₁c hMne
        obtain ⟨x₀, hx₀X, hx₀M₀⟩ := auxSetX_meets_heavyModule hM₀m
        obtain ⟨x₁, hx₁X, hx₁M₁⟩ := auxSetX_meets_heavyModule hM₁m
        have hx₀Z : x₀ ∈ Z :=
          auxSetY_subset_auxSetZ T hT S c a (auxSetX_subset_auxSetY T S c a hx₀X)
        have hx₁Z : x₁ ∈ Z :=
          auxSetY_subset_auxSetZ T hT S c a (auxSetX_subset_auxSetY T S c a hx₁X)
        -- First exit from `S'` along a walk in `M` from `u ∈ S'` to `x ∉ S'` lies in `M ∩ N(S')`.
        have hfirst : ∀ {u x : V} {M : Finset V}, IsSubtreeSet T M → M ⊆ S →
            u ∈ S' → u ∈ M → x ∉ S' → x ∈ M →
            ∃ z ∈ M, z ∈ Z ∧ z ∈ neighborsIn T S S' := by
          intro u x M hMtree hMS huS' huM hxnotS' hxM
          obtain ⟨w⟩ := hMtree.connected ⟨u, huM⟩ ⟨x, hxM⟩
          have hexit : ∀ {p q : (M : Set V)} (ww : (T.induce (M : Set V)).Walk p q),
              p.1 ∈ S' → q.1 ∉ S' → ∃ z ∈ M, z ∈ neighborsIn T S S' := by
            intro p q ww
            induction ww with
            | nil => intro hp hq; exact absurd hp hq
            | @cons p₁ p₂ p₃ hadj rest ih =>
              intro hp₁ hp₃
              by_cases hp₂ : p₂.1 ∈ S'
              · exact ih hp₂ hp₃
              · exact ⟨p₂.1, p₂.2, mem_neighborsIn_iff.mpr ⟨hMS p₂.2, hp₂, p₁.1, hp₁, hadj⟩⟩
          obtain ⟨z, hzM, hzN⟩ := hexit w huS' hxnotS'
          exact ⟨z, hzM, hNsubZ hzN, hzN⟩
        have hM₀S : M₀ ⊆ S :=
          fun q hq ↦ (Finset.mem_filter.mp (subset_of_mem_compSets hM₀c hq)).1
        have hM₁S : M₁ ⊆ S :=
          fun q hq ↦ (Finset.mem_filter.mp (subset_of_mem_compSets hM₁c hq)).1
        obtain ⟨z₀, hz₀M₀, hz₀Z, hz₀N⟩ := hfirst (isSubtreeSet_of_mem_compSets hM₀c) hM₀S
          hv₀S' (mem_compOf_self (Finset.mem_filter.mpr ⟨hS'subS hv₀S', hv₀_gt⟩))
          (fun h ↦ Finset.disjoint_left.mp hS'disjZ h hx₀Z) hx₀M₀
        obtain ⟨z₁, hz₁M₁, hz₁Z, hz₁N⟩ := hfirst (isSubtreeSet_of_mem_compSets hM₁c) hM₁S
          hvS' (mem_compOf_self (Finset.mem_filter.mpr ⟨hS'subS hvS', hv_gt⟩))
          (fun h ↦ Finset.disjoint_left.mp hS'disjZ h hx₁Z) hx₁M₁
        have hz01 : z₀ ≠ z₁ := fun h ↦ Finset.disjoint_left.mp hMdisj hz₀M₀ (h ▸ hz₁M₁)
        -- `openPath T hT z₀ z₁` equals `treePathVerts T hT w₀ w₁ ⊆ S'`.
        obtain ⟨_, hz₀notS', w₀, hw₀S', hadj₀⟩ := mem_neighborsIn_iff.mp hz₀N
        obtain ⟨_, hz₁notS', w₁, hw₁S', hadj₁⟩ := mem_neighborsIn_iff.mp hz₁N
        have hP_S' : treePathVerts T hT w₀ w₁ ⊆ S' :=
          treePathVerts_subset_of_isSubtreeSet hT hS'tree hw₀S' hw₁S'
        have hopen_eq : openPath T hT z₀ z₁ = treePathVerts T hT w₀ w₁ := by
          let pMid := hT.uniquePath w₀ w₁
          let wFull : T.Walk z₀ z₁ := Walk.cons hadj₀.symm (pMid.append (Walk.cons hadj₁ Walk.nil))
          have hpath : wFull.IsPath := by
            rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
            refine ⟨?_, ?_⟩
            · intro h1
              rw [Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons,
                List.mem_append, List.mem_singleton] at h1
              rcases h1 with h | h
              · exact hz₀notS' (hP_S' ((mem_treePathVerts_iff hT).mpr h))
              · exact hz01 h
            · rw [Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons,
                List.nodup_append]
              refine ⟨(hT.uniquePath_isPath w₀ w₁).support_nodup, List.nodup_singleton z₁, ?_⟩
              intro q hq q' hq' heq
              rw [List.mem_singleton] at hq'; subst hq'; subst heq
              exact hz₁notS' (hP_S' ((mem_treePathVerts_iff hT).mpr hq))
          have hup := hT.uniquePath_eq_of_isPath hpath
          ext q
          rw [mem_openPath_iff hT, mem_treePathVerts_iff hT, ← hup, Walk.support_cons,
            List.mem_cons, Walk.support_append, Walk.support_cons, Walk.support_nil,
            List.tail_cons, List.mem_append, List.mem_singleton]
          constructor
          · rintro ⟨(rfl | h | rfl), hq0, hq1⟩
            · exact absurd rfl hq0
            · exact h
            · exact absurd rfl hq1
          · intro hqP
            exact ⟨Or.inr (Or.inl hqP),
              fun h ↦ hz₀notS' (h ▸ hP_S' ((mem_treePathVerts_iff hT).mpr hqP)),
              fun h ↦ hz₁notS' (h ▸ hP_S' ((mem_treePathVerts_iff hT).mpr hqP))⟩
        have hopen_sub_S' : openPath T hT z₀ z₁ ⊆ S' := hopen_eq ▸ hP_S'
        have hopen_ne : (openPath T hT z₀ z₁).Nonempty :=
          ⟨w₀, hopen_eq ▸ left_mem_treePathVerts hT w₀ w₁⟩
        have hopen_disj_Z : Disjoint (openPath T hT z₀ z₁) Z :=
          hS'disjZ.mono_left hopen_sub_S'
        -- Helper: if one endpoint `za ∈ Ma` lies in `Z \ Y`, then `openPath za zb ⊆ Ma`,
        -- contradicting `T.Adj wb zb` with `zb ∈ Mb` (`Disjoint Ma Mb`)!
        have hnotY_contra : ∀ {za zb wa wb : V} {Ma Mb : Finset V},
            Ma ∈ heavyModules T S c a → Mb ∈ heavyModules T S c a → Disjoint Ma Mb →
            za ∈ Ma → za ∈ Z → za ∉ Y → zb ∈ Mb → zb ∈ Z →
            wa ∈ S' → wb ∈ S' → T.Adj wa za → T.Adj wb zb →
            openPath T hT za zb = treePathVerts T hT wa wb → False := by
          intro za zb wa wb Ma Mb hMam hMbm hdisjM hzaMa hzaZ hzanotY hzbMb hzbZ
            hwaS' hwbS' hadj_a hadj_b hop
          have hMac := mem_heavyModules_iff.mp hMam
          have hMbc := mem_heavyModules_iff.mp hMbm
          have hSX : IsSubtreeSet T SX :=
            isSubtreeSet_subtreeSpan hT (auxSetX_nonempty_iff.mpr hH)
          have hSX_S : SX ⊆ S :=
            subtreeSpan_subset_of_isSubtreeSet hT hS (auxSetX_subset T S c a)
          have hzaSX : za ∈ SX := auxSetZ_subset_subtreeSpanX hT hH hzaZ
          obtain ⟨P, hP, hPne, hPeq⟩ := (mem_auxSetZ_iff.mp hzaZ).resolve_left hzanotY
          have hzaP : za ∈ P := hPeq ▸ minCostVert_mem c P hPne
          obtain ⟨uP, huPY, vP, hvPY, huvP_ne, _, hPdisjY, hP_open⟩ :=
            mem_bareOpenPaths_iff.mp hP
          have hP_SX : P ⊆ SX := by
            rw [← hP_open]; intro q hq
            exact treePathVerts_subset_of_isSubtreeSet hT hSX
              (auxSetY_subset_subtreeSpanX T S c a huPY)
              (auxSetY_subset_subtreeSpanX T S c a hvPY)
              ((mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hq).1)
          have hP_diff : P ⊆ SX \ Y := fun q hq ↦
            Finset.mem_sdiff.mpr ⟨hP_SX hq, Finset.disjoint_left.mp (hP_open ▸ hPdisjY) hq⟩
          have hK_eq_P : P ⊆ compOf T (SX \ Y) za := by
            intro q hq
            have hq_sub : treePathVerts T hT za q ⊆ SX \ Y := by
              intro r hr
              rw [← hP_open] at hzaP hq
              have hrP : r ∈ treePathVerts T hT uP vP := by
                have h1 := treePathVerts_eq_union_of_mem hT
                  ((mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hzaP).1)
                have h2 := treePathVerts_eq_union_of_mem hT
                  ((mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hq).1)
                have hsub := treePathVerts_subset_union hT za uP q hr
                rw [treePathVerts_symm hT za uP] at hsub
                rcases Finset.mem_union.mp hsub with h | h
                · rw [h1]; exact Finset.mem_union_left _ h
                · rw [h2]; exact Finset.mem_union_left _ h
              have hru : r ≠ uP := by
                intro hru_eq
                rw [hru_eq] at hr
                have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support
                  ((mem_openPath_iff hT).mp hzaP).1
                have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support
                  ((mem_openPath_iff hT).mp hq).1
                have hza_v : uP ∉ treePathVerts T hT za vP := fun h ↦ by
                  have h4 := hT.dist_add_dist_eq_of_mem_uniquePath_support
                    ((mem_treePathVerts_iff hT).mp h)
                  have hsym := SimpleGraph.dist_comm (G := T) (u := uP) (v := za)
                  have hzero : T.dist uP za = 0 := by omega
                  exact ((mem_openPath_iff hT).mp hzaP).2.1
                    ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hzero).resolve_right
                      (not_not.mpr (hT.connected.preconnected uP za))).symm
                have hq_v : uP ∉ treePathVerts T hT q vP := fun h ↦ by
                  have h4 := hT.dist_add_dist_eq_of_mem_uniquePath_support
                    ((mem_treePathVerts_iff hT).mp h)
                  have hsym := SimpleGraph.dist_comm (G := T) (u := uP) (v := q)
                  have hzero : T.dist uP q = 0 := by omega
                  exact ((mem_openPath_iff hT).mp hq).2.1
                    ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hzero).resolve_right
                      (not_not.mpr (hT.connected.preconnected uP q))).symm
                rcases Finset.mem_union.mp (treePathVerts_subset_union hT za vP q hr) with h | h
                · exact hza_v h
                · rw [treePathVerts_symm hT] at h; exact hq_v h
              have hrv : r ≠ vP := by
                intro hrv_eq
                rw [hrv_eq] at hr
                have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support
                  ((mem_openPath_iff hT).mp hzaP).1
                have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support
                  ((mem_openPath_iff hT).mp hq).1
                have hza_u : vP ∉ treePathVerts T hT za uP := fun h ↦ by
                  have h4 := hT.dist_add_dist_eq_of_mem_uniquePath_support
                    ((mem_treePathVerts_iff hT).mp h)
                  have hsym1 := SimpleGraph.dist_comm (G := T) (u := vP) (v := za)
                  have hsym2 := SimpleGraph.dist_comm (G := T) (u := uP) (v := za)
                  have hsym3 := SimpleGraph.dist_comm (G := T) (u := uP) (v := vP)
                  have hzero : T.dist za vP = 0 := by omega
                  exact ((mem_openPath_iff hT).mp hzaP).2.2
                    ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hzero).resolve_right
                      (not_not.mpr (hT.connected.preconnected za vP)))
                have hq_u : vP ∉ treePathVerts T hT q uP := fun h ↦ by
                  have h4 := hT.dist_add_dist_eq_of_mem_uniquePath_support
                    ((mem_treePathVerts_iff hT).mp h)
                  have hsym1 := SimpleGraph.dist_comm (G := T) (u := vP) (v := q)
                  have hsym2 := SimpleGraph.dist_comm (G := T) (u := uP) (v := q)
                  have hsym3 := SimpleGraph.dist_comm (G := T) (u := uP) (v := vP)
                  have hzero : T.dist q vP = 0 := by omega
                  exact ((mem_openPath_iff hT).mp hq).2.2
                    ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hzero).resolve_right
                      (not_not.mpr (hT.connected.preconnected q vP)))
                rcases Finset.mem_union.mp (treePathVerts_subset_union hT za uP q hr) with h | h
                · exact hza_u h
                · rw [treePathVerts_symm hT] at h; exact hq_u h
              exact hP_diff (hP_open ▸ (mem_openPath_iff hT).mpr
                ⟨(mem_treePathVerts_iff hT).mp hrP, hru, hrv⟩)
            refine mem_compOf_iff.mpr ⟨hP_diff hzaP, hP_diff hq, ?_⟩
            exact ⟨(hT.uniquePath za q).induce _ fun r hr ↦
              hq_sub ((mem_treePathVerts_iff hT).mpr hr)⟩
          have hKm : compOf T (SX \ Y) za ∈ compSets T (SX \ Y) :=
            mem_compSets_iff.mpr ⟨za, Finset.mem_sdiff.mpr ⟨hzaSX, hzanotY⟩, rfl⟩
          obtain ⟨u', hu'Y, v', hv'Y, huv', hKopen, _, hKNeq⟩ :=
            comp_sdiff_auxSetY_eq_bareOpenPath hT hH hKm
          have huP_in_N : uP ∈ neighborsIn T SX (compOf T (SX \ Y) za) := by
            cases hpath : hT.uniquePath uP vP with
            | nil => exact absurd rfl huvP_ne
            | @cons _ n _ hadj rest =>
              have hn_ne_v : n ≠ vP := by
                rintro rfl
                have h0 := openPath_of_adj hT hadj
                rw [h0] at hP_open; rw [← hP_open] at hzaP; simp at hzaP
              have hnP : n ∈ P := hP_open ▸ (mem_openPath_iff hT).mpr
                ⟨by rw [hpath, Walk.support_cons]
                    exact List.mem_cons_of_mem _ rest.start_mem_support,
                  hadj.ne.symm, hn_ne_v⟩
              exact mem_neighborsIn_iff.mpr ⟨auxSetY_subset_subtreeSpanX T S c a huPY,
                fun h ↦ (Finset.mem_sdiff.mp (compOf_subset za h)).2 huPY,
                n, hK_eq_P hnP, hadj.symm⟩
          have hvP_in_N : vP ∈ neighborsIn T SX (compOf T (SX \ Y) za) := by
            cases hpath : hT.uniquePath vP uP with
            | nil => exact absurd rfl huvP_ne.symm
            | @cons _ n _ hadj rest =>
              have hn_ne_u : n ≠ uP := by
                rintro rfl
                have h0 := openPath_of_adj hT hadj.symm
                rw [h0] at hP_open; rw [← hP_open] at hzaP; simp at hzaP
              have hnP : n ∈ P := by
                rw [← hP_open, openPath_symm hT]
                exact (mem_openPath_iff hT).mpr
                  ⟨by rw [hpath, Walk.support_cons]
                      exact List.mem_cons_of_mem _ rest.start_mem_support,
                    hadj.ne.symm, hn_ne_u⟩
              exact mem_neighborsIn_iff.mpr ⟨auxSetY_subset_subtreeSpanX T S c a hvPY,
                fun h ↦ (Finset.mem_sdiff.mp (compOf_subset za h)).2 hvPY,
                n, hK_eq_P hnP, hadj.symm⟩
          rw [hKNeq, Finset.mem_insert, Finset.mem_singleton] at huP_in_N hvP_in_N
          have hP_eq_K : compOf T (SX \ Y) za = P := by
            rw [hKopen, ← hP_open]
            rcases huP_in_N with rfl | rfl <;> rcases hvP_in_N with rfl | rfl
            · exact absurd rfl huvP_ne
            · rfl
            · exact openPath_symm hT _ _
            · exact absurd rfl huvP_ne
          have hwb_in_K : wb ∈ compOf T (SX \ Y) za := by
            have hpath_D : treePathVerts T hT wa wb ⊆ SX \ Y := by
              intro q hq
              have hqO : q ∈ openPath T hT za zb := hop ▸ hq
              have hqSX : q ∈ SX := treePathVerts_subset_of_isSubtreeSet hT hSX
                hzaSX (auxSetZ_subset_subtreeSpanX hT hH hzbZ)
                ((mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hqO).1)
              have hqS' : q ∈ S' :=
                treePathVerts_subset_of_isSubtreeSet hT hS'tree hwaS' hwbS' hq
              exact Finset.mem_sdiff.mpr ⟨hqSX, fun hqY ↦
                Finset.disjoint_left.mp hS'disjZ hqS' (auxSetY_subset_auxSetZ T hT S c a hqY)⟩
            have hwa_in : wa ∈ compOf T (SX \ Y) za := mem_compOf_iff.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hzaSX, hzanotY⟩,
                hpath_D (left_mem_treePathVerts hT wa wb), Adj.reachable hadj_a.symm⟩
            have hwb_wa : wb ∈ compOf T (SX \ Y) wa := mem_compOf_iff.mpr
              ⟨hpath_D (left_mem_treePathVerts hT wa wb),
                hpath_D (right_mem_treePathVerts hT wa wb),
                ⟨(hT.uniquePath wa wb).induce _ fun q hq ↦
                  hpath_D ((mem_treePathVerts_iff hT).mpr hq)⟩⟩
            rwa [compOf_eq_of_mem hwa_in] at hwb_wa
          have hP_heavy : P ⊆ S.filter (fun q ↦ a < c q) := by
            intro q hq
            have hza_gt : a < c za :=
              (Finset.mem_filter.mp (subset_of_mem_compSets hMac hzaMa)).2
            have hle : c za ≤ c q := by rw [← hPeq]; exact minCostVert_le c P hPne hq
            exact Finset.mem_filter.mpr ⟨hSX_S (hP_SX hq), lt_of_lt_of_le hza_gt hle⟩
          have hP_tree : IsSubtreeSet T P := hP_eq_K ▸ isSubtreeSet_compOf
            (Finset.mem_sdiff.mpr ⟨hzaSX, hzanotY⟩)
          obtain ⟨M', ⟨hM'm, hPM'⟩, _⟩ := existsUnique_compSets_superset hP_tree hP_heavy
          have hM'eq : M' = Ma :=
            (compOf_eq_of_mem_compSets hM'm (hPM' hzaP)).symm.trans
              (compOf_eq_of_mem_compSets hMac hzaMa)
          have hwb_Ma : wb ∈ Ma := hM'eq ▸ hPM' (hP_eq_K ▸ hwb_in_K)
          have hzb_flt : zb ∈ S.filter (fun q ↦ a < c q) := subset_of_mem_compSets hMbc hzbMb
          have hzb_in_Ma : zb ∈ compOf T (S.filter fun q ↦ a < c q) wb :=
            mem_compOf_iff.mpr ⟨subset_of_mem_compSets hMac hwb_Ma, hzb_flt, Adj.reachable hadj_b⟩
          rw [compOf_eq_of_mem_compSets hMac hwb_Ma] at hzb_in_Ma
          exact Finset.disjoint_left.mp hdisjM hzb_in_Ma hzbMb
        by_cases hz₀Y : z₀ ∈ Y
        · by_cases hz₁Y : z₁ ∈ Y
          · have hbare : openPath T hT z₀ z₁ ∈ bareOpenPaths T hT Y :=
              mem_bareOpenPaths_iff.mpr ⟨z₀, hz₀Y, z₁, hz₁Y, hz01, hopen_ne,
                hopen_disj_Z.mono_right (auxSetY_subset_auxSetZ T hT S c a), rfl⟩
            have hmZ : minCostVert c (openPath T hT z₀ z₁) hopen_ne ∈ Z :=
              mem_auxSetZ_iff.mpr (Or.inr ⟨_, hbare, hopen_ne, rfl⟩)
            exact Finset.disjoint_left.mp hopen_disj_Z (minCostVert_mem c _ hopen_ne) hmZ
          · exact hnotY_contra hM₁m hM₀m hMdisj.symm hz₁M₁ hz₁Z hz₁Y hz₀M₀ hz₀Z
              hw₁S' hw₀S' hadj₁ hadj₀ (by rw [openPath_symm hT, hopen_eq, treePathVerts_symm hT])
        · exact hnotY_contra hM₀m hM₁m hMdisj hz₀M₀ hz₀Z hz₀Y hz₁M₁ hz₁Z
            hw₀S' hw₁S' hadj₀ hadj₁ hopen_eq
      have hH'_eq : H' = M₀ ∩ S' := by
        ext x
        simp only [H', Finset.mem_filter, Finset.mem_inter]
        exact ⟨fun ⟨hxS', hxgt⟩ ↦ ⟨hH'_sub_M₀ x (Finset.mem_filter.mpr ⟨hxS', hxgt⟩), hxS'⟩,
          fun ⟨hxM₀, hxS'⟩ ↦ ⟨hxS', (Finset.mem_filter.mp (subset_of_mem_compSets hM₀c hxM₀)).2⟩⟩
      rw [hH'_eq]
      exact isSubtreeSet_inter hT (isSubtreeSet_of_mem_compSets hM₀c) hS'tree
        ⟨v₀, Finset.mem_inter.mpr ⟨mem_compOf_self
          (Finset.mem_filter.mpr ⟨hS'subS hv₀S', hv₀_gt⟩), hv₀S'⟩⟩
  · intro L hL v hvL
    have hvD := subset_of_mem_compSets hL hvL
    have hvS' := (Finset.mem_sdiff.mp hvD).1
    have hvnotH' := (Finset.mem_sdiff.mp hvD).2
    by_contra hgt
    push Not at hgt
    exact hvnotH' (Finset.mem_filter.mpr ⟨hvS', hgt⟩)

/-- **Lemma `heavygroupcostlemma` (`main.tex:422-438`)**:
For any subtree `H ⊆ S` consisting entirely of heavy vertices (`a < c v ≤ b ≤ 2 * a` with
`0 < a`), `D_H = (rankingBasedDT T hT H hH).ret` satisfies `D_H.cost c ≤ 2 * optCost T S c`. -/
theorem heavyGroupCostLemma [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S H : Finset V} (hS : IsSubtreeSet T S) (hH : IsSubtreeSet T H) (hsub : H ⊆ S)
    {c : V → ℝ} (hc_nonneg : ∀ v ∈ S, 0 ≤ c v) {a b : ℝ} (ha : 0 < a) (h2a : b ≤ 2 * a)
    (hheavy : ∀ v ∈ H, a < c v) (hle_b : ∀ v ∈ H, c v ≤ b) :
    (rankingBasedDT T hT H hH).ret.cost c ≤ 2 * optCost T S c := by
  set D_H := (rankingBasedDT T hT H hH).ret
  obtain ⟨hD_dt, hD_opt, _, _⟩ := rankingBasedDT_spec hT hH (le_of_lt ha)
  have hcost_le_2a : D_H.cost c ≤ 2 * D_H.cost (fun _ ↦ a) := by
    have hscale : 2 * D_H.cost (fun _ ↦ a) = D_H.cost (fun _ ↦ 2 * a) := by
      simpa using (SearchTree.cost_scale (c := fun _ ↦ a) (α := 2) (by linarith) D_H).symm
    rw [hscale]
    exact SearchTree.cost_mono hD_dt.nodupVerts fun v hv ↦
      le_trans (hle_b v (hD_dt.verts_eq ▸ hv)) h2a
  have hopt_mono : optCost T H (fun _ ↦ a) ≤ optCost T H c :=
    optCost_mono hH.nonempty fun v hv ↦ le_of_lt (hheavy v hv)
  have hopt_sub : optCost T H c ≤ optCost T S c :=
    subtreeOptLemma hT hS hH hsub hc_nonneg
  linarith

end AuxTreeCostAndHeavyGroup

end Papers.arxiv_2504_17887
