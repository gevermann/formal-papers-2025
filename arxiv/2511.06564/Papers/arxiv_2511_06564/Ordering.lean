module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Approximating the
   Average-Case Graph Search Problem with Non-Uniform Costs", arXiv:2511.06564,
   https://arxiv.org/abs/2511.06564, DOI: https://doi.org/10.1007/978-981-95-7127-7_7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06564.Levels

/-!
# Elimination-Ordering Characterization of Decision Trees

This module proves an exact combinatorial equivalence between vertex-query decision trees
(`DecisionTree G`) on a finite connected graph `G` and vertex elimination orderings (`p : List V`
listing every vertex of `G` once). Given an ordering `p`, querying at each connected component the
vertex appearing earliest in `p` produces a decision tree whose candidate set for `v` is precisely
the connected component of `v` in the subgraph induced by `{u | p.idxOf v ≤ p.idxOf u}`. Conversely,
the preorder traversal of any decision tree yields an ordering with the exact same candidate sets
and cost.

This characterization underpins the polynomial-time `NP` verifier for Decision Tree Search in
`Papers.arxiv_2511_06564.Hardness` (`main.tex:841-842`).

## Main definitions

* `afterReachableOn`, `afterReachable`: reachability from `v` to `u` inside vertices appearing at
  or after `v` in an ordering `p`.
* `DecisionTreeOn.preorder`: preorder vertex listing of a decision tree.
* `treeOfOrdering`: decision tree induced by recursively querying the earliest vertex in `p`.

## Main results

* `exists_decisionTree_cost_le_iff_ordering`: a finite connected graph `G` admits a decision tree of
  cost at most `K` iff some permutation `p` of `V` has elimination-ordering cost at most `K`.
-/

public section

namespace Papers.arxiv_2511_06564

section OrderingHelpers

variable {α : Type*} [DecidableEq α]

private theorem idxOf_append_left {l₁ l₂ : List α} {a : α} (ha : a ∈ l₁) :
    (l₁ ++ l₂).idxOf a = l₁.idxOf a := by
  induction l₁ with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.cons_append]
    by_cases hax : x = a
    · subst hax
      simp [List.idxOf_cons_self]
    · have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hax)
      rw [List.idxOf_cons_ne _ hax, List.idxOf_cons_ne _ hax, ih ha']

private theorem idxOf_append_right {l₁ l₂ : List α} {a : α} (ha : a ∉ l₁) :
    (l₁ ++ l₂).idxOf a = l₁.length + l₂.idxOf a := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    have hax : x ≠ a := fun h => ha (h ▸ List.mem_cons_self ..)
    have haxs : a ∉ xs := fun h => ha (List.mem_cons_of_mem _ h)
    simp only [List.cons_append, List.length_cons]
    rw [List.idxOf_cons_ne _ hax, ih haxs]
    omega

private theorem idxOf_flatten_shift {ls : List (List α)}
    (hDisj : ls.Pairwise fun l₁ l₂ => ∀ x ∈ l₁, x ∉ l₂) {l : List α} (hl : l ∈ ls) :
    ∃ k : ℕ, ∀ x ∈ l, ls.flatten.idxOf x = k + l.idxOf x := by
  induction ls with
  | nil => cases hl
  | cons m ms ih =>
    rw [List.pairwise_cons] at hDisj
    rw [List.flatten_cons]
    rcases List.mem_cons.mp hl with rfl | hlms
    · exact ⟨0, fun x hx => by rw [Nat.zero_add, idxOf_append_left hx]⟩
    · obtain ⟨k, hk⟩ := ih hDisj.2 hlms
      refine ⟨m.length + k, fun x hx => ?_⟩
      have hxNotM : x ∉ m := fun hxm => hDisj.1 l hlms x hxm hx
      rw [idxOf_append_right hxNotM, hk x hx, Nat.add_assoc]

omit [DecidableEq α] in
private theorem nodup_flatten_of_pairwise {ls : List (List α)}
    (hNd : ∀ l ∈ ls, l.Nodup)
    (hDisj : ls.Pairwise fun l₁ l₂ => ∀ x ∈ l₁, x ∉ l₂) :
    ls.flatten.Nodup := by
  induction ls with
  | nil => simp
  | cons m ms ih =>
    rw [List.pairwise_cons] at hDisj
    rw [List.flatten_cons, List.nodup_append]
    refine ⟨hNd m (List.mem_cons_self ..),
      ih (fun l hl => hNd l (List.mem_cons_of_mem _ hl)) hDisj.2, ?_⟩
    intro x hxm y hyms hxy
    subst hxy
    rw [List.mem_flatten] at hyms
    obtain ⟨l, hlms, hxl⟩ := hyms
    exact hDisj.1 l hlms x hxm hxl

end OrderingHelpers

section EliminationOrdering

variable {V : Type*}

/-- Reachability from `v` to `u` inside `U ∩ {x | p.idxOf v ≤ p.idxOf x}` in graph `G`. -/
def afterReachableOn [DecidableEq V] (G : SimpleGraph V) (U : Finset V) (p : List V)
    (v u : V) : Prop :=
  ∃ hvU : v ∈ U, ∃ huU : u ∈ U, ∃ hvu : p.idxOf v ≤ p.idxOf u,
    (G.induce {x | x ∈ U ∧ p.idxOf v ≤ p.idxOf x}).Reachable ⟨v, hvU, le_rfl⟩ ⟨u, huU, hvu⟩

/-- Reachability from `v` to `u` inside `{x | p.idxOf v ≤ p.idxOf x}` in graph `G`. -/
def afterReachable [DecidableEq V] (G : SimpleGraph V) (p : List V) (v u : V) : Prop :=
  ∃ hvu : p.idxOf v ≤ p.idxOf u,
    (G.induce {x | p.idxOf v ≤ p.idxOf x}).Reachable ⟨v, Set.mem_ofPred.mpr le_rfl⟩ ⟨u, hvu⟩

/-- Unfolding characterization of `afterReachable`. -/
theorem afterReachable_iff [DecidableEq V] (G : SimpleGraph V) (p : List V) (v u : V) :
    afterReachable G p v u ↔
      ∃ hvu : p.idxOf v ≤ p.idxOf u,
        (G.induce {x | p.idxOf v ≤ p.idxOf x}).Reachable ⟨v, Set.mem_ofPred.mpr le_rfl⟩ ⟨u, hvu⟩ :=
  Iff.rfl

/-- On `Finset.univ`, `afterReachableOn` coincides with `afterReachable`. -/
theorem afterReachableOn_univ_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (p : List V) (v u : V) :
    afterReachableOn G Finset.univ p v u ↔ afterReachable G p v u := by
  constructor
  · rintro ⟨_, _, hvu, ⟨w⟩⟩
    refine ⟨hvu, ⟨?_⟩⟩
    let f : G.induce {x | x ∈ (Finset.univ : Finset V) ∧ p.idxOf v ≤ p.idxOf x} →g
        G.induce {x | p.idxOf v ≤ p.idxOf x} :=
      { toFun := fun x => ⟨x.1, x.2.2⟩
        map_rel' := fun h => h }
    exact w.map f
  · rintro ⟨hvu, ⟨w⟩⟩
    refine ⟨Finset.mem_univ v, Finset.mem_univ u, hvu, ⟨?_⟩⟩
    let f : G.induce {x | p.idxOf v ≤ p.idxOf x} →g
        G.induce {x | x ∈ (Finset.univ : Finset V) ∧ p.idxOf v ≤ p.idxOf x} :=
      { toFun := fun x => ⟨x.1, Finset.mem_univ x.1, x.2⟩
        map_rel' := fun h => h }
    exact w.map f

/-- Any walk in `G[U \ {r}]` starting at `v ∈ C` (a component of `G[U \ {r}]`) stays inside `C`. -/
private theorem walk_mem_component_of_avoid_root {G : SimpleGraph V} {U : Finset V} {r : V}
    {C : Finset V} (hC : C ∈ componentsAfterDelete G U {r})
    {P : V → Prop} (hAvoid : ∀ x, P x → x ∈ U ∧ x ≠ r)
    {x y : {z // P z}} (w : (G.induce {z | P z}).Walk x y) (hxC : x.1 ∈ C) :
    y.1 ∈ C := by
  induction w with
  | nil => exact hxC
  | @cons a b c hadj _ ih =>
    have hbU : b.1 ∈ U := (hAvoid b.1 b.2).1
    have hbNotR : b.1 ∉ ({r} : Finset V) := Finset.notMem_singleton.mpr (hAvoid b.1 b.2).2
    have hbC : b.1 ∈ C := by
      obtain ⟨Cb, ⟨hCb, hbCb⟩, _⟩ := existsUnique_mem_componentsAfterDelete (G := G) hbU hbNotR
      have hEq : C = Cb := by
        by_contra hne
        exact not_adj_of_mem_componentsAfterDelete_ne hC hCb hne hxC hbCb hadj
      exact hEq ▸ hbCb
    exact ih hbC

/-- Preorder vertex listing of a decision tree `D` on `U`. -/
noncomputable def DecisionTreeOn.preorder [DecidableEq V] {G : SimpleGraph V} :
    {U : Finset V} → DecisionTreeOn G U → List V
  | U, .node _ r _ children =>
    r :: (componentsAfterDelete G U {r}).attach.toList.flatMap fun C =>
      (children C.1 C.2).preorder

/-- Membership in `D.preorder` is exact: `v ∈ D.preorder ↔ v ∈ U`. -/
theorem DecisionTreeOn.mem_preorder_iff [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    (D : DecisionTreeOn G U) (v : V) :
    v ∈ D.preorder ↔ v ∈ U := by
  induction D with
  | @node U hU r hr children ih =>
    rw [DecisionTreeOn.preorder, List.mem_cons, List.mem_flatMap]
    constructor
    · rintro (rfl | ⟨C, _, hvC⟩)
      · exact hr
      · exact subset_of_mem_componentsAfterDelete C.2 ((ih C.1 C.2).mp hvC)
    · intro hvU
      by_cases hvr : v = r
      · exact Or.inl hvr
      · right
        obtain ⟨C, ⟨hC, hvC⟩, _⟩ :=
          existsUnique_mem_componentsAfterDelete (G := G) hvU (Finset.notMem_singleton.mpr hvr)
        exact ⟨⟨C, hC⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), (ih C hC).mpr hvC⟩

/-- `D.preorder` lists every vertex of `U` without repetitions. -/
theorem DecisionTreeOn.nodup_preorder [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    (D : DecisionTreeOn G U) :
    D.preorder.Nodup := by
  induction D with
  | @node U hU r hr children ih =>
    rw [DecisionTreeOn.preorder, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hrMem
      rw [List.mem_flatMap] at hrMem
      obtain ⟨C, _, hrC⟩ := hrMem
      exact (mem_and_notMem_of_mem_componentsAfterDelete C.2 ((children C.1 C.2).mem_preorder_iff
        r |>.mp hrC)).2 (Finset.mem_singleton_self r)
    · rw [List.flatMap_def]
      apply nodup_flatten_of_pairwise
      · intro l hl
        obtain ⟨C, _, rfl⟩ := List.mem_map.mp hl
        exact ih C.1 C.2
      · rw [List.pairwise_map]
        have hNdList : (componentsAfterDelete G U {r}).attach.toList.Nodup :=
          Finset.nodup_toList _
        rw [List.nodup_iff_pairwise_ne] at hNdList
        refine hNdList.imp fun {C₁ C₂} hne x hx₁ hx₂ => ?_
        have hneVal : C₁.1 ≠ C₂.1 := fun h => hne (Subtype.ext h)
        exact Finset.disjoint_left.mp
          (pairwiseDisjoint_componentsAfterDelete G U {r} C₁.2 C₂.2 hneVal)
          ((children C₁.1 C₁.2).mem_preorder_iff x |>.mp hx₁)
          ((children C₂.1 C₂.2).mem_preorder_iff x |>.mp hx₂)

/-- For any decision tree `D` on `U`, reachability in `U ∩ {x | idxOf v ≤ idxOf x}` under
`D.preorder` is exact membership in `D.candidateSet v`. -/
theorem DecisionTreeOn.afterReachableOn_preorder_iff [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} (D : DecisionTreeOn G U) {v u : V} :
    afterReachableOn G U D.preorder v u ↔ u ∈ D.candidateSet v := by
  induction D with
  | @node U hU r hr children ih =>
    by_cases hvU : v ∈ U
    · by_cases hvr : v = r
      · subst hvr
        rw [DecisionTreeOn.candidateSet_root]
        have hrIdx : (DecisionTreeOn.node hU v hr children).preorder.idxOf v = 0 := by
          rw [DecisionTreeOn.preorder, List.idxOf_cons_self]
        constructor
        · rintro ⟨_, huU, _, _⟩
          exact huU
        · intro huU
          refine ⟨hr, huU, by rw [hrIdx]; exact Nat.zero_le _, ?_⟩
          obtain ⟨w⟩ := hU.connected ⟨v, hr⟩ ⟨u, huU⟩
          let f : G.induce (U : Set V) →g
              G.induce {x | x ∈ U ∧ (DecisionTreeOn.node hU v hr children).preorder.idxOf v ≤
                (DecisionTreeOn.node hU v hr children).preorder.idxOf x} :=
            { toFun := fun x => ⟨x.1, x.2, by rw [hrIdx]; exact Nat.zero_le _⟩
              map_rel' := fun h => h }
          exact ⟨w.map f⟩
      · obtain ⟨Cv, ⟨hCv, hvCv⟩, _⟩ :=
          existsUnique_mem_componentsAfterDelete (G := G) hvU (Finset.notMem_singleton.mpr hvr)
        rw [DecisionTreeOn.candidateSet_child hU r hr children hCv hvCv]
        set p := (DecisionTreeOn.node hU r hr children).preorder
        set pCv := (children Cv hCv).preorder
        have hShift : ∃ k : ℕ, ∀ x ∈ Cv, p.idxOf x = k + 1 + pCv.idxOf x := by
          let ls := (componentsAfterDelete G U {r}).attach.toList.map fun C =>
            (children C.1 C.2).preorder
          have hDisjLs : ls.Pairwise fun l₁ l₂ => ∀ x ∈ l₁, x ∉ l₂ := by
            rw [List.pairwise_map]
            have hNdList := (Finset.nodup_toList (componentsAfterDelete G U {r}).attach)
            rw [List.nodup_iff_pairwise_ne] at hNdList
            refine hNdList.imp fun {C₁ C₂} hne x hx₁ hx₂ => ?_
            have hneVal : C₁.1 ≠ C₂.1 := fun h => hne (Subtype.ext h)
            exact Finset.disjoint_left.mp
              (pairwiseDisjoint_componentsAfterDelete G U {r} C₁.2 C₂.2 hneVal)
              ((children C₁.1 C₁.2).mem_preorder_iff x |>.mp hx₁)
              ((children C₂.1 C₂.2).mem_preorder_iff x |>.mp hx₂)
          have hMemLs : pCv ∈ ls :=
            List.mem_map.mpr ⟨⟨Cv, hCv⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
          obtain ⟨k, hk⟩ := idxOf_flatten_shift hDisjLs hMemLs
          refine ⟨k, fun x hxCv => ?_⟩
          have hxr : r ≠ x :=
            (Finset.notMem_singleton.mp
              (mem_and_notMem_of_mem_componentsAfterDelete hCv hxCv).2).symm
          have hpEq : p = r :: ls.flatten := by
            simp only [p, ls, DecisionTreeOn.preorder, List.flatMap_def]
          rw [hpEq, List.idxOf_cons_ne _ hxr,
            hk x ((children Cv hCv).mem_preorder_iff x |>.mpr hxCv)]
          omega
        obtain ⟨k, hk⟩ := hShift
        have hrIdx : p.idxOf r = 0 := by
          simp only [p, DecisionTreeOn.preorder, List.idxOf_cons_self]
        have hvIdxPos : 0 < p.idxOf v := by
          rw [hk v hvCv]; omega
        rw [← ih Cv hCv]
        constructor
        · rintro ⟨_, huU, hvu, ⟨w⟩⟩
          have hAvoid : ∀ x, (x ∈ U ∧ p.idxOf v ≤ p.idxOf x) → x ∈ U ∧ x ≠ r := by
            intro x ⟨hxU, hle⟩
            refine ⟨hxU, fun hxr => ?_⟩
            rw [hxr, hrIdx] at hle
            omega
          have hStay : ∀ z ∈ w.support, z.1 ∈ Cv := by
            intro z hz
            exact walk_mem_component_of_avoid_root hCv hAvoid (w.takeUntil z hz) hvCv
          have huCv : u ∈ Cv := walk_mem_component_of_avoid_root hCv hAvoid w hvCv
          have hvuCv : pCv.idxOf v ≤ pCv.idxOf u := by
            have := hk v hvCv; have := hk u huCv; omega
          refine ⟨hvCv, huCv, hvuCv, ?_⟩
          have liftW : ∀ {a b : {x // x ∈ U ∧ p.idxOf v ≤ p.idxOf x}}
              (q : (G.induce {x | x ∈ U ∧ p.idxOf v ≤ p.idxOf x}).Walk a b)
              (ha : a.1 ∈ Cv) (hb : b.1 ∈ Cv),
              (G.induce {x | x ∈ Cv ∧ pCv.idxOf v ≤ pCv.idxOf x}).Reachable
                ⟨a.1, ha, by have := hk v hvCv; have := hk a.1 ha; have := a.2.2; omega⟩
                ⟨b.1, hb, by have := hk v hvCv; have := hk b.1 hb; have := b.2.2; omega⟩ := by
            intro a b q
            induction q with
            | nil => intro ha hb; exact SimpleGraph.Reachable.refl _
            | @cons x y z hadj rest ihq =>
              intro hx hyz
              have hy : y.1 ∈ Cv :=
                walk_mem_component_of_avoid_root hCv hAvoid
                  (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil) hx
              have hstep : (G.induce {x | x ∈ Cv ∧ pCv.idxOf v ≤ pCv.idxOf x}).Adj
                  ⟨x.1, hx, by have := hk v hvCv; have := hk x.1 hx; have := x.2.2; omega⟩
                  ⟨y.1, hy, by have := hk v hvCv; have := hk y.1 hy; have := y.2.2; omega⟩ := hadj
              exact (SimpleGraph.Adj.reachable hstep).trans (ihq hy hyz)
          exact liftW w hvCv huCv
        · rintro ⟨_, huCv, hvuCv, ⟨w⟩⟩
          have huU : u ∈ U := subset_of_mem_componentsAfterDelete hCv huCv
          change pCv.idxOf v ≤ pCv.idxOf u at hvuCv
          have hvu : p.idxOf v ≤ p.idxOf u := by
            have := hk v hvCv; have := hk u huCv; omega
          refine ⟨hvU, huU, hvu, ?_⟩
          let f : G.induce {x | x ∈ Cv ∧ pCv.idxOf v ≤ pCv.idxOf x} →g
              G.induce {x | x ∈ U ∧ p.idxOf v ≤ p.idxOf x} :=
            { toFun := fun x =>
                ⟨x.1, subset_of_mem_componentsAfterDelete hCv x.2.1, by
                  have := hk v hvCv; have := hk x.1 x.2.1; have := x.2.2; omega⟩
              map_rel' := fun h => h }
          exact ⟨w.map f⟩
    · rw [DecisionTreeOn.candidateSet_of_notMem _ hvU]
      simp only [Finset.notMem_empty, iff_false]
      rintro ⟨hvU', _, _, _⟩
      exact hvU hvU'

/-- Build a decision tree on `U` from an elimination ordering `p` by always querying the vertex
in `U` with smallest index in `p`. -/
noncomputable def treeOfOrdering [DecidableEq V] (G : SimpleGraph V) (p : List V)
    (U : Finset V) (hU : IsConnectedSubset G U) : DecisionTreeOn G U :=
  let hmin := Finset.exists_min_image U p.idxOf hU.nonempty
  let r := hmin.choose
  have hr : r ∈ U := hmin.choose_spec.1
  DecisionTreeOn.node hU r hr fun C hC =>
    have _hlt : C.card < U.card := card_lt_of_mem_componentsAfterDelete_singleton hr hC
    treeOfOrdering G p C (isConnectedSubset_of_mem_componentsAfterDelete hC)
termination_by U.card

/-- For any ordering `p` covering `U`, the candidate sets of `treeOfOrdering G p U hU` are
precisely the `afterReachableOn` sets. -/
theorem candidateSet_treeOfOrdering_iff [DecidableEq V] {G : SimpleGraph V} {p : List V}
    {U : Finset V} (hU : IsConnectedSubset G U) (hSub : ∀ v ∈ U, v ∈ p) {v u : V} :
    u ∈ (treeOfOrdering G p U hU).candidateSet v ↔ afterReachableOn G U p v u := by
  induction hN : U.card using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    unfold treeOfOrdering
    set hmin := Finset.exists_min_image U p.idxOf hU.nonempty
    set r := hmin.choose
    have hr : r ∈ U := hmin.choose_spec.1
    have hrMin : ∀ x ∈ U, p.idxOf r ≤ p.idxOf x := hmin.choose_spec.2
    by_cases hvU : v ∈ U
    · by_cases hvr : v = r
      · subst hvr
        rw [DecisionTreeOn.candidateSet_root]
        constructor
        · intro huU
          refine ⟨hr, huU, hrMin u huU, ?_⟩
          obtain ⟨w⟩ := hU.connected ⟨r, hr⟩ ⟨u, huU⟩
          let f : G.induce (U : Set V) →g G.induce {x | x ∈ U ∧ p.idxOf r ≤ p.idxOf x} :=
            { toFun := fun x => ⟨x.1, x.2, hrMin x.1 x.2⟩
              map_rel' := fun h => h }
          exact ⟨w.map f⟩
        · rintro ⟨_, huU, _, _⟩
          exact huU
      · obtain ⟨Cv, ⟨hCv, hvCv⟩, _⟩ :=
          existsUnique_mem_componentsAfterDelete (G := G) hvU (Finset.notMem_singleton.mpr hvr)
        rw [DecisionTreeOn.candidateSet_child hU r hr _ hCv hvCv]
        have hlt : Cv.card < n := hN ▸ card_lt_of_mem_componentsAfterDelete_singleton hr hCv
        have hSubCv : ∀ x ∈ Cv, x ∈ p :=
          fun x hx => hSub x (subset_of_mem_componentsAfterDelete hCv hx)
        rw [ih Cv.card hlt (isConnectedSubset_of_mem_componentsAfterDelete hCv) hSubCv rfl]
        have hrLtV : p.idxOf r < p.idxOf v := by
          have hle := hrMin v hvU
          refine lt_of_le_of_ne hle ?_
          intro hEq
          have hrIn : r ∈ p := hSub r hr
          have hvIn : v ∈ p := hSub v hvU
          have hgetR : p[p.idxOf r]'(List.idxOf_lt_length_iff.mpr hrIn) = r :=
            List.getElem_idxOf _
          have hgetV : p[p.idxOf v]'(List.idxOf_lt_length_iff.mpr hvIn) = v :=
            List.getElem_idxOf _
          have hEqVR : r = v := by
            rw [← hgetR, ← hgetV]
            congr 1
          exact hvr hEqVR.symm
        constructor
        · rintro ⟨_, huCv, hvu, ⟨w⟩⟩
          refine ⟨hvU, subset_of_mem_componentsAfterDelete hCv huCv, hvu, ?_⟩
          let f : G.induce {x | x ∈ Cv ∧ p.idxOf v ≤ p.idxOf x} →g
              G.induce {x | x ∈ U ∧ p.idxOf v ≤ p.idxOf x} :=
            { toFun := fun x => ⟨x.1, subset_of_mem_componentsAfterDelete hCv x.2.1, x.2.2⟩
              map_rel' := fun h => h }
          exact ⟨w.map f⟩
        · rintro ⟨_, huU, hvu, ⟨w⟩⟩
          have hAvoid : ∀ x, (x ∈ U ∧ p.idxOf v ≤ p.idxOf x) → x ∈ U ∧ x ≠ r := by
            intro x ⟨hxU, hle⟩
            refine ⟨hxU, fun hxr => ?_⟩
            rw [hxr] at hle
            omega
          have huCv : u ∈ Cv := walk_mem_component_of_avoid_root hCv hAvoid w hvCv
          refine ⟨hvCv, huCv, hvu, ?_⟩
          have liftW : ∀ {a b : {x // x ∈ U ∧ p.idxOf v ≤ p.idxOf x}}
              (q : (G.induce {x | x ∈ U ∧ p.idxOf v ≤ p.idxOf x}).Walk a b)
              (ha : a.1 ∈ Cv) (hb : b.1 ∈ Cv),
              (G.induce {x | x ∈ Cv ∧ p.idxOf v ≤ p.idxOf x}).Reachable
                ⟨a.1, ha, a.2.2⟩ ⟨b.1, hb, b.2.2⟩ := by
            intro a b q
            induction q with
            | nil => intro ha hb; exact SimpleGraph.Reachable.refl _
            | @cons x y z hadj rest ihq =>
              intro hx hyz
              have hy : y.1 ∈ Cv :=
                walk_mem_component_of_avoid_root hCv hAvoid
                  (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil) hx
              have hstep : (G.induce {x | x ∈ Cv ∧ p.idxOf v ≤ p.idxOf x}).Adj
                  ⟨x.1, hx, x.2.2⟩ ⟨y.1, hy, y.2.2⟩ := hadj
              exact (SimpleGraph.Adj.reachable hstep).trans (ihq hy hyz)
          exact liftW w hvCv huCv
    · rw [DecisionTreeOn.candidateSet_of_notMem _ hvU]
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨hvU', _, _, _⟩
      exact hvU hvU'

/-- Weighted elimination-ordering search cost of a vertex ordering `p`:
`∑ v, (∑ u with afterReachable G p v u, w u) * c v`. -/
noncomputable def orderingCost [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (c w : V → ℕ) (p : List V) : ℕ :=
  ∑ v : V,
    (∑ u ∈ @Finset.filter V (fun u => afterReachable G p v u) (Classical.decPred _) Finset.univ,
      w u) * c v

/-- Sum expression for `orderingCost`. -/
theorem orderingCost_eq_sum [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (c w : V → ℕ) (p : List V) :
    orderingCost G c w p =
      ∑ v : V,
        (∑ u ∈ @Finset.filter V (fun u => afterReachable G p v u) (Classical.decPred _)
          Finset.univ, w u) * c v := by
  rfl

/-- **Elimination-ordering characterization of Decision Tree Search**:
a finite connected graph `G` admits a vertex-query decision tree of cost at most `K` iff there
exists a duplicate-free listing `p` of all vertices of `G` with `orderingCost G c w p ≤ K`. -/
theorem exists_decisionTree_cost_le_iff_ordering [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (c w : V → ℕ) (K : ℕ) :
    (∃ D : DecisionTree G, cost G c w D ≤ K) ↔
      ∃ p : List V, p.Nodup ∧ (∀ v : V, v ∈ p) ∧ orderingCost G c w p ≤ K := by
  constructor
  · rintro ⟨D, hD⟩
    refine ⟨D.preorder, D.nodup_preorder,
      fun v => (D.mem_preorder_iff v).mpr (Finset.mem_univ v), ?_⟩
    have hCostEq := cost_eq_sum_candidateSet c w D
    have hEqSum :
        orderingCost G c w D.preorder =
        ∑ v : V, setWeight w (D.candidateSet v) * c v := by
      rw [orderingCost_eq_sum]
      apply Finset.sum_congr rfl
      intro v _
      congr 1
      rw [setWeight_eq_sum]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← afterReachableOn_univ_iff, D.afterReachableOn_preorder_iff]
    rw [hEqSum, ← hCostEq]
    exact hD
  · rintro ⟨p, _, hpAll, hpCost⟩
    let D : DecisionTree G := treeOfOrdering G p Finset.univ (isConnectedSubset_univ hG)
    refine ⟨D, ?_⟩
    rw [cost_eq_sum_candidateSet]
    have hEqSum :
        ∑ v : V, setWeight w (D.candidateSet v) * c v = orderingCost G c w p := by
      rw [orderingCost_eq_sum]
      apply Finset.sum_congr rfl
      intro v _
      congr 1
      rw [setWeight_eq_sum]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← afterReachableOn_univ_iff]
      exact candidateSet_treeOfOrdering_iff (isConnectedSubset_univ hG) (fun x _ => hpAll x)
    rw [hEqSum]
    exact hpCost

end EliminationOrdering

end Papers.arxiv_2511_06564
