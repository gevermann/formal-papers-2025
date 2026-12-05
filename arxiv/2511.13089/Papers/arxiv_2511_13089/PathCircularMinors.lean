module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerry Toft, "A new minor-closed class of
   transversal matroids", arXiv:2511.13089 (v1), https://arxiv.org/abs/2511.13089. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Matroid.Minor.Order
public import Papers.arxiv_2511_13089.PathCircularLemmas
public import Papers.arxiv_2511_13089.ContractionTheorem

import Mathlib.Tactic.FinCases

/-!
# Minor Closure of Path-Circular Matroids

This module completes Section 4 of Gerry Toft, *A new minor-closed class of transversal matroids*
(`arXiv:2511.13089v1`), proving Lemma 4.3 (`M(P) / p = M(P')`), Theorem 1.3 (closure of
path-circular matroids under single-element deletions and contractions, arbitrary contractions,
and minors), and a concrete non-bicircular, non-multipath contraction benchmark, all under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2511_13089.pathCircularMatroid_contractElem_eq`: Lemma 4.3
  (`\label{lem: contraction}`), identifying `pathCircularMatroid E G P ／ {e₀.1}` with the
  path-circular matroid of the contracted graph and contracted path collection when
  `Fintype.card V = M.rank`.
- `Papers.arxiv_2511_13089.IsPathCircularMatroid.deleteElem`,
  `IsPathCircularMatroid.contractElem`, `IsPathCircularMatroid.contract`,
  `IsPathCircularMatroid.isMinor`: Theorem 1.3 (`\label{thm: minors}`) and full minor closure of
  path-circular matroids.
- `Papers.arxiv_2511_13089.pathCircular_contraction_benchmark`: non-degenerate witness on a
  5-vertex graph with degree-3 vertices and a 4-vertex path verifying path-circularity and the
  Lemma 4.3 contraction identity.

## Source correspondence

In `transversal2.tex`:

- Lemma 4.3 (`\label{lem: contraction}`, lines 815–825): `pathCircularMatroid_contractElem_eq`.
- Theorem 1.3 (`\label{thm: minors}`, lines 238–240, 828–830): `IsPathCircularMatroid.deleteElem`,
  `IsPathCircularMatroid.contractElem`, `IsPathCircularMatroid.contract`,
  `IsPathCircularMatroid.isMinor`.
-/

public section

namespace Papers.arxiv_2511_13089

open Set Function
open scoped Matroid

/-! ### 1. Lemma 4.3: Contraction Formula for Path-Circular Matroids -/

/-- Bijection between `Fin (k - 1)` and the edge set of `SimpleGraph.pathGraph k`. -/
private def pathGraphEdgeEquiv (k : ℕ) :
    Fin (k - 1) ≃ (SimpleGraph.pathGraph k).edgeSet where
  toFun i :=
    ⟨s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩), by simp [SimpleGraph.pathGraph_adj]⟩
  invFun a :=
    ⟨Sym2.lift ⟨fun u v : Fin k ↦ min u.1 v.1, fun _ _ ↦ min_comm _ _⟩ a.1, by
      rcases a with ⟨a, ha⟩
      exact Sym2.ind (fun u v (h : (SimpleGraph.pathGraph k).Adj u v) ↦ by
        rw [SimpleGraph.pathGraph_adj] at h
        change min u.1 v.1 < k - 1
        omega) a ha⟩
  left_inv i := by
    ext
    change min i.1 (i.1 + 1) = i.1
    omega
  right_inv a := by
    rcases a with ⟨a, ha⟩
    apply Subtype.ext
    exact Sym2.ind (fun u v (h : (SimpleGraph.pathGraph k).Adj u v) ↦ by
      rw [SimpleGraph.pathGraph_adj] at h
      change s((⟨min u.1 v.1, _⟩ : Fin k), (⟨min u.1 v.1 + 1, _⟩ : Fin k)) = s(u, v)
      rcases h with huv | hvu
      · have hmin : min u.1 v.1 = u.1 := Nat.min_eq_left (by omega)
        have h1 : (⟨min u.1 v.1, by omega⟩ : Fin k) = u := Fin.ext hmin
        have h2 : (⟨min u.1 v.1 + 1, by omega⟩ : Fin k) = v := Fin.ext (by dsimp; omega)
        rw [h1, h2]
      · have hmin : min u.1 v.1 = v.1 := Nat.min_eq_right (by omega)
        have h1 : (⟨min u.1 v.1, by omega⟩ : Fin k) = v := Fin.ext hmin
        have h2 : (⟨min u.1 v.1 + 1, by omega⟩ : Fin k) = u := Fin.ext (by dsimp; omega)
        rw [h1, h2, Sym2.eq_swap]) a ha

/-- When a path-circular collection `P` on a finite graph `G` has `|V(G)| = rank(M(P))`,
contracting any element `e₀ ∈ E` yields the path-circular matroid of the contracted graph
`contractedGraph G (P e₀)` and contracted paths `contractedPaths P (P e₀) e₀.1`. -/
theorem pathCircularMatroid_contractElem_eq {α V : Type*} [Fintype V] {E : Set α}
    (hfin : E.Finite) {G : SimpleGraph V} {P : E → GraphPath G}
    (hP : IsPathCircularCollection G P)
    (hr : Fintype.card V = (pathCircularMatroid E G P).rank) (e₀ : E)
    [Fintype (ContractedVert G (P e₀))] :
    pathCircularMatroid E G P ／ {e₀.1} =
      pathCircularMatroid (E \ {e₀.1}) (contractedGraph G (P e₀))
        (contractedPaths P (P e₀) e₀.1) := by
  let M := pathCircularMatroid E G P
  have hMfin : M.Finite := ⟨by simpa [M] using hfin⟩
  have hMground : (M ／ {e₀.1}).E = E \ {e₀.1} := by simp [M, Matroid.contract_ground]
  by_cases hp : (P e₀).verts = []
  · have hloop : M.IsLoop e₀.1 := (isLoop_pathCircularMatroid_iff e₀.2).mpr hp
    have hcd : M ／ {e₀.1} = M ＼ {e₀.1} :=
      Matroid.contract_eq_delete_of_subset_loops (singleton_subset_iff.mpr hloop)
    have hdel : M ＼ {e₀.1} = pathCircularMatroid (E \ {e₀.1}) G (fun x ↦ P ⟨x.1, x.2.1⟩) :=
      pathCircularMatroid_delete E G P {e₀.1}
    let e : ContractedVert G (P e₀) ≃ V :=
      { toFun := fun
          | .inl u => u.1
          | .inr i => absurd i.isLt (by simp [hp])
        invFun := fun v ↦ .inl ⟨v, by simp [hp]⟩
        left_inv := by
          rintro (⟨u, hu⟩ | i)
          · rfl
          · exact absurd i.isLt (by simp [hp])
        right_inv := fun _ ↦ rfl }
    have hre := (isPresentation_vertexPathSet (E \ {e₀.1}) G (fun x ↦ P ⟨x.1, x.2.1⟩)).reindex e
    have hEq : vertexPathSet (E \ {e₀.1}) (fun x ↦ P ⟨x.1, x.2.1⟩) ∘ e =
        vertexPathSet (E \ {e₀.1}) (contractedPaths P (P e₀) e₀.1) := by
      funext x
      rcases x with u | i
      · rw [comp_apply, vertexPathSet_contractedPaths_inl hP e₀ u]
        ext a
        simp only [e, Equiv.coe_fn_mk, mem_vertexPathSet_iff, mem_sdiff, mem_singleton_iff]
        constructor
        · rintro ⟨⟨ha, _⟩, hmem⟩
          exact ⟨ha, hmem⟩
        · rintro ⟨ha, hmem⟩
          refine ⟨⟨ha, ?_⟩, hmem⟩
          rintro rfl
          simp [hp] at hmem
      · exact absurd i.isLt (by simp [hp])
    rw [hEq] at hre
    have hEqM := hre.eq_transversalMatroid
    rw [pathCircularMatroid_ground] at hEqM
    exact hcd.trans (hdel.trans hEqM)
  · let k := (P e₀).verts.length
    have hlen : k = (k - 1) + 1 := (Nat.sub_add_cancel (List.length_pos_of_ne_nil hp)).symm
    have hT : (SimpleGraph.pathGraph k).IsTree := by
      rw [hlen]
      exact SimpleGraph.isTree_pathGraph_add_one _
    have hmap := pathGraph_isPresentingMap_pathCircular hP e₀
    have hpres := isPresentation_contractElem_of_isTree (isPresentation_vertexPathSet E G P) hr
      (by simp) hmap hT
    have hnot_iff (v : V) : v ∉ (P e₀).verts ↔ e₀.1 ∉ vertexPathSet E P v := by
      simp only [mem_vertexPathSet_iff]
      exact ⟨fun h ⟨_, hv⟩ ↦ h hv, fun h hv ↦ h ⟨e₀.2, hv⟩⟩
    let σ : ContractedVert G (P e₀) ≃
        (SimpleGraph.pathGraph k).edgeSet ⊕ {v : V // e₀.1 ∉ vertexPathSet E P v} :=
      (Equiv.sumComm _ _).trans <|
        Equiv.sumCongr (pathGraphEdgeEquiv k) (Equiv.subtypeEquivRight hnot_iff)
    have hEq :
        contractedPresentation e₀.1 (vertexPathSet E P) (SimpleGraph.pathGraph k)
          (pathPresentingEquiv P e₀) ∘ σ =
        vertexPathSet (E \ {e₀.1}) (contractedPaths P (P e₀) e₀.1) := by
      funext x
      rcases x with u | i
      · rw [comp_apply, vertexPathSet_contractedPaths_inl hP e₀ u]
        rfl
      · rw [comp_apply, vertexPathSet_contractedPaths_inr hP e₀ i]
        rfl
    have hre := hpres.reindex σ
    rw [hEq] at hre
    have hEqM := hre.eq_transversalMatroid
    rw [hMground] at hEqM
    exact hEqM

/-! ### 2. Theorem 1.3: Minor Closure of Path-Circular Matroids -/

/-- Deleting a single element from a path-circular matroid yields a path-circular matroid. -/
theorem IsPathCircularMatroid.deleteElem {α : Type*} {M : Matroid α}
    (h : IsPathCircularMatroid M) (e : α) : IsPathCircularMatroid (M ＼ {e}) :=
  h.delete {e}

private lemma isColoop_contractElem_of_ne {α : Type*} {M : Matroid α} {c e : α}
    (hc : M.IsColoop c) (hce : c ≠ e) : (M ／ {e}).IsColoop c := by
  rw [← Matroid.dual_isLoop_iff_isColoop, Matroid.dual_contract, Matroid.delete_isLoop_iff]
  exact ⟨Matroid.dual_isLoop_iff_isColoop.mpr hc, hce⟩

/-- Contracting a single element from a path-circular matroid yields a path-circular matroid. -/
theorem IsPathCircularMatroid.contractElem {α : Type*} {M : Matroid α}
    (h : IsPathCircularMatroid M) (e : α) : IsPathCircularMatroid (M ／ {e}) := by
  classical
  suffices ∀ n : ℕ, ∀ M : Matroid α, M.E.ncard = n → IsPathCircularMatroid M →
      ∀ e : α, IsPathCircularMatroid (M ／ {e}) from this M.E.ncard M rfl h e
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M hcard hM e
    have hMfin : M.Finite := ⟨hM.1⟩
    by_cases he : e ∈ M.E
    · by_cases hcol_e : M.IsColoop e
      · rw [Matroid.contract_eq_delete_of_subset_coloops (singleton_subset_iff.mpr hcol_e)]
        exact hM.deleteElem e
      · by_cases hex : ∃ c ∈ M.E, M.IsColoop c
        · obtain ⟨c, hcE, hcol_c⟩ := hex
          have hce : c ≠ e := fun hEq ↦ hcol_e (hEq ▸ hcol_c)
          have hlt : (M ＼ {c}).E.ncard < n := by
            rw [Matroid.delete_ground]
            have hstep := ncard_sdiff_singleton_add_one hcE hM.1
            omega
          have hdel_con : IsPathCircularMatroid ((M ＼ {c}) ／ {e}) :=
            ih (M ＼ {c}).E.ncard hlt (M ＼ {c}) rfl (hM.deleteElem c) e
          have hdisj : Disjoint ({e} : Set α) {c} :=
            disjoint_singleton.mpr hce.symm
          rw [← Matroid.contract_delete_comm M hdisj] at hdel_con
          have hcon_fin : (M ／ {e}).Finite :=
            ⟨by rw [Matroid.contract_ground]; exact hM.1.sdiff⟩
          exact IsPathCircularMatroid.of_delete_coloop
            (isColoop_contractElem_of_ne hcol_c hce) hdel_con
        · obtain ⟨hfin, r, G, P, hP, hMeq⟩ := hM
          let U : Set (Fin r) := {v : Fin r | (vertexPathSet M.E P v).Nonempty}
          obtain ⟨hP', hne', hM'eq⟩ := isPathCircularCollection_pruneUnused hP
          let G' := G.induce U
          let P' := pruneUnusedPaths P
          have hMeq' : M = pathCircularMatroid M.E G' P' := hMeq.trans hM'eq.symm
          have hpres' : IsPresentation M (vertexPathSet M.E P') := by
            have hp := isPresentation_vertexPathSet M.E G' P'
            rwa [← hMeq'] at hp
          have hle : M.rank ≤ Fintype.card U := hpres'.rank_le_card
          have hge : Fintype.card U ≤ M.rank := by
            by_contra hlt
            push Not at hlt
            exact hex (exists_isColoop_of_rank_lt_card hpres' hne' hlt)
          have hr : Fintype.card U = (pathCircularMatroid M.E G' P').rank := by
            rw [← hMeq']
            omega
          let e₀ : M.E := ⟨e, he⟩
          have hcon_eq : M ／ {e} =
              pathCircularMatroid (M.E \ {e}) (contractedGraph G' (P' e₀))
                (contractedPaths P' (P' e₀) e₀.1) := by
            conv_lhs => rw [hMeq']
            exact pathCircularMatroid_contractElem_eq hfin hP' hr e₀
          have hE : (M ／ {e}).E = M.E \ {e} := Matroid.contract_ground M {e}
          let Q : (M ／ {e}).E → GraphPath (contractedGraph G' (P' e₀)) :=
            contractedPaths P' (P' e₀) e₀.1 ∘ fun x : (M ／ {e}).E ↦ ⟨x.1, hE ▸ x.2⟩
          have hQ : IsPathCircularCollection (contractedGraph G' (P' e₀)) Q :=
            (isPathCircularCollection_contractedPaths hP' e₀).comp _
          have hMeq_Q : M ／ {e} =
              pathCircularMatroid (M ／ {e}).E (contractedGraph G' (P' e₀)) Q := by
            refine hcon_eq.trans
              (Matroid.ext_indep (by rw [pathCircularMatroid_ground, pathCircularMatroid_ground,
                hE])
                fun I _ ↦ ?_)
            simp only [pathCircularMatroid_def, Matroid.transversalMatroid_indep_iff,
              Matroid.isPartialTransversal_def, mem_vertexPathSet_iff, Q, comp_apply]
            refine and_congr (by rw [hE]) (exists_congr fun g ↦ and_congr_right fun _ ↦
              forall_congr' fun x ↦ ?_)
            exact ⟨fun ⟨hx, hv⟩ ↦ ⟨hE.symm ▸ hx, hv⟩, fun ⟨hx, hv⟩ ↦ ⟨hE ▸ hx, hv⟩⟩
          exact isPathCircularMatroid_of_collection (by rw [hE]; exact hfin.sdiff)
            (contractedGraph G' (P' e₀)) Q hQ hMeq_Q
    · have hself : M ／ {e} = M :=
        Matroid.contract_eq_self_iff.mpr (disjoint_singleton_left.mpr he)
      rwa [hself]

/-- Contracting any subset `C` from a path-circular matroid yields a path-circular matroid. -/
theorem IsPathCircularMatroid.contract {α : Type*} {M : Matroid α}
    (h : IsPathCircularMatroid M) (C : Set α) : IsPathCircularMatroid (M ／ C) := by
  classical
  rw [← Matroid.contract_inter_ground_eq]
  have hfin : (C ∩ M.E).Finite := h.1.subset inter_subset_right
  rw [← hfin.coe_toFinset]
  generalize hfin.toFinset = S
  induction S using Finset.induction_on with
  | empty => simpa [Matroid.contract_empty] using h
  | @insert a s _ ih =>
    rw [Finset.coe_insert, insert_eq, union_comm, ← Matroid.contract_contract]
    exact ih.contractElem a

/-- Full minor closure of path-circular matroids: every minor `N ≤m M` of a path-circular matroid
`M` is path-circular. -/
theorem IsPathCircularMatroid.isMinor {α : Type*} {M N : Matroid α}
    (h : IsPathCircularMatroid M) (hNM : N ≤m M) : IsPathCircularMatroid N := by
  obtain ⟨C, D, -, -, -, rfl⟩ := hNM.exists_eq_contract_delete_disjoint
  exact (h.contract C).delete D

/-! ### 3. Concrete Non-Degenerate Contraction Benchmark -/

private def benchAdj (a b : Fin 5) : Bool :=
  (a == 0 && b == 1) || (a == 1 && b == 0) ||
  (a == 1 && b == 2) || (a == 2 && b == 1) ||
  (a == 2 && b == 3) || (a == 3 && b == 2) ||
  (a == 3 && b == 0) || (a == 0 && b == 3) ||
  (a == 0 && b == 4) || (a == 4 && b == 0) ||
  (a == 3 && b == 4) || (a == 4 && b == 3)

private def benchGraph : SimpleGraph (Fin 5) where
  Adj a b := benchAdj a b = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private local instance instDecidableRelBenchGraph : DecidableRel benchGraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (benchAdj a b = true))

/-- Non-degenerate contraction benchmark: a 5-vertex simple graph `G` with degree-3 vertices
(hence not a cycle / multipath graph) and a 6-element path-circular collection containing a
4-vertex path `p = [0, 1, 2, 3]` (hence not bicircular) together with an external chord path
`[0, 4, 3]` linking both endpoints of `p`. Both `M(P)` and `M(P) / {e₀}` are path-circular, and
`M(P) / {e₀}` equals the contracted path-circular matroid `pathCircularMatroid ...`. -/
theorem pathCircular_contraction_benchmark :
    ∃ (G : SimpleGraph (Fin 5)) (P : ↥(univ : Set (Fin 6)) → GraphPath G)
      (e₀ : ↥(univ : Set (Fin 6))),
      (∃ v : Fin 5, (G.neighborSet v).ncard = 3) ∧
      (P e₀).verts.length = 4 ∧
      IsPathCircularCollection G P ∧
      IsPathCircularMatroid (pathCircularMatroid univ G P) ∧
      IsPathCircularMatroid (pathCircularMatroid univ G P ／ {e₀.1}) ∧
      pathCircularMatroid univ G P ／ {e₀.1} =
        pathCircularMatroid (univ \ {e₀.1}) (contractedGraph G (P e₀))
          (contractedPaths P (P e₀) e₀.1) := by
  let p0 : GraphPath benchGraph :=
    { verts := [0, 1, 2, 3]
      nodup := by decide
      isChain := by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        decide }
  let p1 : GraphPath benchGraph :=
    { verts := [0, 4, 3]
      nodup := by decide
      isChain := by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        decide }
  let p2 : GraphPath benchGraph :=
    { verts := [0, 1]
      nodup := by decide
      isChain := by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        decide }
  let p3 : GraphPath benchGraph :=
    { verts := [2, 3]
      nodup := by decide
      isChain := by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        decide }
  let p4 : GraphPath benchGraph := GraphPath.singleton 0
  let p5 : GraphPath benchGraph :=
    { verts := [4, 3]
      nodup := by decide
      isChain := by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        decide }
  let P : ↥(univ : Set (Fin 6)) → GraphPath benchGraph := fun x ↦
    match x.1 with
    | 0 => p0
    | 1 => p1
    | 2 => p2
    | 3 => p3
    | 4 => p4
    | 5 => p5
  let e₀ : ↥(univ : Set (Fin 6)) := ⟨0, trivial⟩
  have hdeg0 : (benchGraph.neighborSet 0).ncard = 3 := by
    rw [SimpleGraph.ncard_neighborSet]
    decide
  have hP : IsPathCircularCollection benchGraph P := by
    rw [isPathCircularCollection_iff_degree]
    intro b i hi0 hil
    rcases b with ⟨b, hb⟩
    fin_cases b
    · change i + 1 < 4 at hil
      have hi_cases : i = 1 ∨ i = 2 := by omega
      rcases hi_cases with rfl | rfl
      · refine ⟨by change benchGraph.degree 1 = 2; decide, fun b' hmem ↦ ?_⟩
        rcases b' with ⟨b', hb'⟩
        fin_cases b' <;> simp_all [P, p0, p1, p2, p3, p4, p5]
      · refine ⟨by change benchGraph.degree 2 = 2; decide, fun b' hmem ↦ ?_⟩
        rcases b' with ⟨b', hb'⟩
        fin_cases b' <;> simp_all [P, p0, p1, p2, p3, p4, p5]
    · change i + 1 < 3 at hil
      have hi1 : i = 1 := by omega
      subst hi1
      refine ⟨by change benchGraph.degree 4 = 2; decide, fun b' hmem ↦ ?_⟩
      rcases b' with ⟨b', hb'⟩
      fin_cases b' <;> simp_all [P, p0, p1, p2, p3, p4, p5]
    · change i + 1 < 2 at hil; omega
    · change i + 1 < 2 at hil; omega
    · change i + 1 < 1 at hil; omega
    · change i + 1 < 2 at hil; omega
  have hM : IsPathCircularMatroid (pathCircularMatroid univ benchGraph P) :=
    isPathCircularMatroid_of_collection finite_univ benchGraph P hP rfl
  have hr : Fintype.card (Fin 5) = (pathCircularMatroid univ benchGraph P).rank := by
    symm
    rw [← (isPresentation_vertexPathSet univ benchGraph P).hasTransversal_iff_rank_eq_card]
    refine ⟨![4, 2, 3, 0, 5], by decide, fun v ↦ ?_⟩
    fin_cases v <;> simp [mem_vertexPathSet_iff, P, p0, p2, p3, p4, p5]
  exact ⟨benchGraph, P, e₀, ⟨0, hdeg0⟩, rfl, hP, hM, hM.contractElem e₀.1,
    pathCircularMatroid_contractElem_eq finite_univ hP hr e₀⟩

end Papers.arxiv_2511_13089
