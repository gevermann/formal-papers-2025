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

public import Papers.arxiv_2512_08554.InducedPathsFacets
import Papers.arxiv_2512_08554.ChordalContraction
import Papers.arxiv_2512_08554.PolyhedralTools
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Orbit-Defining Cliques, Auxiliary Graph, Case-2 Refutation of Theorem 2.16, and Figure 6

This module formalizes the remaining claims of Section 2.2 of arXiv:2512.08554 (`main.tex:872-951`):

## Main definitions

* `orbitAuxGraph`: the auxiliary graph `H` attached to `G[N(w)]` by adding a true-twin clique `W`
  (`main.tex:890`).
* `fanGraph4`: the 5-vertex chordal graph `w` universal over `P_4`, refuting the chordality claim
  for `H` (`main.tex:894`).
* `splitCounterexampleGraph k`: the `(2k + 1)`-vertex chordal split-plus-universal graph
  exhibiting at least `2^k - 1 - k - k.choose 2` distinct facet-defining (and orbit-defining)
  inequalities (6).
* `figure6Graph`: the 7-vertex chordal graph of Figure 6 (`fig:orbitnotfacet`, `main.tex:918-951`).

## Main results

* `pathInequality_dominated_of_not_isOrbitDefiningClique` and
  `isOrbitDefiningClique_of_isFacetDefining`: orbit-defining clique domination (`main.tex:882-883`).
* `orbitDefiningClique_equiv_auxGraph_maximalClique`: exact bijection between orbit-defining
  cliques of `G` at `w` and maximal cliques of `orbitAuxGraph G w` (`main.tex:896-899`).
* `auxGraph_fanGraph4_not_isChordal`: disproof of `H.IsChordal` (`main.tex:894`).
* `splitCounterexampleGraph_isChordal`, `splitCounterexampleGraph_facet_count_ge`,
  `refute_polyorbit_quadratic_bound`, `refute_polyorbit_polynomial_bound`:
  **Case-2 refutation of Theorem 2.16** (`the:polyorbit`, `main.tex:885-887`), showing that
  the number of non-dominated facet-defining (and orbit-defining) inequalities (6) in chordal
  graphs grows exponentially (`Ω(2^{|V|/2})`), refuting both `O(|V|^2)` and every polynomial bound.
* `refute_pathPolytope_xy_space_quadratic_size`,
  `refute_pathPolytope_xy_space_polynomial_size`: **Case-2 refutation of Corollary 2.17**
  (`cor:polyinducedpath`, `main.tex:906-908`) for linear descriptions in `(x, y)`-space.
* `splitCounterexampleGraph_three_witness`: standing-hypothesis non-vacuity witness (`k = 3`).
* `figure6Graph_isChordal`, `figure6_orbitDefining_not_facet`: Figure 6 concrete 7-vertex
  chordal witness of an orbit-defining clique whose inequality (6) is not facet-defining.
-/

public section

namespace Papers.arxiv_2512_08554

open Finset SimpleGraph
open scoped Matrix

/-! ### Orbit-Defining Clique Domination and Facet Necessity (`main.tex:882-883`) -/

/-- If `K ⊆ K'`, then `C_G(K' ∪ {w}) ⊆ C_G(K ∪ {w})` (`main.tex:882-883`). -/
theorem commonNeighbors_anti_of_subset {V : Type*} {G : SimpleGraph V} {w : V}
    {K K' : Set V} (hsub : K ⊆ K') :
    commonNeighbors G (insert w K') ⊆ commonNeighbors G (insert w K) := by
  intro u hu
  obtain ⟨hunot, huadj⟩ := mem_commonNeighbors_iff.mp hu
  refine mem_commonNeighbors_iff.mpr ⟨fun h ↦ hunot ?_, fun v hv ↦ huadj v ?_⟩
  · rcases Set.mem_insert_iff.mp h with rfl | hK
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem w (hsub hK)
  · rcases Set.mem_insert_iff.mp hv with rfl | hK
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem w (hsub hK)

/-- If `K ⊆ K' ⊆ N(w)` and `insert w K ∪ C(insert w K) ⊆ insert w K' ∪ C(insert w K')`, then
inequality (6) for `(w, K)` is dominated by inequality (6) for `(w, K')` plus `y ≥ 0`
(`main.tex:883`). -/
theorem pathInequality_dominated_of_not_isOrbitDefiningClique {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (w : V) {K K' : Finset V}
    (hKsub : (K : Set V) ⊆ G.neighborSet w) (hK'sub : (K' : Set V) ⊆ G.neighborSet w)
    (hKK' : K ⊆ K')
    (hcov : insert w (K : Set V) ∪ commonNeighbors G (insert w (K : Set V)) ⊆
      insert w (K' : Set V) ∪ commonNeighbors G (insert w (K' : Set V)))
    {z : ExtVec G} (hy : ∀ e : G.edgeSet, 0 ≤ z (.inr e)) :
    pathInequalityVec G w K ⬝ᵥ z ≤ pathInequalityVec G w K' ⬝ᵥ z := by
  classical
  rw [pathInequalityVec_dotProduct G w K hKsub z, pathInequalityVec_dotProduct G w K' hK'sub z,
    pathInequalityLHS_eq, pathInequalityLHS_eq]
  let C := commonNeighborsFinset G (insert w (K : Set V))
  let C' := commonNeighborsFinset G (insert w (K' : Set V))
  have hC'_sub : C' ⊆ C := fun u hu ↦
    mem_commonNeighborsFinset_iff.mpr
      (commonNeighbors_anti_of_subset (Finset.coe_subset.mpr hKK')
        (mem_commonNeighborsFinset_iff.mp hu))
  have hdisjK'C' : Disjoint K' C' := by
    rw [Finset.disjoint_left]
    intro u huK' huC'
    exact (mem_commonNeighbors_iff.mp (mem_commonNeighborsFinset_iff.mp huC')).1
      (Set.mem_insert_of_mem w huK')
  have hC_sdiff_sub : C \ C' ⊆ K' \ K := by
    intro u hu
    obtain ⟨huC, hunotC'⟩ := Finset.mem_sdiff.mp hu
    have huCset : u ∈ commonNeighbors G (insert w (K : Set V)) :=
      mem_commonNeighborsFinset_iff.mp huC
    have hunotK : u ∉ K := fun h ↦ (mem_commonNeighbors_iff.mp huCset).1 (Set.mem_insert_of_mem w h)
    have hune : u ≠ w := fun h ↦ by
      have h1 := (mem_commonNeighbors_iff.mp huCset).1
      rw [h] at h1
      exact h1 (Set.mem_insert w _)
    have hmem := hcov (Set.mem_union_right _ huCset)
    rcases hmem with (rfl | huK') | huC'
    · exact absurd rfl hune
    · exact Finset.mem_sdiff.mpr ⟨huK', hunotK⟩
    · exact absurd (mem_commonNeighborsFinset_iff.mpr huC') hunotC'
  have hCsplit : ∑ u ∈ C, edgeVal z w u =
      (∑ u ∈ C', edgeVal z w u) + ∑ u ∈ C \ C', edgeVal z w u := by
    rw [add_comm, Finset.sum_sdiff hC'_sub]
  have hK'split : ∑ u ∈ K', edgeVal z w u =
      (∑ u ∈ K, edgeVal z w u) + ∑ u ∈ K' \ K, edgeVal z w u := by
    rw [add_comm, Finset.sum_sdiff hKK']
  have hnn : ∀ u : V, 0 ≤ edgeVal z w u := fun u ↦ edgeVal_nonneg hy w u
  have hle_sdiff : ∑ u ∈ C \ C', edgeVal z w u ≤ ∑ u ∈ K' \ K, edgeVal z w u :=
    Finset.sum_le_sum_of_subset_of_nonneg hC_sdiff_sub fun u _ _ ↦ hnn u
  have hnn_sdiff : 0 ≤ ∑ u ∈ K' \ K, edgeVal z w u := Finset.sum_nonneg fun u _ ↦ hnn u
  rw [hCsplit, hK'split]
  linarith

/-- Every facet-defining inequality (6) comes from an orbit-defining clique
(`main.tex:877, 883`). -/
theorem isOrbitDefiningClique_of_isFacetDefining {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (w : V) (K : Finset V)
    (hKsub : (K : Set V) ⊆ G.neighborSet w) (hKcl : G.IsClique (K : Set V))
    (hfac : IsFacetDefining (inducedPathPolytope G) (pathInequalityVec G w K) 0) :
    IsOrbitDefiningClique G w (K : Set V) := by
  have hnb := (pathInequality_isFacet_iff_inducedPathPolytope G w K hKsub hKcl).mp hfac
  refine isOrbitDefiningClique_iff.mpr ⟨hKsub, hKcl, fun K' hK'sub hK'cl hssub hcov ↦ ?_⟩
  obtain ⟨u, huK', huNotK⟩ := Set.exists_of_ssubset hssub
  have huC : u ∈ commonNeighbors G (insert w (K : Set V)) := by
    refine mem_commonNeighbors_iff.mpr ⟨fun h ↦ ?_, fun v hv ↦ ?_⟩
    · rcases Set.mem_insert_iff.mp h with rfl | hK
      · exact G.loopless.irrefl _ (hK'sub huK')
      · exact huNotK hK
    · rcases Set.mem_insert_iff.mp hv with rfl | hK
      · exact (hK'sub huK').symm
      · exact hK'cl huK' (hssub.1 hK) (fun h ↦ huNotK (h ▸ hK))
  let Cset := commonNeighbors G (insert w (K : Set V))
  let H : SimpleGraph Cset := Gᶜ.induce Cset
  let c : H.ConnectedComponent := H.connectedComponentMk ⟨u, huC⟩
  -- Every vertex `v ∈ Cset` with `v ≠ u` is adjacent to `u` in `G`, so `c` is a singleton `{u}`.
  have hiso : ∀ y : Cset, ¬ H.Adj ⟨u, huC⟩ y := by
    rintro ⟨v, hvC⟩ ⟨hne, hnot⟩
    have hvne : v ≠ w := fun h ↦ by
      have h1 := (mem_commonNeighbors_iff.mp hvC).1
      rw [h] at h1
      exact h1 (Set.mem_insert w _)
    rcases hcov (Set.mem_union_right _ hvC) with (rfl | hvK') | hvC'
    · exact hvne rfl
    · exact hnot (hK'cl huK' hvK' hne)
    · exact hnot ((mem_commonNeighbors_iff.mp hvC').2 u (Set.mem_insert_of_mem w huK')).symm
  have hsing : ∀ x : c, x.1 = ⟨u, huC⟩ := by
    intro x
    obtain ⟨p⟩ := c.connected_toSimpleGraph ⟨⟨u, huC⟩, rfl⟩ x
    cases p with
    | nil => rfl
    | @cons _ y _ hxy _ => exact absurd hxy (hiso y.1)
  have hbip : c.toSimpleGraph.IsBipartite :=
    ⟨SimpleGraph.Coloring.mk (fun _ ↦ (0 : Fin 2)) fun {a b} hab ↦ by
      have ha : a = b := Subtype.ext ((hsing a).trans (hsing b).symm)
      exact absurd (ha ▸ hab) (c.toSimpleGraph.loopless.irrefl _)⟩
  exact hnb c hbip

/-! ### Auxiliary Graph `H`, Positive Bijection, and Disproof of Chordality (`main.tex:889-899`) -/

/-- The auxiliary graph `H` constructed in the proof of Theorem 2.16 (`main.tex:890`):
take `G[N(w)]` (`false` copy), add a true twin `W` (`true` copy) for each vertex of `N(w)`,
and make `W` into a clique. -/
def orbitAuxGraph {V : Type*} (G : SimpleGraph V) (w : V) :
    SimpleGraph (Bool × {u : V // G.Adj w u}) where
  Adj p q := match p.1, q.1 with
    | false, false => G.Adj p.2.1 q.2.1
    | true, true => p.2 ≠ q.2
    | false, true => p.2 = q.2 ∨ G.Adj p.2.1 q.2.1
    | true, false => p.2 = q.2 ∨ G.Adj p.2.1 q.2.1
  symm := ⟨fun ⟨b₁, u₁⟩ ⟨b₂, u₂⟩ h ↦ by
    cases b₁ <;> cases b₂
    · exact h.symm
    · exact h.elim (fun heq ↦ Or.inl heq.symm) (fun hadj ↦ Or.inr hadj.symm)
    · exact h.elim (fun heq ↦ Or.inl heq.symm) (fun hadj ↦ Or.inr hadj.symm)
    · exact Ne.symm h⟩
  loopless := ⟨fun ⟨b, u⟩ h ↦ by
    cases b
    · exact G.loopless.irrefl _ h
    · exact h rfl⟩

/-- Exact bijection (`main.tex:896-899`): for ANY graph `G` and vertex `w`, orbit-defining cliques
of `G` at `w` are in bijection with maximal cliques of `orbitAuxGraph G w`. -/
noncomputable def orbitDefiningClique_equiv_auxGraph_maximalClique {V : Type*}
    (G : SimpleGraph V) (w : V) :
    {K : Set V // IsOrbitDefiningClique G w K} ≃
      {M : Set (Bool × {u : V // G.Adj w u}) // Maximal (orbitAuxGraph G w).IsClique M} where
  toFun K :=
    let M : Set (Bool × {u : V // G.Adj w u}) :=
      {p | (p.1 = false ∧ p.2.1 ∈ K.1) ∨
        (p.1 = true ∧ (p.2.1 ∈ K.1 ∨ p.2.1 ∈ commonNeighbors G (insert w K.1)))}
    ⟨M, by
      obtain ⟨hKsub, hKcl, hKorb⟩ := isOrbitDefiningClique_iff.mp K.2
      have hMcl : (orbitAuxGraph G w).IsClique M := by
        rintro ⟨b₁, u₁⟩ h1 ⟨b₂, u₂⟩ h2 hne
        cases b₁ <;> cases b₂
        · simp only [M, Set.mem_ofPred_eq, true_and, Bool.false_eq_true, false_and, or_false]
            at h1 h2
          exact hKcl h1 h2 (fun h ↦ hne (Prod.ext rfl (Subtype.ext h)))
        · simp only [M, Set.mem_ofPred_eq, true_and, Bool.false_eq_true, false_and, or_false,
            Bool.true_eq_false, false_or] at h1 h2
          rcases h2 with h2K | h2C
          · by_cases heq : u₁ = u₂
            · exact Or.inl heq
            · exact Or.inr (hKcl h1 h2K (fun h ↦ heq (Subtype.ext h)))
          · exact Or.inr ((mem_commonNeighbors_iff.mp h2C).2 u₁.1 (Set.mem_insert_of_mem w h1)).symm
        · simp only [M, Set.mem_ofPred_eq, true_and, Bool.false_eq_true, false_and, or_false,
            Bool.true_eq_false, false_or] at h1 h2
          rcases h1 with h1K | h1C
          · by_cases heq : u₁ = u₂
            · exact Or.inl heq
            · exact Or.inr (hKcl h1K h2 (fun h ↦ heq (Subtype.ext h)))
          · exact Or.inr ((mem_commonNeighbors_iff.mp h1C).2 u₂.1 (Set.mem_insert_of_mem w h2))
        · exact fun h ↦ hne (Prod.ext rfl h)
      refine ⟨hMcl, fun M' hM'cl hMM' ↦ ?_⟩
      rintro ⟨b, u⟩ huM'
      by_contra hunotM
      cases b
      · -- `p = (false, u) ∈ M' \ M`: then `u` is complete to `K ∪ C(insert w K)`,
        -- contradicting orbit!
        have hu_notK : u.1 ∉ K.1 := fun h ↦ hunotM (Or.inl ⟨rfl, h⟩)
        let K' : Set V := insert u.1 K.1
        have hK'sub : K' ⊆ G.neighborSet w := by
          intro x hx; rcases Set.mem_insert_iff.mp hx with rfl | hK
          · exact u.2
          · exact hKsub hK
        have hK'cl : G.IsClique K' := by
          intro a ha b hb hab
          rcases Set.mem_insert_iff.mp ha with rfl | haK <;>
          rcases Set.mem_insert_iff.mp hb with rfl | hbK
          · exact absurd rfl hab
          · exact hM'cl huM'
              (hMM' (show (false, ⟨b, hKsub hbK⟩) ∈ M from Or.inl ⟨rfl, hbK⟩))
              (fun h ↦ hab (congrArg (fun p ↦ p.2.1) h))
          · exact hM'cl
              (hMM' (show (false, ⟨a, hKsub haK⟩) ∈ M from Or.inl ⟨rfl, haK⟩))
              huM' (fun h ↦ hab (congrArg (fun p ↦ p.2.1) h))
          · exact hKcl haK hbK hab
        have hssub : K.1 ⊂ K' := Set.ssubset_insert hu_notK
        refine hKorb K' hK'sub hK'cl hssub ?_
        intro x hx
        rcases hx with (rfl | hxK) | hxC
        · exact Set.mem_union_left _ (Set.mem_insert _ _)
        · exact Set.mem_union_left _ (Set.mem_insert_of_mem w (Set.mem_insert_of_mem u.1 hxK))
        · by_cases hxu : x = u.1
          · exact Set.mem_union_left _ (Set.mem_insert_of_mem w (hxu ▸ Set.mem_insert u.1 K.1))
          · right
            have hwx : G.Adj w x := ((mem_commonNeighbors_iff.mp hxC).2 w (Set.mem_insert w _)).symm
            have htx : (true, ⟨x, hwx⟩) ∈ M := Or.inr ⟨rfl, Or.inr hxC⟩
            have hadj_ux : G.Adj u.1 x := by
              have h := hM'cl huM' (hMM' htx) (by simp)
              rcases h with heq | hadj
              · exact absurd (congrArg Subtype.val heq).symm hxu
              · exact hadj
            refine mem_commonNeighbors_iff.mpr ⟨fun h ↦ ?_, fun y hy ↦ ?_⟩
            · rcases Set.mem_insert_iff.mp h with rfl | hyK'
              · exact (mem_commonNeighbors_iff.mp hxC).1 (Set.mem_insert _ _)
              · rcases Set.mem_insert_iff.mp hyK' with rfl | hyK
                · exact hxu rfl
                · exact (mem_commonNeighbors_iff.mp hxC).1 (Set.mem_insert_of_mem w hyK)
            · rcases Set.mem_insert_iff.mp hy with rfl | hyK'
              · exact hwx.symm
              · rcases Set.mem_insert_iff.mp hyK' with rfl | hyK
                · exact hadj_ux.symm
                · exact (mem_commonNeighbors_iff.mp hxC).2 y (Set.mem_insert_of_mem w hyK)
      · -- `p = (true, u) ∈ M' \ M`: then `u` is complete to `K`,
        -- so `u ∈ K ∪ C(insert w K)`, contradiction!
        have hu_notK : u.1 ∉ K.1 := fun h ↦ hunotM (Or.inr ⟨rfl, Or.inl h⟩)
        have huC : u.1 ∈ commonNeighbors G (insert w K.1) := by
          refine mem_commonNeighbors_iff.mpr ⟨fun h ↦ ?_, fun y hy ↦ ?_⟩
          · rcases Set.mem_insert_iff.mp h with heq | hyK
            · have hwu := u.2; rw [heq] at hwu; exact G.loopless.irrefl _ hwu
            · exact hu_notK hyK
          · rcases Set.mem_insert_iff.mp hy with rfl | hyK
            · exact u.2.symm
            · have hfy : (false, ⟨y, hKsub hyK⟩) ∈ M := Or.inl ⟨rfl, hyK⟩
              have h := hM'cl huM' (hMM' hfy) (by simp)
              rcases h with heq | hadj
              · exact absurd (congrArg Subtype.val heq ▸ hyK) hu_notK
              · exact hadj
        exact hunotM (Or.inr ⟨rfl, Or.inr huC⟩)⟩
  invFun M :=
    let K : Set V := {u | ∃ h : G.Adj w u, (false, ⟨u, h⟩) ∈ M.1}
    ⟨K, by
      have hKsub : K ⊆ G.neighborSet w := fun _ ⟨h, _⟩ ↦ h
      have hKcl : G.IsClique K := by
        rintro a ⟨ha, haM⟩ b ⟨hb, hbM⟩ hab
        exact M.2.prop haM hbM (fun h ↦ hab (congrArg (fun p ↦ p.2.1) h))
      refine isOrbitDefiningClique_iff.mpr ⟨hKsub, hKcl, fun K' hK'sub hK'cl hssub hcov ↦ ?_⟩
      let M' : Set (Bool × {u : V // G.Adj w u}) :=
        {p | (p.1 = false ∧ p.2.1 ∈ K') ∨
          (p.1 = true ∧ (p.2.1 ∈ K' ∨ p.2.1 ∈ commonNeighbors G (insert w K')))}
      have hM'cl : (orbitAuxGraph G w).IsClique M' := by
        rintro ⟨b₁, u₁⟩ h1 ⟨b₂, u₂⟩ h2 hne
        cases b₁ <;> cases b₂
        · simp only [M', Set.mem_ofPred_eq, true_and, Bool.false_eq_true, false_and, or_false]
            at h1 h2
          exact hK'cl h1 h2 (fun h ↦ hne (Prod.ext rfl (Subtype.ext h)))
        · simp only [M', Set.mem_ofPred_eq, true_and, Bool.false_eq_true, false_and, or_false,
            Bool.true_eq_false, false_or] at h1 h2
          rcases h2 with h2K' | h2C'
          · by_cases heq : u₁ = u₂
            · exact Or.inl heq
            · exact Or.inr (hK'cl h1 h2K' (fun h ↦ heq (Subtype.ext h)))
          · exact Or.inr ((mem_commonNeighbors_iff.mp h2C').2 u₁.1
              (Set.mem_insert_of_mem w h1)).symm
        · simp only [M', Set.mem_ofPred_eq, true_and, Bool.false_eq_true, false_and, or_false,
            Bool.true_eq_false, false_or] at h1 h2
          rcases h1 with h1K' | h1C'
          · by_cases heq : u₁ = u₂
            · exact Or.inl heq
            · exact Or.inr (hK'cl h1K' h2 (fun h ↦ heq (Subtype.ext h)))
          · exact Or.inr ((mem_commonNeighbors_iff.mp h1C').2 u₂.1 (Set.mem_insert_of_mem w h2))
        · exact fun h ↦ hne (Prod.ext rfl h)
      have hMM' : M.1 ⊆ M' := by
        rintro ⟨b, u⟩ huM
        cases b
        · exact Or.inl ⟨rfl, hssub.1 ⟨u.2, huM⟩⟩
        · right
          refine ⟨rfl, ?_⟩
          by_cases huK : u.1 ∈ K
          · exact Or.inl (hssub.1 huK)
          · have huC : u.1 ∈ commonNeighbors G (insert w K) := by
              refine mem_commonNeighbors_iff.mpr ⟨fun h ↦ ?_, fun y hy ↦ ?_⟩
              · rcases Set.mem_insert_iff.mp h with heq | hyK
                · have hwu := u.2; rw [heq] at hwu; exact G.loopless.irrefl _ hwu
                · exact huK hyK
              · rcases Set.mem_insert_iff.mp hy with rfl | ⟨hyw, hyM⟩
                · exact u.2.symm
                · have h := M.2.prop huM hyM (by simp)
                  rcases h with heq | hadj
                  · dsimp at heq
                    rw [← heq] at hyM
                    exact absurd ⟨u.2, hyM⟩ huK
                  · exact hadj
            rcases hcov (Set.mem_union_right _ huC) with (heq | huK') | huC'
            · have hwu := u.2; rw [heq] at hwu; exact absurd hwu (G.loopless.irrefl _)
            · exact Or.inl huK'
            · exact Or.inr huC'
      have hM'M := M.2.le_of_ge hM'cl hMM'
      obtain ⟨u, huK', huNotK⟩ := Set.exists_of_ssubset hssub
      exact huNotK ⟨hK'sub huK', hM'M (Or.inl ⟨rfl, huK'⟩)⟩⟩
  left_inv K := by
    apply Subtype.ext
    ext u
    obtain ⟨hKsub, _, _⟩ := isOrbitDefiningClique_iff.mp K.2
    simp only [Set.mem_ofPred_eq, true_and, Bool.false_eq_true, false_and, or_false]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hKsub h, h⟩⟩
  right_inv M := by
    apply Subtype.ext
    ext ⟨b, u⟩
    cases b
    · simp only [Set.mem_ofPred_eq, true_and, Bool.false_eq_true, false_and, or_false]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨u.2, h⟩⟩
    · simp only [Set.mem_ofPred_eq, Bool.true_eq_false, false_and, true_and, false_or]
      constructor
      · intro h
        have hcl : (orbitAuxGraph G w).IsClique (insert (true, u) M.1) := by
          intro p hp q hq hpq
          rcases Set.mem_insert_iff.mp hp with rfl | hpM <;>
          rcases Set.mem_insert_iff.mp hq with rfl | hqM
          · exact absurd rfl hpq
          · cases q with
            | mk bq v =>
              cases bq
              · rcases h with ⟨_, huM⟩ | huC
                · by_cases heq : u = v
                  · exact Or.inl heq
                  · exact Or.inr (M.2.prop huM hqM (fun h' ↦ heq (congrArg Prod.snd h')))
                · exact Or.inr ((mem_commonNeighbors_iff.mp huC).2 v.1
                    (Set.mem_insert_of_mem w ⟨v.2, hqM⟩))
              · exact fun heq ↦ hpq (Prod.ext rfl heq)
          · cases p with
            | mk bp v =>
              cases bp
              · rcases h with ⟨_, huM⟩ | huC
                · by_cases heq : v = u
                  · exact Or.inl heq
                  · exact Or.inr (M.2.prop hpM huM (fun h' ↦ heq (congrArg Prod.snd h')))
                · exact Or.inr ((mem_commonNeighbors_iff.mp huC).2 v.1
                    (Set.mem_insert_of_mem w ⟨v.2, hpM⟩)).symm
              · exact fun heq ↦ hpq (Prod.ext rfl heq)
          · exact M.2.prop hpM hqM hpq
        exact M.2.le_of_ge hcl (Set.subset_insert _ _) (Set.mem_insert _ _)
      · intro huM
        by_cases hfalse : (false, u) ∈ M.1
        · exact Or.inl ⟨u.2, hfalse⟩
        · right
          refine mem_commonNeighbors_iff.mpr ⟨fun h ↦ ?_, fun y hy ↦ ?_⟩
          · rcases Set.mem_insert_iff.mp h with heq | ⟨_, hyM⟩
            · have hwu := u.2; rw [heq] at hwu; exact G.loopless.irrefl _ hwu
            · exact hfalse hyM
          · rcases Set.mem_insert_iff.mp hy with rfl | ⟨hyw, hyM⟩
            · exact u.2.symm
            · rcases M.2.prop huM hyM (by simp) with heq | hadj
              · dsimp at heq
                rw [← heq] at hyM
                exact absurd hyM hfalse
              · exact hadj

/-- The 5-vertex chordal fan graph `F_4`: universal vertex `0` attached to `P_4 = (1-2-3-4)`. -/
def fanGraph4 : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun a b ↦
    (a = 0 ∧ b ≠ 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 4)

theorem fanGraph4_isChordal : fanGraph4.IsChordal := by
  rw [SimpleGraph.isChordal_iff_exists_isPerfectElimination]
  -- PEO: `(1, 4, 2, 3, 0)`.
  let σ : Fin (Fintype.card (Fin 5)) ≃ Fin 5 :=
    { toFun := ![1, 4, 2, 3, 0]
      invFun := ![4, 0, 2, 3, 1]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  refine ⟨σ, SimpleGraph.isPerfectElimination_iff.mpr fun i j k hij hik hjk hadj1 hadj2 ↦ ?_⟩
  have hne : σ j ≠ σ k := fun h ↦ hjk (σ.injective h)
  by_cases hj4 : j = 4
  · subst hj4
    exact (SimpleGraph.fromRel_adj ..).mpr ⟨hne, Or.inl (Or.inl ⟨rfl, hne.symm⟩)⟩
  · by_cases hk4 : k = 4
    · subst hk4
      exact (SimpleGraph.fromRel_adj ..).mpr ⟨hne, Or.inr (Or.inl ⟨rfl, hne⟩)⟩
    · exfalso
      have h5 : ∀ a b c : Fin 5, a < b → a < c → b ≠ c → b ≠ 4 → c ≠ 4 →
          fanGraph4.Adj ((![1, 4, 2, 3, 0] : Fin 5 → Fin 5) a)
            ((![1, 4, 2, 3, 0] : Fin 5 → Fin 5) b) →
          fanGraph4.Adj ((![1, 4, 2, 3, 0] : Fin 5 → Fin 5) a)
            ((![1, 4, 2, 3, 0] : Fin 5 → Fin 5) c) → False := by
        intro a b c hab hac hbc hb4 hc4 h1 h2
        rw [fanGraph4, SimpleGraph.fromRel_adj] at h1 h2
        revert a b c hab hac hbc hb4 hc4 h1 h2
        decide
      exact h5 i j k hij hik hjk hj4 hk4 hadj1 hadj2

/-- **Pinpointed proof error (`main.tex:894`)**: even for the 5-vertex chordal graph `fanGraph4`
(`G[N(0)] = P_4`), the auxiliary graph `orbitAuxGraph fanGraph4 0` contains the chordless 4-cycle
`(true, 1) - (false, 2) - (false, 3) - (true, 4) - (true, 1)` and is therefore NOT chordal. -/
theorem auxGraph_fanGraph4_not_isChordal : ¬ (orbitAuxGraph fanGraph4 0).IsChordal := by
  have h1 : fanGraph4.Adj 0 1 := by simp [fanGraph4, SimpleGraph.fromRel_adj]
  have h2 : fanGraph4.Adj 0 2 := by simp [fanGraph4, SimpleGraph.fromRel_adj]
  have h3 : fanGraph4.Adj 0 3 := by simp [fanGraph4, SimpleGraph.fromRel_adj]
  have h4 : fanGraph4.Adj 0 4 := by simp [fanGraph4, SimpleGraph.fromRel_adj]
  let f : Fin 4 → Bool × {u : Fin 5 // fanGraph4.Adj 0 u} :=
    ![(true, ⟨1, h1⟩), (false, ⟨2, h2⟩), (false, ⟨3, h3⟩), (true, ⟨4, h4⟩)]
  refine not_isChordal_of_cycle_seq (G := orbitAuxGraph fanGraph4 0) (m := 4) (by omega) f ?_ ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
  · intro i
    fin_cases i
    · change (orbitAuxGraph fanGraph4 0).Adj (f 0) (f 1)
      exact Or.inr (show fanGraph4.Adj 1 2 by simp [fanGraph4, SimpleGraph.fromRel_adj])
    · change (orbitAuxGraph fanGraph4 0).Adj (f 1) (f 2)
      exact show fanGraph4.Adj 2 3 by simp [fanGraph4, SimpleGraph.fromRel_adj]
    · change (orbitAuxGraph fanGraph4 0).Adj (f 2) (f 3)
      exact Or.inr (show fanGraph4.Adj 3 4 by simp [fanGraph4, SimpleGraph.fromRel_adj])
    · change (orbitAuxGraph fanGraph4 0).Adj (f 3) (f 0)
      intro h; exact absurd (show (4 : Fin 5) = 1 from congrArg Subtype.val h) (by decide)
  · intro i j hne h1' h2'
    have hnot13 : ¬ fanGraph4.Adj 1 3 := by simp [fanGraph4, SimpleGraph.fromRel_adj]
    have hnot24 : ¬ fanGraph4.Adj 2 4 := by simp [fanGraph4, SimpleGraph.fromRel_adj]
    fin_cases i <;> fin_cases j
    all_goals
      try (exact absurd rfl hne)
      try (exact absurd rfl h1')
      try (exact absurd rfl h2')
    · rintro (heq | hadj)
      · exact absurd (show (1 : Fin 5) = 3 from congrArg Subtype.val heq) (by decide)
      · exact hnot13 hadj
    · rintro (heq | hadj)
      · exact absurd (show (2 : Fin 5) = 4 from congrArg Subtype.val heq) (by decide)
      · exact hnot24 hadj
    · rintro (heq | hadj)
      · exact absurd (show (3 : Fin 5) = 1 from congrArg Subtype.val heq) (by decide)
      · exact hnot13 hadj.symm
    · rintro (heq | hadj)
      · exact absurd (show (4 : Fin 5) = 2 from congrArg Subtype.val heq) (by decide)
      · exact hnot24 hadj.symm

/-! ### Case-2 Refutation of Theorem 2.16 (`the:polyorbit`) and `(x, y)`-Space Corollary 2.17 -/

/-- The `(2k + 1)`-vertex chordal counterexample family `G_k` (`k : ℕ`) on `Fin (2 * k + 1)`:
* `0, ..., k - 1` form an independent set `S = {s_0, ..., s_{k-1}}`;
* `k, ..., 2k - 1` form a clique `Q = {q_0, ..., q_{k-1}}`;
* `2k` is a universal vertex `w`;
* `s_i` is adjacent to `q_j` if and only if `i ≠ j`. -/
def splitCounterexampleGraph (k : ℕ) : SimpleGraph (Fin (2 * k + 1)) where
  Adj a b := a ≠ b ∧
    (a.val = 2 * k ∨ b.val = 2 * k ∨
      (k ≤ a.val ∧ k ≤ b.val) ∨
      (a.val < k ∧ k ≤ b.val ∧ b.val < 2 * k ∧ a.val + k ≠ b.val) ∨
      (b.val < k ∧ k ≤ a.val ∧ a.val < 2 * k ∧ b.val + k ≠ a.val))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

instance instDecidableRelSplitCounterexampleGraph (k : ℕ) :
    DecidableRel (splitCounterexampleGraph k).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a ≠ b ∧
    (a.val = 2 * k ∨ b.val = 2 * k ∨
      (k ≤ a.val ∧ k ≤ b.val) ∨
      (a.val < k ∧ k ≤ b.val ∧ b.val < 2 * k ∧ a.val + k ≠ b.val) ∨
      (b.val < k ∧ k ≤ a.val ∧ a.val < 2 * k ∧ b.val + k ≠ a.val))))

/-- Every graph `splitCounterexampleGraph k` is chordal (the identity order `0 < 1 < ... < 2k`
is directly a perfect elimination ordering). -/
theorem splitCounterexampleGraph_isChordal (k : ℕ) : (splitCounterexampleGraph k).IsChordal := by
  rw [SimpleGraph.isChordal_iff_exists_isPerfectElimination]
  let σ : Fin (Fintype.card (Fin (2 * k + 1))) ≃ Fin (2 * k + 1) :=
    finCongr (Fintype.card_fin (2 * k + 1))
  refine ⟨σ, SimpleGraph.isPerfectElimination_iff.mpr fun i j l hij hil hjl hadj1 hadj2 ↦ ?_⟩
  have hne : σ j ≠ σ l := fun h ↦ hjl (σ.injective h)
  have hj_ge : k ≤ (σ j).val := by
    have hlt : (σ i).val < (σ j).val := by simpa [σ] using hij
    rcases hadj1.2 with hi | hj | ⟨_, hj⟩ | ⟨_, hj, _, _⟩ | ⟨hj, _, _, _⟩ <;> omega
  have hl_ge : k ≤ (σ l).val := by
    have hlt : (σ i).val < (σ l).val := by simpa [σ] using hil
    rcases hadj2.2 with hi | hl | ⟨_, hl⟩ | ⟨_, hl, _, _⟩ | ⟨hl, _, _, _⟩ <;> omega
  exact ⟨hne, Or.inr (Or.inr (Or.inl ⟨hj_ge, hl_ge⟩))⟩

/-- Vertex `w = ⟨2k, _⟩` of `splitCounterexampleGraph k`. -/
def splitUnivVert (k : ℕ) : Fin (2 * k + 1) := ⟨2 * k, by omega⟩

/-- Clique vertex `q_i = ⟨k + i, _⟩` of `splitCounterexampleGraph k`. -/
def splitCliqueVert (k : ℕ) (i : Fin k) : Fin (2 * k + 1) := ⟨k + i.val, by omega⟩

/-- Independent-set vertex `s_i = ⟨i, _⟩` of `splitCounterexampleGraph k`. -/
def splitIndepVert (k : ℕ) (i : Fin k) : Fin (2 * k + 1) := ⟨i.val, by omega⟩

/-- Clique `K_A = {q_i : i ∈ A}` in `N(w)` associated with `A : Finset (Fin k)`. -/
def splitCliqueOfFinset (k : ℕ) (A : Finset (Fin k)) : Finset (Fin (2 * k + 1)) :=
  A.image (splitCliqueVert k)

theorem splitCliqueOfFinset_nonempty {k : ℕ} {A : Finset (Fin k)} (hA : A.Nonempty) :
    (splitCliqueOfFinset k A).Nonempty :=
  hA.image (splitCliqueVert k)

theorem splitCliqueOfFinset_subset_neighbor (k : ℕ) (A : Finset (Fin k)) :
    (splitCliqueOfFinset k A : Set (Fin (2 * k + 1))) ⊆
      (splitCounterexampleGraph k).neighborSet (splitUnivVert k) := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  refine ⟨fun h ↦ by
    have := congrArg Fin.val h; dsimp [splitUnivVert, splitCliqueVert] at this; omega,
    Or.inl rfl⟩

theorem splitCliqueOfFinset_isClique (k : ℕ) (A : Finset (Fin k)) :
    (splitCounterexampleGraph k).IsClique (splitCliqueOfFinset k A : Set (Fin (2 * k + 1))) := by
  intro a ha b hb hab
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
  exact ⟨hab, Or.inr (Or.inr (Or.inl ⟨by simp [splitCliqueVert], by simp [splitCliqueVert]⟩))⟩

/-- Exact characterization of `C_{G_k}(K_A ∪ {w})`: it consists precisely of `q_i` and `s_i`
for `i ∉ A`. -/
private theorem mem_commonNeighbors_splitCliqueOfFinset (k : ℕ) (A : Finset (Fin k))
    (x : Fin (2 * k + 1)) :
    x ∈ commonNeighbors (splitCounterexampleGraph k)
        (insert (splitUnivVert k) (splitCliqueOfFinset k A : Set (Fin (2 * k + 1)))) ↔
      ∃ i : Fin k, i ∉ A ∧ (x = splitCliqueVert k i ∨ x = splitIndepVert k i) := by
  rw [mem_commonNeighbors_iff]
  constructor
  · rintro ⟨hxnot, hxadj⟩
    have hxw : x ≠ splitUnivVert k := fun h ↦ hxnot (h ▸ Set.mem_insert _ _)
    have hxlt : x.val < 2 * k := by
      have hne : x.val ≠ 2 * k := fun h ↦ hxw (Fin.ext h)
      omega
    by_cases hxk : x.val < k
    · let i : Fin k := ⟨x.val, hxk⟩
      have hxi : x = splitIndepVert k i := Fin.ext rfl
      refine ⟨i, fun hiA ↦ ?_, Or.inr hxi⟩
      have hadj := hxadj (splitCliqueVert k i)
        (Set.mem_insert_of_mem _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hiA)))
      rcases hadj.2 with h1 | h2 | ⟨h3, _⟩ | ⟨_, _, _, h4⟩ | ⟨h5, _, _, _⟩
      · omega
      · dsimp [splitCliqueVert] at h2; omega
      · omega
      · dsimp [splitCliqueVert, i] at h4; omega
      · dsimp [splitCliqueVert] at h5; omega
    · let i : Fin k := ⟨x.val - k, by omega⟩
      have hxi : x = splitCliqueVert k i := Fin.ext (by dsimp [splitCliqueVert, i]; omega)
      refine ⟨i, fun hiA ↦ hxnot (Set.mem_insert_of_mem _
        (Finset.mem_coe.mpr (hxi ▸ Finset.mem_image_of_mem _ hiA))), Or.inl hxi⟩
  · rintro ⟨i, hiA, rfl | rfl⟩
    · refine ⟨fun h ↦ ?_, fun y hy ↦ ?_⟩
      · rcases Set.mem_insert_iff.mp h with h1 | h2
        · have := congrArg Fin.val h1; dsimp [splitCliqueVert, splitUnivVert] at this; omega
        · obtain ⟨j, hjA, hjq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h2)
          have hji : j = i := Fin.ext (by
            have := congrArg Fin.val hjq; dsimp [splitCliqueVert] at this; omega)
          exact hiA (hji ▸ hjA)
      · rcases Set.mem_insert_iff.mp hy with rfl | h2
        · exact ⟨fun h ↦ by
            have := congrArg Fin.val h; dsimp [splitCliqueVert, splitUnivVert] at this; omega,
            Or.inr (Or.inl rfl)⟩
        · obtain ⟨j, hjA, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h2)
          have hij : i ≠ j := fun h ↦ hiA (h ▸ hjA)
          exact ⟨fun h ↦ hij (Fin.ext (by
            have := congrArg Fin.val h; dsimp [splitCliqueVert] at this; omega)),
            Or.inr (Or.inr (Or.inl ⟨by simp [splitCliqueVert], by simp [splitCliqueVert]⟩))⟩
    · refine ⟨fun h ↦ ?_, fun y hy ↦ ?_⟩
      · rcases Set.mem_insert_iff.mp h with h1 | h2
        · have := congrArg Fin.val h1; dsimp [splitIndepVert, splitUnivVert] at this; omega
        · obtain ⟨j, _, hjq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h2)
          have := congrArg Fin.val hjq; dsimp [splitIndepVert, splitCliqueVert] at this; omega
      · rcases Set.mem_insert_iff.mp hy with rfl | h2
        · exact ⟨fun h ↦ by
            have := congrArg Fin.val h; dsimp [splitIndepVert, splitUnivVert] at this; omega,
            Or.inr (Or.inl rfl)⟩
        · obtain ⟨j, hjA, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h2)
          have hij : i ≠ j := fun h ↦ hiA (h ▸ hjA)
          refine ⟨fun h ↦ by
            have := congrArg Fin.val h; dsimp [splitIndepVert, splitCliqueVert] at this; omega,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [splitIndepVert],
              by simp [splitCliqueVert], by dsimp [splitCliqueVert]; omega, ?_⟩)))⟩
          dsimp [splitIndepVert, splitCliqueVert]
          intro h; exact hij (Fin.ext (by omega))

/-- For every `A : Finset (Fin k)` with `3 ≤ (Finset.univ \ A).card`, inequality (6) for
`(w, K_A)` defines a facet of `inducedPathPolytope (splitCounterexampleGraph k)` and `K_A` is
an orbit-defining clique. -/
theorem splitCounterexampleGraph_isFacet_of_card_compl_ge_three (k : ℕ) (A : Finset (Fin k))
    (hcard : 3 ≤ (Finset.univ \ A).card) :
    IsFacetDefining (inducedPathPolytope (splitCounterexampleGraph k))
      (pathInequalityVec (splitCounterexampleGraph k) (splitUnivVert k)
        (splitCliqueOfFinset k A)) 0 ∧
    IsOrbitDefiningClique (splitCounterexampleGraph k) (splitUnivVert k)
      (splitCliqueOfFinset k A : Set (Fin (2 * k + 1))) := by
  classical
  have hKsub := splitCliqueOfFinset_subset_neighbor k A
  have hKcl := splitCliqueOfFinset_isClique k A
  have hfac : IsFacetDefining (inducedPathPolytope (splitCounterexampleGraph k))
      (pathInequalityVec (splitCounterexampleGraph k) (splitUnivVert k) (splitCliqueOfFinset k A))
      0 := by
    rw [pathInequality_isFacet_iff_inducedPathPolytope _ _ _ hKsub hKcl]
    intro c ⟨col⟩
    -- Pick 3 distinct indices `i₀, i₁, i₂ ∉ A`.
    obtain ⟨i₀, hi₀, i₁, hi₁, i₂, hi₂, h01, h02, h12⟩ :
        ∃ i₀ ∈ Finset.univ \ A, ∃ i₁ ∈ Finset.univ \ A, ∃ i₂ ∈ Finset.univ \ A,
          i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ := by
      have hne0 : (Finset.univ \ A).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i₀, hi₀⟩ := hne0
      have hne1 : ((Finset.univ \ A).erase i₀).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi₀]; omega)
      obtain ⟨i₁, hi₁'⟩ := hne1
      obtain ⟨h10, hi₁⟩ := Finset.mem_erase.mp hi₁'
      have hne2 : (((Finset.univ \ A).erase i₀).erase i₁).Nonempty :=
        Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hi₁', Finset.card_erase_of_mem hi₀]; omega)
      obtain ⟨i₂, hi₂'⟩ := hne2
      obtain ⟨h21, hi₂''⟩ := Finset.mem_erase.mp hi₂'
      obtain ⟨h20, hi₂⟩ := Finset.mem_erase.mp hi₂''
      exact ⟨i₀, hi₀, i₁, hi₁, i₂, hi₂, h10.symm, h20.symm, h21.symm⟩
    have hnotA : ∀ i ∈ Finset.univ \ A, i ∉ A := fun i hi ↦ (Finset.mem_sdiff.mp hi).2
    let Cset := commonNeighbors (splitCounterexampleGraph k)
      (insert (splitUnivVert k) (splitCliqueOfFinset k A : Set (Fin (2 * k + 1))))
    let H : SimpleGraph Cset := (splitCounterexampleGraph k)ᶜ.induce Cset
    have hs_mem : ∀ i : Fin k, i ∉ A → splitIndepVert k i ∈ Cset := fun i hi ↦
      (mem_commonNeighbors_splitCliqueOfFinset k A _).mpr ⟨i, hi, Or.inr rfl⟩
    have hs_adj_H : ∀ {a b : Fin k} (ha : a ∉ A) (hb : b ∉ A), a ≠ b →
        H.Adj ⟨splitIndepVert k a, hs_mem a ha⟩ ⟨splitIndepVert k b, hs_mem b hb⟩ := by
      intro a b ha hb hab
      refine ⟨fun h ↦ hab (Fin.ext (by simpa [splitIndepVert] using congrArg Fin.val h)),
        fun hadj ↦ ?_⟩
      rcases hadj.2 with h1 | h2 | ⟨h3, _⟩ | ⟨_, h4, _, _⟩ | ⟨_, h5, _, _⟩ <;>
        (dsimp [splitIndepVert] at *; omega)
    have hq_adj_s : ∀ {a : Fin k} (ha : a ∉ A) (hq : splitCliqueVert k a ∈ Cset),
        H.Adj ⟨splitCliqueVert k a, hq⟩ ⟨splitIndepVert k a, hs_mem a ha⟩ := by
      intro a ha hq
      refine ⟨fun h ↦ by
        have := congrArg Fin.val h; dsimp [splitCliqueVert, splitIndepVert] at this; omega,
        fun hadj ↦ ?_⟩
      rcases hadj.2 with h1 | h2 | ⟨_, h3⟩ | ⟨h4, _, _, _⟩ | ⟨_, _, _, h5⟩ <;>
        (dsimp [splitCliqueVert, splitIndepVert] at *; omega)
    -- `H` is connected, so all `s_{i₀}, s_{i₁}, s_{i₂}` belong to `c`.
    obtain ⟨x₀, hx₀c⟩ := c.nonempty_supp
    have hreach_i0 : H.Reachable x₀ ⟨splitIndepVert k i₀, hs_mem i₀ (hnotA i₀ hi₀)⟩ := by
      obtain ⟨j, hjA, hxjq | hxjs⟩ := (mem_commonNeighbors_splitCliqueOfFinset k A x₀.1).mp x₀.2
      · have hx_eq : x₀ = ⟨splitCliqueVert k j, hxjq ▸ x₀.2⟩ := Subtype.ext hxjq
        have hstep1 : H.Adj x₀ ⟨splitIndepVert k j, hs_mem j hjA⟩ := by
          rw [hx_eq]; exact hq_adj_s hjA (hxjq ▸ x₀.2)
        by_cases hji : j = i₀
        · subst hji; exact hstep1.reachable
        · exact hstep1.reachable.trans (hs_adj_H hjA (hnotA i₀ hi₀) hji).reachable
      · have hx_eq : x₀ = ⟨splitIndepVert k j, hs_mem j hjA⟩ := Subtype.ext hxjs
        rw [hx_eq]
        by_cases hji : j = i₀
        · subst hji; exact SimpleGraph.Reachable.refl _
        · exact (hs_adj_H hjA (hnotA i₀ hi₀) hji).reachable
    have hm0 : (⟨splitIndepVert k i₀, hs_mem i₀ (hnotA i₀ hi₀)⟩ : Cset) ∈ c := by
      change H.connectedComponentMk _ = c
      rw [← SimpleGraph.ConnectedComponent.sound hreach_i0]
      exact hx₀c
    have hm1 : (⟨splitIndepVert k i₁, hs_mem i₁ (hnotA i₁ hi₁)⟩ : Cset) ∈ c := by
      change H.connectedComponentMk _ = c
      rw [← SimpleGraph.ConnectedComponent.sound
        (hs_adj_H (hnotA i₀ hi₀) (hnotA i₁ hi₁) h01).reachable]
      exact hm0
    have hm2 : (⟨splitIndepVert k i₂, hs_mem i₂ (hnotA i₂ hi₂)⟩ : Cset) ∈ c := by
      change H.connectedComponentMk _ = c
      rw [← SimpleGraph.ConnectedComponent.sound
        (hs_adj_H (hnotA i₀ hi₀) (hnotA i₂ hi₂) h02).reachable]
      exact hm0
    let p0 : c := ⟨⟨splitIndepVert k i₀, hs_mem i₀ (hnotA i₀ hi₀)⟩, hm0⟩
    let p1 : c := ⟨⟨splitIndepVert k i₁, hs_mem i₁ (hnotA i₁ hi₁)⟩, hm1⟩
    let p2 : c := ⟨⟨splitIndepVert k i₂, hs_mem i₂ (hnotA i₂ hi₂)⟩, hm2⟩
    have hc01 : col p0 ≠ col p1 := col.valid (hs_adj_H (hnotA i₀ hi₀) (hnotA i₁ hi₁) h01)
    have hc02 : col p0 ≠ col p2 := col.valid (hs_adj_H (hnotA i₀ hi₀) (hnotA i₂ hi₂) h02)
    have hc12 : col p1 ≠ col p2 := col.valid (hs_adj_H (hnotA i₁ hi₁) (hnotA i₂ hi₂) h12)
    rcases fin2_eq_zero_or_one (col p0) with h0 | h0 <;>
    rcases fin2_eq_zero_or_one (col p1) with h1 | h1 <;>
    rcases fin2_eq_zero_or_one (col p2) with h2 | h2 <;> simp_all
  exact ⟨hfac, isOrbitDefiningClique_of_isFacetDefining _ _ _ hKsub hKcl hfac⟩

/-- Distinct subsets `A₁ ≠ A₂ ⊆ Fin k` yield distinct nonempty facets of
`inducedPathPolytope (splitCounterexampleGraph k)`. -/
private theorem splitCounterexampleGraph_facet_nonempty_and_distinct (k : ℕ) (hk : 1 ≤ k) :
    (∀ A : Finset (Fin k),
      (inducedPathPolytope (splitCounterexampleGraph k) ∩
        {z | pathInequalityVec (splitCounterexampleGraph k) (splitUnivVert k)
          (splitCliqueOfFinset k A) ⬝ᵥ z = 0}).Nonempty) ∧
    (∀ A₁ A₂ : Finset (Fin k), A₁ ≠ A₂ →
      inducedPathPolytope (splitCounterexampleGraph k) ∩
        {z | pathInequalityVec (splitCounterexampleGraph k) (splitUnivVert k)
          (splitCliqueOfFinset k A₁) ⬝ᵥ z = 0} ≠
      inducedPathPolytope (splitCounterexampleGraph k) ∩
        {z | pathInequalityVec (splitCounterexampleGraph k) (splitUnivVert k)
          (splitCliqueOfFinset k A₂) ⬝ᵥ z = 0}) := by
  classical
  let G := splitCounterexampleGraph k
  let w := splitUnivVert k
  constructor
  · intro A
    let v₀ : Fin (2 * k + 1) := splitIndepVert k ⟨0, by omega⟩
    have hv₀ne : v₀ ≠ w := fun h ↦ by
      have := congrArg Fin.val h; dsimp [v₀, splitIndepVert, w, splitUnivVert] at this; omega
    refine ⟨extIncidence G {v₀}, ?_, ?_⟩
    · rw [inducedPathPolytope_eq]
      exact subset_convexHull ℝ _ (mem_inducedPathVectors_iff.mpr
        ⟨{v₀}, isInducedPath_singleton G v₀, rfl⟩)
    · rw [Set.mem_ofPred_eq,
        pathInequalityVec_dotProduct G w _ (splitCliqueOfFinset_subset_neighbor k A),
        pathInequalityLHS_eq]
      have hwnot : w ∉ ({v₀} : Finset (Fin (2 * k + 1))) := by simp [hv₀ne.symm]
      have h0 : ∀ u, edgeVal (extIncidence G {v₀}) w u = 0 := fun u ↦
        edgeVal_extIncidence_of_not fun h ↦ hwnot h.2.1
      simp [h0, extIncidence_inl_of_notMem G hwnot]
  · intro A₁ A₂ hne
    -- Extract an index `i` belonging to exactly one of `A₁, A₂`, and test `ξ^{{w, q_i}}`.
    have hex_sym : ∃ i : Fin k, (i ∈ A₁ ∧ i ∉ A₂) ∨ (i ∈ A₂ ∧ i ∉ A₁) := by
      by_contra hno
      push Not at hno
      exact hne (Finset.ext fun i ↦ ⟨(hno i).1, (hno i).2⟩)
    have htest : ∀ (B₁ B₂ : Finset (Fin k)) (i : Fin k), i ∈ B₁ → i ∉ B₂ →
        extIncidence G ({w, splitCliqueVert k i} : Finset (Fin (2 * k + 1))) ∈
          inducedPathPolytope G ∩
            {z | pathInequalityVec G w (splitCliqueOfFinset k B₁) ⬝ᵥ z = 0} ∧
        extIncidence G ({w, splitCliqueVert k i} : Finset (Fin (2 * k + 1))) ∉
          inducedPathPolytope G ∩
            {z | pathInequalityVec G w (splitCliqueOfFinset k B₂) ⬝ᵥ z = 0} := by
      intro B₁ B₂ i hi1 hi2
      let q := splitCliqueVert k i
      have hwq : G.Adj w q :=
        splitCliqueOfFinset_subset_neighbor k B₁ (Finset.mem_image_of_mem _ hi1)
      have hP : IsInducedPath G ({w, q} : Finset (Fin (2 * k + 1))) := isInducedPath_pair hwq
      have hmemP : extIncidence G ({w, q} : Finset (Fin (2 * k + 1))) ∈ inducedPathPolytope G := by
        rw [inducedPathPolytope_eq]
        exact subset_convexHull ℝ _ (mem_inducedPathVectors_iff.mpr ⟨{w, q}, hP, rfl⟩)
      have hedge_eval : ∀ u : Fin (2 * k + 1),
          edgeVal (extIncidence G ({w, q} : Finset (Fin (2 * k + 1)))) w u =
            if u = q then 1 else 0 := by
        intro u
        by_cases huq : u = q
        · subst huq; rw [ite_eq_left rfl]; exact edgeVal_extIncidence_of_mem hwq (by simp) (by simp)
        · rw [ite_eq_right huq]
          exact edgeVal_extIncidence_of_not fun ⟨hwu, _, hum⟩ ↦ by
            rcases Finset.mem_insert.mp hum with rfl | hu'
            · exact G.loopless.irrefl _ hwu
            · exact huq (Finset.mem_singleton.mp hu')
      have hq_in_B1 : q ∈ splitCliqueOfFinset k B₁ := Finset.mem_image_of_mem _ hi1
      have hq_not_C1 : q ∉ commonNeighborsFinset G
          (insert w (splitCliqueOfFinset k B₁ : Set (Fin (2 * k + 1)))) := fun h ↦
        (mem_commonNeighbors_iff.mp (mem_commonNeighborsFinset_iff.mp h)).1
          (Set.mem_insert_of_mem w hq_in_B1)
      have hq_not_B2 : q ∉ splitCliqueOfFinset k B₂ := by
        intro h
        obtain ⟨j, hj2, hjq⟩ := Finset.mem_image.mp h
        have hji : j = i := Fin.ext (by
          have := congrArg Fin.val hjq; dsimp [q, splitCliqueVert] at this; omega)
        exact hi2 (hji ▸ hj2)
      have hq_in_C2 : q ∈ commonNeighborsFinset G
          (insert w (splitCliqueOfFinset k B₂ : Set (Fin (2 * k + 1)))) :=
        mem_commonNeighborsFinset_iff.mpr
          ((mem_commonNeighbors_splitCliqueOfFinset k B₂ q).mpr ⟨i, hi2, Or.inl rfl⟩)
      refine ⟨⟨hmemP, ?_⟩, fun ⟨_, hdot2⟩ ↦ ?_⟩
      · rw [Set.mem_ofPred_eq,
          pathInequalityVec_dotProduct G w _ (splitCliqueOfFinset_subset_neighbor k B₁),
          pathInequalityLHS_eq]
        change (∑ u ∈ commonNeighborsFinset G
              (insert w (splitCliqueOfFinset k B₁ : Set (Fin (2 * k + 1)))),
            edgeVal (extIncidence G ({w, q} : Finset (Fin (2 * k + 1)))) w u) +
          2 * (∑ u ∈ splitCliqueOfFinset k B₁,
            edgeVal (extIncidence G ({w, q} : Finset (Fin (2 * k + 1)))) w u) -
          2 * extIncidence G ({w, q} : Finset (Fin (2 * k + 1))) (.inl w) = 0
        simp_rw [hedge_eval, Finset.sum_ite_eq']
        rw [extIncidence_inl_of_mem G (by simp)]
        simp [hq_not_C1, hq_in_B1]
      · rw [Set.mem_ofPred_eq,
          pathInequalityVec_dotProduct G w _ (splitCliqueOfFinset_subset_neighbor k B₂),
          pathInequalityLHS_eq] at hdot2
        change (∑ u ∈ commonNeighborsFinset G
              (insert w (splitCliqueOfFinset k B₂ : Set (Fin (2 * k + 1)))),
            edgeVal (extIncidence G ({w, q} : Finset (Fin (2 * k + 1)))) w u) +
          2 * (∑ u ∈ splitCliqueOfFinset k B₂,
            edgeVal (extIncidence G ({w, q} : Finset (Fin (2 * k + 1)))) w u) -
          2 * extIncidence G ({w, q} : Finset (Fin (2 * k + 1))) (.inl w) = 0 at hdot2
        simp_rw [hedge_eval, Finset.sum_ite_eq'] at hdot2
        rw [extIncidence_inl_of_mem G (by simp)] at hdot2
        simp only [hq_in_C2, ite_true, hq_not_B2, ite_false, mul_zero, add_zero] at hdot2
        linarith
    intro heq
    obtain ⟨i, ⟨h1, h2⟩ | ⟨h2, h1⟩⟩ := hex_sym
    · obtain ⟨hmem, hnot⟩ := htest A₁ A₂ i h1 h2
      exact hnot (heq ▸ hmem)
    · obtain ⟨hmem, hnot⟩ := htest A₂ A₁ i h2 h1
      exact hnot (heq.symm ▸ hmem)

/-- Cardinality lower bound for `{A : Finset (Fin k) | 3 ≤ (univ \ A).card}`:
at least `2 ^ k - 1 - k - k.choose 2`. -/
private theorem card_finset_compl_ge_three (k : ℕ) :
    2 ^ k ≤ (Finset.univ.filter fun A : Finset (Fin k) ↦ 3 ≤ (Finset.univ \ A).card).card +
      1 + k + k.choose 2 := by
  let S_ge := Finset.univ.filter fun A : Finset (Fin k) ↦ 3 ≤ (Finset.univ \ A).card
  let S_lt := Finset.univ.filter fun A : Finset (Fin k) ↦ ¬ 3 ≤ (Finset.univ \ A).card
  have hsum_all : S_ge.card + S_lt.card = 2 ^ k := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  -- Biject `S_lt` with subsets `B = univ \ A` of cardinality `≤ 2`.
  let T_le : Finset (Finset (Fin k)) := Finset.univ.filter fun B : Finset (Fin k) ↦ B.card ≤ 2
  have hS_lt_eq : S_lt.card = T_le.card := by
    refine Finset.card_bij (fun A _ ↦ Finset.univ \ A) ?_ ?_ ?_
    · intro A hA
      have h := (Finset.mem_filter.mp hA).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    · intro A₁ _ A₂ _ heq
      have h1 : Finset.univ \ (Finset.univ \ A₁) = A₁ := by
        ext x; simp
      have h2 : Finset.univ \ (Finset.univ \ A₂) = A₂ := by
        ext x; simp
      rw [← h1, ← h2, heq]
    · intro B hB
      refine ⟨Finset.univ \ B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hB2 := (Finset.mem_filter.mp hB).2
        have hdd : Finset.univ \ (Finset.univ \ B) = B := by ext x; simp
        rw [hdd]; omega
      · ext x; simp
  have hT_sub : T_le ⊆
      (Finset.powersetCard 0 (Finset.univ : Finset (Fin k))) ∪
      (Finset.powersetCard 1 (Finset.univ : Finset (Fin k))) ∪
      (Finset.powersetCard 2 (Finset.univ : Finset (Fin k))) := by
    intro B hB
    have hle := (Finset.mem_filter.mp hB).2
    have h012 : B.card = 0 ∨ B.card = 1 ∨ B.card = 2 := by omega
    rcases h012 with hc | hc | hc
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩)
  have hT_le : T_le.card ≤ 1 + k + k.choose 2 := by
    calc T_le.card
        ≤ ((Finset.powersetCard 0 (Finset.univ : Finset (Fin k))) ∪
            (Finset.powersetCard 1 (Finset.univ : Finset (Fin k))) ∪
            (Finset.powersetCard 2 (Finset.univ : Finset (Fin k)))).card :=
          Finset.card_le_card hT_sub
      _ ≤ ((Finset.powersetCard 0 (Finset.univ : Finset (Fin k))) ∪
            (Finset.powersetCard 1 (Finset.univ : Finset (Fin k)))).card +
            (Finset.powersetCard 2 (Finset.univ : Finset (Fin k))).card := Finset.card_union_le _ _
      _ ≤ (Finset.powersetCard 0 (Finset.univ : Finset (Fin k))).card +
            (Finset.powersetCard 1 (Finset.univ : Finset (Fin k))).card +
            (Finset.powersetCard 2 (Finset.univ : Finset (Fin k))).card := by
          have := Finset.card_union_le (Finset.powersetCard 0 (Finset.univ : Finset (Fin k)))
            (Finset.powersetCard 1 (Finset.univ : Finset (Fin k)))
          omega
      _ = 1 + k + k.choose 2 := by
          simp [Finset.card_powersetCard]
  change 2 ^ k ≤ S_ge.card + 1 + k + k.choose 2
  omega

/-- Elementary `ℕ` exponential-beats-polynomial lemma: for all `C d : ℕ`, there exists `k ≥ 3`
such that `C * (2k + 1)^d + 1 + k + k.choose 2 < 2^k`. -/
private theorem exists_exp_gt_poly_plus_quad (C d : ℕ) :
    ∃ k : ℕ, 3 ≤ k ∧ C * (2 * k + 1) ^ d + 1 + k + k.choose 2 < 2 ^ k := by
  have hchoose_le : ∀ n m : ℕ, n.choose m ≤ 2 ^ n := by
    intro n m
    by_cases h : m ≤ n
    · calc n.choose m ≤ ∑ i ∈ Finset.range (n + 1), n.choose i :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        _ = 2 ^ n := Nat.sum_range_choose n
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
  have hpow_le_desc : ∀ m n : ℕ, m ≤ n → (n - m) ^ m ≤ n.descFactorial m := by
    intro m
    induction m with
    | zero => intro _ _; simp
    | succ m ih =>
      intro n hmn
      rw [Nat.descFactorial_succ, pow_succ']
      have h1 : n - (m + 1) ≤ n - m := by omega
      have h2 : (n - (m + 1)) ^ m ≤ (n - m) ^ m := Nat.pow_le_pow_left h1 m
      exact Nat.mul_le_mul h1 (le_trans h2 (ih n (by omega)))
  let e : ℕ := max d 2
  let M : ℕ := e + 1
  let k : ℕ := max (3 * M + 3) (M + 1 + M.factorial * ((C + 1) * 3 ^ e))
  have hk3 : 3 ≤ k := by omega
  have hMk : M ≤ k := by omega
  have h2k_le : 2 * k + 1 ≤ 3 * (k - M) := by omega
  have hchoose_k2 : k.choose 2 ≤ k * k := by
    rw [Nat.choose_two_right]
    exact le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_left k (Nat.sub_le k 1))
  have hquad_le : 1 + k + k.choose 2 ≤ (2 * k + 1) ^ 2 := by
    have : (2 * k + 1) ^ 2 = 4 * (k * k) + 4 * k + 1 := by ring
    omega
  have hpow_d : (2 * k + 1) ^ d ≤ (2 * k + 1) ^ e :=
    Nat.pow_le_pow_right (by omega) (le_max_left d 2)
  have hpow_2 : (2 * k + 1) ^ 2 ≤ (2 * k + 1) ^ e :=
    Nat.pow_le_pow_right (by omega) (le_max_right d 2)
  have hlhs_le : C * (2 * k + 1) ^ d + 1 + k + k.choose 2 ≤ (C + 1) * (2 * k + 1) ^ e := by
    have h1 : C * (2 * k + 1) ^ d ≤ C * (2 * k + 1) ^ e := Nat.mul_le_mul_left C hpow_d
    have h2 : 1 + k + k.choose 2 ≤ (2 * k + 1) ^ e := le_trans hquad_le hpow_2
    have h3 : (C + 1) * (2 * k + 1) ^ e = C * (2 * k + 1) ^ e + (2 * k + 1) ^ e := by ring
    omega
  have hpow_3 : (2 * k + 1) ^ e ≤ 3 ^ e * (k - M) ^ e := by
    calc (2 * k + 1) ^ e ≤ (3 * (k - M)) ^ e := Nat.pow_le_pow_left h2k_le e
      _ = 3 ^ e * (k - M) ^ e := Nat.mul_pow 3 (k - M) e
  have hkm_pos : 0 < (k - M) ^ e := Nat.pow_pos (by omega)
  have hstrict : M.factorial * ((C + 1) * (2 * k + 1) ^ e) < M.factorial * 2 ^ k := by
    calc M.factorial * ((C + 1) * (2 * k + 1) ^ e)
        ≤ M.factorial * ((C + 1) * (3 ^ e * (k - M) ^ e)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow_3)
      _ = (M.factorial * ((C + 1) * 3 ^ e)) * (k - M) ^ e := by ring
      _ < (k - M) * (k - M) ^ e := Nat.mul_lt_mul_of_pos_right (by omega) hkm_pos
      _ = (k - M) ^ M := by rw [← pow_succ']
      _ ≤ k.descFactorial M := hpow_le_desc M k hMk
      _ = M.factorial * k.choose M := Nat.descFactorial_eq_factorial_mul_choose k M
      _ ≤ M.factorial * 2 ^ k := Nat.mul_le_mul_left _ (hchoose_le k M)
  have hlt : (C + 1) * (2 * k + 1) ^ e < 2 ^ k :=
    Nat.lt_of_mul_lt_mul_left hstrict
  exact ⟨k, hk3, lt_of_le_of_lt hlhs_le hlt⟩

/-- **Exponential facet and orbit-defining clique lower bound on `splitCounterexampleGraph k`**:
the `(2k + 1)`-vertex chordal graph `splitCounterexampleGraph k` has at least
`2^k - 1 - k - k.choose 2` distinct facet-defining (hence non-dominated and orbit-defining)
inequalities (6) at the single universal vertex `w = splitUnivVert k`. -/
theorem splitCounterexampleGraph_facet_count_ge (k : ℕ) :
    let G := splitCounterexampleGraph k
    ∃ (m : ℕ) (Kfam : Fin m → Finset (Fin (2 * k + 1))),
      2 ^ k ≤ m + 1 + k + k.choose 2 ∧
      (∀ j, (Kfam j : Set (Fin (2 * k + 1))) ⊆ G.neighborSet (splitUnivVert k) ∧
        G.IsClique (Kfam j : Set (Fin (2 * k + 1))) ∧
        IsOrbitDefiningClique G (splitUnivVert k) (Kfam j : Set (Fin (2 * k + 1))) ∧
        IsFacetDefining (inducedPathPolytope G)
          (pathInequalityVec G (splitUnivVert k) (Kfam j)) 0 ∧
        (inducedPathPolytope G ∩
          {z | pathInequalityVec G (splitUnivVert k) (Kfam j) ⬝ᵥ z = 0}).Nonempty) ∧
      Pairwise fun j₁ j₂ ↦
        inducedPathPolytope G ∩
            {z | pathInequalityVec G (splitUnivVert k) (Kfam j₁) ⬝ᵥ z = 0} ≠
          inducedPathPolytope G ∩
            {z | pathInequalityVec G (splitUnivVert k) (Kfam j₂) ⬝ᵥ z = 0} := by
  classical
  intro G
  let S_ge := Finset.univ.filter fun A : Finset (Fin k) ↦ 3 ≤ (Finset.univ \ A).card
  let eqv := Fintype.equivFin S_ge
  let Kfam : Fin S_ge.card → Finset (Fin (2 * k + 1)) :=
    fun j ↦ splitCliqueOfFinset k (eqv.symm (j.cast (Fintype.card_coe S_ge).symm)).1
  have hcnt := card_finset_compl_ge_three k
  refine ⟨S_ge.card, Kfam, hcnt, ?_, ?_⟩
  · intro j
    let A := (eqv.symm (j.cast (Fintype.card_coe S_ge).symm)).1
    have hA_card : 3 ≤ (Finset.univ \ A).card :=
      (Finset.mem_filter.mp (eqv.symm (j.cast (Fintype.card_coe S_ge).symm)).2).2
    have hk1 : 1 ≤ k := by
      have hle : (Finset.univ \ A).card ≤ k := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ \ A)
      omega
    obtain ⟨hfac, horb⟩ := splitCounterexampleGraph_isFacet_of_card_compl_ge_three k A hA_card
    have hne := (splitCounterexampleGraph_facet_nonempty_and_distinct k hk1).1 A
    exact ⟨splitCliqueOfFinset_subset_neighbor k A, splitCliqueOfFinset_isClique k A,
      horb, hfac, hne⟩
  · intro j₁ j₂ hjne
    have hA1_card : 3 ≤ (Finset.univ \ (eqv.symm (j₁.cast (Fintype.card_coe S_ge).symm)).1).card :=
      (Finset.mem_filter.mp (eqv.symm (j₁.cast (Fintype.card_coe S_ge).symm)).2).2
    have hk1 : 1 ≤ k := by
      have hle : (Finset.univ \ (eqv.symm (j₁.cast (Fintype.card_coe S_ge).symm)).1).card ≤ k := by
        simpa [Fintype.card_fin] using
          Finset.card_le_univ (Finset.univ \ (eqv.symm (j₁.cast (Fintype.card_coe S_ge).symm)).1)
      omega
    have hAne : (eqv.symm (j₁.cast (Fintype.card_coe S_ge).symm)).1 ≠
        (eqv.symm (j₂.cast (Fintype.card_coe S_ge).symm)).1 := fun h ↦ by
      have hs : eqv.symm (j₁.cast (Fintype.card_coe S_ge).symm) =
          eqv.symm (j₂.cast (Fintype.card_coe S_ge).symm) := Subtype.ext h
      have hc := eqv.symm.injective hs
      exact hjne (Fin.ext (by simpa using congrArg Fin.val hc))
    exact (splitCounterexampleGraph_facet_nonempty_and_distinct k hk1).2 _ _ hAne

/-- **Case-2 Refutation of Theorem 2.16 (`the:polyorbit`, `main.tex:885-887`, general polynomial
bound)**: for every polynomial `C * |V|^d`, there exists a finite chordal graph `G` on `Fin n`
whose number of pairwise distinct facet-defining (hence non-dominated and orbit-defining)
inequalities (6) strictly exceeds `C * n^d`. -/
theorem refute_polyorbit_polynomial_bound (C d : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (m : ℕ) (w : Fin n) (Kfam : Fin m → Finset (Fin n)),
      G.IsChordal ∧ C * n ^ d < m ∧
      ∀ [Fintype G.edgeSet],
        (∀ j, (Kfam j : Set (Fin n)) ⊆ G.neighborSet w ∧ G.IsClique (Kfam j : Set (Fin n)) ∧
          IsOrbitDefiningClique G w (Kfam j : Set (Fin n)) ∧
          IsFacetDefining (inducedPathPolytope G) (pathInequalityVec G w (Kfam j)) 0 ∧
          (inducedPathPolytope G ∩ {z | pathInequalityVec G w (Kfam j) ⬝ᵥ z = 0}).Nonempty) ∧
        Pairwise fun j₁ j₂ ↦
          inducedPathPolytope G ∩ {z | pathInequalityVec G w (Kfam j₁) ⬝ᵥ z = 0} ≠
            inducedPathPolytope G ∩ {z | pathInequalityVec G w (Kfam j₂) ⬝ᵥ z = 0} := by
  obtain ⟨k, _, hgt⟩ := exists_exp_gt_poly_plus_quad C d
  obtain ⟨m, Kfam, hcnt, hprop, hdist⟩ := splitCounterexampleGraph_facet_count_ge k
  refine ⟨2 * k + 1, splitCounterexampleGraph k, m, splitUnivVert k, Kfam,
    splitCounterexampleGraph_isChordal k, by omega, ?_⟩
  intro inst
  convert And.intro hprop hdist

/-- **Case-2 Refutation of Theorem 2.16 (`the:polyorbit`, `main.tex:885-887`, literal `O(|V|^2)`
bound)**: for every constant `C : ℕ`, there exists a finite chordal graph `G` on `Fin n` with
strictly more than `C * n^2` pairwise distinct facet-defining (and orbit-defining) inequalities
(6). -/
theorem refute_polyorbit_quadratic_bound (C : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (m : ℕ) (w : Fin n) (Kfam : Fin m → Finset (Fin n)),
      G.IsChordal ∧ C * n ^ 2 < m ∧
      ∀ [Fintype G.edgeSet],
        (∀ j, (Kfam j : Set (Fin n)) ⊆ G.neighborSet w ∧ G.IsClique (Kfam j : Set (Fin n)) ∧
          IsOrbitDefiningClique G w (Kfam j : Set (Fin n)) ∧
          IsFacetDefining (inducedPathPolytope G) (pathInequalityVec G w (Kfam j)) 0 ∧
          (inducedPathPolytope G ∩ {z | pathInequalityVec G w (Kfam j) ⬝ᵥ z = 0}).Nonempty) ∧
        Pairwise fun j₁ j₂ ↦
          inducedPathPolytope G ∩ {z | pathInequalityVec G w (Kfam j₁) ⬝ᵥ z = 0} ≠
            inducedPathPolytope G ∩ {z | pathInequalityVec G w (Kfam j₂) ⬝ᵥ z = 0} :=
  refute_polyorbit_polynomial_bound C 2

/-- **Case-2 Refutation of Corollary 2.17 in `(x, y)`-space (`cor:polyinducedpath`,
`main.tex:906-908`, polynomial bound)**: no polynomial-size linear inequality system in the
extended `(x, y)`-space `ExtVec G` describes `inducedPathPolytope G` across all chordal graphs. -/
theorem refute_pathPolytope_xy_space_polynomial_size (C d : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsChordal ∧
      ∀ [Fintype G.edgeSet] (μ τ : Type) [Fintype μ] [Finite τ]
        (A : Matrix μ (ExtIdx G) ℝ) (b : μ → ℝ)
        (E : Matrix τ (ExtIdx G) ℝ) (dvec : τ → ℝ),
        inducedPathPolytope G = {x | A *ᵥ x ≤ b ∧ E *ᵥ x = dvec} →
        C * n ^ d < Fintype.card μ := by
  obtain ⟨n, G, m, w, Kfam, hG, hgt, hall⟩ := refute_polyorbit_polynomial_bound C d
  refine ⟨n, G, hG, ?_⟩
  intro inst μ τ _ _ A b E dvec hP
  obtain ⟨hprop, hdist⟩ := @hall inst
  have hle := card_inequalities_ge_of_distinct_facets hP
    (a := fun j ↦ pathInequalityVec G w (Kfam j)) (α := fun _ ↦ 0)
    (fun j ↦ (hprop j).2.2.2.1) (fun j ↦ (hprop j).2.2.2.2) hdist
  omega

/-- **Case-2 Refutation of Corollary 2.17 in `(x, y)`-space (`cor:polyinducedpath`,
`main.tex:906-908`, literal `O(|V|^2)` bound)**. -/
theorem refute_pathPolytope_xy_space_quadratic_size (C : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsChordal ∧
      ∀ [Fintype G.edgeSet] (μ τ : Type) [Fintype μ] [Finite τ]
        (A : Matrix μ (ExtIdx G) ℝ) (b : μ → ℝ)
        (E : Matrix τ (ExtIdx G) ℝ) (dvec : τ → ℝ),
        inducedPathPolytope G = {x | A *ᵥ x ≤ b ∧ E *ᵥ x = dvec} →
        C * n ^ 2 < Fintype.card μ :=
  refute_pathPolytope_xy_space_polynomial_size C 2

/-- **Standing-hypothesis non-vacuity witness (`k = 3`)**: `splitCounterexampleGraph 3` is a
non-trivial 7-vertex chordal graph with a facet-defining orbit-defining clique (`K = ∅`). -/
theorem splitCounterexampleGraph_three_witness :
    (splitCounterexampleGraph 3).IsChordal ∧
    IsOrbitDefiningClique (splitCounterexampleGraph 3) (splitUnivVert 3)
      (splitCliqueOfFinset 3 ∅ : Set (Fin 7)) ∧
    IsFacetDefining (inducedPathPolytope (splitCounterexampleGraph 3))
      (pathInequalityVec (splitCounterexampleGraph 3) (splitUnivVert 3)
        (splitCliqueOfFinset 3 ∅)) 0 := by
  have hcard : 3 ≤ (Finset.univ \ (∅ : Finset (Fin 3))).card := by decide
  obtain ⟨hfac, horb⟩ := splitCounterexampleGraph_isFacet_of_card_compl_ge_three 3 ∅ hcard
  exact ⟨splitCounterexampleGraph_isChordal 3, horb, hfac⟩

/-! ### Figure 6 Concrete Example (`fig:orbitnotfacet`, `main.tex:915-951`) -/

/-- The 7-vertex chordal graph of Figure 6 (`fig:orbitnotfacet`, `main.tex:918-951`), with
vertices `0, 1, 2` (paper's `1, 2, 3`), `3, 4` (paper's `4, 5`), and `5, 6` (paper's `6, 7`):
`{0, 1, 2}` is a triangle complete to both edges `{3, 4}` and `{5, 6}`, with no edges between
`{3, 4}` and `{5, 6}`. -/
def figure6Graph : SimpleGraph (Fin 7) where
  Adj a b := a ≠ b ∧
    (a.val < 3 ∨ b.val < 3 ∨
      (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨
      (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

instance instDecidableRelFigure6Graph : DecidableRel figure6Graph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a ≠ b ∧
    (a.val < 3 ∨ b.val < 3 ∨
      (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨
      (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5))))

/-- `figure6Graph` is chordal (explicit PEO `(3, 4, 5, 6, 0, 1, 2)`). -/
theorem figure6Graph_isChordal : figure6Graph.IsChordal := by
  rw [SimpleGraph.isChordal_iff_exists_isPerfectElimination]
  let σ : Fin (Fintype.card (Fin 7)) ≃ Fin 7 :=
    { toFun := ![3, 4, 5, 6, 0, 1, 2]
      invFun := ![4, 5, 6, 0, 1, 2, 3]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  refine ⟨σ, SimpleGraph.isPerfectElimination_iff.mpr fun i j k hij hik hjk hadj1 hadj2 ↦ ?_⟩
  have hne : σ j ≠ σ k := fun h ↦ hjk (σ.injective h)
  have hsmall : ∀ t : Fin 7, 4 ≤ t.val → (σ t).val < 3 := by
    have hdec : ∀ t : Fin 7, 4 ≤ t.val → ((![3, 4, 5, 6, 0, 1, 2] : Fin 7 → Fin 7) t).val < 3 := by
      decide
    exact hdec
  by_cases hj : 4 ≤ j.val
  · exact ⟨hne, Or.inl (hsmall j hj)⟩
  · by_cases hk : 4 ≤ k.val
    · exact ⟨hne, Or.inr (Or.inl (hsmall k hk))⟩
    · -- Both `j < 4` and `k < 4`, impossible since `i < j, k < 4` and `{3,4,5,6}` is `2 K_2`.
      exfalso
      have hi : i.val < 4 := by omega
      have hj' : j.val < 4 := by omega
      have hk' : k.val < 4 := by omega
      have hge3 : ∀ t : Fin 7, t.val < 4 → (σ t).val = t.val + 3 := by
        have hdec : ∀ t : Fin 7, t.val < 4 →
            ((![3, 4, 5, 6, 0, 1, 2] : Fin 7 → Fin 7) t).val = t.val + 3 := by
          decide
        exact hdec
      have h1 := hge3 i hi
      have h2 := hge3 j hj'
      have h3 := hge3 k hk'
      rcases hadj1.2 with ha | ha | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      rcases hadj2.2 with hc | hc | ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ <;>
        omega

/-- **Figure 6 concrete witness** (`fig:orbitnotfacet`, `main.tex:915-951`):
in the 7-vertex chordal graph `figure6Graph`, for `w = 0` and clique `K = {1, 2}`, `K` defines an
orbit of `0`, yet `C({0, 1, 2}) = {3, 4, 5, 6}` induces a bipartite 4-cycle `K_{2, 2}` in the
complement, so inequality (6) for `(0, {1, 2})` is NOT facet-defining. -/
theorem figure6_orbitDefining_not_facet :
    figure6Graph.IsChordal ∧
    IsOrbitDefiningClique figure6Graph 0 (({1, 2} : Finset (Fin 7)) : Set (Fin 7)) ∧
    ¬ IsFacetDefining (inducedPathPolytope figure6Graph)
        (pathInequalityVec figure6Graph 0 ({1, 2} : Finset (Fin 7))) 0 := by
  classical
  have hKsub : (({1, 2} : Finset (Fin 7)) : Set (Fin 7)) ⊆ figure6Graph.neighborSet 0 := by
    intro x hx; fin_cases x <;> simp_all [figure6Graph]
  have hKcl : figure6Graph.IsClique (({1, 2} : Finset (Fin 7)) : Set (Fin 7)) := by
    intro a ha b hb hab; fin_cases a <;> fin_cases b <;> simp_all [figure6Graph]
  have hC_iff : ∀ x : Fin 7,
      x ∈ commonNeighbors figure6Graph (insert 0 (({1, 2} : Finset (Fin 7)) : Set (Fin 7))) ↔
        x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by
    intro x
    rw [mem_commonNeighbors_iff]
    fin_cases x <;> simp [figure6Graph]
  have horb : IsOrbitDefiningClique figure6Graph 0 (({1, 2} : Finset (Fin 7)) : Set (Fin 7)) := by
    refine isOrbitDefiningClique_iff.mpr ⟨hKsub, hKcl, fun K' hK'sub hK'cl hssub hcov ↦ ?_⟩
    obtain ⟨u, huK', huNotK⟩ := Set.exists_of_ssubset hssub
    have hu0 : u ≠ 0 := fun h ↦ by
      have := hK'sub huK'; rw [h] at this; exact figure6Graph.loopless.irrefl 0 this
    have hu3456 : u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by
      fin_cases u <;> simp_all
    -- Adding `3` or `4` drops `5` from `K' ∪ C(insert 0 K')`; adding `5` or `6` drops `3`.
    rcases hu3456 with rfl | rfl | rfl | rfl
    · have h5in := hcov (Set.mem_union_right _ ((hC_iff 5).mpr (by decide)))
      rcases h5in with (h | h5K') | h5C'
      · exact absurd h (by decide)
      · exact absurd (hK'cl huK' h5K' (by decide)) (by simp [figure6Graph])
      · exact absurd ((mem_commonNeighbors_iff.mp h5C').2 3 (Set.mem_insert_of_mem 0 huK'))
          (by simp [figure6Graph])
    · have h5in := hcov (Set.mem_union_right _ ((hC_iff 5).mpr (by decide)))
      rcases h5in with (h | h5K') | h5C'
      · exact absurd h (by decide)
      · exact absurd (hK'cl huK' h5K' (by decide)) (by simp [figure6Graph])
      · exact absurd ((mem_commonNeighbors_iff.mp h5C').2 4 (Set.mem_insert_of_mem 0 huK'))
          (by simp [figure6Graph])
    · have h3in := hcov (Set.mem_union_right _ ((hC_iff 3).mpr (by decide)))
      rcases h3in with (h | h3K') | h3C'
      · exact absurd h (by decide)
      · exact absurd (hK'cl huK' h3K' (by decide)) (by simp [figure6Graph])
      · exact absurd ((mem_commonNeighbors_iff.mp h3C').2 5 (Set.mem_insert_of_mem 0 huK'))
          (by simp [figure6Graph])
    · have h3in := hcov (Set.mem_union_right _ ((hC_iff 3).mpr (by decide)))
      rcases h3in with (h | h3K') | h3C'
      · exact absurd h (by decide)
      · exact absurd (hK'cl huK' h3K' (by decide)) (by simp [figure6Graph])
      · exact absurd ((mem_commonNeighbors_iff.mp h3C').2 6 (Set.mem_insert_of_mem 0 huK'))
          (by simp [figure6Graph])
  have hnot_fac : ¬ IsFacetDefining (inducedPathPolytope figure6Graph)
      (pathInequalityVec figure6Graph 0 ({1, 2} : Finset (Fin 7))) 0 := by
    rw [pathInequality_isFacet_iff_inducedPathPolytope _ _ _ hKsub hKcl]
    push Not
    let Cset := commonNeighbors figure6Graph (insert 0 (({1, 2} : Finset (Fin 7)) : Set (Fin 7)))
    let H : SimpleGraph Cset := figure6Graphᶜ.induce Cset
    have h3C : (3 : Fin 7) ∈ Cset := (hC_iff 3).mpr (by decide)
    refine ⟨H.connectedComponentMk ⟨3, h3C⟩, ⟨SimpleGraph.Coloring.mk
      (fun x ↦ if x.1.1 = 3 ∨ x.1.1 = 4 then (0 : Fin 2) else 1) ?_⟩⟩
    intro a b hab
    have ha := (hC_iff a.1.1).mp a.1.2
    have hb := (hC_iff b.1.1).mp b.1.2
    have hnot_adj : ¬ figure6Graph.Adj a.1.1 b.1.1 := hab.2
    have hne : a.1.1 ≠ b.1.1 := hab.1
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
      simp_all [figure6Graph]
  exact ⟨figure6Graph_isChordal, horb, hnot_fac⟩

end Papers.arxiv_2512_08554
