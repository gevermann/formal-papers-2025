module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Čertík, Andreas Emil Feldmann,
   Jaroslav Nešetřil, Paweł Rzążewski, "On Computational Aspects of Ordered Matching Problems",
   arXiv:2511.23093, https://arxiv.org/abs/2511.23093. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2511_23093.Defs
public import Papers.arxiv_2511_23093.PermutationPatternDefs
public import Papers.arxiv_2511_23093.SubgraphNPC
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Papers.arxiv_2511_23093.PermutationPattern

/-!
# NP-Completeness of Ordered Matching Homomorphism Problems

Formalizes Section 4 of Čertík, Feldmann, Nešetřil, and Rzążewski,
*On Computational Aspects of Ordered Matching Problems* (`arXiv:2511.23093`).

## Main definitions

* `homPermVtx`, `homMatching`, `permPatternToMatchingHom`: Section 4 reduction
  (`thm:MatchingsHomNPC`) from `PermutationPatternMatching` to `MatchingHom`.

## Main results

* `matchingHom_npComplete`: Theorem 2 (`thm:MatchingsHomNPC`, `main.tex:280-283`).
* `orderedGraphHom_npComplete`: Corollary of Theorem 2 (`main.tex:324-326`).
-/

public section

namespace Papers.arxiv_2511_23093

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Section 4: Theorem 2 (`thm:MatchingsHomNPC`) and Corollary 2 -/

/-- Position of original permutation vertex `k < 2 * m` inside the `6 * m`-vertex ordered
matching `homMatching π` (`main.tex:289-292`). -/
@[expose]
def homPermVtx (m k : ℕ) : ℕ :=
  if k < m then 3 * k else 3 * k + 2

/-- The `6 * m`-vertex, `3 * m`-edge ordered matching constructed from a permutation `π` of length
`m` in the proof of Theorem 2 (`thm:MatchingsHomNPC`, `main.tex:289-292`). -/
@[expose]
def homMatching (π : List ℕ) : OrderedGraph :=
  let m := π.length
  let permEdges := (List.range m).map fun i =>
    (homPermVtx m i, homPermVtx m (m + π.getD i 0))
  let leftAux := (List.range m).map fun k => (3 * k + 1, 3 * k + 2)
  let midAux := [(3 * m, 3 * m + 1)]
  let rightAux := (List.range (m - 1)).map fun k => (3 * (m + k) + 3, 3 * (m + k) + 4)
  ⟨6 * m, permEdges ++ leftAux ++ midAux ++ rightAux⟩

/-- Fixed 2-edge non-collapsible ordered matching (`0 — 1, 2 — 3`), which admits no ordered
homomorphism to `sepMatchingOneEdge` (`K₂`). -/
@[expose]
def disjointMatchingTwoEdges : OrderedGraph := ⟨4, [(0, 1), (2, 3)]⟩

/-- Section 4 reduction (`thm:MatchingsHomNPC`) from `PermutationPatternMatching` to
`MatchingHom`. -/
@[expose]
def permPatternToMatchingHom (x : PermPatternInstance) : OrderedGraph × OrderedGraph :=
  if !(isPermListBool x.pattern && isPermListBool x.text) then
    (disjointMatchingTwoEdges, sepMatchingOneEdge)
  else if x.pattern.isEmpty then
    (sepMatchingOneEdge, sepMatchingOneEdge)
  else if x.text.isEmpty then
    (disjointMatchingTwoEdges, sepMatchingOneEdge)
  else
    (homMatching x.pattern, homMatching x.text)

private theorem isOrderedMatching_disjointMatchingTwoEdges :
    IsOrderedMatching disjointMatchingTwoEdges.toSimpleGraph := by
  intro v
  fin_cases v
  · refine ⟨⟨1, by decide⟩,
      by dsimp only; rw [OrderedGraph.toSimpleGraph_adj]; decide, fun y hy => ?_⟩
    dsimp only at hy; rw [OrderedGraph.toSimpleGraph_adj] at hy
    fin_cases y <;> simp_all [disjointMatchingTwoEdges]
  · refine ⟨⟨0, by decide⟩,
      by dsimp only; rw [OrderedGraph.toSimpleGraph_adj]; decide, fun y hy => ?_⟩
    dsimp only at hy; rw [OrderedGraph.toSimpleGraph_adj] at hy
    fin_cases y <;> simp_all [disjointMatchingTwoEdges]
  · refine ⟨⟨3, by decide⟩,
      by dsimp only; rw [OrderedGraph.toSimpleGraph_adj]; decide, fun y hy => ?_⟩
    dsimp only at hy; rw [OrderedGraph.toSimpleGraph_adj] at hy
    fin_cases y <;> simp_all [disjointMatchingTwoEdges]
  · refine ⟨⟨2, by decide⟩,
      by dsimp only; rw [OrderedGraph.toSimpleGraph_adj]; decide, fun y hy => ?_⟩
    dsimp only at hy; rw [OrderedGraph.toSimpleGraph_adj] at hy
    fin_cases y <;> simp_all [disjointMatchingTwoEdges]

private theorem not_hasOrderedHom_disjoint_one :
    ¬HasOrderedHom disjointMatchingTwoEdges.toSimpleGraph sepMatchingOneEdge.toSimpleGraph := by
  rintro ⟨f⟩
  have h01 : sepMatchingOneEdge.toSimpleGraph.Adj (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) :=
    f.map_rel' (show disjointMatchingTwoEdges.toSimpleGraph.Adj ⟨0, by decide⟩ ⟨1, by decide⟩
      from by simp [OrderedGraph.toSimpleGraph_adj, disjointMatchingTwoEdges])
  have h23 : sepMatchingOneEdge.toSimpleGraph.Adj (f ⟨2, by decide⟩) (f ⟨3, by decide⟩) :=
    f.map_rel' (show disjointMatchingTwoEdges.toSimpleGraph.Adj ⟨2, by decide⟩ ⟨3, by decide⟩
      from by simp [OrderedGraph.toSimpleGraph_adj, disjointMatchingTwoEdges])
  have h0_lt_1 : f ⟨0, by decide⟩ < f ⟨1, by decide⟩ :=
    lt_of_le_of_ne (f.monotone' (by decide)) (fun heq => by
      rw [heq] at h01; exact sepMatchingOneEdge.toSimpleGraph.loopless.irrefl _ h01)
  have h1_le_2 : f ⟨1, by decide⟩ ≤ f ⟨2, by decide⟩ := f.monotone' (by decide)
  have h2_lt_3 : f ⟨2, by decide⟩ < f ⟨3, by decide⟩ :=
    lt_of_le_of_ne (f.monotone' (by decide)) (fun heq => by
      rw [heq] at h23; exact sepMatchingOneEdge.toSimpleGraph.loopless.irrefl _ h23)
  have h3_val : (f ⟨3, by decide⟩).val < 2 :=
    (f ⟨3, by decide⟩).isLt.trans_eq sepMatchingOneEdge_numVertices
  omega

private theorem homMatching_adj_iff {π : List ℕ} (hπ : IsPermList π)
    (u v : Fin (homMatching π).numVertices) :
    (homMatching π).toSimpleGraph.Adj u v ↔
      let m := π.length
      (∃ i : Fin m,
        (u.val = homPermVtx m i.val ∧ v.val = homPermVtx m (m + π[i])) ∨
        (v.val = homPermVtx m i.val ∧ u.val = homPermVtx m (m + π[i]))) ∨
      (∃ k < m, (u.val = 3 * k + 1 ∧ v.val = 3 * k + 2) ∨
        (v.val = 3 * k + 1 ∧ u.val = 3 * k + 2)) ∨
      ((u.val = 3 * m ∧ v.val = 3 * m + 1) ∨ (v.val = 3 * m ∧ u.val = 3 * m + 1)) ∨
      (∃ k < m - 1,
        (u.val = 3 * (m + k) + 3 ∧ v.val = 3 * (m + k) + 4) ∨
        (v.val = 3 * (m + k) + 3 ∧ u.val = 3 * (m + k) + 4)) := by
  have hlt : ∀ i : Fin π.length, π[i] < π.length := fun i =>
    List.mem_range.mp (hπ.subset (List.getElem_mem i.isLt))
  rw [OrderedGraph.toSimpleGraph_adj]
  simp only [homMatching, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_, h⟩
    rcases h with (((⟨i, hi, hu, hv⟩ | ⟨k, hk, hu, hv⟩) | ⟨hu, hv⟩) | ⟨k, hk, hu, hv⟩) |
        (((⟨i, hi, hv, hu⟩ | ⟨k, hk, hv, hu⟩) | ⟨hv, hu⟩) | ⟨k, hk, hv, hu⟩)
    · left; exact ⟨⟨i, hi⟩, Or.inl ⟨hu.symm, by rw [← hv, List.getD_eq_getElem _ _ hi]; rfl⟩⟩
    · right; left; exact ⟨k, hk, Or.inl ⟨hu.symm, hv.symm⟩⟩
    · right; right; left; exact Or.inl ⟨hu, hv⟩
    · right; right; right; exact ⟨k, hk, Or.inl ⟨hu.symm, hv.symm⟩⟩
    · left; exact ⟨⟨i, hi⟩, Or.inr ⟨hv.symm, by rw [← hu, List.getD_eq_getElem _ _ hi]; rfl⟩⟩
    · right; left; exact ⟨k, hk, Or.inr ⟨hv.symm, hu.symm⟩⟩
    · right; right; left; exact Or.inr ⟨hv, hu⟩
    · right; right; right; exact ⟨k, hk, Or.inr ⟨hv.symm, hu.symm⟩⟩
  · rintro (⟨i, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ | ⟨k, hk, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ |
      (⟨hu, hv⟩ | ⟨hv, hu⟩) | ⟨k, hk, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩)
    · have hi := hlt i
      refine ⟨by intro h; have := congrArg Fin.val h; simp [homPermVtx] at hu hv; omega,
        Or.inl (Or.inl (Or.inl (Or.inl ⟨i.val, i.isLt, hu.symm,
          by rw [hv, List.getD_eq_getElem _ _ i.isLt]; rfl⟩)))⟩
    · have hi := hlt i
      refine ⟨by intro h; have := congrArg Fin.val h; simp [homPermVtx] at hu hv; omega,
        Or.inr (Or.inl (Or.inl (Or.inl ⟨i.val, i.isLt, hv.symm,
          by rw [hu, List.getD_eq_getElem _ _ i.isLt]; rfl⟩)))⟩
    · exact ⟨by intro h; have := congrArg Fin.val h; omega,
        Or.inl (Or.inl (Or.inl (Or.inr ⟨k, hk, hu.symm, hv.symm⟩)))⟩
    · exact ⟨by intro h; have := congrArg Fin.val h; omega,
        Or.inr (Or.inl (Or.inl (Or.inr ⟨k, hk, hv.symm, hu.symm⟩)))⟩
    · exact ⟨by intro h; have := congrArg Fin.val h; omega,
        Or.inl (Or.inl (Or.inr ⟨hu, hv⟩))⟩
    · exact ⟨by intro h; have := congrArg Fin.val h; omega,
        Or.inr (Or.inl (Or.inr ⟨hv, hu⟩))⟩
    · exact ⟨by intro h; have := congrArg Fin.val h; omega,
        Or.inl (Or.inr ⟨k, hk, hu.symm, hv.symm⟩)⟩
    · exact ⟨by intro h; have := congrArg Fin.val h; omega,
        Or.inr (Or.inr ⟨k, hk, hv.symm, hu.symm⟩)⟩

private theorem isOrderedMatching_homMatching {π : List ℕ} (hπ : IsPermList π) (hne : π ≠ []) :
    IsOrderedMatching (homMatching π).toSimpleGraph := by
  set m := π.length
  have hm : 0 < m := List.length_pos_iff.mpr hne
  have hlt : ∀ i : Fin m, π[i.val] < m := fun i =>
    List.mem_range.mp (hπ.subset (List.getElem_mem i.isLt))
  have hnd : π.Nodup := hπ.nodup_iff.mpr List.nodup_range
  intro u
  have hu_lt : u.val < 6 * m := u.isLt
  -- Partition `0 .. 6*m - 1` into the 5 residue classes.
  by_cases h1 : u.val < 3 * m
  · by_cases hmod0 : u.val % 3 = 0
    · let i : Fin m := ⟨u.val / 3, by omega⟩
      let w : Fin (homMatching π).numVertices :=
        ⟨homPermVtx m (m + π[i]), by have := hlt i; simp [homMatching, homPermVtx]; omega⟩
      refine ⟨w, (homMatching_adj_iff hπ u w).mpr
        (Or.inl ⟨i, Or.inl ⟨by
          dsimp only [homPermVtx, i]
          simp only [show u.val / 3 < π.length by omega, ↓reduceIte]; omega, rfl⟩⟩),
        fun y hy => ?_⟩
      rcases (homMatching_adj_iff hπ u y).mp hy with
        ⟨j, ⟨hu, hy'⟩ | ⟨_, hu⟩⟩ | ⟨k, hk, ⟨hu, _⟩ | ⟨_, hu⟩⟩ | (⟨hu, _⟩ | ⟨_, hu⟩) |
        ⟨k, hk, ⟨hu, _⟩ | ⟨_, hu⟩⟩ <;>
        (try (dsimp only [homPermVtx] at hu; split_ifs at hu)) <;> try omega
      exact Fin.ext (by
        have hji : j = i := Fin.ext (by dsimp [i]; omega)
        subst hji; exact hy')
    · by_cases hmod1 : u.val % 3 = 1
      · let k := u.val / 3
        let w : Fin (homMatching π).numVertices := ⟨3 * k + 2, by simp [homMatching]; omega⟩
        refine ⟨w, (homMatching_adj_iff hπ u w).mpr
          (Or.inr (Or.inl ⟨k, by omega, Or.inl ⟨by omega, rfl⟩⟩)), fun y hy => ?_⟩
        rcases (homMatching_adj_iff hπ u y).mp hy with
          ⟨j, ⟨hu, _⟩ | ⟨_, hu⟩⟩ | ⟨k', _, ⟨hu, hy'⟩ | ⟨_, hu⟩⟩ | (⟨hu, _⟩ | ⟨_, hu⟩) |
          ⟨k', _, ⟨hu, _⟩ | ⟨_, hu⟩⟩ <;>
          (try (dsimp only [homPermVtx] at hu; split_ifs at hu)) <;> try omega
        exact Fin.ext (by dsimp only [w]; omega)
      · let k := u.val / 3
        let w : Fin (homMatching π).numVertices := ⟨3 * k + 1, by simp [homMatching]; omega⟩
        refine ⟨w, (homMatching_adj_iff hπ u w).mpr
          (Or.inr (Or.inl ⟨k, by omega, Or.inr ⟨rfl, by omega⟩⟩)), fun y hy => ?_⟩
        rcases (homMatching_adj_iff hπ u y).mp hy with
          ⟨j, ⟨hu, _⟩ | ⟨_, hu⟩⟩ | ⟨k', _, ⟨hu, _⟩ | ⟨hy', hu⟩⟩ | (⟨hu, _⟩ | ⟨_, hu⟩) |
          ⟨k', _, ⟨hu, _⟩ | ⟨_, hu⟩⟩ <;>
          (try (dsimp only [homPermVtx] at hu; split_ifs at hu)) <;> try omega
        exact Fin.ext (by dsimp only [w]; omega)
  · by_cases h2 : u.val = 3 * m
    · let w : Fin (homMatching π).numVertices := ⟨3 * m + 1, by simp [homMatching]; omega⟩
      refine ⟨w, (homMatching_adj_iff hπ u w).mpr
        (Or.inr (Or.inr (Or.inl (Or.inl ⟨h2, rfl⟩)))), fun y hy => ?_⟩
      rcases (homMatching_adj_iff hπ u y).mp hy with
        ⟨j, ⟨hu, _⟩ | ⟨_, hu⟩⟩ | ⟨k', _, ⟨hu, _⟩ | ⟨_, hu⟩⟩ | (⟨hu, hy'⟩ | ⟨_, hu⟩) |
        ⟨k', _, ⟨hu, _⟩ | ⟨_, hu⟩⟩ <;>
        (try (dsimp only [homPermVtx] at hu; split_ifs at hu)) <;> try omega
      exact Fin.ext hy'
    · by_cases h3 : u.val = 3 * m + 1
      · let w : Fin (homMatching π).numVertices := ⟨3 * m, by simp [homMatching]; omega⟩
        refine ⟨w, (homMatching_adj_iff hπ u w).mpr
          (Or.inr (Or.inr (Or.inl (Or.inr ⟨rfl, h3⟩)))), fun y hy => ?_⟩
        rcases (homMatching_adj_iff hπ u y).mp hy with
          ⟨j, ⟨hu, _⟩ | ⟨_, hu⟩⟩ | ⟨k', _, ⟨hu, _⟩ | ⟨_, hu⟩⟩ | (⟨hu, _⟩ | ⟨hy', hu⟩) |
          ⟨k', _, ⟨hu, _⟩ | ⟨_, hu⟩⟩ <;>
          (try (dsimp only [homPermVtx] at hu; split_ifs at hu)) <;> try omega
        exact Fin.ext hy'
      · -- `3*m + 2 ≤ u.val < 6*m`: write `u.val - (3*m + 2)` mod 3!
        by_cases hmod2 : u.val % 3 = 2
        · have hval : (u.val - (3 * m + 2)) / 3 < m := by omega
          have hmem : (u.val - (3 * m + 2)) / 3 ∈ π := hπ.symm.subset (List.mem_range.mpr hval)
          obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hmem
          let w : Fin (homMatching π).numVertices := ⟨3 * i, by simp [homMatching]; omega⟩
          refine ⟨w, (homMatching_adj_iff hπ u w).mpr
            (Or.inl ⟨⟨i, hi⟩, Or.inr ⟨by dsimp only [w, homPermVtx]; simp only [hi, ↓reduceIte],
              by
                have hnot : ¬(π.length + π[i] < π.length) := by omega
                dsimp only [homPermVtx]; simp only [Fin.getElem_fin, hnot, ↓reduceIte]
                omega⟩⟩), fun y hy => ?_⟩
          rcases (homMatching_adj_iff hπ u y).mp hy with
            ⟨j, ⟨hu, _⟩ | ⟨hy', hu⟩⟩ | ⟨k', hk', ⟨hu, _⟩ | ⟨_, hu⟩⟩ | (⟨hu, _⟩ | ⟨_, hu⟩) |
            ⟨k', hk', ⟨hu, _⟩ | ⟨_, hu⟩⟩ <;>
            (try (dsimp only [homPermVtx] at hu; split_ifs at hu)) <;> try omega
          have hji : j.val = i := hnd.getElem_inj_iff.mp (by
            simp only [Fin.getElem_fin] at hu; omega)
          exact Fin.ext (by
            dsimp only [w]; rw [hy', hji]; dsimp only [homPermVtx]; simp only [hi, ↓reduceIte])
        · by_cases hmod0 : u.val % 3 = 0
          · let k := (u.val - (3 * m + 3)) / 3
            have hk : k < m - 1 := by omega
            let w : Fin (homMatching π).numVertices :=
              ⟨3 * (m + k) + 4, by simp [homMatching]; omega⟩
            refine ⟨w, (homMatching_adj_iff hπ u w).mpr
              (Or.inr (Or.inr (Or.inr ⟨k, hk, Or.inl ⟨by omega, rfl⟩⟩))), fun y hy => ?_⟩
            rcases (homMatching_adj_iff hπ u y).mp hy with
              ⟨j, ⟨hu, _⟩ | ⟨_, hu⟩⟩ | ⟨k', _, ⟨hu, _⟩ | ⟨_, hu⟩⟩ | (⟨hu, _⟩ | ⟨_, hu⟩) |
              ⟨k', _, ⟨hu, hy'⟩ | ⟨_, hu⟩⟩ <;>
              (try (dsimp only [homPermVtx] at hu; split_ifs at hu)) <;> try omega
            exact Fin.ext (by dsimp only [w]; omega)
          · let k := (u.val - (3 * m + 3)) / 3
            have hk : k < m - 1 := by omega
            let w : Fin (homMatching π).numVertices :=
              ⟨3 * (m + k) + 3, by simp [homMatching]; omega⟩
            refine ⟨w, (homMatching_adj_iff hπ u w).mpr
              (Or.inr (Or.inr (Or.inr ⟨k, hk, Or.inr ⟨rfl, by omega⟩⟩))), fun y hy => ?_⟩
            rcases (homMatching_adj_iff hπ u y).mp hy with
              ⟨j, ⟨hu, _⟩ | ⟨_, hu⟩⟩ | ⟨k', _, ⟨hu, _⟩ | ⟨_, hu⟩⟩ | (⟨hu, _⟩ | ⟨_, hu⟩) |
              ⟨k', _, ⟨hu, _⟩ | ⟨hy', hu⟩⟩ <;>
              (try (dsimp only [homPermVtx] at hu; split_ifs at hu)) <;> try omega
            exact Fin.ext (by dsimp only [w]; omega)

private theorem hasOrderedHom_homMatching_mpr {π τ : List ℕ}
    (hπ : IsPermList π) (hτ : IsPermList τ) (hπne : π ≠ []) (hτne : τ ≠ []) :
    PermContains π τ →
      HasOrderedHom (homMatching π).toSimpleGraph (homMatching τ).toSimpleGraph := by
  set n := π.length
  set m := τ.length
  have hn : 0 < n := List.length_pos_iff.mpr hπne
  have hm : 0 < m := List.length_pos_iff.mpr hτne
  have hπ_lt : ∀ i : Fin n, π[i.val] < n := fun i =>
    List.mem_range.mp (hπ.subset (List.getElem_mem i.isLt))
  have hτ_lt : ∀ i : Fin m, τ[i.val] < m := fun i =>
    List.mem_range.mp (hτ.subset (List.getElem_mem i.isLt))
  rintro ⟨g, hg_mono, hg_ord⟩
  have hπ_nd : π.Nodup := hπ.nodup_iff.mpr List.nodup_range
  have hinv : ∀ k : ℕ, k < n → ∃ i : Fin n, π[i] = k := fun k hk =>
    let ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (hπ.symm.subset (List.mem_range.mpr hk))
    ⟨⟨i, hi⟩, heq⟩
  classical
  let inv : Fin n → Fin n := fun k => (hinv k.val k.isLt).choose
  have hinv_spec : ∀ k : Fin n, π[inv k] = k.val := fun k => (hinv k.val k.isLt).choose_spec
  let fFun : Fin (homMatching π).numVertices → Fin (homMatching τ).numVertices := fun u =>
    if h1 : u.val < 3 * n then
      let k := u.val / 3
      have hk : k < n := by omega
      if u.val % 3 = 0 then
        ⟨3 * (g ⟨k, hk⟩).val, by have := (g ⟨k, hk⟩).isLt; simp [homMatching]; omega⟩
      else if u.val % 3 = 1 then
        ⟨3 * (g ⟨k, hk⟩).val + 1, by have := (g ⟨k, hk⟩).isLt; simp [homMatching]; omega⟩
      else
        ⟨3 * (g ⟨k, hk⟩).val + 2, by have := (g ⟨k, hk⟩).isLt; simp [homMatching]; omega⟩
    else if u.val = 3 * n then
      ⟨3 * m, by simp [homMatching]; omega⟩
    else if u.val = 3 * n + 1 then
      ⟨3 * m + 1, by simp [homMatching]; omega⟩
    else
      let r := u.val - (3 * n + 2)
      let k := r / 3
      have hk : k < n := by have hu_lt := u.isLt; simp [homMatching] at hu_lt; omega
      let idx := g (inv ⟨k, hk⟩)
      have hPi : τ[idx.val] < m := hτ_lt idx
      have hPi_aux : r % 3 ≠ 0 → τ[idx.val] + 1 < m := fun hmod => by
        have hk1 : k + 1 < n := by have hu_lt := u.isLt; simp [homMatching] at hu_lt; omega
        have hord' : τ[idx.val] < τ[(g (inv ⟨k + 1, hk1⟩)).val] :=
          (hg_ord _ _).mp (by rw [hinv_spec, hinv_spec]; simp)
        have hlt2 := hτ_lt (g (inv ⟨k + 1, hk1⟩))
        omega
      if hmod0 : r % 3 = 0 then
        ⟨3 * (m + τ[idx.val]) + 2, by simp [homMatching]; omega⟩
      else if r % 3 = 1 then
        ⟨3 * (m + τ[idx.val]) + 3, by have := hPi_aux hmod0; simp [homMatching]; omega⟩
      else
        ⟨3 * (m + τ[idx.val]) + 4, by have := hPi_aux hmod0; simp [homMatching]; omega⟩
  have hleft_val : ∀ (x : Fin (homMatching π).numVertices) (hx : x.val < 3 * n),
      (fFun x).val = 3 * (g ⟨x.val / 3, by omega⟩).val + x.val % 3 := by
    intro x hx
    simp only [fFun, hx, ↓reduceDIte]
    rcases (by omega : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2) with hm | hm | hm
    · simp only [hm, ↓reduceIte]; omega
    · simp only [hm, show ¬(1 = 0) by decide, ↓reduceIte]
    · simp only [hm, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte]
  have hmid0_val : ∀ x : Fin (homMatching π).numVertices,
      x.val = 3 * n → (fFun x).val = 3 * m := by
    intro x hx
    have hx1 : ¬(x.val < 3 * n) := by omega
    simp only [fFun, hx1, ↓reduceDIte]
    simp only [hx, ↓reduceIte]
  have hmid1_val : ∀ x : Fin (homMatching π).numVertices,
      x.val = 3 * n + 1 → (fFun x).val = 3 * m + 1 := by
    intro x hx
    have hx1 : ¬(x.val < 3 * n) := by omega
    have hx2 : 3 * n + 1 ≠ 3 * n := by omega
    simp only [fFun, hx1, ↓reduceDIte]
    simp only [hx, hx2, ↓reduceIte]
  have hright_val : ∀ (x : Fin (homMatching π).numVertices),
      ¬(x.val < 3 * n) → x.val ≠ 3 * n → x.val ≠ 3 * n + 1 →
      ∃ hx : (x.val - (3 * n + 2)) / 3 < n,
        (fFun x).val = 3 * (m + τ[(g (inv ⟨(x.val - (3 * n + 2)) / 3, hx⟩)).val]) + 2 +
          (x.val - (3 * n + 2)) % 3 := by
    intro x hx1 hx2 hx3
    have hx_lt : (x.val - (3 * n + 2)) / 3 < n := by
      have h := x.isLt; simp [homMatching] at h; omega
    refine ⟨hx_lt, ?_⟩
    simp only [fFun, hx1, hx2, hx3, ↓reduceDIte, ↓reduceIte]
    rcases (by omega : (x.val - (3 * n + 2)) % 3 = 0 ∨ (x.val - (3 * n + 2)) % 3 = 1 ∨
      (x.val - (3 * n + 2)) % 3 = 2) with hm | hm | hm
    · simp only [hm, ↓reduceDIte]
    · simp only [hm, show ¬(1 = 0) by decide, ↓reduceDIte, ↓reduceIte]
    · simp only [hm, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceDIte, ↓reduceIte]
  have hf_mono : Monotone fFun := by
    intro u v huv
    simp only [Fin.le_iff_val_le_val] at huv ⊢
    have hg_val : ∀ a b : Fin n, a.val < b.val → (g a).val < (g b).val := fun a b h => hg_mono h
    have hr_val : ∀ a b : Fin n, a.val < b.val → τ[(g (inv a)).val] < τ[(g (inv b)).val] := by
      intro a b hab
      have hlt : π[inv a] < π[inv b] := by rw [hinv_spec, hinv_spec]; exact hab
      exact (hg_ord _ _).mp hlt
    by_cases hu1 : u.val < 3 * n <;> by_cases hv1 : v.val < 3 * n
    · rw [hleft_val u hu1, hleft_val v hv1]
      rcases lt_or_eq_of_le (Nat.div_le_div_right (c := 3) huv) with hdiv | hdiv
      · have := hg_val ⟨u.val / 3, by omega⟩ ⟨v.val / 3, by omega⟩ hdiv; omega
      · have hge : (g ⟨u.val / 3, by omega⟩).val = (g ⟨v.val / 3, by omega⟩).val :=
          congrArg (fun k => (g k).val) (Fin.ext hdiv)
        omega
    · rw [hleft_val u hu1]
      have hgu := (g ⟨u.val / 3, by omega⟩).isLt
      by_cases hv2 : v.val = 3 * n
      · rw [hmid0_val v hv2]; omega
      · by_cases hv3 : v.val = 3 * n + 1
        · rw [hmid1_val v hv3]; omega
        · obtain ⟨_, hv_eq⟩ := hright_val v hv1 hv2 hv3; rw [hv_eq]; omega
    · omega
    · by_cases hu2 : u.val = 3 * n <;> by_cases hv2 : v.val = 3 * n
      · rw [hmid0_val u hu2, hmid0_val v hv2]
      · rw [hmid0_val u hu2]
        by_cases hv3 : v.val = 3 * n + 1
        · rw [hmid1_val v hv3]; omega
        · obtain ⟨_, hv_eq⟩ := hright_val v hv1 hv2 hv3; rw [hv_eq]; omega
      · omega
      · by_cases hu3 : u.val = 3 * n + 1 <;> by_cases hv3 : v.val = 3 * n + 1
        · rw [hmid1_val u hu3, hmid1_val v hv3]
        · obtain ⟨_, hv_eq⟩ := hright_val v hv1 hv2 hv3; rw [hmid1_val u hu3, hv_eq]; omega
        · omega
        · obtain ⟨hu_lt, hu_eq⟩ := hright_val u hu1 hu2 hu3
          obtain ⟨hv_lt, hv_eq⟩ := hright_val v hv1 hv2 hv3
          rw [hu_eq, hv_eq]
          have hsub : u.val - (3 * n + 2) ≤ v.val - (3 * n + 2) := by omega
          rcases lt_or_eq_of_le (Nat.div_le_div_right (c := 3) hsub) with hdiv | hdiv
          · have := hr_val ⟨(u.val - (3 * n + 2)) / 3, hu_lt⟩
              ⟨(v.val - (3 * n + 2)) / 3, hv_lt⟩ hdiv
            omega
          · have heq : τ[(g (inv ⟨(u.val - (3 * n + 2)) / 3, hu_lt⟩)).val] =
                τ[(g (inv ⟨(v.val - (3 * n + 2)) / 3, hv_lt⟩)).val] :=
              congrArg (fun k => τ[(g (inv k)).val]) (Fin.ext hdiv)
            omega
  refine ⟨⟨fFun, fun {u v} huv => ?_, hf_mono⟩⟩
  have hsym : ∀ a b : Fin (homMatching π).numVertices,
      (∃ i : Fin n, a.val = homPermVtx n i.val ∧ b.val = homPermVtx n (n + π[i])) ∨
      (∃ k < n, a.val = 3 * k + 1 ∧ b.val = 3 * k + 2) ∨
      (a.val = 3 * n ∧ b.val = 3 * n + 1) ∨
      (∃ k < n - 1, a.val = 3 * (n + k) + 3 ∧ b.val = 3 * (n + k) + 4) →
      (homMatching τ).toSimpleGraph.Adj (fFun a) (fFun b) := by
    intro a b h
    rcases h with ⟨i, ha, hb⟩ | ⟨k, hk, ha, hb⟩ | ⟨ha, hb⟩ | ⟨k, hk, ha, hb⟩
    · refine (homMatching_adj_iff hτ (fFun a) (fFun b)).mpr (Or.inl ⟨g i, Or.inl ⟨?_, ?_⟩⟩)
      · simp only [homPermVtx, i.isLt, ↓reduceIte] at ha
        rw [hleft_val a (by omega)]
        simp only [homPermVtx, (g i).isLt, ↓reduceIte]
        have hdiv : a.val / 3 = i.val := by omega
        have hmod : a.val % 3 = 0 := by omega
        rw [hmod, Nat.add_zero]
        exact congrArg (fun x : Fin n => 3 * (g x).val) (Fin.ext hdiv)
      · have hnot_n : ¬(n + π[i] < n) := by omega
        simp only [homPermVtx, hnot_n, ↓reduceIte] at hb
        obtain ⟨hb_lt, hb_eq⟩ := hright_val b (by omega) (by omega) (by omega)
        rw [hb_eq]
        simp only [homPermVtx, show ¬(τ.length + τ[g i] < τ.length) by omega, ↓reduceIte]
        have hdiv : (b.val - (3 * n + 2)) / 3 = π[i] := by omega
        have hmod : (b.val - (3 * n + 2)) % 3 = 0 := by omega
        rw [hmod, Nat.add_zero]
        have hinv_eq : inv ⟨(b.val - (3 * n + 2)) / 3, hb_lt⟩ = i := by
          apply Fin.ext
          exact hπ_nd.getElem_inj_iff.mp ((hinv_spec _).trans hdiv)
        exact congrArg (fun x : Fin n => 3 * (m + τ[(g x).val]) + 2) hinv_eq
    · refine (homMatching_adj_iff hτ (fFun a) (fFun b)).mpr
        (Or.inr (Or.inl ⟨(g ⟨k, hk⟩).val, (g ⟨k, hk⟩).isLt, Or.inl ⟨?_, ?_⟩⟩))
      · rw [hleft_val a (by omega)]
        have hdiv : a.val / 3 = k := by omega
        have hmod : a.val % 3 = 1 := by omega
        rw [hmod]
        exact congrArg (fun x : Fin n => 3 * (g x).val + 1) (Fin.ext hdiv)
      · rw [hleft_val b (by omega)]
        have hdiv : b.val / 3 = k := by omega
        have hmod : b.val % 3 = 2 := by omega
        rw [hmod]
        exact congrArg (fun x : Fin n => 3 * (g x).val + 2) (Fin.ext hdiv)
    · refine (homMatching_adj_iff hτ (fFun a) (fFun b)).mpr
        (Or.inr (Or.inr (Or.inl (Or.inl ⟨hmid0_val a ha, hmid1_val b hb⟩))))
    · have hτ_k : τ[(g (inv ⟨k, by omega⟩)).val] < m - 1 := by
        have hlt1 := hτ_lt (g (inv ⟨k, by omega⟩))
        have hlt2 := hτ_lt (g (inv ⟨k + 1, by omega⟩))
        have hord' : τ[(g (inv ⟨k, by omega⟩)).val] < τ[(g (inv ⟨k + 1, by omega⟩)).val] :=
          (hg_ord _ _).mp (by rw [hinv_spec, hinv_spec]; simp)
        omega
      refine (homMatching_adj_iff hτ (fFun a) (fFun b)).mpr
        (Or.inr (Or.inr (Or.inr ⟨τ[(g (inv ⟨k, by omega⟩)).val], hτ_k, Or.inl ⟨?_, ?_⟩⟩)))
      · obtain ⟨ha_lt, ha_eq⟩ := hright_val a (by omega) (by omega) (by omega)
        rw [ha_eq]
        have hdiv : (a.val - (3 * n + 2)) / 3 = k := by omega
        have hmod : (a.val - (3 * n + 2)) % 3 = 1 := by omega
        rw [hmod]
        exact congrArg (fun x : Fin n => 3 * (m + τ[(g (inv x)).val]) + 3) (Fin.ext hdiv)
      · obtain ⟨hb_lt, hb_eq⟩ := hright_val b (by omega) (by omega) (by omega)
        rw [hb_eq]
        have hdiv : (b.val - (3 * n + 2)) / 3 = k := by omega
        have hmod : (b.val - (3 * n + 2)) % 3 = 2 := by omega
        rw [hmod]
        exact congrArg (fun x : Fin n => 3 * (m + τ[(g (inv x)).val]) + 4) (Fin.ext hdiv)
  rcases (homMatching_adj_iff hπ u v).mp huv with
    ⟨i, h | h⟩ | ⟨k, hk, h | h⟩ | (h | h) | ⟨k, hk, h | h⟩
  · exact hsym u v (Or.inl ⟨i, h⟩)
  · exact (hsym v u (Or.inl ⟨i, h⟩)).symm
  · exact hsym u v (Or.inr (Or.inl ⟨k, hk, h⟩))
  · exact (hsym v u (Or.inr (Or.inl ⟨k, hk, h⟩))).symm
  · exact hsym u v (Or.inr (Or.inr (Or.inl h)))
  · exact (hsym v u (Or.inr (Or.inr (Or.inl h)))).symm
  · exact hsym u v (Or.inr (Or.inr (Or.inr ⟨k, hk, h⟩)))
  · exact (hsym v u (Or.inr (Or.inr (Or.inr ⟨k, hk, h⟩)))).symm

private theorem hasOrderedHom_homMatching_iff {π τ : List ℕ}
    (hπ : IsPermList π) (hτ : IsPermList τ) (hπne : π ≠ []) (hτne : τ ≠ []) :
    HasOrderedHom (homMatching π).toSimpleGraph (homMatching τ).toSimpleGraph ↔
      PermContains π τ := by
  refine ⟨?_, hasOrderedHom_homMatching_mpr hπ hτ hπne hτne⟩
  set n := π.length
  set m := τ.length
  have hn : 0 < n := List.length_pos_iff.mpr hπne
  have hm : 0 < m := List.length_pos_iff.mpr hτne
  have hπ_lt : ∀ i : Fin n, π[i.val] < n := fun i =>
    List.mem_range.mp (hπ.subset (List.getElem_mem i.isLt))
  have hτ_lt : ∀ i : Fin m, τ[i.val] < m := fun i =>
    List.mem_range.mp (hτ.subset (List.getElem_mem i.isLt))
  rintro ⟨f⟩
  -- Every permutation edge of `homMatching π` spans the two middle aux edges, hence cannot map
  -- to a consecutive aux edge of `homMatching τ`; so it maps to a permutation edge!
  have hf_perm : ∀ i : Fin n,
      ∃ j : Fin m,
        (f ⟨homPermVtx n i.val, by simp [homMatching, homPermVtx, i.isLt]; omega⟩).val =
          homPermVtx m j.val ∧
        (f ⟨homPermVtx n (n + π[i]), by
          have := hπ_lt i; simp [homMatching, homPermVtx]; omega⟩).val =
          homPermVtx m (m + τ[j]) := by
    intro i
    let u : Fin (homMatching π).numVertices :=
      ⟨homPermVtx n i.val, by simp [homMatching, homPermVtx, i.isLt]; omega⟩
    let v : Fin (homMatching π).numVertices :=
      ⟨homPermVtx n (n + π[i]), by have := hπ_lt i; simp [homMatching, homPermVtx]; omega⟩
    let a : Fin (homMatching π).numVertices := ⟨3 * n - 2, by simp [homMatching]; omega⟩
    let b : Fin (homMatching π).numVertices := ⟨3 * n - 1, by simp [homMatching]; omega⟩
    have ha_adj : (homMatching π).toSimpleGraph.Adj a b :=
      (homMatching_adj_iff hπ a b).mpr
        (Or.inr (Or.inl ⟨n - 1, by omega, Or.inl ⟨by dsimp [a]; omega, by dsimp [b]; omega⟩⟩))
    have hfa_lt_fb : (f a).val < (f b).val :=
      lt_of_le_of_ne (f.monotone' (by simp [Fin.le_iff_val_le_val, a, b]; omega))
        (fun heq => by
          have h' : (homMatching τ).toSimpleGraph.Adj (f a) (f b) := f.map_rel' ha_adj
          rw [Fin.ext heq] at h'
          exact (homMatching τ).toSimpleGraph.loopless.irrefl _ h')
    have hfu_le_fa : (f u).val ≤ (f a).val :=
      f.monotone' (by simp [Fin.le_iff_val_le_val, u, a, homPermVtx, i.isLt]; omega)
    have hfb_le_fv : (f b).val ≤ (f v).val :=
      f.monotone' (by simp [Fin.le_iff_val_le_val, b, v, homPermVtx]; omega)
    -- Combining `f u ≤ f a < f b ≤ f c < f d ≤ f v` gives `f v - f u ≥ 2`, excluding
    -- consecutive auxiliary edges.
    let c : Fin (homMatching π).numVertices := ⟨3 * n, by simp [homMatching]; omega⟩
    let d : Fin (homMatching π).numVertices := ⟨3 * n + 1, by simp [homMatching]; omega⟩
    have hc_adj : (homMatching π).toSimpleGraph.Adj c d :=
      (homMatching_adj_iff hπ c d).mpr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))))
    have hfc_lt_fd : (f c).val < (f d).val :=
      lt_of_le_of_ne (f.monotone' (by simp [Fin.le_iff_val_le_val, c, d]))
        (fun heq => by
          have h' : (homMatching τ).toSimpleGraph.Adj (f c) (f d) := f.map_rel' hc_adj
          rw [Fin.ext heq] at h'
          exact (homMatching τ).toSimpleGraph.loopless.irrefl _ h')
    have hfb_le_fc : (f b).val ≤ (f c).val :=
      f.monotone' (by simp [Fin.le_iff_val_le_val, b, c])
    have hfd_le_fv : (f d).val ≤ (f v).val :=
      f.monotone' (by simp [Fin.le_iff_val_le_val, d, v, homPermVtx]; omega)
    have hgap : (f u).val + 2 ≤ (f v).val := by omega
    have huv : (homMatching π).toSimpleGraph.Adj u v :=
      (homMatching_adj_iff hπ u v).mpr (Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩)
    rcases (homMatching_adj_iff hτ (f u) (f v)).mp (f.map_rel' huv) with
      ⟨j, ⟨h1, h2⟩ | ⟨h2, h1⟩⟩ | ⟨k, _, ⟨h1, h2⟩ | ⟨h2, h1⟩⟩ | (⟨h1, h2⟩ | ⟨h2, h1⟩) |
      ⟨k, _, ⟨h1, h2⟩ | ⟨h2, h1⟩⟩
    · exact ⟨j, h1, h2⟩
    · exfalso; simp [homPermVtx] at h1 h2; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  -- Strict monotonicity on left perm vertices (separated by `(3*i₁ + 1, 3*i₁ + 2)`):
  have hf_strict_left : ∀ i₁ i₂ : Fin n, i₁ < i₂ →
      (f ⟨homPermVtx n i₁.val, by simp [homMatching, homPermVtx, i₁.isLt]; omega⟩).val <
      (f ⟨homPermVtx n i₂.val, by simp [homMatching, homPermVtx, i₂.isLt]; omega⟩).val := by
    intro i₁ i₂ hlt
    let a : Fin (homMatching π).numVertices := ⟨3 * i₁.val + 1, by simp [homMatching]; omega⟩
    let b : Fin (homMatching π).numVertices := ⟨3 * i₁.val + 2, by simp [homMatching]; omega⟩
    have hab : (homMatching π).toSimpleGraph.Adj a b :=
      (homMatching_adj_iff hπ a b).mpr (Or.inr (Or.inl ⟨i₁.val, i₁.isLt, Or.inl ⟨rfl, rfl⟩⟩))
    have hfa_lt_fb : (f a).val < (f b).val :=
      lt_of_le_of_ne (f.monotone' (by simp [Fin.le_iff_val_le_val, a, b]))
        (fun heq => by
          have h' : (homMatching τ).toSimpleGraph.Adj (f a) (f b) := f.map_rel' hab
          rw [Fin.ext heq] at h'
          exact (homMatching τ).toSimpleGraph.loopless.irrefl _ h')
    have h1 : (f ⟨homPermVtx n i₁.val,
        by simp [homMatching, homPermVtx, i₁.isLt]; omega⟩).val ≤ (f a).val :=
      f.monotone' (by simp [Fin.le_iff_val_le_val, a, homPermVtx, i₁.isLt])
    have h2 : (f b).val ≤ (f ⟨homPermVtx n i₂.val,
        by simp [homMatching, homPermVtx, i₂.isLt]; omega⟩).val :=
      f.monotone' (by
        have : i₁.val < i₂.val := hlt
        simp [Fin.le_iff_val_le_val, b, homPermVtx, i₂.isLt]; omega)
    omega
  -- Strict monotonicity on right perm vertices (separated by `(3*(n+k₁) + 3, 3*(n+k₁) + 4)`):
  have hf_strict_right : ∀ k₁ k₂ : Fin n, k₁ < k₂ →
      (f ⟨homPermVtx n (n + k₁.val), by simp [homMatching, homPermVtx]; omega⟩).val <
      (f ⟨homPermVtx n (n + k₂.val), by simp [homMatching, homPermVtx]; omega⟩).val := by
    intro k₁ k₂ hlt
    let a : Fin (homMatching π).numVertices :=
      ⟨3 * (n + k₁.val) + 3, by simp [homMatching]; omega⟩
    let b : Fin (homMatching π).numVertices :=
      ⟨3 * (n + k₁.val) + 4, by simp [homMatching]; omega⟩
    have hab : (homMatching π).toSimpleGraph.Adj a b :=
      (homMatching_adj_iff hπ a b).mpr
        (Or.inr (Or.inr (Or.inr ⟨k₁.val, by have : k₁.val < k₂.val := hlt; omega,
          Or.inl ⟨rfl, rfl⟩⟩)))
    have hfa_lt_fb : (f a).val < (f b).val :=
      lt_of_le_of_ne (f.monotone' (by simp [Fin.le_iff_val_le_val, a, b]))
        (fun heq => by
          have h' : (homMatching τ).toSimpleGraph.Adj (f a) (f b) := f.map_rel' hab
          rw [Fin.ext heq] at h'
          exact (homMatching τ).toSimpleGraph.loopless.irrefl _ h')
    have h1 : (f ⟨homPermVtx n (n + k₁.val),
        by simp [homMatching, homPermVtx]; omega⟩).val ≤ (f a).val :=
      f.monotone' (by simp [Fin.le_iff_val_le_val, a, homPermVtx])
    have h2 : (f b).val ≤ (f ⟨homPermVtx n (n + k₂.val),
        by simp [homMatching, homPermVtx]; omega⟩).val :=
      f.monotone' (by
        have : k₁.val < k₂.val := hlt
        simp [Fin.le_iff_val_le_val, b, homPermVtx]; omega)
    omega
  classical
  let g : Fin n → Fin m := fun i => (hf_perm i).choose
  have hg_left : ∀ i : Fin n,
      (f ⟨homPermVtx n i.val, by simp [homMatching, homPermVtx, i.isLt]; omega⟩).val =
        3 * (g i).val := fun i => by
    have hspec : (f ⟨homPermVtx n i.val,
        by simp [homMatching, homPermVtx, i.isLt]; omega⟩).val = homPermVtx m (g i).val :=
      (hf_perm i).choose_spec.1
    simpa [homPermVtx, (g i).isLt] using hspec
  have hg_right : ∀ i : Fin n,
      (f ⟨homPermVtx n (n + π[i]), by
        have := hπ_lt i; simp [homMatching, homPermVtx]; omega⟩).val =
        3 * (m + τ[g i]) + 2 := fun i => by
    have hspec : (f ⟨homPermVtx n (n + π[i]), by
        have := hπ_lt i; simp [homMatching, homPermVtx]; omega⟩).val =
        homPermVtx m (m + τ[g i]) := (hf_perm i).choose_spec.2
    simpa [homPermVtx] using hspec
  refine ⟨g, fun i₁ i₂ hlt => ?_, fun i₁ i₂ => ?_⟩
  · have h := hf_strict_left i₁ i₂ hlt
    rw [hg_left i₁, hg_left i₂] at h
    simp only [Fin.lt_def]; omega
  · constructor
    · intro hlt
      have h := hf_strict_right ⟨π[i₁], hπ_lt i₁⟩ ⟨π[i₂], hπ_lt i₂⟩ hlt
      rw [hg_right i₁, hg_right i₂] at h; omega
    · intro hlt
      by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
      · have h1 : i₁ = i₂ := Fin.ext
          ((hπ.nodup_iff.mpr List.nodup_range).getElem_inj_iff.mp heq.symm)
        rw [h1] at hlt; exact lt_irrefl _ hlt
      · have h := hf_strict_right ⟨π[i₂], hπ_lt i₂⟩ ⟨π[i₁], hπ_lt i₁⟩ hgt
        rw [hg_right i₂, hg_right i₁] at h; omega

/-- Correctness of the Section 4 reduction `permPatternToMatchingHom`. -/
theorem mem_matchingHom_permPatternToMatchingHom_iff (x : PermPatternInstance) :
    permPatternToMatchingHom x ∈ MatchingHom ↔ x ∈ PermutationPatternMatching := by
  unfold permPatternToMatchingHom
  by_cases hvalid : (isPermListBool x.pattern && isPermListBool x.text) = true
  · simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have ⟨hp, ht⟩ : IsPermList x.pattern ∧ IsPermList x.text := by
      simpa [isPermListBool_eq_true_iff] using hvalid
    by_cases hp0 : x.pattern.isEmpty = true
    · simp only [hp0, ↓reduceIte]
      have hnil : x.pattern = [] := List.isEmpty_iff.mp hp0
      have hlen0 : x.pattern.length = 0 := by simp [hnil]
      refine ⟨fun _ => ⟨hp, ht, ⟨fun i => (hlen0 ▸ i).elim0, fun a => (hlen0 ▸ a).elim0,
        fun a => (hlen0 ▸ a).elim0⟩⟩,
        fun _ => ⟨isOrderedMatching_sepMatchingOneEdge, isOrderedMatching_sepMatchingOneEdge,
          ⟨OrderedHom.id _⟩⟩⟩
    · simp only [hp0]
      have hpne : x.pattern ≠ [] := fun h => hp0 (by simp [h])
      by_cases ht0 : x.text.isEmpty = true
      · simp only [ht0, ↓reduceIte]
        have htnil : x.text = [] := List.isEmpty_iff.mp ht0
        refine ⟨fun h => absurd h.2.2 not_hasOrderedHom_disjoint_one,
          fun ⟨_, _, f, hf, _⟩ => ?_⟩
        have hcard := Fintype.card_le_of_injective f hf.injective
        have hpos : 0 < x.pattern.length := List.length_pos_iff.mpr hpne
        simp only [Fintype.card_fin] at hcard
        rw [htnil, List.length_nil] at hcard; omega
      · simp only [ht0]
        have htne : x.text ≠ [] := fun h => ht0 (by simp [h])
        rw [mem_matchingHom_iff, mem_permutationPatternMatching_iff]
        exact ⟨fun h => ⟨hp, ht, (hasOrderedHom_homMatching_iff hp ht hpne htne).mp h.2.2⟩,
          fun h => ⟨isOrderedMatching_homMatching hp hpne, isOrderedMatching_homMatching ht htne,
            (hasOrderedHom_homMatching_iff hp ht hpne htne).mpr h.2.2⟩⟩
  · have hvf : (isPermListBool x.pattern && isPermListBool x.text) = false :=
      Bool.eq_false_iff.mpr hvalid
    simp only [hvf, Bool.not_false, ↓reduceIte]
    have hnot : ¬(IsPermList x.pattern ∧ IsPermList x.text) := by
      simpa [isPermListBool_eq_true_iff] using hvalid
    exact ⟨fun h => absurd h.2.2 not_hasOrderedHom_disjoint_one,
      fun h => absurd ⟨h.1, h.2.1⟩ hnot⟩

@[fun_prop]
private theorem computableInPolyTime_homMatching :
    ComputableInPolyTime homMatching (encList encNat) encOrderedGraph := by
  unfold homMatching homPermVtx
  have hnum : ComputableInPolyTime (fun π : List ℕ => 6 * π.length) (encList encNat) encUnary :=
    unary_mul' (const 6) (length_list encNat)
  have hperm : ComputableInPolyTime
      (fun π : List ℕ => (List.range π.length).map fun i =>
        (if i < π.length then 3 * i else 3 * i + 2,
         if π.length + π.getD i 0 < π.length then 3 * (π.length + π.getD i 0)
         else 3 * (π.length + π.getD i 0) + 2))
      (encList encNat) (encList (encPair encNat encNat)) := by
    have hmap : ComputableInPolyTime
        (fun q : List ℕ × ℕ =>
          (if q.2 < q.1.length then 3 * q.2 else 3 * q.2 + 2,
           if q.1.length + q.1.getD q.2 0 < q.1.length then 3 * (q.1.length + q.1.getD q.2 0)
           else 3 * (q.1.length + q.1.getD q.2 0) + 2))
        (encPair (encList encNat) encUnary) (encPair encNat encNat) := by
      have h1 : ComputableInPolyTime
          (fun q : List ℕ × ℕ => if q.2 < q.1.length then 3 * q.2 else 3 * q.2 + 2)
          (encPair (encList encNat) encUnary) encNat :=
        ((unary_lt' (snd _ _) ((length_list encNat).comp (fst _ _))).ite
          (unary_to_binary.comp (unary_mul' (const 3) (snd _ _)))
          (unary_to_binary.comp (unary_add' (unary_mul' (const 3) (snd _ _)) (const 2)))).of_enc_eq
          fun _ => by simp
      have hsum : ComputableInPolyTime
          (fun q : List ℕ × ℕ => q.1.length + q.1.getD q.2 0)
          (encPair (encList encNat) encUnary) encNat :=
        binary_add' (unary_to_binary.comp ((length_list encNat).comp (fst _ _)))
          (by fun_prop)
      have h2 : ComputableInPolyTime
          (fun q : List ℕ × ℕ =>
            if q.1.length + q.1.getD q.2 0 < q.1.length then 3 * (q.1.length + q.1.getD q.2 0)
            else 3 * (q.1.length + q.1.getD q.2 0) + 2)
          (encPair (encList encNat) encUnary) encNat :=
        ((binary_lt' hsum
          (unary_to_binary.comp ((length_list encNat).comp (fst _ _)))).ite
            (binary_mul' (const 3) hsum)
            (binary_add' (binary_mul' (const 3) hsum) (const 2))).of_enc_eq fun _ => by simp
      exact h1.prod h2
    exact mapWithInput (range.comp (length_list encNat)) hmap
  have hleft : ComputableInPolyTime
      (fun π : List ℕ => (List.range π.length).map fun k => (3 * k + 1, 3 * k + 2))
      (encList encNat) (encList (encPair encNat encNat)) :=
    mapWithInput (range.comp (length_list encNat))
      ((unary_to_binary.comp (by fun_prop)).prod (unary_to_binary.comp (by fun_prop)))
  have hmid : ComputableInPolyTime
      (fun π : List ℕ => [(3 * π.length, 3 * π.length + 1)])
      (encList encNat) (encList (encPair encNat encNat)) :=
    ((unary_to_binary.comp (by fun_prop)).prod (unary_to_binary.comp (by fun_prop))).cons'
      (const [])
  have hright : ComputableInPolyTime
      (fun π : List ℕ =>
        (List.range (π.length - 1)).map fun k => (3 * (π.length + k) + 3, 3 * (π.length + k) + 4))
      (encList encNat) (encList (encPair encNat encNat)) :=
    mapWithInput (range.comp (unary_sub' (length_list encNat) (const 1)))
      ((unary_to_binary.comp (by fun_prop)).prod (unary_to_binary.comp (by fun_prop)))
  exact encOrderedGraph_mk_polyTime hnum
    (((hperm.listAppend' hleft).listAppend' hmid).listAppend' hright)

/-- `permPatternToMatchingHom` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_permPatternToMatchingHom :
    ComputableInPolyTime permPatternToMatchingHom encPermPatternInstance encOrderedGraphPair := by
  unfold permPatternToMatchingHom
  have hc1 : ComputableInPolyTime
      (fun x : PermPatternInstance => !(isPermListBool x.pattern && isPermListBool x.text))
      encPermPatternInstance encBool := by fun_prop
  have hc2 : ComputableInPolyTime (fun x : PermPatternInstance => x.pattern.isEmpty)
      encPermPatternInstance encBool := by fun_prop
  have hc3 : ComputableInPolyTime (fun x : PermPatternInstance => x.text.isEmpty)
      encPermPatternInstance encBool := by fun_prop
  have hmain : ComputableInPolyTime
      (fun x : PermPatternInstance => (homMatching x.pattern, homMatching x.text))
      encPermPatternInstance encOrderedGraphPair :=
    (computableInPolyTime_homMatching.comp (encPermPatternInstance_pattern_polyTime id')).prod
      (computableInPolyTime_homMatching.comp (encPermPatternInstance_text_polyTime id'))
  exact hc1.ite (const (disjointMatchingTwoEdges, sepMatchingOneEdge))
    (hc2.ite (const (sepMatchingOneEdge, sepMatchingOneEdge))
      (hc3.ite (const (disjointMatchingTwoEdges, sepMatchingOneEdge)) hmain))

/-- **Theorem 2 (`thm:MatchingsHomNPC`)**: Deciding whether an ordered matching `N` admits an
ordered homomorphism to an ordered matching `M` (`Hom_<^M`) is `NP`-complete. -/
theorem matchingHom_npComplete : NPComplete encOrderedGraphPair MatchingHom :=
  ⟨matchingHom_mem_NP,
    permutationPatternMatching_npHard.trans
      ⟨permPatternToMatchingHom, computableInPolyTime_permPatternToMatchingHom,
        fun x => (mem_matchingHom_permPatternToMatchingHom_iff x).symm⟩⟩

/-- **Corollary 2 (`Hom_<`)**: Deciding whether an ordered graph `G` admits an ordered
homomorphism to an ordered graph `H` (`OrderedGraphHom`) is `NP`-complete. -/
theorem orderedGraphHom_npComplete : NPComplete encOrderedGraphPair OrderedGraphHom := by
  refine ⟨orderedGraphHom_mem_NP, matchingHom_npComplete.2.trans ?_⟩
  refine ⟨fun p => if p.1.isMatchingBool && p.2.isMatchingBool then p
      else (disjointMatchingTwoEdges, sepMatchingOneEdge),
    (bool_and' (OrderedGraph.computableInPolyTime_isMatchingBool.comp (fst _ _))
      (OrderedGraph.computableInPolyTime_isMatchingBool.comp (snd _ _))).ite id'
      (const (disjointMatchingTwoEdges, sepMatchingOneEdge)), ?_⟩
  intro ⟨N, M⟩
  by_cases hm : (N.isMatchingBool && M.isMatchingBool) = true
  · simp only [hm, ↓reduceIte]
    simp only [Bool.and_eq_true, OrderedGraph.isMatchingBool_eq_true_iff] at hm
    simp [mem_matchingHom_iff, mem_orderedGraphHom_iff, hm.1, hm.2]
  · simp only [hm]
    simp only [Bool.and_eq_true, OrderedGraph.isMatchingBool_eq_true_iff, not_and] at hm
    rw [mem_matchingHom_iff, mem_orderedGraphHom_iff]
    exact ⟨fun ⟨h1, h2, _⟩ => absurd h2 (hm h1),
      fun h => absurd h not_hasOrderedHom_disjoint_one⟩

end Papers.arxiv_2511_23093
