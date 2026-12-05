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

public import Papers.arxiv_2512_08554.Defs
public import CslibFrontier.Computability.Complexity.Problems.UGraph
public import CslibFrontier.Computability.PolyTime.Int.Table
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Weighted Graph Instances, Canonical Binary Encoding, Greedy PEO Finder, and Reindexing

This module defines the weighted graph instances, decision languages, and executable greedy
perfect elimination ordering (PEO) recognition and reindexing routines shared by the induced-tree
(Corollary 1.5) and induced-path (Corollary 2.18) polynomial-time dynamic programs.

## Main definitions

* `WeightedGraphInstance`: finite undirected graph `Cslib.Complexity.UGraphInstance` equipped with
  signed integer vertex weights, symmetric signed integer edge weights, and an integer threshold.
* `encWeightedGraph`: canonical injective binary encoding of `WeightedGraphInstance`.
* `inducedSubgraphWeight`, `netWeight`, `totalAbsWeight`: vertex-plus-edge weight functionals.
* `MaxWeightedInducedTreeChordal`, `MaxWeightedInducedPathChordal`: chordal decision languages for
  Corollaries 1.5 and 2.18.
* `adjAt`, `isSimplicialIn`, `peoStep`, `findPEO`: executable greedy PEO recognition algorithm.
* `IsIdentityPEO`, `reindexAdjBits`, `reindexVWeight`, `reindexEWeight`, `reindexInstance`:
  reindexing into identity-PEO order.

## Main results

* `findPEO_length_of_isChordal`, `findPEO_isPerfectElimination`,
  `findPEO_length_eq_iff_isChordal`: exact soundness and completeness of `findPEO`.
* `inducedSubgraphWeight_reindex`, `reindexAdjBits_eq`, `reindexVWeight_eq`, `reindexEWeight_eq`:
  weight- and graph-isomorphism invariance of PEO reindexing.
* `inducedSubgraphWeight_union_of_lt`, `netWeight_natAbs_le`, `inducedSubgraphWeight_natAbs_le`:
  additivity and magnitude bounds for DP entry bitlengths.
-/

public section

namespace Papers.arxiv_2512_08554

open Finset SimpleGraph Cslib.Complexity Turing.MultiTapeTM

/-! ### Weighted Graph Instances and Canonical Binary Encoding -/

/-- A finite undirected graph on `Fin g.n` equipped with signed integer vertex weights, symmetric
signed integer edge weights, and an integer threshold `target`. -/
@[ext]
structure WeightedGraphInstance where
  /-- Underlying simple undirected graph on `Fin g.n`. -/
  g : UGraphInstance
  /-- Signed integer vertex weight function `w_V : Fin g.n → ℤ`. -/
  vWeight : Fin g.n → ℤ
  /-- Symmetric signed integer edge weight matrix `w_E : Fin g.n → Fin g.n → ℤ`. -/
  eWeight : Fin g.n → Fin g.n → ℤ
  /-- Symmetry of edge weights. -/
  eWeight_symm : ∀ u v, eWeight u v = eWeight v u
  /-- Integer decision threshold `k : ℤ`. -/
  target : ℤ

namespace WeightedGraphInstance

/-- Vertex weights serialized as a length-`g.n` list of integers. -/
@[expose] def vWeightList (inst : WeightedGraphInstance) : List ℤ :=
  (List.range inst.g.n).map fun i ↦ if h : i < inst.g.n then inst.vWeight ⟨i, h⟩ else 0

/-- Edge weights serialized as a `g.n × g.n` integer table. -/
@[expose] def eWeightTable (inst : WeightedGraphInstance) : List (List ℤ) :=
  Cslib.tabulateTable inst.g.n inst.g.n fun i j ↦
    if h : i < inst.g.n ∧ j < inst.g.n then inst.eWeight ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- Flat row-major `g.n * g.n` adjacency bitstring of `inst.g`. -/
@[expose] def adjBits (inst : WeightedGraphInstance) : List Bool :=
  inst.g.encode.drop (inst.g.n + 1)

theorem length_vWeightList (inst : WeightedGraphInstance) :
    inst.vWeightList.length = inst.g.n := by
  simp [vWeightList]

theorem getD_vWeightList (inst : WeightedGraphInstance) (i : Fin inst.g.n) :
    inst.vWeightList.getD i.val 0 = inst.vWeight i := by
  simp [vWeightList, i.isLt]

theorem rowEntry_eWeightTable (inst : WeightedGraphInstance) (i j : Fin inst.g.n) :
    Cslib.rowEntry inst.eWeightTable i.val j.val = inst.eWeight i j := by
  rw [eWeightTable, Cslib.rowEntry_tabulateTable_of_lt _ i.isLt j.isLt]
  simp [i.isLt, j.isLt]

theorem isTableShape_eWeightTable (inst : WeightedGraphInstance) :
    Cslib.IsTableShape inst.g.n inst.g.n inst.eWeightTable :=
  Cslib.isTableShape_tabulateTable _ _ _

theorem mem_vWeightList_of_fin (inst : WeightedGraphInstance) (v : Fin inst.g.n) :
    inst.vWeight v ∈ inst.vWeightList := by
  rw [vWeightList, List.mem_map]
  exact ⟨v.val, List.mem_range.mpr v.isLt, by simp [v.isLt]⟩

theorem exists_row_mem_eWeightTable (inst : WeightedGraphInstance) (u v : Fin inst.g.n) :
    ∃ row ∈ inst.eWeightTable, inst.eWeight u v ∈ row := by
  refine ⟨(List.range inst.g.n).map (fun j ↦
      if h : u.val < inst.g.n ∧ j < inst.g.n then inst.eWeight ⟨u.val, h.1⟩ ⟨j, h.2⟩ else 0),
    ?_, ?_⟩
  · rw [eWeightTable, Cslib.tabulateTable, List.mem_map]
    exact ⟨u.val, List.mem_range.mpr u.isLt, rfl⟩
  · rw [List.mem_map]
    exact ⟨v.val, List.mem_range.mpr v.isLt, by simp [u.isLt, v.isLt]⟩

theorem adjBits_getD (inst : WeightedGraphInstance) (i j : Fin inst.g.n) :
    inst.adjBits.getD (i.val * inst.g.n + j.val) false = inst.g.adj i j := by
  have hget := inst.g.getElem?_encode_matrix i.isLt j.isLt
  rw [adjBits, List.getD_eq_getElem?_getD, List.getElem?_drop, hget]
  rfl

/-- Canonical tuple representation used for `encWeightedGraph`. -/
@[expose] def toTuple (inst : WeightedGraphInstance) :
    ((UGraphInstance × List ℤ) × List (List ℤ)) × ℤ :=
  (((inst.g, inst.vWeightList), inst.eWeightTable), inst.target)

theorem toTuple_eq (inst : WeightedGraphInstance) :
    inst.toTuple = (((inst.g, inst.vWeightList), inst.eWeightTable), inst.target) := rfl

theorem toTuple_injective : Function.Injective toTuple := by
  intro a b h
  simp only [toTuple, Prod.mk.injEq] at h
  rcases h with ⟨⟨⟨hg, hv⟩, he⟩, ht⟩
  rcases a with ⟨ga, va, ea, sa, ta⟩
  rcases b with ⟨gb, vb, eb, sb, tb⟩
  dsimp at hg hv he ht
  subst hg
  subst ht
  have hv_eq : va = vb := by
    funext i
    have h1 := congrArg (fun l : List ℤ ↦ l.getD i.val 0) hv
    simpa [vWeightList, i.isLt] using h1
  have he_eq : ea = eb := by
    funext i j
    have h1 := congrArg (fun t : List (List ℤ) ↦ Cslib.rowEntry t i.val j.val) he
    simpa [eWeightTable, Cslib.rowEntry_tabulateTable_of_lt, i.isLt, j.isLt] using h1
  subst hv_eq
  subst he_eq
  rfl

end WeightedGraphInstance

/-- Canonical injective binary encoding of `WeightedGraphInstance`: undirected graph adjacency
matrix (`encUGraph`), binary vertex weight list (`encList encIntBin`), binary edge weight table
(`Cslib.encIntTable`), and binary threshold (`encIntBin`). -/
@[expose] def encWeightedGraph : WeightedGraphInstance ↪ List Bool :=
  ⟨fun inst ↦
      encPair (encPair (encPair encUGraph (encList encIntBin)) Cslib.encIntTable) encIntBin
        inst.toTuple,
    (encPair _ _).injective.comp WeightedGraphInstance.toTuple_injective⟩

theorem encWeightedGraph_apply (inst : WeightedGraphInstance) :
    encWeightedGraph inst =
      encPair (encPair (encPair encUGraph (encList encIntBin)) Cslib.encIntTable) encIntBin
        inst.toTuple := rfl

/-- Total vertex-plus-edge weight of a vertex subset `W` in `inst`:
`∑ v ∈ W, w_V(v) + ∑_{u < v ∈ W, u ~ v} w_E(u, v)`. -/
@[expose] def inducedSubgraphWeight (inst : WeightedGraphInstance)
    (W : Finset (Fin inst.g.n)) : ℤ :=
  (∑ v ∈ W, inst.vWeight v) +
    ∑ u ∈ W, ∑ v ∈ W.filter (fun v ↦ u < v ∧ inst.g.adj u v = true), inst.eWeight u v

theorem inducedSubgraphWeight_eq (inst : WeightedGraphInstance) (W : Finset (Fin inst.g.n)) :
    inducedSubgraphWeight inst W =
      (∑ v ∈ W, inst.vWeight v) +
        ∑ u ∈ W, ∑ v ∈ W.filter (fun v ↦ u < v ∧ inst.g.adj u v = true), inst.eWeight u v := rfl

theorem inducedSubgraphWeight_empty (inst : WeightedGraphInstance) :
    inducedSubgraphWeight inst ∅ = 0 := by
  simp [inducedSubgraphWeight]

theorem inducedSubgraphWeight_singleton (inst : WeightedGraphInstance) (x : Fin inst.g.n) :
    inducedSubgraphWeight inst {x} = inst.vWeight x := by
  unfold inducedSubgraphWeight
  have hemp : ({x} : Finset (Fin inst.g.n)).filter
      (fun v ↦ x < v ∧ inst.g.adj x v = true) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro v hv h
    rw [Finset.mem_singleton.mp hv] at h
    exact lt_irrefl x h.1
  simp [hemp]

theorem inducedSubgraphWeight_pair_of_lt_adj (inst : WeightedGraphInstance)
    {j a : Fin inst.g.n} (hja : j < a) (hadj : inst.g.adj j a = true) :
    inducedSubgraphWeight inst {j, a} = inst.vWeight j + inst.vWeight a + inst.eWeight j a := by
  unfold inducedSubgraphWeight
  have hne : j ≠ a := ne_of_lt hja
  rw [Finset.sum_pair hne, Finset.sum_pair hne]
  have hf1 : ({j, a} : Finset (Fin inst.g.n)).filter
      (fun v ↦ j < v ∧ inst.g.adj j v = true) = {a} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hv, hlt, _⟩ ↦ hv.resolve_left (fun h ↦ lt_irrefl j (h ▸ hlt)),
      fun h ↦ ⟨Or.inr h, h ▸ hja, h ▸ hadj⟩⟩
  have hf2 : ({j, a} : Finset (Fin inst.g.n)).filter
      (fun v ↦ a < v ∧ inst.g.adj a v = true) = ∅ := by
    ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl)
    · exact fun h _ ↦ not_lt_of_gt hja h
    · exact fun h _ ↦ lt_irrefl _ h
  rw [hf1, hf2, Finset.sum_singleton, Finset.sum_empty, add_zero]

/-- Net weight of `S` relative to a disjoint clique interface `I`: vertex weights of `S` plus
internal edge weights of `G[S]` plus cross edge weights between `S` and `I`. -/
@[expose] def netWeight (inst : WeightedGraphInstance) (S I : Finset (Fin inst.g.n)) : ℤ :=
  inducedSubgraphWeight inst S +
    ∑ u ∈ S, ∑ a ∈ I.filter (fun a ↦ inst.g.adj u a = true), inst.eWeight u a

theorem netWeight_eq (inst : WeightedGraphInstance) (S I : Finset (Fin inst.g.n)) :
    netWeight inst S I =
      inducedSubgraphWeight inst S +
        ∑ u ∈ S, ∑ a ∈ I.filter (fun a ↦ inst.g.adj u a = true), inst.eWeight u a := rfl

theorem netWeight_empty_left (inst : WeightedGraphInstance) (I : Finset (Fin inst.g.n)) :
    netWeight inst ∅ I = 0 := by
  simp [netWeight, inducedSubgraphWeight]

/-- Sum of absolute vertex and edge weights in `inst`, bounding every DP entry magnitude. -/
@[expose] def totalAbsWeight (inst : WeightedGraphInstance) : ℕ :=
  (∑ v : Fin inst.g.n, (inst.vWeight v).natAbs) +
    ∑ u : Fin inst.g.n, ∑ v : Fin inst.g.n, (inst.eWeight u v).natAbs

theorem totalAbsWeight_eq (inst : WeightedGraphInstance) :
    totalAbsWeight inst =
      (∑ v : Fin inst.g.n, (inst.vWeight v).natAbs) +
        ∑ u : Fin inst.g.n, ∑ v : Fin inst.g.n, (inst.eWeight u v).natAbs := rfl

/-- Decision language for Corollary 1.5 (`cor:inducedpathchordal`): chordal graphs admitting a
nonempty induced tree of total vertex-plus-edge weight at least `target`. -/
@[expose] def MaxWeightedInducedTreeChordal : Set WeightedGraphInstance :=
  {inst | inst.g.graph.IsChordal ∧
    ∃ W : Finset (Fin inst.g.n), IsInducedTree inst.g.graph W ∧
      inst.target ≤ inducedSubgraphWeight inst W}

theorem mem_maxWeightedInducedTreeChordal_iff (inst : WeightedGraphInstance) :
    inst ∈ MaxWeightedInducedTreeChordal ↔
      inst.g.graph.IsChordal ∧
        ∃ W : Finset (Fin inst.g.n), IsInducedTree inst.g.graph W ∧
          inst.target ≤ inducedSubgraphWeight inst W := Iff.rfl

/-- Decision language for Corollary 2.18 (`main.tex:910-912`): chordal graphs admitting a
nonempty induced path of total vertex-plus-edge weight at least `target`. -/
@[expose] def MaxWeightedInducedPathChordal : Set WeightedGraphInstance :=
  {inst | inst.g.graph.IsChordal ∧
    ∃ W : Finset (Fin inst.g.n), IsInducedPath inst.g.graph W ∧
      inst.target ≤ inducedSubgraphWeight inst W}

theorem mem_maxWeightedInducedPathChordal_iff (inst : WeightedGraphInstance) :
    inst ∈ MaxWeightedInducedPathChordal ↔
      inst.g.graph.IsChordal ∧
        ∃ W : Finset (Fin inst.g.n), IsInducedPath inst.g.graph W ∧
          inst.target ≤ inducedSubgraphWeight inst W := Iff.rfl

/-! ### Executable Adjacency Lookup and Greedy PEO Finder -/

/-- Adjacency bit lookup in a flat `n * n` row-major bitstring `adjBits`. -/
@[expose] def adjAt (adjBits : List Bool) (n u v : ℕ) : Bool :=
  decide (u < n ∧ v < n) && adjBits.getD (u * n + v) false

theorem adjAt_adjBits (inst : WeightedGraphInstance) (u v : ℕ) :
    adjAt inst.adjBits inst.g.n u v = inst.g.adjN u v := by
  unfold adjAt UGraphInstance.adjN
  by_cases h : u < inst.g.n ∧ v < inst.g.n
  · rw [decide_eq_true h, Bool.true_and, dite_eq_left h]
    exact inst.adjBits_getD ⟨u, h.1⟩ ⟨v, h.2⟩
  · simp [h]

theorem adjAt_fin (inst : WeightedGraphInstance) (u v : Fin inst.g.n) :
    adjAt inst.adjBits inst.g.n u.val v.val = inst.g.adj u v := by
  rw [adjAt_adjBits]
  simp [UGraphInstance.adjN, u.isLt, v.isLt]

/-- Check whether `v` is simplicial in the induced subgraph on `rem`. -/
@[expose] def isSimplicialIn (adjBits : List Bool) (n : ℕ) (rem : List ℕ) (v : ℕ) : Bool :=
  rem.all fun u ↦
    !adjAt adjBits n v u ||
      rem.all fun w ↦ !(decide (u ≠ w) && adjAt adjBits n v w) || adjAt adjBits n u w

theorem isSimplicialIn_formula (adjBits : List Bool) (n : ℕ) (rem : List ℕ) (v : ℕ) :
    isSimplicialIn adjBits n rem v =
      rem.all fun u ↦
        !adjAt adjBits n v u ||
          rem.all fun w ↦ !(decide (u ≠ w) && adjAt adjBits n v w) || adjAt adjBits n u w := rfl

/-- One greedy simplicial-elimination step: find the first simplicial vertex in `rem`, remove it
from `rem`, and prepend it to `acc`. -/
@[expose] def peoStep (adjBits : List Bool) (n : ℕ) (st : List ℕ × List ℕ) :
    List ℕ × List ℕ :=
  match st.1.find? (isSimplicialIn adjBits n st.1) with
  | some v => (st.1.filter (fun x ↦ decide (x ≠ v)), v :: st.2)
  | none => st

theorem peoStep_formula (adjBits : List Bool) (n : ℕ) (st : List ℕ × List ℕ) :
    peoStep adjBits n st =
      match st.1.find? (isSimplicialIn adjBits n st.1) with
      | some v => (st.1.filter (fun x ↦ decide (x ≠ v)), v :: st.2)
      | none => st := rfl

/-- Greedy PEO finder: iterate `peoStep` `n` times and reverse the collected order. -/
@[expose] def findPEO (adjBits : List Bool) (n : ℕ) : List ℕ :=
  ((peoStep adjBits n)^[n] (List.range n, [])).2.reverse

/-- Loop invariant for `peoStep` on an undirected graph `G`. -/
private def PEOInv (G : UGraphInstance) (st : List ℕ × List ℕ) : Prop :=
  st.1.Nodup ∧ st.2.Nodup ∧
  (∀ x, x ∈ st.1 ∨ x ∈ st.2 ↔ x < G.n) ∧
  (∀ x, x ∈ st.1 → x ∉ st.2) ∧
  (∀ i (hi : i < st.2.length), ∀ u v : ℕ,
    (u ∈ st.1 ∨ ∃ j, ∃ hj : j < i, st.2[j]'(Nat.lt_trans hj hi) = u) →
    (v ∈ st.1 ∨ ∃ k, ∃ hk : k < i, st.2[k]'(Nat.lt_trans hk hi) = v) →
    u ≠ v → G.adjN st.2[i] u = true → G.adjN st.2[i] v = true → G.adjN u v = true)

private theorem isSimplicialIn_iff (G : UGraphInstance) (rem : List ℕ) (v : ℕ) :
    isSimplicialIn (G.encode.drop (G.n + 1)) G.n rem v = true ↔
      ∀ u ∈ rem, ∀ w ∈ rem, u ≠ w → G.adjN v u = true → G.adjN v w = true →
        G.adjN u w = true := by
  have hadj : ∀ a b, adjAt (G.encode.drop (G.n + 1)) G.n a b = G.adjN a b := by
    intro a b
    unfold adjAt UGraphInstance.adjN
    by_cases h : a < G.n ∧ b < G.n
    · rw [decide_eq_true h, Bool.true_and, dite_eq_left h, List.getD_eq_getElem?_getD,
        List.getElem?_drop, G.getElem?_encode_matrix h.1 h.2]
      rfl
    · simp [h]
  simp only [isSimplicialIn, hadj, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h u hu w hw huw hvu hvw
    rcases h u hu with h1 | h2
    · rw [hvu] at h1; exact Bool.noConfusion h1
    · rcases h2 w hw with h3 | h4
      · simp [huw, hvw] at h3
      · exact h4
  · intro h u hu
    by_cases hvu : G.adjN v u = true
    · right
      intro w hw
      by_cases hcond : u ≠ w ∧ G.adjN v w = true
      · exact Or.inr (h u hu w hw hcond.1 hvu hcond.2)
      · left
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.eq_false_iff]
        exact not_and_or.mp hcond
    · exact Or.inl (Bool.eq_false_iff.mpr hvu)

private theorem peoStep_preserves (G : UGraphInstance) (st : List ℕ × List ℕ)
    (hinv : PEOInv G st) : PEOInv G (peoStep (G.encode.drop (G.n + 1)) G.n st) := by
  unfold peoStep
  cases hfind : st.1.find? (isSimplicialIn (G.encode.drop (G.n + 1)) G.n st.1) with
  | none => exact hinv
  | some v =>
    have hv_mem : v ∈ st.1 := List.mem_of_find?_eq_some hfind
    have hv_simp : isSimplicialIn (G.encode.drop (G.n + 1)) G.n st.1 v = true :=
      List.find?_some hfind
    rw [isSimplicialIn_iff] at hv_simp
    obtain ⟨hn1, hn2, hpart, hdisj, hord⟩ := hinv
    have hv_not2 : v ∉ st.2 := hdisj v hv_mem
    refine ⟨hn1.filter _, List.nodup_cons.mpr ⟨hv_not2, hn2⟩, ?_, ?_, ?_⟩
    · intro x
      simp only [List.mem_filter, decide_eq_true_eq, List.mem_cons]
      rw [← hpart x]
      by_cases hxv : x = v
      · subst hxv; tauto
      · tauto
    · intro x hx
      obtain ⟨hx1, hxv⟩ := List.mem_filter.mp hx
      simp only [List.mem_cons, not_or]
      exact ⟨decide_eq_true_eq.mp hxv, hdisj x hx1⟩
    · intro i hi u w hu hw huw h1 h2
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at h1 h2
        have hu1 : u ∈ st.1 := by
          rcases hu with hu | ⟨j, hj, _⟩
          · exact (List.mem_filter.mp hu).1
          · omega
        have hw1 : w ∈ st.1 := by
          rcases hw with hw | ⟨k, hk, _⟩
          · exact (List.mem_filter.mp hw).1
          · omega
        exact hv_simp u hu1 w hw1 huw h1 h2
      | succ i' =>
        simp only [List.getElem_cons_succ] at h1 h2
        have hi' : i' < st.2.length := Nat.lt_of_succ_lt_succ hi
        have hu' : u ∈ st.1 ∨ ∃ j, ∃ hj : j < i', st.2[j]'(Nat.lt_trans hj hi') = u := by
          rcases hu with hu | ⟨j, hj, hju⟩
          · exact Or.inl (List.mem_filter.mp hu).1
          · cases j with
            | zero => simp only [List.getElem_cons_zero] at hju; subst hju; exact Or.inl hv_mem
            | succ j' => exact Or.inr ⟨j', Nat.lt_of_succ_lt_succ hj, hju⟩
        have hw' : w ∈ st.1 ∨ ∃ k, ∃ hk : k < i', st.2[k]'(Nat.lt_trans hk hi') = w := by
          rcases hw with hw | ⟨k, hk, hkw⟩
          · exact Or.inl (List.mem_filter.mp hw).1
          · cases k with
            | zero => simp only [List.getElem_cons_zero] at hkw; subst hkw; exact Or.inl hv_mem
            | succ k' => exact Or.inr ⟨k', Nat.lt_of_succ_lt_succ hk, hkw⟩
        exact hord i' hi' u w hu' hw' huw h1 h2

private theorem peoInv_iterate (G : UGraphInstance) (t : ℕ) :
    PEOInv G ((peoStep (G.encode.drop (G.n + 1)) G.n)^[t] (List.range G.n, [])) := by
  induction t with
  | zero =>
    refine ⟨List.nodup_range, List.nodup_nil, ?_, ?_, ?_⟩
    · intro x; simp
    · intro x _; simp
    · intro i hi; simp at hi
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact peoStep_preserves G _ ih

private theorem peoInv_length_sum (G : UGraphInstance) (st : List ℕ × List ℕ)
    (hinv : PEOInv G st) : st.1.length + st.2.length = G.n := by
  obtain ⟨hn1, hn2, hpart, hdisj, _⟩ := hinv
  have hdisjF : Disjoint st.1.toFinset st.2.toFinset := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hdisj x (List.mem_toFinset.mp hx1) (List.mem_toFinset.mp hx2)
  have hunion : st.1.toFinset ∪ st.2.toFinset = Finset.range G.n := by
    ext x
    simp [Finset.mem_union, List.mem_toFinset, Finset.mem_range, hpart x]
  have h1 := List.toFinset_card_of_nodup hn1
  have h2 := List.toFinset_card_of_nodup hn2
  have h3 := Finset.card_union_of_disjoint hdisjF
  rw [hunion, Finset.card_range] at h3
  omega

/-- If `G.graph` is chordal, then every nonempty vertex list `rem` has a simplicial vertex. -/
private theorem exists_isSimplicialIn_of_isChordal (G : UGraphInstance)
    (hch : G.graph.IsChordal) {rem : List ℕ} (hne : rem ≠ []) (hlt : ∀ x ∈ rem, x < G.n) :
    ∃ v ∈ rem, isSimplicialIn (G.encode.drop (G.n + 1)) G.n rem v = true := by
  let S : Set (Fin G.n) := {x | x.val ∈ rem}
  have hSne : S.Nonempty := by
    cases rem with
    | nil => exact absurd rfl hne
    | cons a l => exact ⟨⟨a, hlt a (by simp)⟩, by simp [S]⟩
  have : Nonempty S := hSne.to_subtype
  obtain ⟨⟨s, hsS⟩, hsimp⟩ := (hch.induce S).exists_isSimplicial
  refine ⟨s.val, hsS, (isSimplicialIn_iff G rem s.val).mpr fun u hu w hw huw h1 h2 ↦ ?_⟩
  have hult : u < G.n := hlt u hu
  have hwlt : w < G.n := hlt w hw
  have h1' : (G.graph.induce S).Adj ⟨s, hsS⟩ ⟨⟨u, hult⟩, hu⟩ := by
    change G.adj s ⟨u, hult⟩ = true
    simpa [UGraphInstance.adjN, s.isLt, hult] using h1
  have h2' : (G.graph.induce S).Adj ⟨s, hsS⟩ ⟨⟨w, hwlt⟩, hw⟩ := by
    change G.adj s ⟨w, hwlt⟩ = true
    simpa [UGraphInstance.adjN, s.isLt, hwlt] using h2
  have hne' : (⟨⟨u, hult⟩, hu⟩ : S) ≠ ⟨⟨w, hwlt⟩, hw⟩ := fun h ↦
    huw (congrArg (fun x : S ↦ x.1.val) h)
  have hadj := hsimp h1' h2' hne'
  change G.adj ⟨u, hult⟩ ⟨w, hwlt⟩ = true at hadj
  simpa [UGraphInstance.adjN, hult, hwlt] using hadj

/-- **Completeness of `findPEO`**: on every chordal graph `G`, `findPEO` outputs a full length-`G.n`
ordering. -/
theorem findPEO_length_of_isChordal (G : UGraphInstance) (hch : G.graph.IsChordal) :
    (findPEO (G.encode.drop (G.n + 1)) G.n).length = G.n := by
  have hstep_len : ∀ t ≤ G.n,
      ((peoStep (G.encode.drop (G.n + 1)) G.n)^[t] (List.range G.n, [])).2.length = t := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      set st := (peoStep (G.encode.drop (G.n + 1)) G.n)^[t] (List.range G.n, [])
      have hinv := peoInv_iterate G t
      have hlen2 : st.2.length = t := ih (Nat.le_of_succ_le ht)
      have hsum := peoInv_length_sum G st hinv
      have hne1 : st.1 ≠ [] := by
        intro hnil; rw [hnil, List.length_nil] at hsum; omega
      have hlt1 : ∀ x ∈ st.1, x < G.n := fun x hx ↦ (hinv.2.2.1 x).mp (Or.inl hx)
      obtain ⟨v, hv, hv_simp⟩ := exists_isSimplicialIn_of_isChordal G hch hne1 hlt1
      have hne_none : st.1.find? (isSimplicialIn (G.encode.drop (G.n + 1)) G.n st.1) ≠ none := by
        intro hnone
        have := List.find?_eq_none.mp hnone v hv
        exact this hv_simp
      cases hfind : st.1.find? (isSimplicialIn (G.encode.drop (G.n + 1)) G.n st.1) with
      | none => exact absurd hfind hne_none
      | some w => simp [peoStep, hfind, hlen2]
  simp only [findPEO, List.length_reverse]
  exact hstep_len G.n le_rfl

/-- **Soundness of `findPEO`**: whenever `ord := findPEO ...` has length `G.n`, it defines a
bijection `Fin G.n ≃ Fin G.n` which is a perfect elimination ordering of `G.graph`. -/
theorem findPEO_isPerfectElimination (G : UGraphInstance)
    (hlen : (findPEO (G.encode.drop (G.n + 1)) G.n).length = G.n) :
    let ord := findPEO (G.encode.drop (G.n + 1)) G.n
    ord.Nodup ∧ (∀ i : Fin G.n, ord.getD i.val 0 < G.n) ∧
    ∃ σ : Fin (Fintype.card (Fin G.n)) ≃ Fin G.n,
      (∀ i : Fin G.n, (σ (i.cast (Fintype.card_fin G.n).symm)).val = ord.getD i.val 0) ∧
      G.graph.IsPerfectElimination σ := by
  set st := (peoStep (G.encode.drop (G.n + 1)) G.n)^[G.n] (List.range G.n, [])
  set ord := st.2.reverse
  have hinv := peoInv_iterate G G.n
  obtain ⟨hn1, hn2, hpart, hdisj, hord⟩ := hinv
  have hlen2 : st.2.length = G.n := by simpa [ord, findPEO, st] using hlen
  have hord_nodup : ord.Nodup := List.nodup_reverse.mpr hn2
  have hord_len : ord.length = G.n := by simpa [ord] using hlen2
  have hord_lt : ∀ i : Fin G.n, ord.getD i.val 0 < G.n := by
    intro i
    have hi : i.val < ord.length := hord_len.symm ▸ i.isLt
    rw [List.getD_eq_getElem _ _ hi]
    exact (hpart _).mp (Or.inr (List.mem_reverse.mp (List.getElem_mem hi)))
  let f : Fin G.n → Fin G.n := fun i ↦ ⟨ord.getD i.val 0, hord_lt i⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hi : i.val < ord.length := hord_len.symm ▸ i.isLt
    have hj : j.val < ord.length := hord_len.symm ▸ j.isLt
    have hval : ord[i.val] = ord[j.val] := by
      have h : ord.getD i.val 0 = ord.getD j.val 0 := congrArg Fin.val hij
      rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hord_nodup).mp hval)
  let eqv : Fin G.n ≃ Fin G.n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  let σ : Fin (Fintype.card (Fin G.n)) ≃ Fin G.n :=
    (finCongr (Fintype.card_fin G.n)).trans eqv
  refine ⟨hord_nodup, hord_lt, σ, ?_, ?_⟩
  · intro i
    change (f ((finCongr (Fintype.card_fin G.n)) (i.cast (Fintype.card_fin G.n).symm))).val =
      ord.getD i.val 0
    simp [f]
  · rw [SimpleGraph.isPerfectElimination_iff]
    intro i j k hij hik hjk hadj1 hadj2
    have hi_lt : i.val < G.n := by simpa [Fintype.card_fin] using i.isLt
    have hj_lt : j.val < G.n := by simpa [Fintype.card_fin] using j.isLt
    have hk_lt : k.val < G.n := by simpa [Fintype.card_fin] using k.isLt
    have hval_rev : ∀ t (ht : t < G.n),
        (σ ⟨t, by simpa [Fintype.card_fin] using ht⟩).val = st.2[G.n - 1 - t]'(by omega) := by
      intro t ht
      have ht_ord : t < ord.length := hord_len.symm ▸ ht
      change ord.getD t 0 = st.2[G.n - 1 - t]'(by omega)
      rw [List.getD_eq_getElem _ _ ht_ord]
      simp only [ord, List.getElem_reverse, hlen2]
    have hσi := hval_rev i.val hi_lt
    have hσj := hval_rev j.val hj_lt
    have hσk := hval_rev k.val hk_lt
    have hi' : G.n - 1 - i.val < st.2.length := by omega
    have hj' : G.n - 1 - j.val < G.n - 1 - i.val := by omega
    have hk' : G.n - 1 - k.val < G.n - 1 - i.val := by omega
    have hne : (σ j).val ≠ (σ k).val := fun h ↦ hjk (σ.injective (Fin.ext h))
    have hadj1' : G.adjN (st.2[G.n - 1 - i.val]'hi') (σ j).val = true := by
      rw [← hσi]
      simpa [UGraphInstance.adjN, (σ i).isLt, (σ j).isLt] using hadj1
    have hadj2' : G.adjN (st.2[G.n - 1 - i.val]'hi') (σ k).val = true := by
      rw [← hσi]
      simpa [UGraphInstance.adjN, (σ i).isLt, (σ k).isLt] using hadj2
    have hres := hord (G.n - 1 - i.val) hi' (σ j).val (σ k).val
      (Or.inr ⟨G.n - 1 - j.val, hj', hσj.symm⟩)
      (Or.inr ⟨G.n - 1 - k.val, hk', hσk.symm⟩) hne hadj1' hadj2'
    simpa [UGraphInstance.adjN, (σ j).isLt, (σ k).isLt] using hres

/-- Exact chordal characterization via `findPEO`: `G.graph.IsChordal` iff `findPEO` outputs `G.n`
vertices. -/
theorem findPEO_length_eq_iff_isChordal (G : UGraphInstance) :
    (findPEO (G.encode.drop (G.n + 1)) G.n).length = G.n ↔ G.graph.IsChordal := by
  constructor
  · intro hlen
    obtain ⟨_, _, σ, _, hpeo⟩ := findPEO_isPerfectElimination G hlen
    exact SimpleGraph.isChordal_iff_exists_isPerfectElimination.mpr ⟨σ, hpeo⟩
  · exact findPEO_length_of_isChordal G

/-! ### Reindexing a Weighted Graph into Identity-PEO Order -/

/-- A simple graph on `Fin n` has the identity perfect elimination ordering
`0 < 1 < ... < n - 1`. -/
@[expose] def IsIdentityPEO {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ i j k : Fin n, i < j → i < k → j ≠ k → G.Adj i j → G.Adj i k → G.Adj j k

/-- Executable flat `n * n` reindexed adjacency bitstring along `ord`. -/
@[expose] def reindexAdjBits (adjBits : List Bool) (n : ℕ) (ord : List ℕ) : List Bool :=
  (List.range n).flatMap fun i ↦
    (List.range n).map fun j ↦ adjAt adjBits n (ord.getD i 0) (ord.getD j 0)

theorem reindexAdjBits_formula (adjBits : List Bool) (n : ℕ) (ord : List ℕ) :
    reindexAdjBits adjBits n ord =
      (List.range n).flatMap fun i ↦
        (List.range n).map fun j ↦ adjAt adjBits n (ord.getD i 0) (ord.getD j 0) := rfl

/-- Executable reindexed vertex weight list along `ord`. -/
@[expose] def reindexVWeight (vw : List ℤ) (n : ℕ) (ord : List ℕ) : List ℤ :=
  (List.range n).map fun i ↦ vw.getD (ord.getD i 0) 0

theorem reindexVWeight_formula (vw : List ℤ) (n : ℕ) (ord : List ℕ) :
    reindexVWeight vw n ord = (List.range n).map fun i ↦ vw.getD (ord.getD i 0) 0 := rfl

/-- Executable reindexed `n × n` edge weight table along `ord`. -/
@[expose] def reindexEWeight (ew : List (List ℤ)) (n : ℕ) (ord : List ℕ) : List (List ℤ) :=
  Cslib.tabulateTable n n fun i j ↦ Cslib.rowEntry ew (ord.getD i 0) (ord.getD j 0)

theorem reindexEWeight_formula (ew : List (List ℤ)) (n : ℕ) (ord : List ℕ) :
    reindexEWeight ew n ord =
      Cslib.tabulateTable n n fun i j ↦ Cslib.rowEntry ew (ord.getD i 0) (ord.getD j 0) := rfl

/-- Reindex a `WeightedGraphInstance` along a vertex bijection `σ : Fin inst.g.n ≃ Fin inst.g.n`. -/
@[expose] def reindexInstance (inst : WeightedGraphInstance) (σ : Fin inst.g.n ≃ Fin inst.g.n) :
    WeightedGraphInstance where
  g :=
    { n := inst.g.n
      adj := fun i j ↦ inst.g.adj (σ i) (σ j)
      symm := fun i j ↦ inst.g.symm (σ i) (σ j)
      loopless := fun i ↦ inst.g.loopless (σ i) }
  vWeight := fun i ↦ inst.vWeight (σ i)
  eWeight := fun i j ↦ inst.eWeight (σ i) (σ j)
  eWeight_symm := fun i j ↦ inst.eWeight_symm (σ i) (σ j)
  target := inst.target

/-- Graph isomorphism between a reindexed instance and the original graph. -/
def reindexInstance_iso (inst : WeightedGraphInstance) (σ : Fin inst.g.n ≃ Fin inst.g.n) :
    (reindexInstance inst σ).g.graph ≃g inst.g.graph where
  toEquiv := σ
  map_rel_iff' := Iff.rfl

theorem inducedSubgraphWeight_reindex (inst : WeightedGraphInstance)
    (σ : Fin inst.g.n ≃ Fin inst.g.n) (W : Finset (Fin inst.g.n)) :
    inducedSubgraphWeight (reindexInstance inst σ) W =
      inducedSubgraphWeight inst (W.map σ.toEmbedding) := by
  unfold inducedSubgraphWeight
  congr 1
  · rw [Finset.sum_map]; rfl
  · have h2 : ∀ (I : WeightedGraphInstance) (S : Finset (Fin I.g.n)),
        2 * (∑ u ∈ S, ∑ v ∈ S.filter (fun v ↦ u < v ∧ I.g.adj u v = true), I.eWeight u v) =
          ∑ u ∈ S, ∑ v ∈ S.filter (fun v ↦ I.g.adj u v = true), I.eWeight u v := by
      intro I S
      have hsplit : ∀ u ∈ S,
          ∑ v ∈ S.filter (fun v ↦ I.g.adj u v = true), I.eWeight u v =
            (∑ v ∈ S.filter (fun v ↦ u < v ∧ I.g.adj u v = true), I.eWeight u v) +
            (∑ v ∈ S.filter (fun v ↦ v < u ∧ I.g.adj u v = true), I.eWeight u v) := by
        intro u _
        rw [← Finset.sum_union]
        · congr 1; ext v
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hv, hadj⟩
            rcases lt_trichotomy u v with hlt | rfl | hgt
            · exact Or.inl ⟨hv, hlt, hadj⟩
            · rw [I.g.loopless u] at hadj; exact Bool.noConfusion hadj
            · exact Or.inr ⟨hv, hgt, hadj⟩
          · rintro (⟨hv, _, hadj⟩ | ⟨hv, _, hadj⟩) <;> exact ⟨hv, hadj⟩
        · rw [Finset.disjoint_left]
          intro v h1 h2
          exact lt_asymm (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      have hswap :
          ∑ u ∈ S, ∑ v ∈ S.filter (fun v ↦ v < u ∧ I.g.adj u v = true), I.eWeight u v =
            ∑ u ∈ S, ∑ v ∈ S.filter (fun v ↦ u < v ∧ I.g.adj u v = true), I.eWeight u v := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases h : u < v ∧ I.g.adj u v = true
        · have h' : u < v ∧ I.g.adj v u = true := ⟨h.1, (I.g.symm v u).trans h.2⟩
          simp [h, h', I.eWeight_symm v u]
        · have h' : ¬ (u < v ∧ I.g.adj v u = true) := fun ⟨h1, h2⟩ ↦
            h ⟨h1, (I.g.symm u v).trans h2⟩
          simp [h, h']
      omega
    have hL := h2 (reindexInstance inst σ) W
    have hR := h2 inst (W.map σ.toEmbedding)
    have heq :
        ∑ u ∈ W, ∑ v ∈ W.filter (fun v ↦ (reindexInstance inst σ).g.adj u v = true),
            (reindexInstance inst σ).eWeight u v =
          ∑ u ∈ W.map σ.toEmbedding,
            ∑ v ∈ (W.map σ.toEmbedding).filter (fun v ↦ inst.g.adj u v = true),
              inst.eWeight u v := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.filter_map, Finset.sum_map]
      rfl
    have hmul := hL.trans (heq.trans hR.symm)
    omega

theorem reindexAdjBits_eq (inst : WeightedGraphInstance) (ord : List ℕ)
    (σ : Fin inst.g.n ≃ Fin inst.g.n)
    (hσ : ∀ i : Fin inst.g.n, (σ i).val = ord.getD i.val 0) :
    ∀ u v : ℕ,
      adjAt (reindexAdjBits inst.adjBits inst.g.n ord) inst.g.n u v =
        (reindexInstance inst σ).g.adjN u v := by
  intro u v
  unfold adjAt UGraphInstance.adjN
  by_cases h : u < inst.g.n ∧ v < inst.g.n
  · have h' : u < (reindexInstance inst σ).g.n ∧ v < (reindexInstance inst σ).g.n := h
    rw [decide_eq_true h, Bool.true_and, dite_eq_left h']
    have hget : (reindexAdjBits inst.adjBits inst.g.n ord).getD (u * inst.g.n + v) false =
        adjAt inst.adjBits inst.g.n (ord.getD u 0) (ord.getD v 0) := by
      unfold reindexAdjBits
      have hflat : ∀ (k : ℕ) (f : ℕ → List Bool), (∀ t < k, (f t).length = inst.g.n) →
          ∀ r < k, ∀ c < inst.g.n,
            ((List.range k).flatMap f).getD (r * inst.g.n + c) false = (f r).getD c false := by
        intro k
        induction k with
        | zero => intro _ _ r hr; omega
        | succ k ih =>
          intro f hf r hr c hc
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
          have hpref_len : ((List.range k).flatMap f).length = k * inst.g.n := by
            rw [List.length_flatMap]
            have hmap : List.map (fun a ↦ (f a).length) (List.range k) =
                List.replicate k inst.g.n := by
              rw [List.map_congr_left (g := fun _ ↦ inst.g.n)
                (fun a ha ↦ hf a (Nat.lt_succ_of_lt (List.mem_range.mp ha))),
                List.map_const', List.length_range]
            rw [hmap, List.sum_replicate, smul_eq_mul]
          by_cases hrk : r < k
          · have hlt : r * inst.g.n + c < ((List.range k).flatMap f).length := by
              rw [hpref_len]; nlinarith
            have hlt_app : r * inst.g.n + c < (((List.range k).flatMap f) ++ f k).length := by
              rw [List.length_append]; omega
            rw [List.getD_eq_getElem _ _ hlt_app, List.getElem_append_left hlt,
              ← List.getD_eq_getElem _ _ hlt]
            exact ih f (fun t ht ↦ hf t (Nat.lt_succ_of_lt ht)) r hrk c hc
          · have hr_eq : r = k := by omega
            subst hr_eq
            have hge : ((List.range r).flatMap f).length ≤ r * inst.g.n + c := by
              rw [hpref_len]; omega
            have hlt : r * inst.g.n + c < (((List.range r).flatMap f) ++ f r).length := by
              rw [List.length_append, hpref_len, hf r (Nat.lt_succ_self r)]; omega
            rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_right hge]
            have hsub : r * inst.g.n + c - ((List.range r).flatMap f).length = c := by
              rw [hpref_len]; omega
            simp only [hsub, List.getD_eq_getElem _ _ (by rw [hf r (Nat.lt_succ_self r)]; exact hc)]
      rw [hflat inst.g.n _ (fun t _ ↦ by simp) u h.1 v h.2]
      simp [h.2]
    rw [hget]
    change adjAt inst.adjBits inst.g.n (ord.getD (⟨u, h.1⟩ : Fin inst.g.n).val 0)
      (ord.getD (⟨v, h.2⟩ : Fin inst.g.n).val 0) = _
    rw [← hσ ⟨u, h.1⟩, ← hσ ⟨v, h.2⟩, adjAt_fin]
    rfl
  · simp [reindexInstance, h]

theorem reindexAdjBits_eq_adjBits (inst : WeightedGraphInstance) (ord : List ℕ)
    (σ : Fin inst.g.n ≃ Fin inst.g.n)
    (hσ : ∀ i : Fin inst.g.n, (σ i).val = ord.getD i.val 0) :
    reindexAdjBits inst.adjBits inst.g.n ord = (reindexInstance inst σ).adjBits := by
  let inst' := reindexInstance inst σ
  have hadj_eq : ∀ u v,
      adjAt (reindexAdjBits inst.adjBits inst.g.n ord) inst.g.n u v =
        adjAt inst'.adjBits inst'.g.n u v := by
    intro u v
    rw [reindexAdjBits_eq inst ord σ hσ u v, adjAt_adjBits inst' u v]
  have hlen2 : inst'.adjBits.length = inst.g.n * inst.g.n := by
    rw [WeightedGraphInstance.adjBits, List.length_drop, UGraphInstance.length_encode]
    change inst.g.n + 1 + inst.g.n * inst.g.n - (inst.g.n + 1) = inst.g.n * inst.g.n
    omega
  apply List.ext_getElem
  · have hlen1 : (reindexAdjBits inst.adjBits inst.g.n ord).length = inst.g.n * inst.g.n := by
      unfold reindexAdjBits
      rw [List.length_flatMap]
      have hmap : List.map (fun i ↦ ((List.range inst.g.n).map fun j ↦
            adjAt inst.adjBits inst.g.n (ord.getD i 0) (ord.getD j 0)).length)
            (List.range inst.g.n) =
          List.replicate inst.g.n inst.g.n := by
        rw [List.map_congr_left (g := fun _ ↦ inst.g.n) (fun _ _ ↦ by simp),
          List.map_const', List.length_range]
      rw [hmap, List.sum_replicate, smul_eq_mul]
    exact hlen1.trans hlen2.symm
  · intro idx hi1 hi2
    have hn_pos : 0 < inst.g.n := by
      by_contra h0
      have hn0 : inst.g.n = 0 := by omega
      have hhi2 : idx < inst'.adjBits.length := hi2
      rw [hlen2, hn0, Nat.zero_mul] at hhi2
      omega
    let u := idx / inst.g.n
    let v := idx % inst.g.n
    have hv : v < inst.g.n := Nat.mod_lt idx hn_pos
    have hu : u < inst.g.n := by
      have hhi2 : idx < inst'.adjBits.length := hi2
      rw [hlen2] at hhi2
      exact (Nat.div_lt_iff_lt_mul hn_pos).mpr (by rwa [mul_comm])
    have huv : u * inst.g.n + v = idx := by
      rw [mul_comm]; exact Nat.div_add_mod idx inst.g.n
    have h := hadj_eq u v
    simp only [adjAt, inst', reindexInstance, hu, hv, and_self, decide_true,
      Bool.true_and, huv] at h
    rw [List.getD_eq_getElem _ _ hi1] at h
    have h2 : inst'.adjBits.getD idx false = inst'.adjBits[idx]'hi2 :=
      List.getD_eq_getElem _ _ hi2
    exact h.trans h2

theorem reindexVWeight_eq (inst : WeightedGraphInstance) (ord : List ℕ)
    (σ : Fin inst.g.n ≃ Fin inst.g.n)
    (hσ : ∀ i : Fin inst.g.n, (σ i).val = ord.getD i.val 0) :
    reindexVWeight inst.vWeightList inst.g.n ord = (reindexInstance inst σ).vWeightList := by
  unfold reindexVWeight
  conv_rhs => unfold WeightedGraphInstance.vWeightList
  refine List.map_congr_left fun i hi ↦ ?_
  have hilt : i < inst.g.n := List.mem_range.mp hi
  have hilt' : i < (reindexInstance inst σ).g.n := hilt
  have h1 : ord.getD i 0 = (σ ⟨i, hilt⟩).val := (hσ ⟨i, hilt⟩).symm
  rw [h1, inst.getD_vWeightList (σ ⟨i, hilt⟩), dite_eq_left hilt']
  rfl

theorem reindexEWeight_eq (inst : WeightedGraphInstance) (ord : List ℕ)
    (σ : Fin inst.g.n ≃ Fin inst.g.n)
    (hσ : ∀ i : Fin inst.g.n, (σ i).val = ord.getD i.val 0) :
    reindexEWeight inst.eWeightTable inst.g.n ord = (reindexInstance inst σ).eWeightTable := by
  unfold reindexEWeight
  conv_rhs => unfold WeightedGraphInstance.eWeightTable
  refine Cslib.eq_of_isTableShape_of_rowEntry_eq
    (Cslib.isTableShape_tabulateTable _ _ _) (Cslib.isTableShape_tabulateTable _ _ _) ?_
  intro i hi j hj
  have hi' : i < (reindexInstance inst σ).g.n := hi
  have hj' : j < (reindexInstance inst σ).g.n := hj
  rw [Cslib.rowEntry_tabulateTable_of_lt _ hi hj, Cslib.rowEntry_tabulateTable_of_lt _ hi' hj']
  have h1 : ord.getD i 0 = (σ ⟨i, hi⟩).val := (hσ ⟨i, hi⟩).symm
  have h2 : ord.getD j 0 = (σ ⟨j, hj⟩).val := (hσ ⟨j, hj⟩).symm
  rw [h1, h2, inst.rowEntry_eWeightTable, dite_eq_left ⟨hi', hj'⟩]
  rfl

/-! ### Weight Additivity and Magnitude Bounds -/

theorem inducedSubgraphWeight_union_of_lt (inst : WeightedGraphInstance)
    {S I : Finset (Fin inst.g.n)} (hlt : ∀ u ∈ S, ∀ a ∈ I, u < a) :
    inducedSubgraphWeight inst (I ∪ S) = inducedSubgraphWeight inst I + netWeight inst S I := by
  have hdisj : Disjoint I S := by
    rw [Finset.disjoint_left]
    intro x hxI hxS
    exact lt_irrefl x (hlt x hxS x hxI)
  unfold netWeight
  unfold inducedSubgraphWeight
  rw [Finset.sum_union hdisj, Finset.sum_union hdisj]
  have hI_part : ∀ a ∈ I,
      ∑ v ∈ (I ∪ S).filter (fun v ↦ a < v ∧ inst.g.adj a v = true), inst.eWeight a v =
        ∑ v ∈ I.filter (fun v ↦ a < v ∧ inst.g.adj a v = true), inst.eWeight a v := by
    intro a ha
    congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hvI | hvS, hav, hadj⟩
      · exact ⟨hvI, hav, hadj⟩
      · exact absurd (hlt v hvS a ha) (not_lt_of_gt hav)
    · rintro ⟨hvI, hav, hadj⟩
      exact ⟨Or.inl hvI, hav, hadj⟩
  have hS_part : ∀ u ∈ S,
      ∑ v ∈ (I ∪ S).filter (fun v ↦ u < v ∧ inst.g.adj u v = true), inst.eWeight u v =
        (∑ v ∈ S.filter (fun v ↦ u < v ∧ inst.g.adj u v = true), inst.eWeight u v) +
        (∑ a ∈ I.filter (fun a ↦ inst.g.adj u a = true), inst.eWeight u a) := by
    intro u hu
    rw [← Finset.sum_union]
    · congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hvI | hvS, huv, hadj⟩
        · exact Or.inr ⟨hvI, hadj⟩
        · exact Or.inl ⟨hvS, huv, hadj⟩
      · rintro (⟨hvS, huv, hadj⟩ | ⟨hvI, hadj⟩)
        · exact ⟨Or.inr hvS, huv, hadj⟩
        · exact ⟨Or.inl hvI, hlt u hu v hvI, hadj⟩
    · exact Disjoint.mono (Finset.filter_subset _ S) (Finset.filter_subset _ I) hdisj.symm
  rw [Finset.sum_congr rfl hI_part, Finset.sum_congr rfl hS_part, Finset.sum_add_distrib]
  ring

theorem netWeight_natAbs_le (inst : WeightedGraphInstance) (S I : Finset (Fin inst.g.n))
    (hdisj : Disjoint S I) :
    (netWeight inst S I).natAbs ≤ totalAbsWeight inst := by
  have hsum_abs : ∀ {α : Type} (t : Finset α) (f : α → ℤ),
      (∑ x ∈ t, f x).natAbs ≤ ∑ x ∈ t, (f x).natAbs := by
    intro α t f
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
  unfold netWeight
  unfold inducedSubgraphWeight totalAbsWeight
  have h1 : (∑ v ∈ S, inst.vWeight v).natAbs ≤ ∑ v : Fin inst.g.n, (inst.vWeight v).natAbs :=
    le_trans (hsum_abs S _) (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
  have h2 : (∑ u ∈ S, ∑ v ∈ S.filter (fun v ↦ u < v ∧ inst.g.adj u v = true), inst.eWeight u v +
      ∑ u ∈ S, ∑ a ∈ I.filter (fun a ↦ inst.g.adj u a = true), inst.eWeight u a).natAbs ≤
      ∑ u : Fin inst.g.n, ∑ v : Fin inst.g.n, (inst.eWeight u v).natAbs := by
    rw [← Finset.sum_add_distrib]
    refine le_trans (hsum_abs S _) ?_
    refine le_trans (Finset.sum_le_sum fun u _ ↦ ?_)
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
    rw [← Finset.sum_union
      (Disjoint.mono (Finset.filter_subset _ S) (Finset.filter_subset _ I) hdisj)]
    exact le_trans (hsum_abs _ _) (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
  have h4 : (∑ v ∈ S, inst.vWeight v +
      (∑ u ∈ S, ∑ v ∈ S.filter (fun v ↦ u < v ∧ inst.g.adj u v = true), inst.eWeight u v +
       ∑ u ∈ S, ∑ a ∈ I.filter (fun a ↦ inst.g.adj u a = true), inst.eWeight u a)) =
      (∑ v ∈ S, inst.vWeight v +
       ∑ u ∈ S, ∑ v ∈ S.filter (fun v ↦ u < v ∧ inst.g.adj u v = true), inst.eWeight u v) +
       ∑ u ∈ S, ∑ a ∈ I.filter (fun a ↦ inst.g.adj u a = true), inst.eWeight u a := by ring
  rw [← h4]
  exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add h1 h2)

theorem inducedSubgraphWeight_natAbs_le (inst : WeightedGraphInstance)
    (W : Finset (Fin inst.g.n)) :
    (inducedSubgraphWeight inst W).natAbs ≤ totalAbsWeight inst := by
  have h := netWeight_natAbs_le inst W ∅ (Finset.disjoint_empty_right W)
  simpa [netWeight] using h

end Papers.arxiv_2512_08554
