module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Fedor V. Fomin, Petr A.
   Golovach, Laure Morelle, "Fault-Tolerant Matroid Bases", arXiv:2506.22010,
   https://arxiv.org/abs/2506.22010. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22010.BinaryRREF
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parameterized & Classical Hardness of Binary Matroid Rank Reduction

This module proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) that `Rank h-Reduction` on binary linear matroids (`BinaryRankReduction`) is
`W[1]`-hard parameterized by the deletion budget `k` and `NP`-hard (Fomin, Golovach, Lokshtanov,
Panolan, and Saurabh 2018), serving as Step 1 of Proposition 1 (`prop:hardtodecide`) in Section 3
(`main.tex` L445–474) of Matthias Bentert, Fedor V. Fomin, Petr A. Golovach, and Laure Morelle,
*Fault-Tolerant Matroid Bases* (`arXiv:2506.22010`).

Given a `Clique` instance `(G, t)`, we form the vertex-edge incidence matrix `B` over `𝔽₂`,
compute a kernel basis `C` via `BinaryRREF.kernelBasisCols`, and set `k = t(t-1)/2` and
`h = (t-1)(t-2)/2`. By `kernelBasisCols_rank_drop` and incidence-matrix rank-component duality,
deleting `X` from `M[C]` drops its rank by `|X| - (n - c(H_X))`, which reaches `h` for `|X| ≤ k`
if and only if `G` contains a `t`-clique.

## Main definitions

- `BinaryRankRedInstance`, `encBinaryRankRedInstance`, `BinaryRankReduction`: `Rank h-Reduction`
  on binary linear matroids (`((d, cols), (h, k))`).
- `graphIndexedEdges`, `incidenceRows`, `cliqueToBinaryRankRed`: deterministic polynomial-time
  FPT reduction from `Clique` to `BinaryRankReduction`.

## Main results

- `cliqueToBinaryRankRed_mem_iff`: soundness and completeness of `cliqueToBinaryRankRed`.
- `computableInPolyTime_cliqueToBinaryRankRed`: deterministic polynomial-time computability.
- `binaryRankReduction_wHard`: `W[1]`-hardness of `BinaryRankReduction` parameterized by `k`.
- `binaryRankReduction_npHard`: `NP`-hardness of `BinaryRankReduction`.
-/

public section

open Set Finset Cslib Cslib.Complexity Cslib.BitString Turing.MultiTapeTM
open scoped Matroid Matrix

namespace Papers.arxiv_2506_22010

section BinaryRankReduction

/-! ### Decision Problem: `BinaryRankReduction` -/

/-- Instance `((d, cols), (h, k))` of `Rank h-Reduction` on a binary linear matroid:
`d` is the ambient dimension (unary), `cols` are bit columns over `𝔽₂`, `h` is the target rank
drop, and `k` is the deletion budget. -/
abbrev BinaryRankRedInstance := (ℕ × List (List Bool)) × (ℕ × ℕ)

/-- Encoding of `BinaryRankRedInstance` (`d` unary, `cols` list of bitstrings, `h, k` binary). -/
abbrev encBinaryRankRedInstance : BinaryRankRedInstance ↪ List Bool :=
  encPair (encPair encUnary (encList encBits)) (encPair encNat encNat)

/-- `Rank h-Reduction` on binary linear matroids: decide whether deleting at most `k` elements from
`M = Matroid.vectorMatroid (ZMod 2) (binaryColVec d cols) Set.univ` drops its rank by at least
`h`. -/
@[expose] def BinaryRankReduction : Set BinaryRankRedInstance :=
  {I | ∃ X : Finset (Fin I.1.2.length), X.card ≤ I.2.2 ∧
    I.2.1 ≤ (Matroid.vectorMatroid (ZMod 2) (binaryColVec I.1.1 I.1.2) Set.univ).rank -
      (Matroid.vectorMatroid (ZMod 2) (binaryColVec I.1.1 I.1.2) Set.univ).rk
        (Set.univ \ (X : Set (Fin I.1.2.length)))}

theorem mem_binaryRankReduction_iff (I : BinaryRankRedInstance) :
    I ∈ BinaryRankReduction ↔
      ∃ X : Finset (Fin I.1.2.length), X.card ≤ I.2.2 ∧
        I.2.1 ≤ (Matroid.vectorMatroid (ZMod 2) (binaryColVec I.1.1 I.1.2) Set.univ).rank -
          (Matroid.vectorMatroid (ZMod 2) (binaryColVec I.1.1 I.1.2) Set.univ).rk
            (Set.univ \ (X : Set (Fin I.1.2.length))) :=
  Iff.rfl

/-! ### Cographic Reduction via Binary RREF -/

/-- Fixed YES-instance of `BinaryRankReduction` (`h = 0`). -/
@[expose] def yesBinaryRankRed : BinaryRankRedInstance := ((0, []), (0, 0))

/-- Fixed NO-instance of `BinaryRankReduction` (`rank = 0 < h = 1`). -/
@[expose] def noBinaryRankRed : BinaryRankRedInstance := ((0, []), (1, 0))

private theorem yesBinaryRankRed_mem : yesBinaryRankRed ∈ BinaryRankReduction :=
  ⟨∅, Nat.zero_le _, Nat.zero_le _⟩

private theorem noBinaryRankRed_not_mem : noBinaryRankRed ∉ BinaryRankReduction := by
  unfold BinaryRankReduction noBinaryRankRed
  simp only [Set.mem_ofPred_eq]
  rintro ⟨X, _, hle⟩
  have hrk : (Matroid.vectorMatroid (ZMod 2) (binaryColVec 0 []) Set.univ).rank = 0 := by
    rw [Matroid.vectorMatroid_rank_eq_finrank]
    have hsub : Submodule.span (ZMod 2) (binaryColVec 0 [] '' Set.univ) ≤ ⊥ := by
      rw [Submodule.span_le]; rintro _ ⟨e, _, _⟩; exact Fin.elim0 e
    rw [le_antisymm hsub bot_le, finrank_bot]
  rw [hrk] at hle
  omega

/-- Undirected indexed edge list `{(u, v) | u < v < vs.length, adj(vs[u], vs[v])}`. -/
@[expose] def graphIndexedEdges (G : Graph) (vs : List ℕ) : List (ℕ × ℕ) :=
  (List.range vs.length).flatMap fun u ↦
    ((List.range vs.length).filter fun v ↦
      decide (u < v) && G.adjBool (vs.getD u 0) (vs.getD v 0)).map fun v ↦ (u, v)

/-- Vertex-edge incidence matrix rows over `𝔽₂` for `n` vertices and indexed edges `edges`. -/
@[expose] def incidenceRows (n : ℕ) (edges : List (ℕ × ℕ)) : List (List Bool) :=
  (List.range n).map fun u ↦ edges.map fun uv ↦ (uv.1 == u) || (uv.2 == u)

/-- Polynomial-time FPT reduction from `Clique` to `BinaryRankReduction`. -/
@[expose] def cliqueToBinaryRankRed (x : CliqueInstance) : BinaryRankRedInstance :=
  let vs := x.graph.distinctVertices
  let n := vs.length
  if x.m == 0 then yesBinaryRankRed
  else if decide (n < x.m) then noBinaryRankRed
  else if x.m == 1 then yesBinaryRankRed
  else if x.m == 2 then
    if (graphIndexedEdges x.graph vs).isEmpty then noBinaryRankRed else yesBinaryRankRed
  else
    let t := min n x.m
    let edges := graphIndexedEdges x.graph vs
    let m := edges.length
    let pivots := rrefBinary m (incidenceRows n edges)
    let d := (freeColsOf m pivots).length
    let cols := kernelBasisCols m pivots
    ((d, cols), ((t - 1) * (t - 2) / 2, t * (t - 1) / 2))

private theorem mem_graphIndexedEdges_iff (G : Graph) (vs : List ℕ) (uv : ℕ × ℕ) :
    uv ∈ graphIndexedEdges G vs ↔
      uv.1 < uv.2 ∧ uv.2 < vs.length ∧ G.toSimpleGraph.Adj (vs.getD uv.1 0) (vs.getD uv.2 0) := by
  simp only [graphIndexedEdges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨u, _, v, ⟨hv, huv, hadj⟩, rfl⟩
    exact ⟨huv, hv, hadj⟩
  · rintro ⟨h1, h2, hadj⟩
    exact ⟨uv.1, lt_trans h1 h2, uv.2, ⟨h2, h1, hadj⟩, Prod.eta uv⟩

private theorem nodup_graphIndexedEdges (G : Graph) (vs : List ℕ) :
    (graphIndexedEdges G vs).Nodup := by
  unfold graphIndexedEdges
  rw [List.nodup_flatMap]
  refine ⟨fun u _ ↦ ?_, ?_⟩
  · exact ((List.nodup_range (n := vs.length)).filter _).map fun a b h ↦ by
      simpa using congrArg Prod.snd h
  · refine (List.nodup_range (n := vs.length)).pairwise_of_forall_ne fun u _ u' _ huu' ↦ ?_
    dsimp only [Function.onFun]
    rw [List.disjoint_left]
    intro uv h1 h2
    obtain ⟨v1, _, rfl⟩ := List.mem_map.mp h1
    obtain ⟨v2, _, heq⟩ := List.mem_map.mp h2
    exact huu' (congrArg Prod.fst heq).symm

/-- Subgraph on `Fin n` formed by an edge subset `X` of an indexed edge list `edges`. -/
private def edgeSubgraph {n : ℕ} (edges : List (ℕ × ℕ))
    (hedges : ∀ uv ∈ edges, uv.1 < uv.2 ∧ uv.2 < n) (X : Finset (Fin edges.length)) :
    SimpleGraph (Fin n) where
  Adj u v := ∃ e ∈ X,
    ((edges[e.1]'e.2).1 = u.1 ∧ (edges[e.1]'e.2).2 = v.1) ∨
    ((edges[e.1]'e.2).1 = v.1 ∧ (edges[e.1]'e.2).2 = u.1)
  symm := ⟨fun _ _ ⟨e, he, h⟩ ↦ ⟨e, he, h.symm⟩⟩
  loopless := ⟨fun u ⟨e, _, h⟩ ↦ by
    have hlt := (hedges (edges[e.1]'e.2) (List.getElem_mem e.2)).1
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

private theorem zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rw [add_eq_zero_iff_eq_neg]
  have hb : -b = b := by fin_cases b <;> rfl
  rw [hb]

/-- Incidence-matrix rank formula over `ZMod 2`: for any subset `X` of edges of a simple graph
`edgeSubgraph edges hedges X` on `Fin n`,
`Matrix.rank BX = n - Fintype.card (edgeSubgraph edges hedges X).ConnectedComponent`. -/
private theorem incidence_submatrix_rank_eq_sub_components {n : ℕ} (edges : List (ℕ × ℕ))
    (hedges : ∀ uv ∈ edges, uv.1 < uv.2 ∧ uv.2 < n) (X : Finset (Fin edges.length)) :
    let B : Matrix (Fin n) (Fin edges.length) (ZMod 2) :=
      fun u e ↦ rowVecZ2 edges.length ((incidenceRows n edges)[u.1]'(by simp [incidenceRows])) e
    Matrix.rank (Matrix.of fun (u : Fin n) (e : X) ↦ B u e.1) =
      n - Fintype.card (edgeSubgraph edges hedges X).ConnectedComponent := by
  classical
  intro B
  let HX := edgeSubgraph edges hedges X
  let BX : Matrix (Fin n) X (ZMod 2) := Matrix.of fun u e ↦ B u e.1
  have hB_entry : ∀ (u : Fin n) (e : Fin edges.length),
      B u e = if (edges[e.1]'e.2).1 = u.1 ∨ (edges[e.1]'e.2).2 = u.1 then 1 else 0 := by
    intro u e
    have hget : (incidenceRows n edges)[u.1]'(by simp [incidenceRows]) =
        edges.map fun uv ↦ (uv.1 == u.1) || (uv.2 == u.1) := by
      simp [incidenceRows]
    dsimp only [B]
    rw [rowVecZ2_apply, hget, List.getD_eq_getElem _ _ (by simp [e.2]), List.getElem_map]
    by_cases h : (edges[e.1]'e.2).1 = u.1 ∨ (edges[e.1]'e.2).2 = u.1
    · rcases h with h1 | h2
      · simp [h1]
      · simp [h2]
    · push Not at h
      have hb1 : ((edges[e.1]'e.2).1 == u.1) = false := beq_eq_false_iff_ne.mpr h.1
      have hb2 : ((edges[e.1]'e.2).2 == u.1) = false := beq_eq_false_iff_ne.mpr h.2
      simp only [hb1, hb2, Bool.or_self, bitEquiv_symm_false, h.1, h.2, or_self, ↓reduceIte]
  have hmulVec_eq : ∀ (y : Fin n → ZMod 2) (e : X),
      (BXᵀ.mulVecLin y) e =
        y ⟨(edges[e.1.1]'e.1.2).1,
            lt_trans (hedges _ (List.getElem_mem e.1.2)).1 (hedges _ (List.getElem_mem e.1.2)).2⟩ +
        y ⟨(edges[e.1.1]'e.1.2).2, (hedges _ (List.getElem_mem e.1.2)).2⟩ := by
    intro y e
    set u0 : Fin n := ⟨(edges[e.1.1]'e.1.2).1,
      lt_trans (hedges _ (List.getElem_mem e.1.2)).1 (hedges _ (List.getElem_mem e.1.2)).2⟩
    set v0 : Fin n := ⟨(edges[e.1.1]'e.1.2).2, (hedges _ (List.getElem_mem e.1.2)).2⟩
    have huv_ne : u0 ≠ v0 := fun h ↦ by
      have hlt := (hedges _ (List.getElem_mem e.1.2)).1
      have heq := congrArg Fin.val h
      dsimp only [u0, v0] at heq
      omega
    change ∑ u : Fin n, B u e.1 * y u = y u0 + y v0
    calc ∑ u : Fin n, B u e.1 * y u
        = ∑ u : Fin n, ((if u = u0 then y u else 0) + (if u = v0 then y u else 0)) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [hB_entry u e.1]
          by_cases hu : u = u0
          · subst hu
            have h1 : (edges[e.1.1]'e.1.2).1 = u0.1 := rfl
            simp [h1, huv_ne]
          · by_cases hv : u = v0
            · subst hv
              have h2 : (edges[e.1.1]'e.1.2).2 = v0.1 := rfl
              simp [h2, huv_ne.symm]
            · have h1 : (edges[e.1.1]'e.1.2).1 ≠ u.1 := fun h ↦ hu (Fin.ext h.symm)
              have h2 : (edges[e.1.1]'e.1.2).2 ≠ u.1 := fun h ↦ hv (Fin.ext h.symm)
              simp [hu, hv, h1, h2]
      _ = y u0 + y v0 := by rw [Finset.sum_add_distrib]; simp
  have hker_iff : ∀ y : Fin n → ZMod 2,
      y ∈ LinearMap.ker BXᵀ.mulVecLin ↔ ∀ u v : Fin n, HX.Adj u v → y u = y v := by
    intro y
    rw [LinearMap.mem_ker, funext_iff]
    constructor
    · intro hy u v ⟨e, heX, h⟩
      have he0 := hy ⟨e, heX⟩
      rw [hmulVec_eq y ⟨e, heX⟩, Pi.zero_apply, zmod2_add_eq_zero_iff] at he0
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1lt : (edges[e.1]'e.2).1 < n :=
          lt_trans (hedges _ (List.getElem_mem e.2)).1 (hedges _ (List.getElem_mem e.2)).2
        have h2lt : (edges[e.1]'e.2).2 < n := (hedges _ (List.getElem_mem e.2)).2
        have hu : (⟨(edges[e.1]'e.2).1, h1lt⟩ : Fin n) = u := Fin.ext h1
        have hv : (⟨(edges[e.1]'e.2).2, h2lt⟩ : Fin n) = v := Fin.ext h2
        rwa [hu, hv] at he0
      · have h1lt : (edges[e.1]'e.2).1 < n :=
          lt_trans (hedges _ (List.getElem_mem e.2)).1 (hedges _ (List.getElem_mem e.2)).2
        have h2lt : (edges[e.1]'e.2).2 < n := (hedges _ (List.getElem_mem e.2)).2
        have hv : (⟨(edges[e.1]'e.2).1, h1lt⟩ : Fin n) = v := Fin.ext h1
        have hu : (⟨(edges[e.1]'e.2).2, h2lt⟩ : Fin n) = u := Fin.ext h2
        rw [hv, hu] at he0
        exact he0.symm
    · intro hy e
      rw [hmulVec_eq y e, Pi.zero_apply, zmod2_add_eq_zero_iff]
      exact hy _ _ ⟨e.1, e.2, Or.inl ⟨rfl, rfl⟩⟩
  have hconst_reach : ∀ {y : Fin n → ZMod 2}, (∀ u v, HX.Adj u v → y u = y v) →
      ∀ u v, HX.Reachable u v → y u = y v := by
    intro y hadj u v ⟨p⟩
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  let eker : LinearMap.ker BXᵀ.mulVecLin ≃ₗ[ZMod 2] (HX.ConnectedComponent → ZMod 2) :=
    { toFun := fun y ↦
        SimpleGraph.ConnectedComponent.lift y.1 fun u v p _ ↦
          hconst_reach ((hker_iff y.1).mp y.2) u v ⟨p⟩
      map_add' := fun y₁ y₂ ↦ by
        funext c
        exact SimpleGraph.ConnectedComponent.ind
          (fun u ↦ by simp [SimpleGraph.ConnectedComponent.lift_mk]) c
      map_smul' := fun a y ↦ by
        funext c
        exact SimpleGraph.ConnectedComponent.ind
          (fun u ↦ by simp [SimpleGraph.ConnectedComponent.lift_mk]) c
      invFun := fun g ↦
        ⟨fun u ↦ g (HX.connectedComponentMk u), (hker_iff _).mpr fun u v hadj ↦
          congrArg g (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj)⟩
      left_inv := fun y ↦ by
        ext u
        simp [SimpleGraph.ConnectedComponent.lift_mk]
      right_inv := fun g ↦ by
        funext c
        exact SimpleGraph.ConnectedComponent.ind
          (fun u ↦ by simp [SimpleGraph.ConnectedComponent.lift_mk]) c }
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker BXᵀ.mulVecLin) =
      Fintype.card HX.ConnectedComponent := by
    rw [eker.finrank_eq, Module.finrank_fintype_fun_eq_card]
  have hrm := LinearMap.finrank_range_add_finrank_ker BXᵀ.mulVecLin
  rw [Module.finrank_fin_fun, hker_dim] at hrm
  have hrng : Module.finrank (ZMod 2) (LinearMap.range BXᵀ.mulVecLin) = Matrix.rank BX := by
    change Matrix.rank BXᵀ = Matrix.rank BX
    exact Matrix.rank_transpose BX
  change Matrix.rank BX = n - Fintype.card HX.ConnectedComponent
  omega

/-- Pure combinatorial clique equivalence for `t ≥ 3`: a graph on `Fin n` with edge list `edges`
has a `t`-clique iff some edge subset `X` of size `≤ t(t-1)/2` achieves cyclomatic number
`|X| - (n - #components(H_X)) ≥ (t-1)(t-2)/2`. -/
private theorem clique_iff_cyclomatic_ge {n t : ℕ} (ht : 3 ≤ t) (htn : t ≤ n)
    (G : SimpleGraph (Fin n)) (edges : List (ℕ × ℕ)) (hnd : edges.Nodup)
    (hedges_iff : ∀ uv : ℕ × ℕ, uv ∈ edges ↔ uv.1 < uv.2 ∧ uv.2 < n ∧
      ∃ (h1 : uv.1 < n) (h2 : uv.2 < n), G.Adj ⟨uv.1, h1⟩ ⟨uv.2, h2⟩)
    (hedges_lt : ∀ uv ∈ edges, uv.1 < uv.2 ∧ uv.2 < n) :
    (∃ T : Finset (Fin n), G.IsNClique t T) ↔
      ∃ X : Finset (Fin edges.length),
        X.card ≤ t * (t - 1) / 2 ∧
        (t - 1) * (t - 2) / 2 ≤
          X.card - (n - Fintype.card (edgeSubgraph edges hedges_lt X).ConnectedComponent) := by
  classical
  have hdiv2_sub : t * (t - 1) / 2 - (t - 1) = (t - 1) * (t - 2) / 2 := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le ht
    have hmul : (3 + q - 1) * (3 + q - 2) + 2 * (3 + q - 1) = (3 + q) * (3 + q - 1) := by
      have h1 : 3 + q - 1 = q + 2 := by omega
      have h2 : 3 + q - 2 = q + 1 := by omega
      rw [h1, h2]
      ring
    omega
  have h2_choose : ∀ m : ℕ, 2 * (m * (m - 1) / 2) = m * (m - 1) := fun m ↦ by
    have heven : Even (m * (m - 1)) := by
      cases m with
      | zero => exact ⟨0, rfl⟩
      | succ m' =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.mul_comm]
        exact Nat.even_mul_succ_self m'
    obtain ⟨q, hq⟩ := heven
    omega
  constructor
  · -- (`→`) A `t`-clique `T` yields `X = E(G[T])` with `|X| = t(t-1)/2` and `n - c = t - 1`.
    rintro ⟨T, hTcl, hTcard⟩
    let X : Finset (Fin edges.length) := Finset.univ.filter fun e ↦
      ⟨(edges[e.1]'e.2).1, lt_trans (hedges_lt _ (List.getElem_mem e.2)).1
        (hedges_lt _ (List.getElem_mem e.2)).2⟩ ∈ T ∧
      ⟨(edges[e.1]'e.2).2, (hedges_lt _ (List.getElem_mem e.2)).2⟩ ∈ T
    let pairsT : Finset (Fin n × Fin n) := (T ×ˢ T).filter fun p ↦ p.1.1 < p.2.1
    have hX_card : X.card = pairsT.card := by
      refine Finset.card_bij
        (fun e _ ↦
          (⟨(edges[e.1]'e.2).1, lt_trans (hedges_lt _ (List.getElem_mem e.2)).1
              (hedges_lt _ (List.getElem_mem e.2)).2⟩,
           ⟨(edges[e.1]'e.2).2, (hedges_lt _ (List.getElem_mem e.2)).2⟩))
        (fun e he ↦ ?_) (fun e₁ _ e₂ _ h ↦ ?_) (fun p hp ↦ ?_)
      · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp he).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩,
          (hedges_lt _ (List.getElem_mem e.2)).1⟩
      · have hpair : edges[e₁.1]'e₁.2 = edges[e₂.1]'e₂.2 :=
          Prod.ext (congrArg (fun p : Fin n × Fin n ↦ p.1.1) h)
            (congrArg (fun p : Fin n × Fin n ↦ p.2.1) h)
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hpair)
      · obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp hmem
        have hadj : G.Adj p.1 p.2 := hTcl hu hv (fun h ↦ by rw [h] at hlt; omega)
        have hedge : (p.1.1, p.2.1) ∈ edges :=
          (hedges_iff (p.1.1, p.2.1)).mpr ⟨hlt, p.2.2, p.1.2, p.2.2, hadj⟩
        obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hedge
        refine ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · constructor
          · convert hu using 1; exact Fin.ext (congrArg Prod.fst heq)
          · convert hv using 1; exact Fin.ext (congrArg Prod.snd heq)
        · exact Prod.ext (Fin.ext (congrArg Prod.fst heq)) (Fin.ext (congrArg Prod.snd heq))
    have hpairsT_card : pairsT.card = t * (t - 1) / 2 := by
      let pairsT' : Finset (Fin n × Fin n) := (T ×ˢ T).filter fun p ↦ p.2.1 < p.1.1
      let diagT : Finset (Fin n × Fin n) := (T ×ˢ T).filter fun p ↦ p.1 = p.2
      have hswap : pairsT.card = pairsT'.card :=
        Finset.card_bij (fun p _ ↦ (p.2, p.1))
          (fun p hp ↦ by
            obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hp
            obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩)
          (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun p hp ↦ by
            obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hp
            obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
            exact ⟨(p.2, p.1),
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩, rfl⟩)
      have hdiag : diagT.card = t := by
        rw [← hTcard]
        refine Finset.card_bij (fun p _ ↦ p.1)
          (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
          (fun p₁ hp₁ p₂ hp₂ h ↦ by
            have h1 := (Finset.mem_filter.mp hp₁).2
            have h2 := (Finset.mem_filter.mp hp₂).2
            exact Prod.ext h (h1.symm.trans (h.trans h2)))
          (fun u hu ↦ ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hu⟩, rfl⟩, rfl⟩)
      have hpart : pairsT ∪ pairsT' ∪ diagT = T ×ˢ T := by
        ext ⟨u, v⟩
        simp only [Finset.mem_union, pairsT, pairsT', diagT, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro h
          rcases lt_trichotomy u.1 v.1 with h1 | h2 | h3
          · exact Or.inl (Or.inl ⟨h, h1⟩)
          · exact Or.inr ⟨h, Fin.ext h2⟩
          · exact Or.inl (Or.inr ⟨h, h3⟩)
      have hd1 : Disjoint pairsT pairsT' := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
      have hd2 : Disjoint (pairsT ∪ pairsT') diagT := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        have heq := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h | h
        · have := (Finset.mem_filter.mp h).2; rw [heq] at this; omega
        · have := (Finset.mem_filter.mp h).2; rw [heq] at this; omega
      have htot : pairsT.card + pairsT'.card + diagT.card = t * t := by
        rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hpart,
          Finset.card_product, hTcard]
      have hmul_eq : t * t = t * (t - 1) + t := by
        cases t with
        | zero => omega
        | succ t' => simp only [Nat.add_sub_cancel]; ring
      have := h2_choose t
      omega
    refine ⟨X, ?_, ?_⟩
    · rw [hX_card, hpairsT_card]
    · set HX : SimpleGraph (Fin n) := edgeSubgraph edges hedges_lt X
      obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      have hcard_comp : Fintype.card HX.ConnectedComponent ≥ 1 + (n - t) := by
        let f : Option {u : Fin n // u ∉ T} → HX.ConnectedComponent := fun o ↦
          match o with
          | none => HX.connectedComponentMk u0
          | some u => HX.connectedComponentMk u.1
        have hf_inj : Function.Injective f := by
          have hiso : ∀ u : Fin n, u ∉ T → ∀ v, HX.Reachable u v → u = v := by
            intro u hu v ⟨p⟩
            cases p with
            | nil => rfl
            | cons hadj _ =>
              obtain ⟨e, heX, h⟩ := hadj
              obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp heX).2
              rcases h with ⟨ha, _⟩ | ⟨_, ha⟩
              · exact absurd (by convert h1 using 1; exact Fin.ext ha.symm) hu
              · exact absurd (by convert h2 using 1; exact Fin.ext ha.symm) hu
          intro a b hab
          cases a with
          | none =>
            cases b with
            | none => rfl
            | some v =>
              have hreach : HX.Reachable v.1 u0 :=
                SimpleGraph.ConnectedComponent.eq.mp hab.symm
              exact absurd (hiso v.1 v.2 u0 hreach ▸ hu0) v.2
          | some u =>
            cases b with
            | none =>
              have hreach : HX.Reachable u.1 u0 := SimpleGraph.ConnectedComponent.eq.mp hab
              exact absurd (hiso u.1 u.2 u0 hreach ▸ hu0) u.2
            | some v =>
              have hreach : HX.Reachable u.1 v.1 := SimpleGraph.ConnectedComponent.eq.mp hab
              exact congrArg some (Subtype.ext (hiso u.1 u.2 v.1 hreach))
        have hle := Fintype.card_le_of_injective f hf_inj
        have hopt : Fintype.card (Option {u : Fin n // u ∉ T}) = 1 + (n - t) := by
          rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_fin,
            Fintype.card_coe, hTcard]
          omega
        omega
      rw [hX_card, hpairsT_card]
      omega
  · -- (`←`) High cyclomatic number forces a single component of size `t` with all `t(t-1)/2` edges.
    rintro ⟨X, hXle, hcyc⟩
    set HX : SimpleGraph (Fin n) := edgeSubgraph edges hedges_lt X
    let compV (C : HX.ConnectedComponent) : Finset (Fin n) :=
      Finset.univ.filter fun u ↦ HX.connectedComponentMk u = C
    let s (C : HX.ConnectedComponent) : ℕ := (compV C).card - 1
    have hcomp_pos : ∀ C : HX.ConnectedComponent, 1 ≤ (compV C).card := by
      intro C
      obtain ⟨u, rfl⟩ := C.exists_rep
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hsum_v : ∑ C : HX.ConnectedComponent, (compV C).card = n := by
      have hcard := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset HX.ConnectedComponent))
        (f := HX.connectedComponentMk) (fun _ _ ↦ Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at hcard
      exact hcard.symm
    have hsum_s : ∑ C : HX.ConnectedComponent, s C = n - Fintype.card HX.ConnectedComponent := by
      have hadd : (∑ C : HX.ConnectedComponent, s C) + Fintype.card HX.ConnectedComponent = n := by
        calc (∑ C : HX.ConnectedComponent, s C) + Fintype.card HX.ConnectedComponent
            = ∑ C : HX.ConnectedComponent, (s C + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
          _ = ∑ C : HX.ConnectedComponent, (compV C).card :=
              Finset.sum_congr rfl fun C _ ↦ Nat.sub_add_cancel (hcomp_pos C)
          _ = n := hsum_v
      omega
    -- Partition edges `X` by their connected component `compOf e`.
    let endU (e : Fin edges.length) : Fin n :=
      ⟨(edges[e.1]'e.2).1,
        lt_trans (hedges_lt _ (List.getElem_mem e.2)).1 (hedges_lt _ (List.getElem_mem e.2)).2⟩
    let endV (e : Fin edges.length) : Fin n :=
      ⟨(edges[e.1]'e.2).2, (hedges_lt _ (List.getElem_mem e.2)).2⟩
    let compOf (e : Fin edges.length) : HX.ConnectedComponent := HX.connectedComponentMk (endU e)
    let compE (C : HX.ConnectedComponent) : Finset (Fin edges.length) :=
      X.filter fun e ↦ compOf e = C
    have hsum_e : ∑ C : HX.ConnectedComponent, (compE C).card = X.card :=
      (Finset.card_eq_sum_card_fiberwise (f := compOf) (fun _ _ ↦ Finset.mem_univ _)).symm
    have hendV_comp : ∀ e ∈ X, HX.connectedComponentMk (endV e) = compOf e := fun e he ↦
      (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (G := HX)
        ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩).symm
    -- For every component `C`, `2 * |compE C| ≤ |compV C| * (|compV C| - 1) = s C * (s C + 1)`.
    have hcomp_edges_le : ∀ C : HX.ConnectedComponent,
        2 * (compE C).card ≤ s C * (s C + 1) := by
      intro C
      let dirPairs : Finset (Fin n × Fin n) := (compV C ×ˢ compV C).filter fun p ↦ p.1 ≠ p.2
      have hdir_card : dirPairs.card = (compV C).card * ((compV C).card - 1) := by
        have hdiag : ((compV C ×ˢ compV C).filter fun p ↦ p.1 = p.2).card = (compV C).card := by
          refine Finset.card_bij (fun p _ ↦ p.1)
            (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
            (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h
              ((Finset.mem_filter.mp hp₁).2.symm.trans (h.trans (Finset.mem_filter.mp hp₂).2)))
            (fun u hu ↦ ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hu⟩, rfl⟩, rfl⟩)
        have hadd := Finset.card_filter_add_card_filter_not
          (s := compV C ×ˢ compV C) (p := fun p : Fin n × Fin n ↦ p.1 = p.2)
        rw [Finset.card_product, hdiag] at hadd
        have hmul : (compV C).card * (compV C).card =
            (compV C).card * ((compV C).card - 1) + (compV C).card := by
          cases hcv : (compV C).card with
          | zero => simp
          | succ m => simp only [Nat.add_sub_cancel]; ring
        change ((compV C ×ˢ compV C).filter fun p ↦ ¬ p.1 = p.2).card = _
        omega
      let mapBoth : Bool × compE C → Fin n × Fin n := fun p ↦
        if p.1 then (endU p.2.1, endV p.2.1) else (endV p.2.1, endU p.2.1)
      have hmap_mem : ∀ p : Bool × compE C, mapBoth p ∈ dirPairs := by
        rintro ⟨b, ⟨e, heC⟩⟩
        obtain ⟨heX, hcomp⟩ := Finset.mem_filter.mp heC
        have huC : endU e ∈ compV C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomp⟩
        have hvC : endV e ∈ compV C :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hendV_comp e heX).trans hcomp⟩
        have hlt : (endU e).1 < (endV e).1 := (hedges_lt _ (List.getElem_mem e.2)).1
        have hne : endU e ≠ endV e := fun h ↦ by have := congrArg Fin.val h; omega
        cases b
        · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvC, huC⟩, hne.symm⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huC, hvC⟩, hne⟩
      have hmap_inj : Function.Injective mapBoth := by
        rintro ⟨b₁, ⟨e₁, _⟩⟩ ⟨b₂, ⟨e₂, _⟩⟩ h
        have hlt1 : (endU e₁).1 < (endV e₁).1 := (hedges_lt _ (List.getElem_mem e₁.2)).1
        have hlt2 : (endU e₂).1 < (endV e₂).1 := (hedges_lt _ (List.getElem_mem e₂.2)).1
        cases b₁ <;> cases b₂
        · have heq : edges[e₁.1]'e₁.2 = edges[e₂.1]'e₂.2 :=
            Prod.ext (congrArg (fun p : Fin n × Fin n ↦ p.2.1) h)
              (congrArg (fun p : Fin n × Fin n ↦ p.1.1) h)
          exact Prod.ext rfl (Subtype.ext (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)))
        · have h1 := congrArg (fun p : Fin n × Fin n ↦ p.1.1) h
          have h2 := congrArg (fun p : Fin n × Fin n ↦ p.2.1) h
          simp only [mapBoth, Bool.false_eq_true, ↓reduceIte] at h1 h2; omega
        · have h1 := congrArg (fun p : Fin n × Fin n ↦ p.1.1) h
          have h2 := congrArg (fun p : Fin n × Fin n ↦ p.2.1) h
          simp only [mapBoth, Bool.false_eq_true, ↓reduceIte] at h1 h2; omega
        · have heq : edges[e₁.1]'e₁.2 = edges[e₂.1]'e₂.2 :=
            Prod.ext (congrArg (fun p : Fin n × Fin n ↦ p.1.1) h)
              (congrArg (fun p : Fin n × Fin n ↦ p.2.1) h)
          exact Prod.ext rfl (Subtype.ext (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)))
      have hle : Fintype.card (Bool × compE C) ≤ dirPairs.card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_le_of_injective (fun p ↦ ⟨mapBoth p, hmap_mem p⟩)
          (fun a b h ↦ hmap_inj (congrArg Subtype.val h))
      rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, hdir_card] at hle
      have hcv_eq : (compV C).card = s C + 1 := (Nat.sub_add_cancel (hcomp_pos C)).symm
      rw [hcv_eq, Nat.add_sub_cancel] at hle
      nlinarith
    -- Sum `2 * |compE C| ≤ s C * (s C - 1) + 2 * s C` over all components.
    have hS_le : ∑ C : HX.ConnectedComponent, s C ≤ t - 1 := by
      have h1 : (t - 1) * (t - 2) / 2 + (n - Fintype.card HX.ConnectedComponent) ≤ X.card := by
        have hpos : 1 ≤ (t - 1) * (t - 2) / 2 := by
          have : 2 ≤ (t - 1) * (t - 2) := by
            have : 2 ≤ t - 1 := by omega
            have : 1 ≤ t - 2 := by omega
            nlinarith
          omega
        omega
      omega
    have h2X_le : 2 * X.card ≤
        (∑ C : HX.ConnectedComponent, s C * (s C - 1)) +
        2 * (∑ C : HX.ConnectedComponent, s C) := by
      have hid : ∀ a : ℕ, a * (a + 1) = a * (a - 1) + 2 * a := fun a ↦ by
        cases a with
        | zero => simp
        | succ a' => simp only [Nat.add_sub_cancel]; ring
      calc 2 * X.card
          = ∑ C : HX.ConnectedComponent, 2 * (compE C).card := by
            rw [← Finset.mul_sum, hsum_e]
        _ ≤ ∑ C : HX.ConnectedComponent, s C * (s C + 1) :=
            Finset.sum_le_sum fun C _ ↦ hcomp_edges_le C
        _ = ∑ C : HX.ConnectedComponent, (s C * (s C - 1) + 2 * s C) :=
            Finset.sum_congr rfl fun C _ ↦ hid (s C)
        _ = (∑ C : HX.ConnectedComponent, s C * (s C - 1)) +
            2 * (∑ C : HX.ConnectedComponent, s C) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hquad_ge : (t - 1) * (t - 2) ≤ ∑ C : HX.ConnectedComponent, s C * (s C - 1) := by
      have h2h := h2_choose (t - 1)
      have hsub : t - 1 - 1 = t - 2 := by omega
      rw [hsub] at h2h
      omega
    -- Some component `Cstar` must satisfy `s Cstar ≥ t - 1`.
    have hex_big : ∃ Cstar : HX.ConnectedComponent, t - 1 ≤ s Cstar := by
      by_contra hsmall
      push Not at hsmall
      have hterm_le : ∀ C : HX.ConnectedComponent, s C * (s C - 1) ≤ s C * (t - 3) := fun C ↦ by
        have hlt := hsmall C
        cases hsc : s C with
        | zero => simp
        | succ m =>
          have : m ≤ t - 3 := by omega
          exact Nat.mul_le_mul_left _ (by omega)
      have hsum_lt : ∑ C : HX.ConnectedComponent, s C * (s C - 1) ≤ (t - 1) * (t - 3) :=
        (Finset.sum_le_sum fun C _ ↦ hterm_le C).trans
          (by rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ hS_le)
      have hstrict : (t - 1) * (t - 3) < (t - 1) * (t - 2) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    obtain ⟨Cstar, hCstar_ge⟩ := hex_big
    have hCstar_le : s Cstar ≤ ∑ C : HX.ConnectedComponent, s C :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ Cstar)
    have hCstar_eq : s Cstar = t - 1 := le_antisymm (hCstar_le.trans hS_le) hCstar_ge
    have hS_eq : ∑ C : HX.ConnectedComponent, s C = t - 1 :=
      le_antisymm hS_le (hCstar_eq ▸ hCstar_le)
    have hother_zero : ∀ C : HX.ConnectedComponent, C ≠ Cstar → s C = 0 := by
      intro C hne
      have hle : s C + s Cstar ≤ ∑ D : HX.ConnectedComponent, s D := by
        have hsub : ({C, Cstar} : Finset HX.ConnectedComponent) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg (f := s) hsub
          (fun _ _ _ ↦ Nat.zero_le _)
        rwa [Finset.sum_pair hne] at hsum2
      omega
    have hother_edges : ∀ C : HX.ConnectedComponent, C ≠ Cstar → (compE C).card = 0 := by
      intro C hne
      have h := hcomp_edges_le C
      rw [hother_zero C hne] at h
      omega
    have hCstar_edges : (compE Cstar).card = X.card := by
      rw [← hsum_e]
      symm
      exact Finset.sum_eq_single Cstar (fun C _ hne ↦ hother_edges C hne)
        (fun h ↦ absurd (Finset.mem_univ _) h)
    have hX_ge : t * (t - 1) / 2 ≤ X.card := by
      have hpos : 1 ≤ (t - 1) * (t - 2) / 2 := by
        have : 2 ≤ (t - 1) * (t - 2) := by
          have : 2 ≤ t - 1 := by omega
          have : 1 ≤ t - 2 := by omega
          nlinarith
        omega
      have hle_div : t - 1 ≤ t * (t - 1) / 2 := by
        have : 2 * (t - 1) ≤ t * (t - 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      omega
    have hCstar_v : (compV Cstar).card = t := by
      have hpos := hcomp_pos Cstar
      have hsc : (compV Cstar).card - 1 = t - 1 := hCstar_eq
      omega
    -- `compV Cstar` has `t` vertices and `t(t-1)/2` edges in `X ⊆ E(G)`, so it is a `t`-clique.
    refine ⟨compV Cstar, ?_, hCstar_v⟩
    intro u hu v hv huv
    have hu' : u ∈ compV Cstar := hu
    have hv' : v ∈ compV Cstar := hv
    let pairsC : Finset (Fin n × Fin n) :=
      (compV Cstar ×ˢ compV Cstar).filter fun p ↦ p.1.1 < p.2.1
    let toPair : Fin edges.length → Fin n × Fin n := fun e ↦ (endU e, endV e)
    have himg_sub : (compE Cstar).image toPair ⊆ pairsC := by
      intro p hp
      obtain ⟨e, heC, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨heX, hcomp⟩ := Finset.mem_filter.mp heC
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomp⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hendV_comp e heX).trans hcomp⟩⟩,
        (hedges_lt _ (List.getElem_mem e.2)).1⟩
    have himg_card : ((compE Cstar).image toPair).card = (compE Cstar).card :=
      Finset.card_image_of_injective _ fun e₁ e₂ h ↦ by
        have heq : edges[e₁.1]'e₁.2 = edges[e₂.1]'e₂.2 :=
          Prod.ext (congrArg (fun p : Fin n × Fin n ↦ p.1.1) h)
            (congrArg (fun p : Fin n × Fin n ↦ p.2.1) h)
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
    have hpairsC_card : pairsC.card = t * (t - 1) / 2 := by
      let pairsC' : Finset (Fin n × Fin n) :=
        (compV Cstar ×ˢ compV Cstar).filter fun p ↦ p.2.1 < p.1.1
      let diagC : Finset (Fin n × Fin n) :=
        (compV Cstar ×ˢ compV Cstar).filter fun p ↦ p.1 = p.2
      have hswap : pairsC.card = pairsC'.card :=
        Finset.card_bij (fun p _ ↦ (p.2, p.1))
          (fun p hp ↦ by
            obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hp
            obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩)
          (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun p hp ↦ by
            obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hp
            obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
            exact ⟨(p.2, p.1),
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩, rfl⟩)
      have hdiag : diagC.card = t := by
        rw [← hCstar_v]
        refine Finset.card_bij (fun p _ ↦ p.1)
          (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
          (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h
            ((Finset.mem_filter.mp hp₁).2.symm.trans (h.trans (Finset.mem_filter.mp hp₂).2)))
          (fun w hw ↦ ⟨(w, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw, hw⟩, rfl⟩, rfl⟩)
      have hpart : pairsC ∪ pairsC' ∪ diagC = compV Cstar ×ˢ compV Cstar := by
        ext ⟨a, b⟩
        simp only [Finset.mem_union, pairsC, pairsC', diagC, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro h
          rcases lt_trichotomy a.1 b.1 with h1 | h2 | h3
          · exact Or.inl (Or.inl ⟨h, h1⟩)
          · exact Or.inr ⟨h, Fin.ext h2⟩
          · exact Or.inl (Or.inr ⟨h, h3⟩)
      have hd1 : Disjoint pairsC pairsC' := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
      have hd2 : Disjoint (pairsC ∪ pairsC') diagC := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        have heq := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h | h
        · have := (Finset.mem_filter.mp h).2; rw [heq] at this; omega
        · have := (Finset.mem_filter.mp h).2; rw [heq] at this; omega
      have htot : pairsC.card + pairsC'.card + diagC.card = t * t := by
        rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hpart,
          Finset.card_product, hCstar_v]
      have hmul_eq : t * t = t * (t - 1) + t := by
        cases t with
        | zero => omega
        | succ t' => simp only [Nat.add_sub_cancel]; ring
      have := h2_choose t
      omega
    have himg_eq : (compE Cstar).image toPair = pairsC :=
      Finset.eq_of_subset_of_card_le himg_sub (by omega)
    rcases lt_or_gt_of_ne (fun h ↦ huv (Fin.ext h)) with hlt | hgt
    · have hmem : (u, v) ∈ (compE Cstar).image toPair :=
        himg_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu', hv'⟩, hlt⟩
      obtain ⟨e, _, heq⟩ := Finset.mem_image.mp hmem
      have h1 := congrArg (fun p : Fin n × Fin n ↦ p.1.1) heq
      have h2 := congrArg (fun p : Fin n × Fin n ↦ p.2.1) heq
      obtain ⟨_, _, _, _, hadj⟩ := (hedges_iff (edges[e.1]'e.2)).mp (List.getElem_mem e.2)
      convert hadj using 1
      · exact Fin.ext h1.symm
      · exact Fin.ext h2.symm
    · have hmem : (v, u) ∈ (compE Cstar).image toPair :=
        himg_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv', hu'⟩, hgt⟩
      obtain ⟨e, _, heq⟩ := Finset.mem_image.mp hmem
      have h1 := congrArg (fun p : Fin n × Fin n ↦ p.1.1) heq
      have h2 := congrArg (fun p : Fin n × Fin n ↦ p.2.1) heq
      obtain ⟨_, _, _, _, hadj⟩ := (hedges_iff (edges[e.1]'e.2)).mp (List.getElem_mem e.2)
      exact (show G.Adj v u by
        convert hadj using 1
        · exact Fin.ext h1.symm
        · exact Fin.ext h2.symm).symm

/-- Soundness and completeness of `cliqueToBinaryRankRed`. -/
theorem cliqueToBinaryRankRed_mem_iff (x : CliqueInstance) :
    x ∈ Clique ↔ cliqueToBinaryRankRed x ∈ BinaryRankReduction := by
  classical
  rcases x with ⟨G, m⟩
  unfold cliqueToBinaryRankRed
  dsimp only
  set vs := G.distinctVertices
  set n := vs.length
  by_cases hm0 : m == 0
  · simp only [hm0, ↓reduceIte]
    have hm0' : m = 0 := by simpa using hm0
    subst hm0'
    exact iff_of_true (mem_Clique_iff.mpr ⟨∅, by simp, by simp⟩) yesBinaryRankRed_mem
  simp only [hm0, Bool.false_eq_true, ↓reduceIte]
  by_cases hlt : decide (n < m) = true
  · simp only [hlt, ↓reduceIte]
    have hlt' : n < m := decide_eq_true_eq.mp hlt
    refine iff_of_false ?_ noBinaryRankRed_not_mem
    intro hx
    obtain ⟨S, hSsub, _, hScard⟩ := mem_Clique_iff.mp hx
    dsimp only at hSsub hScard
    have hle : S.card ≤ G.vertices.toFinset.card :=
      Finset.card_le_card fun v hv ↦ List.mem_toFinset.mpr (hSsub v hv)
    have hlen : n = G.vertices.toFinset.card := G.length_distinctVertices
    omega
  simp only [hlt, Bool.false_eq_true, ↓reduceIte]
  have hmn : m ≤ n := Nat.le_of_not_lt (by simpa [decide_eq_true_eq] using hlt)
  by_cases hm1 : m == 1
  · simp only [hm1, ↓reduceIte]
    have hm1' : m = 1 := by simpa using hm1
    subst hm1'
    refine iff_of_true ?_ yesBinaryRankRed_mem
    have hne : vs ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨v, tl, hvs⟩ := List.exists_cons_of_ne_nil hne
    have hv_mem : v ∈ G.vertices := by
      apply G.mem_distinctVertices.mp
      change v ∈ vs
      rw [hvs]
      exact List.mem_cons_self ..
    exact mem_Clique_iff.mpr ⟨{v}, fun w hw ↦ by rwa [Finset.mem_singleton.mp hw],
      by simp [SimpleGraph.isNClique_iff]⟩
  simp only [hm1, Bool.false_eq_true, ↓reduceIte]
  by_cases hm2 : m == 2
  · simp only [hm2, ↓reduceIte]
    have hm2' : m = 2 := by simpa using hm2
    subst hm2'
    by_cases hemp : (graphIndexedEdges G vs).isEmpty = true
    · simp only [hemp, ↓reduceIte]
      have hnil : graphIndexedEdges G vs = [] := List.isEmpty_iff.mp hemp
      refine iff_of_false ?_ noBinaryRankRed_not_mem
      intro hx
      obtain ⟨S, hSsub, hScl, hScard⟩ := mem_Clique_iff.mp hx
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hScard
      have ha_vs : a ∈ vs := G.mem_distinctVertices.mpr (hSsub a (by simp))
      have hb_vs : b ∈ vs := G.mem_distinctVertices.mpr (hSsub b (by simp))
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha_vs
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb_vs
      have hij : i ≠ j := fun h ↦ hab (by subst h; rfl)
      have hadj : G.toSimpleGraph.Adj vs[i] vs[j] := hScl (by simp) (by simp) hab
      have hmem : (min i j, max i j) ∈ graphIndexedEdges G vs := by
        rw [mem_graphIndexedEdges_iff]
        rcases lt_or_gt_of_ne hij with h | h
        · simp only [min_eq_left h.le, max_eq_right h.le, List.getD_eq_getElem _ _ hi,
            List.getD_eq_getElem _ _ hj]
          exact ⟨h, hj, hadj⟩
        · simp only [min_eq_right h.le, max_eq_left h.le, List.getD_eq_getElem _ _ hi,
            List.getD_eq_getElem _ _ hj]
          exact ⟨h, hi, hadj.symm⟩
      simp [hnil] at hmem
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      refine iff_of_true ?_ yesBinaryRankRed_mem
      have hne : graphIndexedEdges G vs ≠ [] := fun h ↦ hemp (List.isEmpty_iff.mpr h)
      obtain ⟨⟨u, v⟩, tl, heq⟩ := List.exists_cons_of_ne_nil hne
      have hmem : (u, v) ∈ graphIndexedEdges G vs := heq ▸ List.mem_cons_self ..
      obtain ⟨huv, hv, hadj⟩ := (mem_graphIndexedEdges_iff G vs (u, v)).mp hmem
      have hu : u < vs.length := lt_trans huv hv
      rw [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv] at hadj
      have hne_v : vs[u]'hu ≠ vs[v]'hv := fun h ↦ hadj.ne h
      refine mem_Clique_iff.mpr ⟨{vs[u]'hu, vs[v]'hv}, fun w hw ↦ ?_, ?_, Finset.card_pair hne_v⟩
      · rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact G.mem_distinctVertices.mp (List.getElem_mem hu)
        · rw [Finset.mem_singleton.mp hw']
          exact G.mem_distinctVertices.mp (List.getElem_mem hv)
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact hadj
        · exact hadj.symm
        · exact absurd rfl hab
  simp only [hm2, Bool.false_eq_true, ↓reduceIte]
  have hm3 : 3 ≤ m := by
    have h0 : m ≠ 0 := by simpa using hm0
    have h1 : m ≠ 1 := by simpa using hm1
    have h2 : m ≠ 2 := by simpa using hm2
    omega
  rw [min_eq_right hmn]
  set edges := graphIndexedEdges G vs
  set pivots := rrefBinary edges.length (incidenceRows n edges)
  set d := (freeColsOf edges.length pivots).length
  set cols := kernelBasisCols edges.length pivots
  have hinc_len : (incidenceRows n edges).length = n := by simp [incidenceRows]
  let Gfin : SimpleGraph (Fin n) :=
    { Adj := fun u v ↦ G.toSimpleGraph.Adj (vs.getD u.1 0) (vs.getD v.1 0)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ h.ne rfl⟩ }
  have hcl_iff : ({ graph := G, m := m } : CliqueInstance) ∈ Clique ↔
      ∃ T : Finset (Fin n), Gfin.IsNClique m T := by
    rw [mem_Clique_iff]
    constructor
    · rintro ⟨S, hSsub, hScl, hScard⟩
      dsimp only at hSsub hScl hScard
      have hidx : ∀ v ∈ S, ∃ i : Fin n, vs.getD i.1 0 = v := fun v hv ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (G.mem_distinctVertices.mpr (hSsub v hv))
        exact ⟨⟨i, hi⟩, List.getD_eq_getElem _ _ hi⟩
      let T : Finset (Fin n) := Finset.univ.filter fun i ↦ vs.getD i.1 0 ∈ S
      have hTcard : T.card = m := by
        rw [← hScard]
        refine Finset.card_bij (fun i _ ↦ vs.getD i.1 0)
          (fun i hi ↦ (Finset.mem_filter.mp hi).2)
          (fun i₁ _ i₂ _ h ↦ by
            rw [List.getD_eq_getElem _ _ i₁.2, List.getD_eq_getElem _ _ i₂.2] at h
            exact Fin.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp h))
          (fun v hv ↦ by
            obtain ⟨i, hi⟩ := hidx v hv
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm ▸ hv⟩, hi⟩)
      refine ⟨T, fun i hi j hj hij ↦ ?_, hTcard⟩
      have hne_v : vs.getD i.1 0 ≠ vs.getD j.1 0 := fun h ↦ by
        rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2] at h
        exact hij (Fin.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp h))
      exact hScl (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 hne_v
    · rintro ⟨T, hTcl, hTcard⟩
      let S : Finset ℕ := T.image fun i ↦ vs.getD i.1 0
      have hinj : Function.Injective fun i : Fin n ↦ vs.getD i.1 0 := fun i₁ i₂ h ↦ by
        dsimp only at h
        rw [List.getD_eq_getElem _ _ i₁.2, List.getD_eq_getElem _ _ i₂.2] at h
        exact Fin.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp h)
      refine ⟨S, fun v hv ↦ ?_, fun a ha b hb hab ↦ ?_,
        by rw [Finset.card_image_of_injective _ hinj, hTcard]⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
        rw [List.getD_eq_getElem _ _ i.2]
        exact G.mem_distinctVertices.mp (List.getElem_mem i.2)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        exact hTcl hi hj fun h ↦ hab (congrArg (fun k : Fin n ↦ vs.getD k.1 0) h)
  have hedges_iff : ∀ uv : ℕ × ℕ, uv ∈ edges ↔ uv.1 < uv.2 ∧ uv.2 < n ∧
      ∃ (h1 : uv.1 < n) (h2 : uv.2 < n), Gfin.Adj ⟨uv.1, h1⟩ ⟨uv.2, h2⟩ := fun uv ↦ by
    rw [mem_graphIndexedEdges_iff]
    exact ⟨fun ⟨h1, h2, hadj⟩ ↦ ⟨h1, h2, lt_trans h1 h2, h2, hadj⟩,
      fun ⟨h1, h2, _, _, hadj⟩ ↦ ⟨h1, h2, hadj⟩⟩
  have hedges_lt : ∀ uv ∈ edges, uv.1 < uv.2 ∧ uv.2 < n := fun uv h ↦
    ⟨((mem_graphIndexedEdges_iff G vs uv).mp h).1, ((mem_graphIndexedEdges_iff G vs uv).mp h).2.1⟩
  rw [hcl_iff,
    clique_iff_cyclomatic_ge hm3 hmn Gfin edges (nodup_graphIndexedEdges G vs) hedges_iff hedges_lt,
    mem_binaryRankReduction_iff]
  obtain ⟨hcols_len, _, _, hdrop⟩ := kernelBasisCols_rank_drop edges.length (incidenceRows n edges)
  let eFin : Fin edges.length ≃ Fin cols.length := finCongr hcols_len.symm
  constructor
  · rintro ⟨X, hXcard, hcyc⟩
    refine ⟨X.map eFin.toEmbedding, by simpa using hXcard, ?_⟩
    have hX'_eq : (X.map eFin.toEmbedding : Set (Fin cols.length)) =
        {e | ⟨e.1, hcols_len ▸ e.2⟩ ∈ X} := by
      ext e
      simp only [Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding, Set.mem_ofPred_eq, eFin]
      refine ⟨fun ⟨a, ha, h⟩ ↦ ?_,
        fun h ↦ ⟨⟨e.1, hcols_len ▸ e.2⟩, h, Fin.ext rfl⟩⟩
      have hval : a.1 = e.1 := congrArg Fin.val h
      have hae : a = ⟨e.1, hcols_len ▸ e.2⟩ := Fin.ext hval
      rwa [← hae]
    rw [hX'_eq, hdrop X]
    have hrank_eq :
        Matrix.rank (Matrix.of fun (r : Fin (incidenceRows n edges).length) (e : X) ↦
          rowVecZ2 edges.length ((incidenceRows n edges)[r.1]'r.2) e.1) =
        Matrix.rank (Matrix.of fun (u : Fin n) (e : X) ↦
          rowVecZ2 edges.length
            ((incidenceRows n edges)[u.1]'(by simp [incidenceRows])) e.1) := by
      have hre : (Matrix.of fun (r : Fin (incidenceRows n edges).length) (e : X) ↦
          rowVecZ2 edges.length ((incidenceRows n edges)[r.1]'r.2) e.1) =
        (Matrix.of fun (u : Fin n) (e : X) ↦
          rowVecZ2 edges.length
            ((incidenceRows n edges)[u.1]'(by simp [incidenceRows])) e.1).submatrix
          (finCongr hinc_len) (Equiv.refl X) := by
        ext r e; rfl
      rw [hre]
      exact Matrix.rank_submatrix _ (finCongr hinc_len) (Equiv.refl X)
    rw [hrank_eq, incidence_submatrix_rank_eq_sub_components edges hedges_lt X]
    exact hcyc
  · rintro ⟨Y, hYcard, hrank_drop⟩
    let X : Finset (Fin edges.length) := Y.map eFin.symm.toEmbedding
    have hX'_eq : (Y : Set (Fin cols.length)) =
        {e | ⟨e.1, hcols_len ▸ e.2⟩ ∈ X} := by
      ext e
      simp only [X, Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding, Set.mem_ofPred_eq, eFin]
      refine ⟨fun h ↦ ⟨e, h, Fin.ext rfl⟩, fun ⟨a, ha, h⟩ ↦ ?_⟩
      have hae : a = e := Fin.ext (by simpa using congrArg Fin.val h)
      rwa [← hae]
    refine ⟨X, by simpa [X] using hYcard, ?_⟩
    rw [hX'_eq, hdrop X] at hrank_drop
    have hrank_eq :
        Matrix.rank (Matrix.of fun (r : Fin (incidenceRows n edges).length) (e : X) ↦
          rowVecZ2 edges.length ((incidenceRows n edges)[r.1]'r.2) e.1) =
        Matrix.rank (Matrix.of fun (u : Fin n) (e : X) ↦
          rowVecZ2 edges.length
            ((incidenceRows n edges)[u.1]'(by simp [incidenceRows])) e.1) := by
      have hre : (Matrix.of fun (r : Fin (incidenceRows n edges).length) (e : X) ↦
          rowVecZ2 edges.length ((incidenceRows n edges)[r.1]'r.2) e.1) =
        (Matrix.of fun (u : Fin n) (e : X) ↦
          rowVecZ2 edges.length
            ((incidenceRows n edges)[u.1]'(by simp [incidenceRows])) e.1).submatrix
          (finCongr hinc_len) (Equiv.refl X) := by
        ext r e; rfl
      rw [hre]
      exact Matrix.rank_submatrix _ (finCongr hinc_len) (Equiv.refl X)
    rw [hrank_eq, incidence_submatrix_rank_eq_sub_components edges hedges_lt X] at hrank_drop
    exact hrank_drop

section PolyTimeCliqueRed

attribute [local irreducible] ComputableInPolyTime rrefBinary freeColsOf kernelBasisCols

private theorem computableInPolyTime_graphIndexedEdges :
    ComputableInPolyTime
      (fun x : CliqueInstance ↦ graphIndexedEdges x.graph x.graph.distinctVertices)
      encCliqueInstance (encList (encPair encUnary encUnary)) := by
  unfold graphIndexedEdges
  have hvs : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph.distinctVertices)
      encCliqueInstance (encList encNat) := by fun_prop
  have hn : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph.distinctVertices.length)
      encCliqueInstance encUnary := (ComputableInPolyTime.length encNat).comp hvs
  have hr : ComputableInPolyTime
      (fun x : CliqueInstance ↦ List.range x.graph.distinctVertices.length)
      encCliqueInstance (encList encUnary) := ComputableInPolyTime.unary_range' hn
  refine ComputableInPolyTime.flatMapWithInput hr ?_
  let encQ := encPair encCliqueInstance encUnary
  have hr_q : ComputableInPolyTime
      (fun q : CliqueInstance × ℕ ↦ List.range q.1.graph.distinctVertices.length)
      encQ (encList encUnary) := hr.comp (ComputableInPolyTime.fst encCliqueInstance encUnary)
  have hfilt : ComputableInPolyTime
      (fun q : CliqueInstance × ℕ ↦
        (List.range q.1.graph.distinctVertices.length).filter fun v ↦
          decide (q.2 < v) &&
            q.1.graph.adjBool (q.1.graph.distinctVertices.getD q.2 0)
              (q.1.graph.distinctVertices.getD v 0))
      encQ (encList encUnary) :=
    ComputableInPolyTime.filterWithInput hr_q (by fun_prop)
  exact ComputableInPolyTime.mapWithInput hfilt (by fun_prop)

private theorem computableInPolyTime_incidenceRows :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) ↦ incidenceRows p.1 p.2)
      (encPair encUnary (encList (encPair encUnary encUnary))) (encList encBits) := by
  unfold incidenceRows
  let encIn := encPair encUnary (encList (encPair encUnary encUnary))
  have hr : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) ↦ List.range p.1)
      encIn (encList encUnary) :=
    ComputableInPolyTime.unary_range' (ComputableInPolyTime.fst encUnary _)
  refine ComputableInPolyTime.mapWithInput hr ?_
  let encQ := encPair encIn encUnary
  have hedges : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × ℕ ↦ q.1.2)
      encQ (encList (encPair encUnary encUnary)) :=
    (ComputableInPolyTime.snd encUnary _).comp (ComputableInPolyTime.fst encIn encUnary)
  exact ComputableInPolyTime.listToBits.comp
    (ComputableInPolyTime.mapWithInput hedges (by fun_prop))

attribute [local irreducible] graphIndexedEdges incidenceRows in
/-- Polynomial-time computability of `cliqueToBinaryRankRed`. -/
theorem computableInPolyTime_cliqueToBinaryRankRed :
    ComputableInPolyTime cliqueToBinaryRankRed encCliqueInstance encBinaryRankRedInstance := by
  have hvs : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph.distinctVertices)
      encCliqueInstance (encList encNat) := by fun_prop
  have hn : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph.distinctVertices.length)
      encCliqueInstance encUnary := (ComputableInPolyTime.length encNat).comp hvs
  have hn_bin : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph.distinctVertices.length)
      encCliqueInstance encNat := ComputableInPolyTime.unary_to_binary.comp hn
  have hm_bin : ComputableInPolyTime (fun x : CliqueInstance ↦ x.m)
      encCliqueInstance encNat := by fun_prop
  have hedges : ComputableInPolyTime
      (fun x : CliqueInstance ↦ graphIndexedEdges x.graph x.graph.distinctVertices)
      encCliqueInstance (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_graphIndexedEdges
  have hm_u : ComputableInPolyTime
      (fun x : CliqueInstance ↦ (graphIndexedEdges x.graph x.graph.distinctVertices).length)
      encCliqueInstance encUnary :=
    (ComputableInPolyTime.length (encPair encUnary encUnary)).comp hedges
  have hinc : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        incidenceRows x.graph.distinctVertices.length
          (graphIndexedEdges x.graph x.graph.distinctVertices))
      encCliqueInstance (encList encBits) :=
    computableInPolyTime_incidenceRows.comp (hn.prod hedges)
  have hpivs : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        rrefBinary (graphIndexedEdges x.graph x.graph.distinctVertices).length
          (incidenceRows x.graph.distinctVertices.length
            (graphIndexedEdges x.graph x.graph.distinctVertices)))
      encCliqueInstance (encList encPivot) :=
    computableInPolyTime_rrefBinary.comp (hm_u.prod hinc)
  have hd : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        (freeColsOf (graphIndexedEdges x.graph x.graph.distinctVertices).length
          (rrefBinary (graphIndexedEdges x.graph x.graph.distinctVertices).length
            (incidenceRows x.graph.distinctVertices.length
              (graphIndexedEdges x.graph x.graph.distinctVertices)))).length)
      encCliqueInstance encUnary :=
    (ComputableInPolyTime.length encUnary).comp
      (computableInPolyTime_freeColsOf.comp (hm_u.prod hpivs))
  have hcols : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        kernelBasisCols (graphIndexedEdges x.graph x.graph.distinctVertices).length
          (rrefBinary (graphIndexedEdges x.graph x.graph.distinctVertices).length
            (incidenceRows x.graph.distinctVertices.length
              (graphIndexedEdges x.graph x.graph.distinctVertices))))
      encCliqueInstance (encList encBits) :=
    computableInPolyTime_kernelBasisCols.comp (hm_u.prod hpivs)
  have ht : ComputableInPolyTime (fun x : CliqueInstance ↦ min x.graph.distinctVertices.length x.m)
      encCliqueInstance encUnary :=
    ComputableInPolyTime.binary_min_unary' hn hm_bin
  have hh : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        let t := min x.graph.distinctVertices.length x.m
        (t - 1) * (t - 2) / 2)
      encCliqueInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.unary_div_const 2).comp (by fun_prop))
  have hk' : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        let t := min x.graph.distinctVertices.length x.m
        t * (t - 1) / 2)
      encCliqueInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.unary_div_const 2).comp (by fun_prop))
  have hmain : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        let t := min x.graph.distinctVertices.length x.m
        let edges := graphIndexedEdges x.graph x.graph.distinctVertices
        let pivots := rrefBinary edges.length (incidenceRows x.graph.distinctVertices.length edges)
        (((freeColsOf edges.length pivots).length, kernelBasisCols edges.length pivots),
          ((t - 1) * (t - 2) / 2, t * (t - 1) / 2)))
      encCliqueInstance encBinaryRankRedInstance :=
    (hd.prod hcols).prod (hh.prod hk')
  have hisEmpty : ComputableInPolyTime
      (fun x : CliqueInstance ↦ (graphIndexedEdges x.graph x.graph.distinctVertices).isEmpty)
      encCliqueInstance encBool := by
    have heq : (fun x : CliqueInstance ↦
        (graphIndexedEdges x.graph x.graph.distinctVertices).isEmpty) =
        fun x ↦ (graphIndexedEdges x.graph x.graph.distinctVertices).length == 0 := by
      funext x; cases graphIndexedEdges x.graph x.graph.distinctVertices <;> rfl
    rw [heq]
    fun_prop
  have hm0 : ComputableInPolyTime (fun x : CliqueInstance ↦ x.m == 0)
      encCliqueInstance encBool := by fun_prop
  have hm1 : ComputableInPolyTime (fun x : CliqueInstance ↦ x.m == 1)
      encCliqueInstance encBool := by fun_prop
  have hm2 : ComputableInPolyTime (fun x : CliqueInstance ↦ x.m == 2)
      encCliqueInstance encBool := by fun_prop
  have hlt : ComputableInPolyTime
      (fun x : CliqueInstance ↦ decide (x.graph.distinctVertices.length < x.m))
      encCliqueInstance encBool := by fun_prop
  have hyes : ComputableInPolyTime (fun _ : CliqueInstance ↦ yesBinaryRankRed)
      encCliqueInstance encBinaryRankRedInstance := ComputableInPolyTime.const _
  have hno : ComputableInPolyTime (fun _ : CliqueInstance ↦ noBinaryRankRed)
      encCliqueInstance encBinaryRankRedInstance := ComputableInPolyTime.const _
  exact ComputableInPolyTime.ite' hm0 hyes <|
    ComputableInPolyTime.ite' hlt hno <|
      ComputableInPolyTime.ite' hm1 hyes <|
        ComputableInPolyTime.ite' hm2 (ComputableInPolyTime.ite' hisEmpty hno hyes) hmain

end PolyTimeCliqueRed

/-- Parameter bound of `cliqueToBinaryRankRed`: output budget `k' ≤ x.m * x.m`. -/
private theorem cliqueToBinaryRankRed_param_le (x : CliqueInstance) :
    (cliqueToBinaryRankRed x).2.2 ≤ x.m * x.m := by
  unfold cliqueToBinaryRankRed
  dsimp only
  split_ifs
  all_goals try exact Nat.zero_le _
  have hle : min x.graph.distinctVertices.length x.m ≤ x.m := Nat.min_le_right _ _
  have h1 : min x.graph.distinctVertices.length x.m *
      (min x.graph.distinctVertices.length x.m - 1) ≤ x.m * x.m :=
    Nat.mul_le_mul hle (Nat.sub_le_of_le_add (by omega))
  exact (Nat.div_le_self _ 2).trans h1

/-- `BinaryRankReduction` parameterized by `k` is `W[1]`-hard (Fomin et al. 2018). -/
theorem binaryRankReduction_wHard :
    WHard 1 encBinaryRankRedInstance (·.2.2) BinaryRankReduction :=
  Clique_wHard.trans <|
    FPTReducible.of_computableInPolyTime computableInPolyTime_cliqueToBinaryRankRed
      (h := fun k ↦ k * k) cliqueToBinaryRankRed_param_le cliqueToBinaryRankRed_mem_iff

/-- `BinaryRankReduction` is `NP`-hard. -/
theorem binaryRankReduction_npHard :
    NPHard encBinaryRankRedInstance BinaryRankReduction :=
  Clique_npHard.trans
    ⟨cliqueToBinaryRankRed, computableInPolyTime_cliqueToBinaryRankRed,
      cliqueToBinaryRankRed_mem_iff⟩

end BinaryRankReduction

end Papers.arxiv_2506_22010
