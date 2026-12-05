module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jona Dirks, Nicole Schirrmacher, Sebastian
   Siebertz, Alexandre Vigny, "Weighted Treedepth is NP-complete on Graphs of Bounded Degree",
   arXiv:2510.18584, https://arxiv.org/abs/2510.18584. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.Graph.VertexColors
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Papers.arxiv_2510_18584.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD

/-!
# Encoded Decision Problems and NP Membership for Weighted Treedepth

This module defines the computational decision problems and binary/unary encodings for unweighted
and weighted treedepth (including chordal, bounded-degree, and polynomially bounded weight
restrictions) on `Cslib.Complexity.Graph`, and proves `NP` containment (`WeightedTreedepth.mem_NP`,
`WeightedTreedepthMaxDeg.mem_NP`).

## Main definitions

* `Papers.arxiv_2510_18584.TreedepthInstance`, `Papers.arxiv_2510_18584.UnweightedTreedepth`,
  `Papers.arxiv_2510_18584.UnweightedTreedepthChordal`
* `Papers.arxiv_2510_18584.WeightedGraphInstance`, `Papers.arxiv_2510_18584.WeightedTreedepth`,
  `Papers.arxiv_2510_18584.WeightedTreedepthPolyBounded`,
  `Papers.arxiv_2510_18584.WeightedTreedepthChordal`,
  `Papers.arxiv_2510_18584.WeightedTreedepthMaxDeg`
* `Papers.arxiv_2510_18584.WeightedTreedepth.verifier`,
  `Papers.arxiv_2510_18584.maxDegreeLeBool`

## Main results

* `Papers.arxiv_2510_18584.WeightedTreedepth.mem_NP`: `WeightedTreedepth` belongs to `NP`.
* `Papers.arxiv_2510_18584.WeightedTreedepthMaxDeg.mem_NP`: bounded-degree `WeightedTreedepth`
  belongs to `NP`.

## References

* J. Dirks, N. Schirrmacher, S. Siebertz, A. Vigny, *Weighted Treedepth is NP-complete on Graphs of
  Bounded Degree*, arXiv:2510.18584 (2026).
-/

public section

namespace Papers.arxiv_2510_18584

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

/-- An instance `(graph, k)` of unweighted **Treedepth**. -/
@[ext]
structure TreedepthInstance where
  /-- The input graph. -/
  graph : Graph
  /-- The target treedepth bound. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `TreedepthInstance`. -/
enc_structure encTreedepthInstance : TreedepthInstance where
  graph : encGraph,
  k : encNat

attribute [local fun_prop] encTreedepthInstance_graph_polyTime
  encTreedepthInstance_k_polyTime encTreedepthInstance_mk_polyTime

/-- The unweighted **Treedepth** decision problem: does `G` have treedepth at most `k`? -/
def UnweightedTreedepth : Set TreedepthInstance :=
  {x | treedepth x.graph.induced ≤ x.k}

/-- Unweighted **Treedepth** restricted to chordal graphs. -/
def UnweightedTreedepthChordal : Set TreedepthInstance :=
  {x | x.graph.induced.IsChordal ∧ treedepth x.graph.induced ≤ x.k}

/-- An instance `(graph, weights, k)` of **Weighted Treedepth**, where `weights` lists vertex
weights parallel to `graph.vertices` (read via `Cslib.Complexity.colorOf`). -/
@[ext]
structure WeightedGraphInstance where
  /-- The input graph. -/
  graph : Graph
  /-- Vertex weights parallel to `graph.vertices`. -/
  weights : List ℕ
  /-- The target weighted treedepth bound. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `WeightedGraphInstance`. -/
enc_structure encWeightedGraphInstance : WeightedGraphInstance where
  graph : encGraph,
  weights : (encList encNat),
  k : encNat

attribute [local fun_prop] encWeightedGraphInstance_graph_polyTime
  encWeightedGraphInstance_weights_polyTime encWeightedGraphInstance_k_polyTime
  encWeightedGraphInstance_mk_polyTime

/-- Encoding of `WeightedGraphInstance` with `k` in unary (`main.tex:355`). -/
enc_structure encWeightedGraphInstanceUnary : WeightedGraphInstance where
  graph : encGraph,
  weights : (encList encNat),
  k : encUnary

attribute [local fun_prop] encWeightedGraphInstanceUnary_graph_polyTime
  encWeightedGraphInstanceUnary_weights_polyTime encWeightedGraphInstanceUnary_k_polyTime
  encWeightedGraphInstanceUnary_mk_polyTime

/-- The weight function on declared vertices of a `WeightedGraphInstance`. -/
def WeightedGraphInstance.weightFn (x : WeightedGraphInstance)
    (v : {v // v ∈ x.graph.vertices}) : ℕ :=
  colorOf x.graph x.weights v.1

/-- Every declared vertex has a strictly positive weight (`w : V(G) → ℕ⁺`, `main.tex:299`). -/
def WeightedGraphInstance.HasPositiveWeights (x : WeightedGraphInstance) : Prop :=
  ∀ v ∈ x.graph.vertices, 0 < colorOf x.graph x.weights v

/-- The **Weighted Treedepth** decision problem: positive weights and weighted treedepth at most
`k`. -/
def WeightedTreedepth : Set WeightedGraphInstance :=
  {x | x.HasPositiveWeights ∧ weightedTreedepth x.graph.induced x.weightFn ≤ x.k}

/-- **Weighted Treedepth** with weights bounded by `|V(G)|^c` (`main.tex:357`). -/
def WeightedTreedepthPolyBounded (c : ℕ) : Set WeightedGraphInstance :=
  {x | x ∈ WeightedTreedepth ∧
    ∀ v ∈ x.graph.vertices, colorOf x.graph x.weights v ≤ x.graph.vertices.toFinset.card ^ c}

/-- **Weighted Treedepth** restricted to chordal graphs (`thm:fpt`, `main.tex:365-367`). -/
def WeightedTreedepthChordal : Set WeightedGraphInstance :=
  {x | x ∈ WeightedTreedepth ∧ x.graph.induced.IsChordal}

/-- **Weighted Treedepth** restricted to chordal graphs with polynomially bounded weights. -/
def WeightedTreedepthChordalPolyBounded (c : ℕ) : Set WeightedGraphInstance :=
  {x | x ∈ WeightedTreedepthPolyBounded c ∧ x.graph.induced.IsChordal}

/-- **Weighted Treedepth** restricted to graphs of maximum degree at most `Δ`
(`thm:td-degree`, `main.tex:712-714`). -/
def WeightedTreedepthMaxDeg (Δ : ℕ) : Set WeightedGraphInstance :=
  {x | x ∈ WeightedTreedepth ∧ x.graph.induced.maxDegree ≤ Δ}

/-- **Weighted Treedepth** restricted to graphs of maximum degree at most `Δ` and weights bounded
by `|V(G)|^c`. -/
def WeightedTreedepthMaxDegPolyBounded (Δ c : ℕ) : Set WeightedGraphInstance :=
  {x | x ∈ WeightedTreedepthPolyBounded c ∧ x.graph.induced.maxDegree ≤ Δ}

theorem mem_UnweightedTreedepth_iff {x : TreedepthInstance} :
    x ∈ UnweightedTreedepth ↔ treedepth x.graph.induced ≤ x.k := by rfl

theorem mem_UnweightedTreedepthChordal_iff {x : TreedepthInstance} :
    x ∈ UnweightedTreedepthChordal ↔
      x.graph.induced.IsChordal ∧ treedepth x.graph.induced ≤ x.k := by rfl

theorem WeightedGraphInstance.weightFn_apply (x : WeightedGraphInstance)
    (v : {v // v ∈ x.graph.vertices}) :
    x.weightFn v = colorOf x.graph x.weights v.1 := by rfl

theorem WeightedGraphInstance.hasPositiveWeights_iff {x : WeightedGraphInstance} :
    x.HasPositiveWeights ↔ ∀ v ∈ x.graph.vertices, 0 < colorOf x.graph x.weights v := by rfl

theorem mem_WeightedTreedepth_iff {x : WeightedGraphInstance} :
    x ∈ WeightedTreedepth ↔
      x.HasPositiveWeights ∧ weightedTreedepth x.graph.induced x.weightFn ≤ x.k := by rfl

theorem mem_WeightedTreedepthPolyBounded_iff {c : ℕ} {x : WeightedGraphInstance} :
    x ∈ WeightedTreedepthPolyBounded c ↔
      x ∈ WeightedTreedepth ∧
        ∀ v ∈ x.graph.vertices,
          colorOf x.graph x.weights v ≤ x.graph.vertices.toFinset.card ^ c := by rfl

theorem mem_WeightedTreedepthChordal_iff {x : WeightedGraphInstance} :
    x ∈ WeightedTreedepthChordal ↔
      x ∈ WeightedTreedepth ∧ x.graph.induced.IsChordal := by rfl

theorem mem_WeightedTreedepthChordalPolyBounded_iff {c : ℕ} {x : WeightedGraphInstance} :
    x ∈ WeightedTreedepthChordalPolyBounded c ↔
      x ∈ WeightedTreedepthPolyBounded c ∧ x.graph.induced.IsChordal := by rfl

theorem mem_WeightedTreedepthMaxDeg_iff {Δ : ℕ} {x : WeightedGraphInstance} :
    x ∈ WeightedTreedepthMaxDeg Δ ↔
      x ∈ WeightedTreedepth ∧ x.graph.induced.maxDegree ≤ Δ := by rfl

theorem mem_WeightedTreedepthMaxDegPolyBounded_iff {Δ c : ℕ} {x : WeightedGraphInstance} :
    x ∈ WeightedTreedepthMaxDegPolyBounded Δ c ↔
      x ∈ WeightedTreedepthPolyBounded c ∧ x.graph.induced.maxDegree ≤ Δ := by rfl

/-! ### Polynomial-time certificate verification (`NP` membership) -/

namespace WeightedTreedepth

/-- Bit-matrix entry `M(i, j)` decoded from a certificate bitstring `cert`. -/
def matGet (n : ℕ) (cert : List Bool) (i j : ℕ) : Bool :=
  cert.getD (n * i + j) false

/-- Executable check that all declared vertices have strictly positive weights. -/
def posWeightsBool (x : WeightedGraphInstance) : Bool :=
  x.graph.distinctVertices.all fun v => decide (0 < colorOf x.graph x.weights v)

/-- Executable check that `cert` encodes a valid `ForestOrder` on `x.graph.distinctVertices` that
is a treedepth decomposition of `x.graph.induced` with weighted depth at most `x.k`. -/
def verifier (p : WeightedGraphInstance × List Bool) : Bool :=
  let x := p.1
  let cert := p.2
  let V := x.graph.distinctVertices
  let n := V.length
  let M := matGet n cert
  posWeightsBool x &&
  (List.range n).all (fun i => M i i) &&
  (List.range n).all (fun i => (List.range n).all fun j =>
    !(M i j && M j i) || (i == j)) &&
  (List.range n).all (fun i => (List.range n).all fun j => (List.range n).all fun l =>
    !(M i j && M j l) || M i l) &&
  (List.range n).all (fun i => (List.range n).all fun j => (List.range n).all fun l =>
    !(M i l && M j l) || (M i j || M j i)) &&
  (List.range n).all (fun i => (List.range n).all fun j =>
    !(x.graph.adjBool (V.getD i 0) (V.getD j 0)) || (M i j || M j i)) &&
  (List.range n).all (fun j =>
    decide (((List.range n).map fun i =>
      if M i j then colorOf x.graph x.weights (V.getD i 0) else 0).sum ≤ x.k))

theorem posWeightsBool_eq_true_iff (x : WeightedGraphInstance) :
    posWeightsBool x = true ↔ x.HasPositiveWeights := by
  simp only [posWeightsBool, List.all_eq_true, decide_eq_true_eq,
    Graph.mem_distinctVertices, WeightedGraphInstance.HasPositiveWeights]

private theorem length_distinctVertices_le_enc (x : WeightedGraphInstance) :
    x.graph.distinctVertices.length ≤ (encWeightedGraphInstance x).length := by
  calc x.graph.distinctVertices.length
      ≤ (encGraph x.graph).length := x.graph.length_distinctVertices_le
    _ ≤ (encWeightedGraphInstance x).length := by
        enc_len [encWeightedGraphInstance_apply]

private theorem sum_map_range_eq_fin_sum {n : ℕ} (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

/-- Soundness and completeness of `WeightedTreedepth.verifier` with quadratic certificate length. -/
theorem isVerifier :
    IsVerifier encWeightedGraphInstance (Polynomial.X ^ 2) verifier WeightedTreedepth := by
  intro x
  set V := x.graph.distinctVertices
  set n := V.length
  simp only [Set.mem_ofPred_eq, Polynomial.eval_pow, Polynomial.eval_X, WeightedTreedepth]
  constructor
  · rintro ⟨hpos, hwtd⟩
    obtain ⟨T, hT, hd⟩ := hasWeightedTreedepthLe_iff.mp (weightedTreedepth_le_iff.mp hwtd)
    let e : Fin n ≃ {v // v ∈ x.graph.vertices} := x.graph.vertexEquiv
    let Tfin : ForestOrder (Fin n) := T.comap e.toEmbedding
    have hd_fin : weightedDepth Tfin (x.weightFn ∘ e) ≤ x.k := by
      rwa [weightedDepth_comap_eq T x.weightFn e]
    let m := (encWeightedGraphInstance x).length
    have hnm : n ≤ m := length_distinctVertices_le_enc x
    let cert : List Bool := (List.range (m ^ 2)).map fun idx =>
      if h1 : idx / n < n then
        if h2 : idx % n < n then
          @decide (Tfin.le ⟨idx / n, h1⟩ ⟨idx % n, h2⟩) (Classical.propDecidable _)
        else false
      else false
    have hcert_len : cert.length = m ^ 2 := by simp [cert]
    have hM : ∀ (i j : Fin n), matGet n cert i.1 j.1 = true ↔ Tfin.le i j := by
      intro i j
      have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
      have hidx : n * i.1 + j.1 < m ^ 2 := by
        have h1 : n * i.1 + j.1 < n * n := by nlinarith [i.2, j.2]
        have h2 : n * n ≤ m * m := Nat.mul_le_mul hnm hnm
        simpa [sq] using lt_of_lt_of_le h1 h2
      have hdiv : (n * i.1 + j.1) / n = i.1 := by
        rw [Nat.mul_add_div hn0, Nat.div_eq_of_lt j.2, Nat.add_zero]
      have hmod : (n * i.1 + j.1) % n = j.1 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
      simp only [matGet, List.getD_eq_getElem?_getD, cert, List.getElem?_map,
        List.getElem?_range hidx, Option.map_some, Option.getD_some, hdiv, hmod, i.2, j.2,
        ↓reduceDIte, decide_eq_true_eq]
    refine ⟨cert, hcert_len, ?_⟩
    simp only [verifier, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq, posWeightsBool_eq_true_iff]
    refine ⟨⟨⟨⟨⟨⟨hpos, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro i hi
      exact (hM ⟨i, hi⟩ ⟨i, hi⟩).mpr (Tfin.le_refl ⟨i, hi⟩)
    · intro i hi j hj
      by_cases h : matGet n cert i j = true ∧ matGet n cert j i = true
      · right
        have h1 := (hM ⟨i, hi⟩ ⟨j, hj⟩).mp h.1
        have h2 := (hM ⟨j, hj⟩ ⟨i, hi⟩).mp h.2
        exact congrArg Fin.val (Tfin.le_antisymm ⟨i, hi⟩ ⟨j, hj⟩ h1 h2)
      · left
        cases h1 : matGet n cert i j <;> cases h2 : matGet n cert j i <;> simp_all
    · intro i hi j hj l hl
      by_cases h : matGet n cert i j = true ∧ matGet n cert j l = true
      · right
        exact (hM ⟨i, hi⟩ ⟨l, hl⟩).mpr
          (Tfin.le_trans ⟨i, hi⟩ ⟨j, hj⟩ ⟨l, hl⟩
            ((hM ⟨i, hi⟩ ⟨j, hj⟩).mp h.1) ((hM ⟨j, hj⟩ ⟨l, hl⟩).mp h.2))
      · left
        cases h1 : matGet n cert i j <;> cases h2 : matGet n cert j l <;> simp_all
    · intro i hi j hj l hl
      by_cases h : matGet n cert i l = true ∧ matGet n cert j l = true
      · right
        rcases Tfin.le_total_of_le ((hM ⟨i, hi⟩ ⟨l, hl⟩).mp h.1)
            ((hM ⟨j, hj⟩ ⟨l, hl⟩).mp h.2) with h1 | h2
        · exact Or.inl ((hM ⟨i, hi⟩ ⟨j, hj⟩).mpr h1)
        · exact Or.inr ((hM ⟨j, hj⟩ ⟨i, hi⟩).mpr h2)
      · left
        cases h1 : matGet n cert i l <;> cases h2 : matGet n cert j l <;> simp_all
    · intro i hi j hj
      by_cases hadj : x.graph.adjBool (V.getD i 0) (V.getD j 0) = true
      · right
        have hadj' : x.graph.induced.Adj (e ⟨i, hi⟩) (e ⟨j, hj⟩) := by
          rw [Graph.induced_adj, ← Graph.adjBool_eq_true_iff,
            x.graph.vertexEquiv_apply ⟨i, hi⟩, x.graph.vertexEquiv_apply ⟨j, hj⟩]
          exact hadj
        rcases (isTreedepthDecomposition_iff.mp hT) hadj' with h1 | h2
        · exact Or.inl ((hM ⟨i, hi⟩ ⟨j, hj⟩).mpr ((ForestOrder.comap_le T e.toEmbedding).mpr h1))
        · exact Or.inr ((hM ⟨j, hj⟩ ⟨i, hi⟩).mpr ((ForestOrder.comap_le T e.toEmbedding).mpr h2))
      · exact Or.inl (Bool.eq_false_iff.mpr hadj)
    · intro j hj
      have hpw := (weightedDepth_le_iff.mp hd_fin) ⟨j, hj⟩
      have hsum : ((List.range n).map fun i =>
          if matGet n cert i j = true then colorOf x.graph x.weights (V.getD i 0) else 0).sum =
          pathWeight Tfin (x.weightFn ∘ e) ⟨j, hj⟩ := by
        rw [sum_map_range_eq_fin_sum, pathWeight_eq_sum]
        classical
        rw [ForestOrder.closedAncestors_eq_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hif : matGet n cert i.1 j = true ↔ Tfin.le i ⟨j, hj⟩ := hM i ⟨j, hj⟩
        split_ifs with h1 h2 h2
        · change colorOf x.graph x.weights (V.getD i.1 0) = colorOf x.graph x.weights (e i).1
          rw [x.graph.vertexEquiv_apply i]
        · exact False.elim (h2 (hif.mp h1))
        · exact False.elim (h1 (hif.mpr h2))
        · rfl
      rw [hsum]
      exact hpw
  · rintro ⟨cert, -, hver⟩
    simp only [verifier, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq,
      posWeightsBool_eq_true_iff] at hver
    rcases hver with ⟨⟨⟨⟨⟨⟨hpos, hrefl⟩, hantisymm⟩, htrans⟩, htot⟩, hemb⟩, hdep⟩
    refine ⟨hpos, ?_⟩
    let Tfin : ForestOrder (Fin n) := {
      le := fun i j => matGet n cert i.1 j.1 = true
      lt := fun i j => matGet n cert i.1 j.1 = true ∧ matGet n cert j.1 i.1 ≠ true
      le_refl := fun i => hrefl i.1 i.2
      le_trans := fun i j l hij hjl => by
        rcases htrans i.1 i.2 j.1 j.2 l.1 l.2 with h | h
        · rw [show x.graph.distinctVertices.length = n from rfl, hij, hjl] at h
          exact False.elim (by cases h)
        · exact h
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_antisymm := fun i j hij hji => by
        rcases hantisymm i.1 i.2 j.1 j.2 with h | h
        · rw [show x.graph.distinctVertices.length = n from rfl, hij, hji] at h
          exact False.elim (by cases h)
        · exact Fin.ext h
      le_total_of_le := fun i j l hil hjl => by
        rcases htot i.1 i.2 j.1 j.2 l.1 l.2 with h | h
        · rw [show x.graph.distinctVertices.length = n from rfl, hil, hjl] at h
          exact False.elim (by cases h)
        · exact h
    }
    let e : Fin n ≃ {v // v ∈ x.graph.vertices} := x.graph.vertexEquiv
    let T : ForestOrder {v // v ∈ x.graph.vertices} := Tfin.comap e.symm.toEmbedding
    rw [weightedTreedepth_le_iff, hasWeightedTreedepthLe_iff]
    refine ⟨T, isTreedepthDecomposition_iff.mpr ?_, ?_⟩
    · intro u v hadj
      set i := e.symm u
      set j := e.symm v
      have hadjB : x.graph.adjBool (V.getD i.1 0) (V.getD j.1 0) = true := by
        rw [← x.graph.vertexEquiv_apply i, ← x.graph.vertexEquiv_apply j,
          e.apply_symm_apply, e.apply_symm_apply, Graph.adjBool_eq_true_iff]
        exact hadj
      rcases hemb i.1 i.2 j.1 j.2 with h | h
      · exact False.elim (by rw [hadjB] at h; cases h)
      · exact h.imp
          (fun h1 => (ForestOrder.comap_le Tfin e.symm.toEmbedding).mpr h1)
          (fun h2 => (ForestOrder.comap_le Tfin e.symm.toEmbedding).mpr h2)
    · have hfn : (x.weightFn ∘ e) ∘ e.symm = x.weightFn := by
        funext u; simp [Function.comp]
      rw [← hfn, weightedDepth_comap_eq Tfin (x.weightFn ∘ e) e.symm]
      rw [weightedDepth_le_iff]
      intro j
      have hj := hdep j.1 j.2
      have hsum : ((List.range n).map fun i =>
          if matGet n cert i j.1 = true then colorOf x.graph x.weights (V.getD i 0) else 0).sum =
          pathWeight Tfin (x.weightFn ∘ e) j := by
        rw [sum_map_range_eq_fin_sum, pathWeight_eq_sum]
        classical
        rw [ForestOrder.closedAncestors_eq_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h1 h2 h2
        · change colorOf x.graph x.weights (V.getD i.1 0) = colorOf x.graph x.weights (e i).1
          rw [x.graph.vertexEquiv_apply i]
        · exact False.elim (h2 h1)
        · exact False.elim (h1 h2)
        · rfl
      rwa [← hsum]

open ComputableInPolyTime in
@[fun_prop]
theorem computableInPolyTime_posWeightsBool :
    ComputableInPolyTime posWeightsBool encWeightedGraphInstance encBool := by
  unfold posWeightsBool
  have hG : ComputableInPolyTime (fun x : WeightedGraphInstance => x.graph)
      encWeightedGraphInstance encGraph :=
    encWeightedGraphInstance_graph_polyTime id'
  have hW : ComputableInPolyTime (fun x : WeightedGraphInstance => x.weights)
      encWeightedGraphInstance (encList encNat) :=
    encWeightedGraphInstance_weights_polyTime id'
  refine allWithInput (Graph.computableInPolyTime_distinctVertices.comp hG) ?_
  exact binary_lt' (const 0)
    (computableInPolyTime_colorOf_comp
      (hG.comp (fst encWeightedGraphInstance encNat))
      (hW.comp (fst encWeightedGraphInstance encNat))
      (snd encWeightedGraphInstance encNat))

open ComputableInPolyTime in
private theorem computableInPolyTime_matGet {γ : Type} {enc : γ ↪ List Bool}
    {n i j : γ → ℕ} {cert : γ → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hcert : ComputableInPolyTime cert enc encBits)
    (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun c => matGet (n c) (cert c) (i c) (j c)) enc encBool :=
  bitsGetDWithInput hcert (unary_add' (unary_mul' hn hi) hj) false

open ComputableInPolyTime in
@[fun_prop]
theorem computableInPolyTime_verifier :
    ComputableInPolyTime verifier (encPair encWeightedGraphInstance encBits) encBool := by
  let encP := encPair encWeightedGraphInstance encBits
  let encP1 := encPair encP encUnary
  let encP2 := encPair encP1 encUnary
  let encP3 := encPair encP2 encUnary
  have hG0 : ComputableInPolyTime (fun p : WeightedGraphInstance × List Bool => p.1.graph)
      encP encGraph :=
    encWeightedGraphInstance_graph_polyTime (fst encWeightedGraphInstance encBits)
  have hW0 : ComputableInPolyTime (fun p : WeightedGraphInstance × List Bool => p.1.weights)
      encP (encList encNat) :=
    encWeightedGraphInstance_weights_polyTime (fst encWeightedGraphInstance encBits)
  have hk0 : ComputableInPolyTime (fun p : WeightedGraphInstance × List Bool => p.1.k)
      encP encNat := encWeightedGraphInstance_k_polyTime (fst encWeightedGraphInstance encBits)
  have hV : ComputableInPolyTime (fun p : WeightedGraphInstance × List Bool =>
      p.1.graph.distinctVertices) encP (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG0
  have hn : ComputableInPolyTime (fun p : WeightedGraphInstance × List Bool =>
      p.1.graph.distinctVertices.length) encP encUnary :=
    (length_list encNat).comp hV
  have hr : ComputableInPolyTime (fun p : WeightedGraphInstance × List Bool =>
      List.range p.1.graph.distinctVertices.length) encP (encList encUnary) :=
    range.comp hn
  have hpos : ComputableInPolyTime (fun p : WeightedGraphInstance × List Bool =>
      posWeightsBool p.1) encP encBool :=
    computableInPolyTime_posWeightsBool.comp (fst encWeightedGraphInstance encBits)
  have hfst1 : ComputableInPolyTime Prod.fst encP1 encP := fst encP encUnary
  have hsnd1 : ComputableInPolyTime Prod.snd encP1 encUnary := snd encP encUnary
  have hfst2 : ComputableInPolyTime Prod.fst encP2 encP1 := fst encP1 encUnary
  have hsnd2 : ComputableInPolyTime Prod.snd encP2 encUnary := snd encP1 encUnary
  have hfst3 : ComputableInPolyTime Prod.fst encP3 encP2 := fst encP2 encUnary
  have hsnd3 : ComputableInPolyTime Prod.snd encP3 encUnary := snd encP2 encUnary
  have hcert0 : ComputableInPolyTime (fun p : WeightedGraphInstance × List Bool => p.2)
      encP encBits := snd encWeightedGraphInstance encBits
  have hrefl : ComputableInPolyTime (fun p : WeightedGraphInstance × List Bool =>
      (List.range p.1.graph.distinctVertices.length).all fun i =>
        matGet p.1.graph.distinctVertices.length p.2 i i) encP encBool :=
    allWithInput hr (computableInPolyTime_matGet (hn.comp hfst1)
      (hcert0.comp hfst1) hsnd1 hsnd1)
  have hanti : ComputableInPolyTime (fun p : WeightedGraphInstance × List Bool =>
      (List.range p.1.graph.distinctVertices.length).all fun i =>
        (List.range p.1.graph.distinctVertices.length).all fun j =>
          !(matGet p.1.graph.distinctVertices.length p.2 i j &&
            matGet p.1.graph.distinctVertices.length p.2 j i) || (i == j)) encP encBool := by
    refine allWithInput hr (allWithInput (hr.comp hfst1) ?_)
    have hn' := hn.comp (hfst1.comp hfst2)
    have hc' := hcert0.comp (hfst1.comp hfst2)
    have hi' := hsnd1.comp hfst2
    exact bool_or' (bool_not.comp (bool_and'
      (computableInPolyTime_matGet hn' hc' hi' hsnd2)
      (computableInPolyTime_matGet hn' hc' hsnd2 hi'))) (unary_beq hi' hsnd2)
  have htrans : ComputableInPolyTime (fun p : WeightedGraphInstance × List Bool =>
      (List.range p.1.graph.distinctVertices.length).all fun i =>
        (List.range p.1.graph.distinctVertices.length).all fun j =>
          (List.range p.1.graph.distinctVertices.length).all fun l =>
            !(matGet p.1.graph.distinctVertices.length p.2 i j &&
              matGet p.1.graph.distinctVertices.length p.2 j l) ||
              matGet p.1.graph.distinctVertices.length p.2 i l) encP encBool := by
    refine allWithInput hr (allWithInput (hr.comp hfst1)
      (allWithInput (hr.comp (hfst1.comp hfst2)) ?_))
    have hn' := hn.comp ((hfst1.comp hfst2).comp hfst3)
    have hc' := hcert0.comp ((hfst1.comp hfst2).comp hfst3)
    have hi' := (hsnd1.comp hfst2).comp hfst3
    have hj' := hsnd2.comp hfst3
    exact bool_or' (bool_not.comp (bool_and'
      (computableInPolyTime_matGet hn' hc' hi' hj')
      (computableInPolyTime_matGet hn' hc' hj' hsnd3)))
      (computableInPolyTime_matGet hn' hc' hi' hsnd3)
  have htot : ComputableInPolyTime (fun p : WeightedGraphInstance × List Bool =>
      (List.range p.1.graph.distinctVertices.length).all fun i =>
        (List.range p.1.graph.distinctVertices.length).all fun j =>
          (List.range p.1.graph.distinctVertices.length).all fun l =>
            !(matGet p.1.graph.distinctVertices.length p.2 i l &&
              matGet p.1.graph.distinctVertices.length p.2 j l) ||
              (matGet p.1.graph.distinctVertices.length p.2 i j ||
                matGet p.1.graph.distinctVertices.length p.2 j i)) encP encBool := by
    refine allWithInput hr (allWithInput (hr.comp hfst1)
      (allWithInput (hr.comp (hfst1.comp hfst2)) ?_))
    have hn' := hn.comp ((hfst1.comp hfst2).comp hfst3)
    have hc' := hcert0.comp ((hfst1.comp hfst2).comp hfst3)
    have hi' := (hsnd1.comp hfst2).comp hfst3
    have hj' := hsnd2.comp hfst3
    exact bool_or' (bool_not.comp (bool_and'
      (computableInPolyTime_matGet hn' hc' hi' hsnd3)
      (computableInPolyTime_matGet hn' hc' hj' hsnd3)))
      (bool_or' (computableInPolyTime_matGet hn' hc' hi' hj')
        (computableInPolyTime_matGet hn' hc' hj' hi'))
  have hemb : ComputableInPolyTime (fun p : WeightedGraphInstance × List Bool =>
      (List.range p.1.graph.distinctVertices.length).all fun i =>
        (List.range p.1.graph.distinctVertices.length).all fun j =>
          !(p.1.graph.adjBool (p.1.graph.distinctVertices.getD i 0)
            (p.1.graph.distinctVertices.getD j 0)) ||
            (matGet p.1.graph.distinctVertices.length p.2 i j ||
              matGet p.1.graph.distinctVertices.length p.2 j i)) encP encBool := by
    refine allWithInput hr (allWithInput (hr.comp hfst1) ?_)
    have hV' := hV.comp (hfst1.comp hfst2)
    have hG' := hG0.comp (hfst1.comp hfst2)
    have hn' := hn.comp (hfst1.comp hfst2)
    have hc' := hcert0.comp (hfst1.comp hfst2)
    have hi' := hsnd1.comp hfst2
    have hvi := (listGetD (encA := encNat) 0).comp (hV'.prod hi')
    have hvj := (listGetD (encA := encNat) 0).comp (hV'.prod hsnd2)
    exact bool_or' (bool_not.comp (Graph.computableInPolyTime_adjBool_comp hG' hvi hvj))
      (bool_or' (computableInPolyTime_matGet hn' hc' hi' hsnd2)
        (computableInPolyTime_matGet hn' hc' hsnd2 hi'))
  have hdep : ComputableInPolyTime (fun p : WeightedGraphInstance × List Bool =>
      (List.range p.1.graph.distinctVertices.length).all fun j =>
        decide (((List.range p.1.graph.distinctVertices.length).map fun i =>
          if matGet p.1.graph.distinctVertices.length p.2 i j then
            colorOf p.1.graph p.1.weights (p.1.graph.distinctVertices.getD i 0)
          else 0).sum ≤ p.1.k)) encP encBool := by
    refine allWithInput hr ?_
    have hlist : ComputableInPolyTime
        (fun q : (WeightedGraphInstance × List Bool) × ℕ =>
          (List.range q.1.1.graph.distinctVertices.length).map fun i =>
            if matGet q.1.1.graph.distinctVertices.length q.1.2 i q.2 then
              colorOf q.1.1.graph q.1.1.weights (q.1.1.graph.distinctVertices.getD i 0)
            else 0)
        encP1 (encList encNat) := by
      refine mapWithInput (hr.comp hfst1) ?_
      have hV' := hV.comp (hfst1.comp hfst2)
      have hG' := hG0.comp (hfst1.comp hfst2)
      have hW' := hW0.comp (hfst1.comp hfst2)
      have hn' := hn.comp (hfst1.comp hfst2)
      have hc' := hcert0.comp (hfst1.comp hfst2)
      have hj' := hsnd1.comp hfst2
      have hvi := (listGetD (encA := encNat) 0).comp (hV'.prod hsnd2)
      exact ite' (computableInPolyTime_matGet hn' hc' hsnd2 hj')
        (computableInPolyTime_colorOf_comp hG' hW' hvi) (const 0)
    exact binary_le' (binary_sum.comp hlist) (hk0.comp hfst1)
  unfold verifier
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
    hpos hrefl) hanti) htrans) htot) hemb) hdep

/-- **Containment in `NP`**: `WeightedTreedepth ∈ NP encWeightedGraphInstance`. -/
theorem mem_NP : WeightedTreedepth ∈ NP encWeightedGraphInstance :=
  ⟨Polynomial.X ^ 2, verifier, computableInPolyTime_verifier, isVerifier⟩

end WeightedTreedepth

/-- Executable check that `G.induced.maxDegree ≤ Δ`. -/
def maxDegreeLeBool (Δ : ℕ) (G : Graph) : Bool :=
  G.distinctVertices.all fun u =>
    decide ((G.distinctVertices.countP fun v => G.adjBool u v) ≤ Δ)

theorem maxDegreeLeBool_eq_true_iff (Δ : ℕ) (G : Graph) :
    maxDegreeLeBool Δ G = true ↔ G.induced.maxDegree ≤ Δ := by
  classical
  simp only [maxDegreeLeBool, List.all_eq_true, decide_eq_true_eq, Graph.mem_distinctVertices]
  have hdeg : ∀ (u : {v // v ∈ G.vertices}),
      (G.distinctVertices.countP fun v => G.adjBool u.1 v) = G.induced.degree u := by
    intro u
    rw [List.countP_eq_length_filter]
    have hnd : (G.distinctVertices.filter fun v => G.adjBool u.1 v).Nodup :=
      G.nodup_distinctVertices.filter _
    rw [← List.toFinset_card_of_nodup hnd, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun v hv => ⟨v, G.mem_distinctVertices.mp
        (List.mem_of_mem_filter (List.mem_toFinset.mp hv))⟩) ?_ ?_ ?_
    · intro v hv
      rw [List.mem_toFinset, List.mem_filter] at hv
      rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj]
      exact (Graph.adjBool_eq_true_iff G u.1 v).mp hv.2
    · intro _ _ _ _ h
      exact congrArg Subtype.val h
    · intro v hv
      rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj] at hv
      refine ⟨v.1, ?_, Subtype.ext rfl⟩
      rw [List.mem_toFinset, List.mem_filter]
      exact ⟨G.mem_distinctVertices.mpr v.2, (Graph.adjBool_eq_true_iff G u.1 v.1).mpr hv⟩
  have hmax : G.induced.maxDegree ≤ Δ ↔ ∀ u : {v // v ∈ G.vertices}, G.induced.degree u ≤ Δ := by
    constructor
    · intro h u
      exact (G.induced.degree_le_maxDegree u).trans h
    · intro h
      by_cases hne : Nonempty {v // v ∈ G.vertices}
      · obtain ⟨u, hu⟩ := G.induced.exists_maximal_degree_vertex
        rw [hu]
        exact h u
      · have : IsEmpty {v // v ∈ G.vertices} := not_nonempty_iff.mp hne
        simp [SimpleGraph.maxDegree]
  rw [hmax]
  constructor
  · intro h u
    rw [← hdeg u]
    exact h u.1 u.2
  · intro h u hu
    rw [hdeg ⟨u, hu⟩]
    exact h ⟨u, hu⟩

open ComputableInPolyTime in
@[fun_prop]
theorem computableInPolyTime_maxDegreeLeBool (Δ : ℕ) :
    ComputableInPolyTime (maxDegreeLeBool Δ) encGraph encBool := by
  unfold maxDegreeLeBool
  refine allWithInput Graph.computableInPolyTime_distinctVertices ?_
  have hcnt : ComputableInPolyTime
      (fun p : Graph × ℕ => p.1.distinctVertices.countP fun v => p.1.adjBool p.2 v)
      (encPair encGraph encNat) encUnary :=
    countPWithInput (Graph.computableInPolyTime_distinctVertices.comp (fst encGraph encNat))
      (Graph.computableInPolyTime_adjBool_comp
        ((fst encGraph encNat).comp (fst (encPair encGraph encNat) encNat))
        ((snd encGraph encNat).comp (fst (encPair encGraph encNat) encNat))
        (snd (encPair encGraph encNat) encNat))
  exact unary_le' hcnt (const Δ)

/-- **Containment in `NP` for bounded-degree Weighted Treedepth** (`main.tex:716`):
`WeightedTreedepthMaxDeg Δ ∈ NP encWeightedGraphInstance`. -/
theorem WeightedTreedepthMaxDeg.mem_NP (Δ : ℕ) :
    WeightedTreedepthMaxDeg Δ ∈ NP encWeightedGraphInstance := by
  refine ⟨Polynomial.X ^ 2,
    fun p => WeightedTreedepth.verifier p && maxDegreeLeBool Δ p.1.graph,
    ComputableInPolyTime.bool_and' WeightedTreedepth.computableInPolyTime_verifier
      ((computableInPolyTime_maxDegreeLeBool Δ).comp
        (encWeightedGraphInstance_graph_polyTime
          (ComputableInPolyTime.fst encWeightedGraphInstance encBits))),
    fun x => ?_⟩
  have hv := WeightedTreedepth.isVerifier x
  change x ∈ WeightedTreedepth ↔
    ∃ w : List Bool, w.length = (Polynomial.X ^ 2).eval (encWeightedGraphInstance x).length ∧
      WeightedTreedepth.verifier (x, w) = true at hv
  change (x ∈ WeightedTreedepth ∧ x.graph.induced.maxDegree ≤ Δ) ↔
    ∃ w : List Bool, w.length = (Polynomial.X ^ 2).eval (encWeightedGraphInstance x).length ∧
      (WeightedTreedepth.verifier (x, w) && maxDegreeLeBool Δ x.graph) = true
  simp only [Bool.and_eq_true, maxDegreeLeBool_eq_true_iff]
  constructor
  · rintro ⟨hx, hdeg⟩
    obtain ⟨w, hw, hvw⟩ := hv.mp hx
    exact ⟨w, hw, hvw, hdeg⟩
  · rintro ⟨w, hw, hvw, hdeg⟩
    exact ⟨hv.mpr ⟨w, hw, hvw⟩, hdeg⟩

end Papers.arxiv_2510_18584
