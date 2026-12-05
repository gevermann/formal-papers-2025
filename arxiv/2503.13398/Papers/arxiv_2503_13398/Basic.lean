module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Lou De Carufel, Anil Maheshwari, Saeed
   Odak, Bodhayan Roy, Michiel Smid, Marc Vicuna, "Deciding if a DAG is Interesting is Hard",
   arXiv:2503.13398 (v1), https://arxiv.org/abs/2503.13398v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.WeightedPathDecomposition
public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Interestingness Score, Path Partitions, and Decision Problems IP and $k$-IP

Formalizes the foundational definitions of Section 1 and the decision problems of Sections 2–3 of
De Carufel, Maheshwari, Odak, Roy, Smid, and Vicuna (`arXiv:2503.13398v1`, "Deciding if a DAG is
Interesting is Hard") on canonical `Digraph (Fin n)` and `Computability` carriers:

1. **Weighted finite directed graphs and DAGs**: `WeightedFinDigraph` and
   `WeightedFinDigraph.IsDAG` (`G.digraph.IsAcyclic`).
2. **Interestingness score of directed paths and path collections**:
   $$\mathrm{score}(\Pi) := \sum_{i=1}^{k} w(e_i) \cdot \log_2(i + 1), \qquad
     \mathrm{score}(\mathcal{C}) := \sum_{\Pi \in \mathcal{C}} \mathrm{score}(\Pi),$$
   together with unit-weight factorial formulas (`pathScore_unit_eq_logb_factorial`), explicit
   evaluations on paths of lengths `1`, `2`, `4`, and `6`, nonnegativity, and monotonicity.
3. **Path partitions and edge-disjoint $k$-path collections**: `IsPathPartition` and
   `IsEdgeDisjointKPaths`.
4. **Decision problems IP and $k$-IP with binary encodings and witnesses**: `IPInstance`,
   `ipLanguage`, `KIPInstance`, `kipLanguage`, binary encodings `encodeIPInstance` and
   `encodeKIPInstance` (`Computability.encodeBinaryNat`), encoding characterization and
   language-invariance theorems, and concrete yes/no separation witnesses.

## Main declarations

- `Papers.arxiv_2503_13398.WeightedFinDigraph`
- `Papers.arxiv_2503_13398.WeightedFinDigraph.IsDAG`
- `Papers.arxiv_2503_13398.pathScore`,
  `Papers.arxiv_2503_13398.pathScore_unit_eq_logb_factorial`
- `Papers.arxiv_2503_13398.IsPathPartition`, `Papers.arxiv_2503_13398.IsEdgeDisjointKPaths`,
  `Papers.arxiv_2503_13398.collectionScore`
- `Papers.arxiv_2503_13398.IPInstance`, `Papers.arxiv_2503_13398.ipLanguage`,
  `Papers.arxiv_2503_13398.KIPInstance`, `Papers.arxiv_2503_13398.kipLanguage`
- `Papers.arxiv_2503_13398.encodeWeightedFinDigraph`,
  `Papers.arxiv_2503_13398.encodeIPInstance`, `Papers.arxiv_2503_13398.encodeKIPInstance`,
  `Papers.arxiv_2503_13398.encodeWeightedFinDigraph_eq_iff`,
  `Papers.arxiv_2503_13398.encodeIPInstance_eq_iff`,
  `Papers.arxiv_2503_13398.encodeKIPInstance_eq_iff`,
  `Papers.arxiv_2503_13398.mem_ipLanguage_iff_of_encode_eq`,
  `Papers.arxiv_2503_13398.mem_kipLanguage_iff_of_encode_eq`
- `Papers.arxiv_2503_13398.exists_mem_and_not_mem_ipLanguage`,
  `Papers.arxiv_2503_13398.noWitnessKIP_not_mem`

## Source correspondence

- `main.tex`:
  - Section 1 (`\section{Introduction}`, lines 188–215): `WeightedFinDigraph`, `pathScore`,
    `IsPathPartition`, `IsEdgeDisjointKPaths`, `collectionScore`.
  - Section 2 (`\section{Hardness of the IP Problem}`, decision box lines 236–240): `IPInstance`,
    `ipLanguage`.
  - Section 3 (`\section{Hardness of $k$-IP Problem}`, decision box lines 423–429): `KIPInstance`,
    `kipLanguage`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_13398

open Computability Turing

/-! ### Section 1: Weighted Finite Digraphs and Interestingness Score -/

/-- A finite directed graph on `Fin numVerts` equipped with natural-number arc weights. -/
@[ext]
structure WeightedFinDigraph where
  /-- Number of vertices in the directed graph. -/
  numVerts : ℕ
  /-- Underlying directed graph on `Fin numVerts`. -/
  digraph : Digraph (Fin numVerts)
  /-- Natural-number weight function on pairs of vertices. -/
  weight : Fin numVerts → Fin numVerts → ℕ

namespace WeightedFinDigraph

/-- A weighted finite directed graph is a DAG if its underlying digraph is acyclic. -/
def IsDAG (G : WeightedFinDigraph) : Prop :=
  G.digraph.IsAcyclic

/-- Definitional unfolding of `WeightedFinDigraph.IsDAG`. -/
lemma isDAG_def (G : WeightedFinDigraph) : G.IsDAG = G.digraph.IsAcyclic := rfl

/-- Characterization of `WeightedFinDigraph.IsDAG`. -/
@[simp, grind =]
lemma isDAG_iff {G : WeightedFinDigraph} : G.IsDAG ↔ G.digraph.IsAcyclic := Iff.rfl

end WeightedFinDigraph

/-- The interestingness score of a vertex-list directed path `P` in `G`:
$$\mathrm{score}(P) = \sum_{i=0}^{m-1} w(e_i) \cdot \log_2(i + 2),$$
where `e_0, ..., e_{m-1}` are the consecutive arcs `Digraph.listArcs P` of `P`. -/
noncomputable def pathScore (G : WeightedFinDigraph) (P : List (Fin G.numVerts)) : ℝ :=
  let arcs := Digraph.listArcs P
  ∑ i ∈ Finset.range arcs.length,
    ((arcs[i]?.map fun e ↦ (G.weight e.1 e.2 : ℝ)).getD 0) * Real.logb 2 ((i : ℝ) + 2)

/-- Definitional unfolding of `pathScore`. -/
lemma pathScore_def (G : WeightedFinDigraph) (P : List (Fin G.numVerts)) :
    pathScore G P =
      ∑ i ∈ Finset.range (Digraph.listArcs P).length,
        (((Digraph.listArcs P)[i]?.map fun e ↦ (G.weight e.1 e.2 : ℝ)).getD 0) *
          Real.logb 2 ((i : ℝ) + 2) := rfl

@[simp]
lemma pathScore_nil (G : WeightedFinDigraph) : pathScore G [] = 0 := by
  simp [pathScore_def]

@[simp]
lemma pathScore_singleton (G : WeightedFinDigraph) (v : Fin G.numVerts) :
    pathScore G [v] = 0 := by
  simp [pathScore_def]

/-- `Real.logb 2 (i + 2)` is strictly positive for every `i : ℕ`. -/
lemma logb_two_add_two_pos (i : ℕ) : 0 < Real.logb 2 ((i : ℝ) + 2) := by
  refine Real.logb_pos (by norm_num) ?_
  have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  linarith

/-- Every `pathScore` is nonnegative. -/
theorem pathScore_nonneg (G : WeightedFinDigraph) (P : List (Fin G.numVerts)) :
    0 ≤ pathScore G P := by
  rw [pathScore_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hnonneg : 0 ≤ (((Digraph.listArcs P)[i]?.map fun e ↦ (G.weight e.1 e.2 : ℝ)).getD 0) := by
    cases (Digraph.listArcs P)[i]? <;> simp
  exact mul_nonneg hnonneg (le_of_lt (logb_two_add_two_pos i))

/-- Explicit `pathScore` formula for a 1-edge path `[v₀, v₁]`. -/
lemma pathScore_two (G : WeightedFinDigraph) (v₀ v₁ : Fin G.numVerts) :
    pathScore G [v₀, v₁] = (G.weight v₀ v₁ : ℝ) := by
  simp [pathScore_def]

/-- Recurrence for `pathScore` when prepending an edge `v₀ → v₁` to `v₁ :: rest`. -/
theorem pathScore_cons_cons (G : WeightedFinDigraph) (v₀ v₁ : Fin G.numVerts)
    (rest : List (Fin G.numVerts)) :
    pathScore G (v₀ :: v₁ :: rest) =
      (G.weight v₀ v₁ : ℝ) +
        ∑ i ∈ Finset.range (Digraph.listArcs (v₁ :: rest)).length,
          (((Digraph.listArcs (v₁ :: rest))[i]?.map fun e ↦ (G.weight e.1 e.2 : ℝ)).getD 0) *
            Real.logb 2 ((i : ℝ) + 3) := by
  have hlog : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  simp only [pathScore_def, Digraph.listArcs_cons_cons, List.length_cons,
    Finset.sum_range_succ', Nat.cast_zero, zero_add, List.getElem?_cons_zero,
    Option.map_some, Option.getD_some, hlog, mul_one, Nat.cast_succ, List.getElem?_cons_succ]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring_nf

/-- Explicit `pathScore` formula for a 2-edge path `[v₀, v₁, v₂]`. -/
lemma pathScore_three (G : WeightedFinDigraph) (v₀ v₁ v₂ : Fin G.numVerts) :
    pathScore G [v₀, v₁, v₂] =
      (G.weight v₀ v₁ : ℝ) + (G.weight v₁ v₂ : ℝ) * Real.logb 2 3 := by
  simp [pathScore_cons_cons]

/-- Explicit `pathScore` formula for a 4-edge path `[v₀, v₁, v₂, v₃, v₄]`. -/
lemma pathScore_five (G : WeightedFinDigraph) (v₀ v₁ v₂ v₃ v₄ : Fin G.numVerts) :
    pathScore G [v₀, v₁, v₂, v₃, v₄] =
      (G.weight v₀ v₁ : ℝ) + (G.weight v₁ v₂ : ℝ) * Real.logb 2 3 +
        (G.weight v₂ v₃ : ℝ) * Real.logb 2 4 + (G.weight v₃ v₄ : ℝ) * Real.logb 2 5 := by
  simp only [pathScore_cons_cons, Digraph.listArcs_cons_cons, Digraph.listArcs_singleton,
    List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
    List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.getElem?_cons_succ]
  norm_num
  ring

/-- Explicit `pathScore` formula for a 6-edge path `[v₀, v₁, v₂, v₃, v₄, v₅, v₆]`. -/
lemma pathScore_seven (G : WeightedFinDigraph)
    (v₀ v₁ v₂ v₃ v₄ v₅ v₆ : Fin G.numVerts) :
    pathScore G [v₀, v₁, v₂, v₃, v₄, v₅, v₆] =
      (G.weight v₀ v₁ : ℝ) + (G.weight v₁ v₂ : ℝ) * Real.logb 2 3 +
        (G.weight v₂ v₃ : ℝ) * Real.logb 2 4 + (G.weight v₃ v₄ : ℝ) * Real.logb 2 5 +
        (G.weight v₄ v₅ : ℝ) * Real.logb 2 6 + (G.weight v₅ v₆ : ℝ) * Real.logb 2 7 := by
  simp only [pathScore_cons_cons, Digraph.listArcs_cons_cons, Digraph.listArcs_singleton,
    List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
    List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.getElem?_cons_succ]
  norm_num
  ring

/-- Sum of `Real.logb 2 (i + 2)` for `i ∈ Finset.range k` equals `Real.logb 2 ((k + 1)!)`. -/
theorem sum_range_logb_two_eq_logb_factorial (k : ℕ) :
    ∑ i ∈ Finset.range k, Real.logb 2 ((i : ℝ) + 2) =
      Real.logb 2 ((Nat.factorial (k + 1) : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ (k + 1), Nat.cast_mul]
    have hpos1 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpos2 : ((Nat.factorial (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Real.logb_mul hpos1 hpos2]
    push_cast
    ring

/-- When all arcs of `P` have weight `1`, `pathScore G P = Real.logb 2 ((k + 1)!)` where
`k = (Digraph.listArcs P).length`. -/
theorem pathScore_unit_eq_logb_factorial (G : WeightedFinDigraph)
    (P : List (Fin G.numVerts))
    (hw : ∀ e ∈ Digraph.listArcs P, G.weight e.1 e.2 = 1) :
    pathScore G P = Real.logb 2 ((Nat.factorial ((Digraph.listArcs P).length + 1) : ℕ) : ℝ) := by
  rw [pathScore_def, ← sum_range_logb_two_eq_logb_factorial]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hlt : i < (Digraph.listArcs P).length := Finset.mem_range.mp hi
  have hmem : (Digraph.listArcs P)[i]'hlt ∈ Digraph.listArcs P := List.getElem_mem hlt
  rw [List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some, hw _ hmem]
  simp

/-! ### Section 2: Path Partitions, Edge-Disjoint $k$-Paths, and Collection Score -/

/-- A collection `paths` of vertex lists is a *path partition* of `G` if every element of `paths`
is a non-trivial directed path in `G` (`≥ 1` arc) and every directed arc of `G` appears in the
concatenated arc list of `paths` with multiplicity `1`. -/
def IsPathPartition (G : WeightedFinDigraph) (paths : List (List (Fin G.numVerts))) : Prop :=
  (∀ P ∈ paths, G.digraph.IsDirectedPath P ∧ 2 ≤ P.length) ∧
    ∀ u v : Fin G.numVerts, G.digraph.Adj u v →
      (paths.flatMap Digraph.listArcs).count (u, v) = 1

/-- Definitional unfolding of `IsPathPartition`. -/
lemma isPathPartition_def (G : WeightedFinDigraph) (paths : List (List (Fin G.numVerts))) :
    IsPathPartition G paths =
      ((∀ P ∈ paths, G.digraph.IsDirectedPath P ∧ 2 ≤ P.length) ∧
        ∀ u v : Fin G.numVerts, G.digraph.Adj u v →
          (paths.flatMap Digraph.listArcs).count (u, v) = 1) := rfl

/-- Characterization of `IsPathPartition`. -/
@[simp, grind =]
lemma isPathPartition_iff {G : WeightedFinDigraph} {paths : List (List (Fin G.numVerts))} :
    IsPathPartition G paths ↔
      (∀ P ∈ paths, G.digraph.IsDirectedPath P ∧ 2 ≤ P.length) ∧
        ∀ u v : Fin G.numVerts, G.digraph.Adj u v →
          (paths.flatMap Digraph.listArcs).count (u, v) = 1 := Iff.rfl

/-- A collection `paths` is an edge-disjoint collection of `k`-paths in `G` if every `P ∈ paths` is
a directed path in `G` with `k` arcs (`P.length = k + 1`) and the concatenated arc list of `paths`
is duplicate-free. -/
def IsEdgeDisjointKPaths (G : WeightedFinDigraph) (k : ℕ)
    (paths : List (List (Fin G.numVerts))) : Prop :=
  (∀ P ∈ paths, G.digraph.IsDirectedPath P ∧ P.length = k + 1) ∧
    (paths.flatMap Digraph.listArcs).Nodup

/-- Definitional unfolding of `IsEdgeDisjointKPaths`. -/
lemma isEdgeDisjointKPaths_def (G : WeightedFinDigraph) (k : ℕ)
    (paths : List (List (Fin G.numVerts))) :
    IsEdgeDisjointKPaths G k paths =
      ((∀ P ∈ paths, G.digraph.IsDirectedPath P ∧ P.length = k + 1) ∧
        (paths.flatMap Digraph.listArcs).Nodup) := rfl

/-- Characterization of `IsEdgeDisjointKPaths`. -/
@[simp, grind =]
lemma isEdgeDisjointKPaths_iff {G : WeightedFinDigraph} {k : ℕ}
    {paths : List (List (Fin G.numVerts))} :
    IsEdgeDisjointKPaths G k paths ↔
      (∀ P ∈ paths, G.digraph.IsDirectedPath P ∧ P.length = k + 1) ∧
        (paths.flatMap Digraph.listArcs).Nodup := Iff.rfl

/-- The interestingness score of a collection `paths` of directed paths in `G`:
$$\mathrm{score}(\mathcal{P}) := \sum_{\Pi \in \mathcal{P}} \mathrm{score}(\Pi).$$ -/
noncomputable def collectionScore (G : WeightedFinDigraph)
    (paths : List (List (Fin G.numVerts))) : ℝ :=
  (paths.map (pathScore G)).sum

/-- Definitional unfolding of `collectionScore`. -/
lemma collectionScore_def (G : WeightedFinDigraph) (paths : List (List (Fin G.numVerts))) :
    collectionScore G paths = (paths.map (pathScore G)).sum := rfl

@[simp]
lemma collectionScore_nil (G : WeightedFinDigraph) : collectionScore G [] = 0 := rfl

@[simp]
lemma collectionScore_cons (G : WeightedFinDigraph) (P : List (Fin G.numVerts))
    (paths : List (List (Fin G.numVerts))) :
    collectionScore G (P :: paths) = pathScore G P + collectionScore G paths := rfl

@[simp]
lemma collectionScore_append (G : WeightedFinDigraph)
    (paths₁ paths₂ : List (List (Fin G.numVerts))) :
    collectionScore G (paths₁ ++ paths₂) = collectionScore G paths₁ + collectionScore G paths₂ := by
  simp [collectionScore_def]

/-! ### Section 3: Decision Problems IP and $k$-IP -/

/-- An instance of the IP decision problem: a weighted finite directed graph `G` and a positive
integer threshold `target` (representing threshold $\log_2(\mathrm{target})$). -/
@[ext]
structure IPInstance where
  /-- Input weighted finite directed graph. -/
  graph : WeightedFinDigraph
  /-- Positive integer threshold parameter `t`. -/
  target : ℕ

/-- The IP decision language: instances `(G, t)` where `G` is a DAG, `0 < t`, and there exists a
path partition `paths` of `G` with `collectionScore G paths ≥ Real.logb 2 t`. -/
def ipLanguage : Set IPInstance :=
  {I | I.graph.IsDAG ∧ 0 < I.target ∧
    ∃ paths : List (List (Fin I.graph.numVerts)),
      IsPathPartition I.graph paths ∧ Real.logb 2 (I.target : ℝ) ≤ collectionScore I.graph paths}

/-- Definitional unfolding of `ipLanguage`. -/
lemma ipLanguage_def :
    ipLanguage =
      {I : IPInstance | I.graph.IsDAG ∧ 0 < I.target ∧
        ∃ paths : List (List (Fin I.graph.numVerts)),
          IsPathPartition I.graph paths ∧
            Real.logb 2 (I.target : ℝ) ≤ collectionScore I.graph paths} :=
  rfl

/-- Membership characterization for `ipLanguage`. -/
@[simp, grind =]
lemma mem_ipLanguage_iff {I : IPInstance} :
    I ∈ ipLanguage ↔
      I.graph.IsDAG ∧ 0 < I.target ∧
        ∃ paths : List (List (Fin I.graph.numVerts)),
          IsPathPartition I.graph paths ∧
            Real.logb 2 (I.target : ℝ) ≤ collectionScore I.graph paths :=
  Iff.rfl

/-- An instance of the $k$-IP decision problem: a weighted finite directed graph `G` and a positive
integer threshold `target` (representing threshold $\log_2(\mathrm{target})$). -/
@[ext]
structure KIPInstance where
  /-- Input weighted finite directed graph. -/
  graph : WeightedFinDigraph
  /-- Positive integer threshold parameter `t`. -/
  target : ℕ

/-- The $k$-IP decision language for fixed `k : ℕ`: instances `(G, t)` where `G` is a DAG,
`0 < t`, and there exists an edge-disjoint collection `paths` of `k`-paths in `G` with
`collectionScore G paths ≥ Real.logb 2 t`. -/
def kipLanguage (k : ℕ) : Set KIPInstance :=
  {I | I.graph.IsDAG ∧ 0 < I.target ∧
    ∃ paths : List (List (Fin I.graph.numVerts)),
      IsEdgeDisjointKPaths I.graph k paths ∧
        Real.logb 2 (I.target : ℝ) ≤ collectionScore I.graph paths}

/-- Definitional unfolding of `kipLanguage`. -/
lemma kipLanguage_def (k : ℕ) :
    kipLanguage k =
      {I : KIPInstance | I.graph.IsDAG ∧ 0 < I.target ∧
        ∃ paths : List (List (Fin I.graph.numVerts)),
          IsEdgeDisjointKPaths I.graph k paths ∧
            Real.logb 2 (I.target : ℝ) ≤ collectionScore I.graph paths} := rfl

/-- Membership characterization for `kipLanguage`. -/
@[simp, grind =]
lemma mem_kipLanguage_iff {k : ℕ} {I : KIPInstance} :
    I ∈ kipLanguage k ↔
      I.graph.IsDAG ∧ 0 < I.target ∧
        ∃ paths : List (List (Fin I.graph.numVerts)),
          IsEdgeDisjointKPaths I.graph k paths ∧
            Real.logb 2 (I.target : ℝ) ≤ collectionScore I.graph paths := Iff.rfl

/-! ### Section 4: Canonical Binary Encodings of Weighted Digraphs and Decision Instances -/

/-- Row-major adjacency bit-list of `G : WeightedFinDigraph` over `Fin G.numVerts × Fin G.numVerts`.
-/
noncomputable def weightedDigraphAdjBits (G : WeightedFinDigraph) : List Bool :=
  by
    classical
    exact (List.finRange G.numVerts).flatMap fun u ↦
      (List.finRange G.numVerts).map fun v ↦ decide (G.digraph.Adj u v)

/-- Row-major list of arc weights of `G : WeightedFinDigraph` (`G.weight u v` on arcs, `0` on
non-arcs). -/
noncomputable def weightedDigraphWeightList (G : WeightedFinDigraph) : List ℕ :=
  by
    classical
    exact (List.finRange G.numVerts).flatMap fun u ↦
      (List.finRange G.numVerts).map fun v ↦
        if G.digraph.Adj u v then G.weight u v else 0

/-- Canonical binary-and-unary encoding of `G : WeightedFinDigraph`: unary vertex count
`G.numVerts`, row-major adjacency bit-string `weightedDigraphAdjBits G`, and delimiter-separated
binary weight list `encodeBinaryNatList (weightedDigraphWeightList G)`. -/
noncomputable def encodeWeightedFinDigraph
    (G : WeightedFinDigraph) : List ((Unit ⊕ Bool) ⊕ Bool) :=
  encodeProdList
    (encodeProdList unaryUnit (id : List Bool → List Bool))
    (id : List Bool → List Bool)
    ((G.numVerts, weightedDigraphAdjBits G), encodeBinaryNatList (weightedDigraphWeightList G))

/-- Definitional unfolding of `encodeWeightedFinDigraph`. -/
lemma encodeWeightedFinDigraph_def (G : WeightedFinDigraph) :
    encodeWeightedFinDigraph G =
      encodeProdList
        (encodeProdList unaryUnit (id : List Bool → List Bool))
        (id : List Bool → List Bool)
        ((G.numVerts, weightedDigraphAdjBits G),
          encodeBinaryNatList (weightedDigraphWeightList G)) := rfl

/-- Canonical binary-and-unary encoding of `I : IPInstance`, pairing `encodeWeightedFinDigraph`
with the binary representation `encodeBinaryNat I.target` of the threshold `I.target`. -/
noncomputable def encodeIPInstance (I : IPInstance) : List (((Unit ⊕ Bool) ⊕ Bool) ⊕ Bool) :=
  encodeProdList encodeWeightedFinDigraph (id : List Bool → List Bool)
    (I.graph, encodeBinaryNat I.target)

/-- Definitional unfolding of `encodeIPInstance`. -/
lemma encodeIPInstance_def (I : IPInstance) :
    encodeIPInstance I =
      encodeProdList encodeWeightedFinDigraph (id : List Bool → List Bool)
        (I.graph, encodeBinaryNat I.target) := rfl

/-- Canonical binary-and-unary encoding of `I : KIPInstance`, pairing `encodeWeightedFinDigraph`
with the binary representation `encodeBinaryNat I.target` of the threshold `I.target`. -/
noncomputable def encodeKIPInstance (I : KIPInstance) : List (((Unit ⊕ Bool) ⊕ Bool) ⊕ Bool) :=
  encodeProdList encodeWeightedFinDigraph (id : List Bool → List Bool)
    (I.graph, encodeBinaryNat I.target)

/-- Definitional unfolding of `encodeKIPInstance`. -/
lemma encodeKIPInstance_def (I : KIPInstance) :
    encodeKIPInstance I =
      encodeProdList encodeWeightedFinDigraph (id : List Bool → List Bool)
        (I.graph, encodeBinaryNat I.target) := rfl

private lemma unaryUnit_inj : Function.Injective unaryUnit := fun a b h ↦ by
  simpa using congrArg List.length h

private lemma encodeProdList_inj {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ}
    (ha : Function.Injective ea) (hb : Function.Injective eb)
    {p₁ p₂ : α × β} (h : encodeProdList ea eb p₁ = encodeProdList ea eb p₂) :
    p₁ = p₂ := by
  rw [encodeProdList_def, encodeProdList_def] at h
  have h1 : ea p₁.1 = ea p₂.1 := by
    simpa [Function.comp_def] using
      congrArg (List.filterMap fun x : αΓ ⊕ βΓ ↦ match x with | .inl a => some a | .inr _ => none) h
  have h2 : eb p₁.2 = eb p₂.2 := by
    simpa [Function.comp_def] using
      congrArg (List.filterMap fun x : αΓ ⊕ βΓ ↦ match x with | .inl _ => none | .inr b => some b) h
  exact Prod.ext (ha h1) (hb h2)

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma weightedDigraphAdjBits_getD (G : WeightedFinDigraph) (u v : Fin G.numVerts) :
    (weightedDigraphAdjBits G).getD (u.1 * G.numVerts + v.1) false =
      by classical exact decide (G.digraph.Adj u v) := by
  classical
  rw [List.getD_eq_getElem?_getD, weightedDigraphAdjBits]
  rw [getElem?_flatMap_const (m := G.numVerts) (fun _ ↦ by simp) _ u.1 v.1 v.2]
  simp [u.2, v.2]

private lemma weightedDigraphWeightList_getD (G : WeightedFinDigraph) (u v : Fin G.numVerts) :
    (weightedDigraphWeightList G).getD (u.1 * G.numVerts + v.1) 0 =
      by classical exact if G.digraph.Adj u v then G.weight u v else 0 := by
  classical
  rw [List.getD_eq_getElem?_getD, weightedDigraphWeightList]
  rw [getElem?_flatMap_const (m := G.numVerts) (fun _ ↦ by simp) _ u.1 v.1 v.2]
  simp [u.2, v.2]

/-- `encodeWeightedFinDigraph` uniquely determines `(G.numVerts, G.digraph)` and all arc weights
`G.weight u v` on arcs `G.digraph.Adj u v`. -/
theorem encodeWeightedFinDigraph_eq_iff {G₁ G₂ : WeightedFinDigraph} :
    encodeWeightedFinDigraph G₁ = encodeWeightedFinDigraph G₂ ↔
      ∃ hn : G₁.numVerts = G₂.numVerts,
        (∀ u v : Fin G₁.numVerts,
          G₁.digraph.Adj u v ↔ G₂.digraph.Adj (u.cast hn) (v.cast hn)) ∧
        (∀ u v : Fin G₁.numVerts, G₁.digraph.Adj u v →
          G₁.weight u v = G₂.weight (u.cast hn) (v.cast hn)) := by
  classical
  constructor
  · intro h
    rw [encodeWeightedFinDigraph_def, encodeWeightedFinDigraph_def] at h
    have h1 := encodeProdList_inj
      (fun _ _ ↦ encodeProdList_inj unaryUnit_inj Function.injective_id)
      Function.injective_id h
    obtain ⟨hpair, hw_enc⟩ := Prod.mk.inj h1
    obtain ⟨hn, hadj_bits⟩ := Prod.mk.inj hpair
    have hw_list : weightedDigraphWeightList G₁ = weightedDigraphWeightList G₂ :=
      encodeBinaryNatList_injective hw_enc
    refine ⟨hn, ?_, ?_⟩
    · intro u v
      have hget := congrArg (fun l : List Bool ↦ l.getD (u.1 * G₁.numVerts + v.1) false) hadj_bits
      have hget1 := weightedDigraphAdjBits_getD G₁ u v
      have hget2 : (weightedDigraphAdjBits G₂).getD (u.1 * G₁.numVerts + v.1) false =
          decide (G₂.digraph.Adj (u.cast hn) (v.cast hn)) := by
        have heq_idx : u.1 * G₁.numVerts + v.1 = (u.cast hn).1 * G₂.numVerts + (v.cast hn).1 := by
          simp [hn]
        rw [heq_idx]
        simpa using weightedDigraphAdjBits_getD G₂ (u.cast hn) (v.cast hn)
      rw [hget1, hget2] at hget
      exact decide_eq_decide.mp hget
    · intro u v hadj1
      have hget := congrArg (fun l : List ℕ ↦ l.getD (u.1 * G₁.numVerts + v.1) 0) hw_list
      have hadj2 : G₂.digraph.Adj (u.cast hn) (v.cast hn) := by
        have hg := congrArg (fun l : List Bool ↦ l.getD (u.1 * G₁.numVerts + v.1) false) hadj_bits
        have heq_idx : u.1 * G₁.numVerts + v.1 = (u.cast hn).1 * G₂.numVerts + (v.cast hn).1 := by
          simp [hn]
        have hg1 := weightedDigraphAdjBits_getD G₁ u v
        have hg2 := weightedDigraphAdjBits_getD G₂ (u.cast hn) (v.cast hn)
        rw [hg1, heq_idx, hg2] at hg
        simp only [hadj1, decide_true, true_eq_decide_iff] at hg
        exact hg
      have hget1 : (weightedDigraphWeightList G₁).getD (u.1 * G₁.numVerts + v.1) 0 =
          G₁.weight u v := by
        simpa [hadj1] using weightedDigraphWeightList_getD G₁ u v
      have hget2 : (weightedDigraphWeightList G₂).getD (u.1 * G₁.numVerts + v.1) 0 =
          G₂.weight (u.cast hn) (v.cast hn) := by
        have heq_idx : u.1 * G₁.numVerts + v.1 = (u.cast hn).1 * G₂.numVerts + (v.cast hn).1 := by
          simp [hn]
        rw [heq_idx]
        simpa [hadj2] using weightedDigraphWeightList_getD G₂ (u.cast hn) (v.cast hn)
      rw [hget1, hget2] at hget
      exact hget
  · rintro ⟨hn, hadj, hw⟩
    rcases G₁ with ⟨n₁, D₁, w₁⟩
    rcases G₂ with ⟨n₂, D₂, w₂⟩
    dsimp only at hn hadj hw
    subst hn
    have hD : D₁ = D₂ := by
      ext u v; exact hadj u v
    subst hD
    have hw_eq :
        weightedDigraphWeightList ⟨n₁, D₁, w₁⟩ = weightedDigraphWeightList ⟨n₁, D₁, w₂⟩ := by
      simp only [weightedDigraphWeightList]
      refine List.flatMap_congr fun u _ ↦ List.map_congr_left fun v _ ↦ ?_
      split_ifs with ha
      · exact hw u v ha
      · rfl
    rw [encodeWeightedFinDigraph_def, encodeWeightedFinDigraph_def, hw_eq]
    rfl

/-- `encodeIPInstance` is injective up to non-arc weights. -/
theorem encodeIPInstance_eq_iff {I₁ I₂ : IPInstance} :
    encodeIPInstance I₁ = encodeIPInstance I₂ ↔
      encodeWeightedFinDigraph I₁.graph = encodeWeightedFinDigraph I₂.graph ∧
        I₁.target = I₂.target := by
  rw [encodeIPInstance_def, encodeIPInstance_def]
  constructor
  · intro h
    rw [encodeProdList_def, encodeProdList_def] at h
    have h1 : encodeWeightedFinDigraph I₁.graph = encodeWeightedFinDigraph I₂.graph := by
      simpa [Function.comp_def] using
        congrArg (List.filterMap fun x : ((Unit ⊕ Bool) ⊕ Bool) ⊕ Bool ↦
          match x with | .inl a => some a | .inr _ => none) h
    have h2 : encodeBinaryNat I₁.target = encodeBinaryNat I₂.target := by
      simpa [Function.comp_def] using
        congrArg (List.filterMap fun x : ((Unit ⊕ Bool) ⊕ Bool) ⊕ Bool ↦
          match x with | .inl _ => none | .inr b => some b) h
    exact ⟨h1, encodeBinaryNat_injective h2⟩
  · rintro ⟨hG, ht⟩
    rw [← encodeIPInstance_def, ← encodeIPInstance_def]
    simp [encodeIPInstance_def, hG, ht]

/-- `encodeKIPInstance` is injective up to non-arc weights. -/
theorem encodeKIPInstance_eq_iff {I₁ I₂ : KIPInstance} :
    encodeKIPInstance I₁ = encodeKIPInstance I₂ ↔
      encodeWeightedFinDigraph I₁.graph = encodeWeightedFinDigraph I₂.graph ∧
        I₁.target = I₂.target := by
  rw [encodeKIPInstance_def, encodeKIPInstance_def]
  constructor
  · intro h
    rw [encodeProdList_def, encodeProdList_def] at h
    have h1 : encodeWeightedFinDigraph I₁.graph = encodeWeightedFinDigraph I₂.graph := by
      simpa [Function.comp_def] using
        congrArg (List.filterMap fun x : ((Unit ⊕ Bool) ⊕ Bool) ⊕ Bool ↦
          match x with | .inl a => some a | .inr _ => none) h
    have h2 : encodeBinaryNat I₁.target = encodeBinaryNat I₂.target := by
      simpa [Function.comp_def] using
        congrArg (List.filterMap fun x : ((Unit ⊕ Bool) ⊕ Bool) ⊕ Bool ↦
          match x with | .inl _ => none | .inr b => some b) h
    exact ⟨h1, encodeBinaryNat_injective h2⟩
  · rintro ⟨hG, ht⟩
    rw [← encodeKIPInstance_def, ← encodeKIPInstance_def]
    simp [encodeKIPInstance_def, hG, ht]

private lemma adj_of_mem_listArcs {n : ℕ} {D : Digraph (Fin n)} :
    ∀ {P : List (Fin n)}, List.IsChain D.Adj P → ∀ {e : Fin n × Fin n},
      e ∈ Digraph.listArcs P → D.Adj e.1 e.2
  | [], _, _, he => by simp at he
  | [_], _, _, he => by simp at he
  | u :: v :: rest, hch, e, he => by
    obtain ⟨huv, hrest⟩ := List.isChain_cons_cons.mp hch
    rcases List.mem_cons.mp he with rfl | hmem
    · exact huv
    · exact adj_of_mem_listArcs hrest hmem

private lemma pathScore_eq_of_arc_weights {n : ℕ} {D : Digraph (Fin n)}
    {w₁ w₂ : Fin n → Fin n → ℕ}
    (hw : ∀ u v : Fin n, D.Adj u v → w₁ u v = w₂ u v)
    {P : List (Fin n)} (hdir : D.IsDirectedPath P) :
    pathScore ⟨n, D, w₁⟩ P = pathScore ⟨n, D, w₂⟩ P := by
  rw [pathScore_def, pathScore_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hlt : i < (Digraph.listArcs P).length := Finset.mem_range.mp hi
  have hmem : (Digraph.listArcs P)[i]'hlt ∈ Digraph.listArcs P := List.getElem_mem hlt
  have hadj := adj_of_mem_listArcs hdir.isChain hmem
  dsimp only
  rw [List.getElem?_eq_getElem hlt, Option.map_some, Option.map_some, Option.getD_some,
    Option.getD_some, hw _ _ hadj]

private lemma collectionScore_eq_of_arc_weights {n : ℕ} {D : Digraph (Fin n)}
    {w₁ w₂ : Fin n → Fin n → ℕ}
    (hw : ∀ u v : Fin n, D.Adj u v → w₁ u v = w₂ u v)
    {paths : List (List (Fin n))} (hpaths : ∀ P ∈ paths, D.IsDirectedPath P) :
    collectionScore ⟨n, D, w₁⟩ paths = collectionScore ⟨n, D, w₂⟩ paths := by
  rw [collectionScore_def, collectionScore_def]
  congr 1
  exact List.map_congr_left fun P hP ↦ pathScore_eq_of_arc_weights hw (hpaths P hP)

/-- Membership in `ipLanguage` is invariant under `encodeIPInstance` (non-arc weights do not
affect DAG acyclicity, path partitions, or `collectionScore`). -/
theorem mem_ipLanguage_iff_of_encode_eq {I₁ I₂ : IPInstance}
    (h : encodeIPInstance I₁ = encodeIPInstance I₂) :
    I₁ ∈ ipLanguage ↔ I₂ ∈ ipLanguage := by
  obtain ⟨hG, ht⟩ := encodeIPInstance_eq_iff.mp h
  obtain ⟨hn, hadj, hw⟩ := encodeWeightedFinDigraph_eq_iff.mp hG
  rcases I₁ with ⟨⟨n₁, D₁, w₁⟩, t₁⟩
  rcases I₂ with ⟨⟨n₂, D₂, w₂⟩, t₂⟩
  dsimp only at ht hn hadj hw
  subst ht; subst hn
  simp only [Fin.cast_eq_self] at hadj hw
  have hD : D₁ = D₂ := by ext u v; exact hadj u v
  subst hD
  simp only [mem_ipLanguage_iff, WeightedFinDigraph.isDAG_iff, isPathPartition_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun paths ↦
    and_congr_right fun hpart ↦ ?_
  rw [collectionScore_eq_of_arc_weights hw (fun P hP ↦ (hpart.1 P hP).1)]

/-- Membership in `kipLanguage k` is invariant under `encodeKIPInstance` (non-arc weights do not
affect DAG acyclicity, edge-disjoint `k`-paths, or `collectionScore`). -/
theorem mem_kipLanguage_iff_of_encode_eq {k : ℕ} {I₁ I₂ : KIPInstance}
    (h : encodeKIPInstance I₁ = encodeKIPInstance I₂) :
    I₁ ∈ kipLanguage k ↔ I₂ ∈ kipLanguage k := by
  obtain ⟨hG, ht⟩ := encodeKIPInstance_eq_iff.mp h
  obtain ⟨hn, hadj, hw⟩ := encodeWeightedFinDigraph_eq_iff.mp hG
  rcases I₁ with ⟨⟨n₁, D₁, w₁⟩, t₁⟩
  rcases I₂ with ⟨⟨n₂, D₂, w₂⟩, t₂⟩
  dsimp only at ht hn hadj hw
  subst ht; subst hn
  simp only [Fin.cast_eq_self] at hadj hw
  have hD : D₁ = D₂ := by ext u v; exact hadj u v
  subst hD
  simp only [mem_kipLanguage_iff, WeightedFinDigraph.isDAG_iff, isEdgeDisjointKPaths_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun paths ↦
    and_congr_right fun hkpaths ↦ ?_
  rw [collectionScore_eq_of_arc_weights hw (fun P hP ↦ (hkpaths.1 P hP).1)]

/-! ### Section 5: Non-Vacuity Yes/No Witnesses -/

/-- A single directed edge `0 → 1` of weight `1` on `Fin 2`. -/
def singleArcDAG : WeightedFinDigraph where
  numVerts := 2
  digraph := { Adj := fun u v ↦ u.1 = 0 ∧ v.1 = 1 }
  weight := fun _ _ ↦ 1

/-- `singleArcDAG` is a directed acyclic graph. -/
lemma singleArcDAG_isDAG : singleArcDAG.IsDAG := by
  intro v hv
  have h1 : ∀ u w, Relation.TransGen singleArcDAG.digraph.Adj u w → u.1 = 0 ∧ w.1 = 1 := by
    intro u w h
    induction h with
    | single e => exact e
    | tail _ e ih => exact ⟨ih.1, e.2⟩
  have hvv := h1 v v hv
  omega

/-- Yes-witness for `ipLanguage`: single arc `0 → 1` of weight `1` with threshold `t = 2`
(`log₂ 2 = 1 ≤ score([[0, 1]]) = 1`). -/
def yesWitnessIP : IPInstance := ⟨singleArcDAG, 2⟩

/-- No-witness for `ipLanguage`: empty 1-vertex DAG with threshold `t = 2` (`log₂ 2 = 1 > 0`). -/
def noWitnessIP : IPInstance :=
  ⟨⟨1, ⊥, fun _ _ ↦ 0⟩, 2⟩

/-- `yesWitnessIP` belongs to `ipLanguage`. -/
theorem yesWitnessIP_mem : yesWitnessIP ∈ ipLanguage := by
  rw [mem_ipLanguage_iff]
  dsimp only [yesWitnessIP]
  refine ⟨singleArcDAG_isDAG, by decide, [[⟨0, by decide⟩, ⟨1, by decide⟩]], ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro P hP
      rcases List.mem_singleton.mp hP with rfl
      refine ⟨⟨by simp, by decide, ?_⟩, by decide⟩
      simp [singleArcDAG]
    · intro u v hadj
      dsimp [singleArcDAG] at hadj
      fin_cases u <;> fin_cases v <;> simp at hadj ⊢
  · rw [collectionScore_cons, collectionScore_nil, add_zero, pathScore_two]
    simp [singleArcDAG]

/-- `noWitnessIP` does not belong to `ipLanguage`. -/
theorem noWitnessIP_not_mem : noWitnessIP ∉ ipLanguage := by
  rw [mem_ipLanguage_iff]
  dsimp only [noWitnessIP]
  rintro ⟨_, _, paths, hpart, hscore⟩
  have hnil : paths = [] := by
    by_contra hne
    obtain ⟨P, hP⟩ := List.exists_mem_of_ne_nil paths hne
    obtain ⟨hdir, hlen⟩ := hpart.1 P hP
    rcases P with _ | ⟨u, _ | ⟨v, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · exact (List.isChain_cons_cons.mp hdir.isChain).1
  subst hnil
  simp [collectionScore_def] at hscore
  linarith

/-- Non-vacuity witness for `ipLanguage`. -/
theorem exists_mem_and_not_mem_ipLanguage :
    ∃ I₁ I₂ : IPInstance, I₁ ∈ ipLanguage ∧ I₂ ∉ ipLanguage :=
  ⟨yesWitnessIP, noWitnessIP, yesWitnessIP_mem, noWitnessIP_not_mem⟩

/-- No-witness for `kipLanguage k` (`k ≥ 1`): empty 1-vertex DAG with threshold `t = 2`. -/
def noWitnessKIP : KIPInstance :=
  ⟨⟨1, ⊥, fun _ _ ↦ 0⟩, 2⟩

/-- For every `k ≥ 1`, `noWitnessKIP` does not belong to `kipLanguage k`. -/
theorem noWitnessKIP_not_mem {k : ℕ} (hk : 1 ≤ k) : noWitnessKIP ∉ kipLanguage k := by
  rw [mem_kipLanguage_iff]
  dsimp only [noWitnessKIP]
  rintro ⟨_, _, paths, hkpaths, hscore⟩
  have hnil : paths = [] := by
    by_contra hne
    obtain ⟨P, hP⟩ := List.exists_mem_of_ne_nil paths hne
    obtain ⟨hdir, hlen⟩ := hkpaths.1 P hP
    rcases P with _ | ⟨u, _ | ⟨v, rest⟩⟩
    · simp at hlen
    · simp at hlen; omega
    · exact (List.isChain_cons_cons.mp hdir.isChain).1
  subst hnil
  simp [collectionScore_def] at hscore
  linarith

end Papers.arxiv_2503_13398
