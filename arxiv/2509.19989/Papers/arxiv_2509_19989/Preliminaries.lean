module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuliang Bai, Rui Li, Shuang Liu, Xin Lai,
   "Ricci Flow on Weighted Digraphs with Balancing Factor", arXiv:2509.19989v1,
   https://arxiv.org/abs/2509.19989v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Curvature.Transport

/-!
# Preliminaries on Weighted Directed Graphs

This module formalizes Section 2 of Bai, Li, Liu, and Lai (*Ricci Flow on Weighted Digraphs with
Balancing Factor*, `arXiv:2509.19989v1`), establishing directed paths, extended-real and finite
shortest-path directed distances, graph diameter, in- and out-neighborhoods and vertex degrees
(reusing `Digraph.inDegree` and `Digraph.outDegree`), and $c$-Lipschitz function spaces together
with uniform boundedness, closedness, and compactness of basepoint-normalized $1$-Lipschitz
potentials.

## Main declarations

- `Papers.arxiv_2509_19989.directedPathSet`,
  `Papers.arxiv_2509_19989.directedPathLength`
- `Papers.arxiv_2509_19989.directedDistanceEReal`,
  `Papers.arxiv_2509_19989.directedDistance`,
  `Papers.arxiv_2509_19989.directedDistanceEReal_eq_coe_of_isStronglyConnected`,
  `Papers.arxiv_2509_19989.directedDistance_nonneg`,
  `Papers.arxiv_2509_19989.directedDistance_triangle`,
  `Papers.arxiv_2509_19989.isDirectedMetric_directedDistance`,
  `Papers.arxiv_2509_19989.directedDistance_asymm_witness`,
  `Papers.arxiv_2509_19989.graphDiameter`
- `Papers.arxiv_2509_19989.inNeighbors`, `Papers.arxiv_2509_19989.outNeighbors`,
  `Papers.arxiv_2509_19989.neighbors`, `Papers.arxiv_2509_19989.degree`,
  `Papers.arxiv_2509_19989.card_inNeighbors_eq_inDegree`,
  `Papers.arxiv_2509_19989.card_outNeighbors_eq_outDegree`
- `Papers.arxiv_2509_19989.IsDirectedLipschitz`, `Papers.arxiv_2509_19989.LipOne`,
  `Papers.arxiv_2509_19989.LipOneBase`,
  `Papers.arxiv_2509_19989.abs_le_directedDiam_of_mem_lipOneBase`,
  `Papers.arxiv_2509_19989.isClosed_lipOneBase`,
  `Papers.arxiv_2509_19989.isCompact_lipOneBase`

## Source correspondence

- Section 2 of `arXiv:2509.19989v1`, Definitions 2.1–2.4.

## Formalization Notes

None.
-/

public section

open Digraph Finset Relation Set TauCeti
open scoped BigOperators

namespace Papers.arxiv_2509_19989

/-! ### 1. Directed Paths, Directed Distance, and Diameter -/

section DirectedDistance

variable {V : Type*} (D : Digraph V)

/-- Set `ℙ(x, y)` of simple directed paths from `x` to `y` in `D`. -/
@[expose] def directedPathSet (x y : V) : Set (ArrowWalk D.AdjHom x y) :=
  { p | p.IsPath }

/-- Definitional unfolding of `directedPathSet`. -/
theorem directedPathSet_def (x y : V) :
    directedPathSet D x y = { p : ArrowWalk D.AdjHom x y | p.IsPath } := by
  rfl

/-- Membership characterization for `directedPathSet`. -/
@[simp]
theorem mem_directedPathSet_iff (x y : V) (p : ArrowWalk D.AdjHom x y) :
    p ∈ directedPathSet D x y ↔ p.IsPath := by
  rfl

/-- Total directed path length `l(p) = ∑ d(vᵢ, vᵢ₊₁)` along an `ArrowWalk` `p`. -/
def directedPathLength (d : V → V → ℝ) {x y : V} (p : ArrowWalk D.AdjHom x y) : ℝ :=
  D.weightedPathLength (fun u v _ ↦ d u v) p

/-- Definitional unfolding of `directedPathLength`. -/
theorem directedPathLength_def (d : V → V → ℝ) {x y : V} (p : ArrowWalk D.AdjHom x y) :
    directedPathLength D d p = D.weightedPathLength (fun u v _ ↦ d u v) p := by
  rfl

/-- Empty path has length `0`. -/
@[simp]
theorem directedPathLength_nil (d : V → V → ℝ) (x : V) :
    directedPathLength D d (ArrowWalk.nil x) = 0 := by
  exact D.weightedPathLength_nil (fun u v _ ↦ d u v) x

/-- Appending an arc adds its length `d v w` to `directedPathLength`. -/
@[simp]
theorem directedPathLength_cons (d : V → V → ℝ) {x v w : V}
    (p : ArrowWalk D.AdjHom x v) (e : D.AdjHom v w) :
    directedPathLength D d (p.cons e) = directedPathLength D d p + d v w := by
  exact D.weightedPathLength_cons (fun u a _ ↦ d u a) p e

/-- Extended-real shortest-path distance `d(x, y) = inf_{p ∈ ℙ(x, y)} l(p)` (taking `⊤` when no
directed path from `x` to `y` exists). -/
noncomputable def directedDistanceEReal (d : V → V → ℝ) (x y : V) : EReal :=
  sInf ((fun p : ArrowWalk D.AdjHom x y ↦ (directedPathLength D d p : EReal)) ''
    directedPathSet D x y)

/-- Definitional unfolding of `directedDistanceEReal`. -/
theorem directedDistanceEReal_def (d : V → V → ℝ) (x y : V) :
    directedDistanceEReal D d x y =
      sInf ((fun p : ArrowWalk D.AdjHom x y ↦ (directedPathLength D d p : EReal)) ''
        directedPathSet D x y) := by
  rfl

/-- Real-valued shortest-path directed distance `d(x, y)` on `D`. -/
noncomputable def directedDistance (d : V → V → ℝ) (x y : V) : ℝ :=
  D.weightedDist (fun u v _ ↦ d u v) x y

/-- Definitional unfolding of `directedDistance`. -/
theorem directedDistance_def (d : V → V → ℝ) (x y : V) :
    directedDistance D d x y = D.weightedDist (fun u v _ ↦ d u v) x y := by
  rfl

/-- When no directed path exists from `x` to `y`, `directedDistanceEReal D d x y = ⊤`. -/
theorem directedDistanceEReal_eq_top_of_empty (d : V → V → ℝ) {x y : V}
    (hempty : directedPathSet D x y = ∅) :
    directedDistanceEReal D d x y = ⊤ := by
  simp [directedDistanceEReal, hempty]

/-- On a finite strongly connected digraph with nonnegative edge lengths, `directedDistanceEReal`
agrees with the finite shortest-path distance `(directedDistance D d x y : EReal)`. -/
theorem directedDistanceEReal_eq_coe_of_isStronglyConnected [Finite V]
    (hD : D.IsStronglyConnected) (d : V → V → ℝ)
    (hd : ∀ u v, D.Adj u v → 0 ≤ d u v) (x y : V) :
    directedDistanceEReal D d x y = (directedDistance D d x y : EReal) := by
  obtain ⟨p, hp, hplen⟩ :=
    hD.exists_isPath_weightedPathLength_eq_weightedDist (fun u v _ ↦ d u v) hd x y
  refine le_antisymm ?_ ?_
  · refine sInf_le ⟨p, hp, ?_⟩
    dsimp only
    rw [directedPathLength_def, directedDistance_def, hplen]
  · refine le_sInf ?_
    rintro r ⟨q, hq, rfl⟩
    dsimp only
    rw [directedPathLength_def, directedDistance_def, EReal.coe_le_coe_iff]
    exact D.weightedDist_le_weightedPathLength (fun u v _ ↦ d u v) hd q

/-- Nonnegativity of `directedDistance` under nonnegative edge lengths. -/
theorem directedDistance_nonneg (d : V → V → ℝ)
    (hd : ∀ u v, D.Adj u v → 0 ≤ d u v) (x y : V) :
    0 ≤ directedDistance D d x y := by
  exact D.weightedDist_nonneg (fun u v _ ↦ d u v) hd x y

/-- Directed triangle inequality `d(x, z) ≤ d(x, y) + d(y, z)` on a finite strongly connected
digraph with nonnegative edge lengths. -/
theorem directedDistance_triangle [Finite V] (hD : D.IsStronglyConnected) (d : V → V → ℝ)
    (hd : ∀ u v, D.Adj u v → 0 ≤ d u v) (x y z : V) :
    directedDistance D d x z ≤ directedDistance D d x y + directedDistance D d y z := by
  exact hD.weightedDist_triangle (fun u v _ ↦ d u v) hd x y z

/-- On a finite strongly connected digraph with strictly positive edge lengths, `directedDistance`
is a `Digraph.IsDirectedMetric`. -/
theorem isDirectedMetric_directedDistance [Finite V] (hD : D.IsStronglyConnected) (d : V → V → ℝ)
    (hd : ∀ u v, D.Adj u v → 0 < d u v) :
    IsDirectedMetric (directedDistance D d) := by
  exact hD.isDirectedMetric_weightedDist (fun u v _ ↦ d u v) hd

/-- Asymmetry witness: there exists a strongly connected loopless digraph on `Fin 3` whose
unit-length shortest-path directed distance satisfies `d(0, 1) = 1`, `d(1, 0) = 2`, and
`d(0, 1) ≠ d(1, 0)`. -/
theorem directedDistance_asymm_witness :
    ∃ D : Digraph (Fin 3), D.IsStronglyConnected ∧ D.IsLoopless ∧
      let d := directedDistance D (fun _ _ ↦ (1 : ℝ))
      d 0 1 = 1 ∧ d 1 0 = 2 ∧ d 0 1 ≠ d 1 0 := by
  obtain ⟨D, hconn, hloop, h01, h10, hne, _, _, _⟩ :=
    exists_fin3_weightedDist_and_wasserstein_asymm
  refine ⟨D, hconn, hloop, ?_⟩
  dsimp only
  simp_rw [directedDistance_def]
  exact ⟨h01, h10, hne⟩

/-- Directed graph diameter `diam(𝒢) = sup_{x, y ∈ 𝒱} d(x, y)`. -/
noncomputable def graphDiameter (d : V → V → ℝ) : ℝ :=
  directedDiam (directedDistance D d)

/-- Definitional unfolding of `graphDiameter`. -/
theorem graphDiameter_def (d : V → V → ℝ) :
    graphDiameter D d = directedDiam (directedDistance D d) := by
  rfl

/-- Every shortest-path distance is bounded above by `graphDiameter`. -/
theorem directedDistance_le_graphDiameter [Finite V] (d : V → V → ℝ) (x y : V) :
    directedDistance D d x y ≤ graphDiameter D d := by
  exact le_directedDiam (directedDistance D d) x y

end DirectedDistance

/-! ### 2. Directed Neighborhoods and Degrees -/

section Neighborhoods

variable {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]

/-- In-neighborhood `𝒩^{in}(x) = { z ∈ 𝒱 | z → x ∈ ℰ }` of a vertex `x`. -/
def inNeighbors (x : V) : Finset V :=
  Finset.univ.filter fun z ↦ D.Adj z x

/-- Definitional unfolding of `inNeighbors`. -/
theorem inNeighbors_def (x : V) :
    inNeighbors D x = Finset.univ.filter fun z ↦ D.Adj z x := by
  rfl

/-- Out-neighborhood `𝒩^{out}(x) = { z ∈ 𝒱 | x → z ∈ ℰ }` of a vertex `x`. -/
def outNeighbors (x : V) : Finset V :=
  Finset.univ.filter (D.Adj x)

/-- Definitional unfolding of `outNeighbors`. -/
theorem outNeighbors_def (x : V) :
    outNeighbors D x = Finset.univ.filter (D.Adj x) := by
  rfl

/-- Total neighborhood `𝒩(x) = 𝒩^{in}(x) ∪ 𝒩^{out}(x)` of a vertex `x`. -/
def neighbors (x : V) : Finset V :=
  Finset.univ.filter fun z ↦ D.Adj z x ∨ D.Adj x z

/-- Definitional unfolding of `neighbors`. -/
theorem neighbors_def (x : V) :
    neighbors D x = Finset.univ.filter fun z ↦ D.Adj z x ∨ D.Adj x z := by
  rfl

/-- Total degree `deg_x = |𝒩(x)|` (counting a neighbor `z` once even if both `z → x` and `x → z`
are arcs; for `deg^{in}_x` and `deg^{out}_x`, reuse `D.inDegree x` and `D.outDegree x` from
`PaperLib.Combinatorics.Digraph.Basic`). -/
def degree (x : V) : ℕ :=
  (neighbors D x).card

/-- Definitional unfolding of `degree`. -/
theorem degree_def (x : V) :
    degree D x = (neighbors D x).card := by
  rfl

/-- Membership in `inNeighbors D x`. -/
@[simp]
theorem mem_inNeighbors_iff (x z : V) : z ∈ inNeighbors D x ↔ D.Adj z x := by
  simp [inNeighbors]

/-- Membership in `outNeighbors D x`. -/
@[simp]
theorem mem_outNeighbors_iff (x z : V) : z ∈ outNeighbors D x ↔ D.Adj x z := by
  simp [outNeighbors]

/-- Membership in `neighbors D x`. -/
@[simp]
theorem mem_neighbors_iff (x z : V) : z ∈ neighbors D x ↔ D.Adj z x ∨ D.Adj x z := by
  simp [neighbors]

/-- Coercing `inNeighbors D x` to `Set V` yields `D.inNeighborSet x`. -/
@[simp]
theorem coe_inNeighbors (x : V) : (inNeighbors D x : Set V) = D.inNeighborSet x := by
  ext z
  simp

/-- Coercing `outNeighbors D x` to `Set V` yields `D.outNeighborSet x`. -/
@[simp]
theorem coe_outNeighbors (x : V) : (outNeighbors D x : Set V) = D.outNeighborSet x := by
  ext z
  simp

/-- Cardinality of `inNeighbors D x` agrees with canonical `D.inDegree x`. -/
@[simp]
theorem card_inNeighbors_eq_inDegree (x : V) :
    (inNeighbors D x).card = D.inDegree x := by
  rw [D.inDegree_eq_card_filter x, inNeighbors_def]

/-- Cardinality of `outNeighbors D x` agrees with canonical `D.outDegree x`. -/
@[simp]
theorem card_outNeighbors_eq_outDegree (x : V) :
    (outNeighbors D x).card = D.outDegree x := by
  rw [D.outDegree_eq_card_filter x, outNeighbors_def]

/-- Union characterization `neighbors D x = inNeighbors D x ∪ outNeighbors D x`. -/
theorem neighbors_eq_union [DecidableEq V] (x : V) :
    neighbors D x = inNeighbors D x ∪ outNeighbors D x := by
  ext z
  simp

/-- On a nontrivial strongly connected digraph, every vertex has a nonempty out-neighborhood. -/
theorem outNeighbors_nonempty_of_isStronglyConnected [Nontrivial V]
    (hD : D.IsStronglyConnected) (x : V) :
    (outNeighbors D x).Nonempty := by
  obtain ⟨y, hyx⟩ := exists_ne x
  obtain ⟨z, hxz, _⟩ := Relation.ReflTransGen.cases_head (hD x y) |>.resolve_left hyx.symm
  exact ⟨z, (mem_outNeighbors_iff D x z).2 hxz⟩

/-- On a nontrivial strongly connected digraph, every vertex has a nonempty in-neighborhood. -/
theorem inNeighbors_nonempty_of_isStronglyConnected [Nontrivial V]
    (hD : D.IsStronglyConnected) (x : V) :
    (inNeighbors D x).Nonempty := by
  obtain ⟨y, hyx⟩ := exists_ne x
  obtain ⟨z, _, hzx⟩ := Relation.ReflTransGen.cases_tail (hD y x) |>.resolve_left hyx.symm
  exact ⟨z, (mem_inNeighbors_iff D x z).2 hzx⟩

/-- On a nontrivial strongly connected digraph, every vertex has positive degree (`deg_x ≠ 0`). -/
theorem degree_pos_of_isStronglyConnected [Nontrivial V]
    (hD : D.IsStronglyConnected) (x : V) :
    0 < degree D x := by
  obtain ⟨z, hz⟩ := outNeighbors_nonempty_of_isStronglyConnected D hD x
  rw [degree_def]
  exact Finset.card_pos.2
    ⟨z, (mem_neighbors_iff D x z).2 (Or.inr ((mem_outNeighbors_iff D x z).1 hz))⟩

end Neighborhoods

/-! ### 3. Directed $c$-Lipschitz Functions and Compactness
of $\mathrm{Lip}_{1, x_0}(\mathcal{V})$ -/

section LipschitzCompactness

variable {V : Type*}

/-- A function `f : V → ℝ` is `c`-Lipschitz with respect to `d` if `c > 0` and
`f y - f x ≤ c * d x y` for all `x, y : V`. -/
@[expose] def IsDirectedLipschitz (d : V → V → ℝ) (c : ℝ) (f : V → ℝ) : Prop :=
  0 < c ∧ DirectedLipschitz d c f

/-- Definitional unfolding of `IsDirectedLipschitz`. -/
theorem isDirectedLipschitz_def (d : V → V → ℝ) (c : ℝ) (f : V → ℝ) :
    IsDirectedLipschitz d c f = (0 < c ∧ DirectedLipschitz d c f) := by
  rfl

/-- Characterization of `IsDirectedLipschitz`. -/
@[simp]
theorem isDirectedLipschitz_iff (d : V → V → ℝ) (c : ℝ) (f : V → ℝ) :
    IsDirectedLipschitz d c f ↔ 0 < c ∧ ∀ x y : V, f y - f x ≤ c * d x y := by
  rfl

/-- The set `Lip₁(𝒱) = { f : 𝒱 → ℝ | ∀ x y, f y - f x ≤ d x y }` of $1$-Lipschitz functions. -/
@[expose] def LipOne (d : V → V → ℝ) : Set (V → ℝ) :=
  { f | DirectedLipschitz d 1 f }

/-- Definitional unfolding of `LipOne`. -/
theorem lipOne_def (d : V → V → ℝ) :
    LipOne d = { f : V → ℝ | DirectedLipschitz d 1 f } := by
  rfl

/-- Membership characterization for `LipOne`. -/
@[simp]
theorem mem_lipOne_iff (d : V → V → ℝ) (f : V → ℝ) :
    f ∈ LipOne d ↔ DirectedLipschitz d 1 f := by
  rfl

/-- The basepoint-normalized $1$-Lipschitz class `Lip_{1, x₀}(𝒱) = { f ∈ Lip₁(𝒱) | f x₀ = 0 }`. -/
@[expose] def LipOneBase (d : V → V → ℝ) (x₀ : V) : Set (V → ℝ) :=
  { f ∈ LipOne d | f x₀ = 0 }

/-- Definitional unfolding of `LipOneBase`. -/
theorem lipOneBase_def (d : V → V → ℝ) (x₀ : V) :
    LipOneBase d x₀ = { f ∈ LipOne d | f x₀ = 0 } := by
  rfl

/-- Membership characterization for `LipOneBase`. -/
@[simp]
theorem mem_lipOneBase_iff (d : V → V → ℝ) (x₀ : V) (f : V → ℝ) :
    f ∈ LipOneBase d x₀ ↔ DirectedLipschitz d 1 f ∧ f x₀ = 0 := by
  rfl

/-- Uniform pointwise bound `|f x| ≤ max (d x₀ x) (d x x₀) ≤ directedDiam d` on `LipOneBase d x₀`.
-/
theorem abs_le_directedDiam_of_mem_lipOneBase [Finite V] {d : V → V → ℝ} {x₀ : V} {f : V → ℝ}
    (hf : f ∈ LipOneBase d x₀) (x : V) :
    |f x| ≤ max (d x₀ x) (d x x₀) ∧ max (d x₀ x) (d x x₀) ≤ directedDiam d := by
  have h1 : |f x| ≤ max (d x₀ x) (d x x₀) := by
    simpa [hf.2] using abs_sub_le_max_of_directedLipschitz hf.1 x x₀
  exact ⟨h1, max_le (le_directedDiam d x₀ x) (le_directedDiam d x x₀)⟩

/-- Closedness of `LipOneBase d x₀` in `V → ℝ`. -/
theorem isClosed_lipOneBase (d : V → V → ℝ) (x₀ : V) :
    IsClosed (LipOneBase d x₀) :=
  (isClosed_directedLipschitz d 1).inter (isClosed_eq (continuous_apply x₀) continuous_const)

/-- Compactness of `LipOneBase d x₀` in `V → ℝ`. -/
theorem isCompact_lipOneBase [Finite V] (d : V → V → ℝ) [IsDirectedMetric d] (x₀ : V) :
    IsCompact (LipOneBase d x₀) :=
  isCompact_directedLipschitz_zero d x₀

end LipschitzCompactness

end Papers.arxiv_2509_19989
