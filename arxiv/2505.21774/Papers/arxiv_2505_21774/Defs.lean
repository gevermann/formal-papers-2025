module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Subhra Hazra, Frank den Hollander,
   Nelly Litvak, Azadeh Parvaneh, "The friendship paradox for trees", arXiv:2505.21774,
   https://arxiv.org/abs/2505.21774, DOI: https://doi.org/10.1214/26-ejp1575. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import PaperLib.Probability.BranchingProcess.UlamHarrisTree
public import PaperLib.Probability.BranchingProcess.LukasiewiczWalk
public import PaperLib.Probability.BranchingProcess.Semigroup
public import PaperLib.Probability.Distributions.SizeBias

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Definitions and Basic API for the Friendship Paradox on Trees

This module defines the core mathematical notions and basic API for the formalization of
R. S. Hazra, F. den Hollander, N. Litvak, and A. Parvaneh, *"The friendship paradox for trees"*
(`arXiv:2505.21774`, *Electron. J. Probab.* 2026):

1. **Vertex types** (`VertexType`, `signType`): the three-element sign alphabet $S = \{-, 0, +\}$
   classifying vertices as negative, neutral, or positive according to the sign of their
   friendship-bias.
2. **Finite-graph friendship-bias and tree significance** (`friendshipBias`, `vertexType`,
   `typeCount`, `posCount`, `negCount`, `neutralCount`, `IsSignificantTree`,
   `IsStrictlySignificantTree`, `IsBranchingPoint`).
3. **Infinite Ulam–Harris / Galton–Watson tree vertex and edge ball statistics** (`gwDegree`,
   `gwVertexBias`, `gwVertexType`, `ballTypeCount`, `ballEdgeTypeCount`,
   `IsInfiniteTreeSignificant`, `IsInfiniteTreeStrictlySignificant`).
4. **Offspring standing conditions and limiting densities/correlations** (`SatisfiesOffspringCond`,
   `vertexTypeDensity`, `parentTypeDensity`, `edgeTypeCorrelation`, `childPosProb`,
   `MonotonePositiveCriterion`).

All statements hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2505_21774

open Finset Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! ### 1. Vertex types `S = {-, 0, +}` -/

section VertexTypes

/-- The three-element vertex type alphabet $S = \{-, 0, +\}$ classifying a vertex according to
the sign of its friendship-bias: negative (`neg`), neutral (`neutral`), or positive (`pos`). -/
inductive VertexType : Type
  | neg
  | neutral
  | pos
  deriving DecidableEq, Repr

instance : Fintype VertexType where
  elems := {.neg, .neutral, .pos}
  complete := by rintro (_ | _ | _) <;> simp

/-- The vertex type alphabet has cardinality $3$. -/
@[simp]
theorem card_vertexType : Fintype.card VertexType = 3 := rfl

/-- Summation over `VertexType` expands as the sum over `.neg`, `.neutral`, and `.pos`. -/
theorem sum_vertexType {M : Type*} [AddCommMonoid M] (f : VertexType → M) :
    ∑ χ : VertexType, f χ = f .neg + f .neutral + f .pos := by
  change ({VertexType.neg, VertexType.neutral, VertexType.pos} : Finset VertexType).sum f = _
  simp [add_assoc]

/-- Sign classification $\mathrm{sign}(x) \in \{-, 0, +\}$ of a real number $x \in \mathbb{R}$. -/
noncomputable def signType (x : ℝ) : VertexType :=
  if 0 < x then .pos else if x < 0 then .neg else .neutral

/-- Definitional unfolding of `signType`. -/
theorem signType_def (x : ℝ) :
    signType x = if 0 < x then .pos else if x < 0 then .neg else .neutral := by rfl

/-- `signType x = .pos` when `0 < x`. -/
@[simp]
theorem signType_of_pos {x : ℝ} (hx : 0 < x) : signType x = .pos := by
  simp [signType_def, hx]

/-- `signType x = .neg` when `x < 0`. -/
@[simp]
theorem signType_of_neg {x : ℝ} (hx : x < 0) : signType x = .neg := by
  have hn : ¬ 0 < x := not_lt.mpr hx.le
  simp [signType_def, hn, hx]

/-- `signType 0 = .neutral`. -/
@[simp]
theorem signType_zero : signType 0 = .neutral := by
  simp [signType_def]

/-- `signType 1 = .pos`. -/
theorem signType_one : signType 1 = .pos :=
  signType_of_pos zero_lt_one

/-- `signType (-1) = .neg`. -/
theorem signType_neg_one : signType (-1) = .neg :=
  signType_of_neg (by norm_num)

/-- Characterization of `signType x = .pos`. -/
@[simp]
theorem signType_eq_pos_iff {x : ℝ} : signType x = .pos ↔ 0 < x := by
  by_cases h1 : 0 < x <;> by_cases h2 : x < 0 <;> simp [signType_def, h1, h2]

/-- Characterization of `signType x = .neg`. -/
@[simp]
theorem signType_eq_neg_iff {x : ℝ} : signType x = .neg ↔ x < 0 := by
  by_cases h1 : 0 < x <;> by_cases h2 : x < 0 <;> simp [signType_def, h1, h2]
  linarith

/-- Characterization of `signType x = .neutral`. -/
@[simp]
theorem signType_eq_neutral_iff {x : ℝ} : signType x = .neutral ↔ x = 0 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [h, h.ne]
  · simp [signType_def]
  · simp [h, h.ne']

/-- Multiplication by a strictly positive constant preserves `signType`. -/
theorem signType_mul_pos {c x : ℝ} (hc : 0 < c) : signType (c * x) = signType x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [mul_neg_of_pos_of_neg hc hx, hx]
  · simp
  · simp [mul_pos hc hx, hx]

/-- Division by a strictly positive constant preserves `signType`. -/
theorem signType_div_pos {c x : ℝ} (hc : 0 < c) : signType (x / c) = signType x := by
  rw [div_eq_inv_mul]
  exact signType_mul_pos (inv_pos.mpr hc)

/-- Characterization of `signType ((a : ℝ) - (b : ℝ)) = .pos` for natural numbers `a, b`. -/
theorem signType_sub_natCast_eq_pos_iff (a b : ℕ) :
    signType ((a : ℝ) - (b : ℝ)) = .pos ↔ b < a := by
  rw [signType_eq_pos_iff, sub_pos, Nat.cast_lt]

/-- Characterization of `signType ((a : ℝ) - (b : ℝ)) = .neg` for natural numbers `a, b`. -/
theorem signType_sub_natCast_eq_neg_iff (a b : ℕ) :
    signType ((a : ℝ) - (b : ℝ)) = .neg ↔ a < b := by
  rw [signType_eq_neg_iff, sub_neg, Nat.cast_lt]

/-- Characterization of `signType ((a : ℝ) - (b : ℝ)) = .neutral` for natural numbers `a, b`. -/
theorem signType_sub_natCast_eq_neutral_iff (a b : ℕ) :
    signType ((a : ℝ) - (b : ℝ)) = .neutral ↔ a = b := by
  rw [signType_eq_neutral_iff, sub_eq_zero, Nat.cast_inj]

/-- Characterization of `signType (z : ℝ) = .pos` for an integer `z`. -/
theorem signType_intCast_eq_pos_iff (z : ℤ) : signType (z : ℝ) = .pos ↔ 0 < z := by
  rw [signType_eq_pos_iff, Int.cast_pos]

/-- Characterization of `signType (z : ℝ) = .neg` for an integer `z`. -/
theorem signType_intCast_eq_neg_iff (z : ℤ) : signType (z : ℝ) = .neg ↔ z < 0 := by
  rw [signType_eq_neg_iff, Int.cast_lt_zero]

/-- Characterization of `signType (z : ℝ) = .neutral` for an integer `z`. -/
theorem signType_intCast_eq_neutral_iff (z : ℤ) : signType (z : ℝ) = .neutral ↔ z = 0 := by
  rw [signType_eq_neutral_iff, Int.cast_eq_zero]

end VertexTypes

/-! ### 2. Finite-graph friendship-bias and tree significance -/

section FiniteGraphs

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The friendship-bias $\Delta_u = \frac{1}{d_u}\sum_{v \sim u} d_v - d_u$ of a vertex $u$ in a
finite simple graph $G$, with the paper's convention $\Delta_u = 0$ when $d_u = 0$. -/
noncomputable def friendshipBias (u : V) : ℝ :=
  if G.degree u = 0 then 0
  else ((∑ v ∈ G.neighborFinset u, (G.degree v : ℝ)) / (G.degree u : ℝ)) - (G.degree u : ℝ)

/-- Definitional unfolding of `friendshipBias`. -/
theorem friendshipBias_def (u : V) :
    friendshipBias G u =
      if G.degree u = 0 then 0
      else ((∑ v ∈ G.neighborFinset u, (G.degree v : ℝ)) / (G.degree u : ℝ)) -
        (G.degree u : ℝ) := by rfl

/-- An isolated vertex (`G.degree u = 0`) has friendship-bias `0`. -/
@[simp]
theorem friendshipBias_of_degree_eq_zero {u : V} (h : G.degree u = 0) :
    friendshipBias G u = 0 := by
  simp [friendshipBias_def, h]

/-- Explicit formula for `friendshipBias` at a vertex of strictly positive degree. -/
theorem friendshipBias_of_degree_pos {u : V} (h : 0 < G.degree u) :
    friendshipBias G u =
      ((∑ v ∈ G.neighborFinset u, (G.degree v : ℝ)) / (G.degree u : ℝ)) -
        (G.degree u : ℝ) := by
  simp [friendshipBias_def, h.ne']

/-- Single-fraction form of `friendshipBias` at a vertex of strictly positive degree. -/
theorem friendshipBias_eq_div_sub {u : V} (h : 0 < G.degree u) :
    friendshipBias G u =
      ((∑ v ∈ G.neighborFinset u, (G.degree v : ℝ)) - ((G.degree u : ℝ)) ^ 2) /
        (G.degree u : ℝ) := by
  have hpos : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr h
  rw [friendshipBias_of_degree_pos G h]
  field_simp [hpos.ne']

/-- At a vertex of strictly positive degree, `0 < friendshipBias G u` holds iff
`(G.degree u)^2 < ∑ v ∈ G.neighborFinset u, G.degree v`. -/
theorem friendshipBias_pos_iff {u : V} (h : 0 < G.degree u) :
    0 < friendshipBias G u ↔ G.degree u ^ 2 < ∑ v ∈ G.neighborFinset u, G.degree v := by
  have hpos : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr h
  rw [friendshipBias_eq_div_sub G h, div_pos_iff_of_pos_right hpos, sub_pos]
  norm_cast

/-- At a vertex of strictly positive degree, `friendshipBias G u < 0` holds iff
`∑ v ∈ G.neighborFinset u, G.degree v < (G.degree u)^2`. -/
theorem friendshipBias_neg_iff {u : V} (h : 0 < G.degree u) :
    friendshipBias G u < 0 ↔ ∑ v ∈ G.neighborFinset u, G.degree v < G.degree u ^ 2 := by
  have hpos : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr h
  rw [friendshipBias_eq_div_sub G h, div_lt_iff₀ hpos, zero_mul, sub_lt_zero]
  norm_cast

/-- Characterization of `friendshipBias G u = 0`. -/
theorem friendshipBias_eq_zero_iff (u : V) :
    friendshipBias G u = 0 ↔
      G.degree u = 0 ∨ ∑ v ∈ G.neighborFinset u, G.degree v = G.degree u ^ 2 := by
  by_cases h : G.degree u = 0
  · simp [h]
  · have hpos : 0 < G.degree u := Nat.pos_of_ne_zero h
    have hposR : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr hpos
    rw [friendshipBias_eq_div_sub G hpos, div_eq_zero_iff, sub_eq_zero, or_iff_left hposR.ne']
    norm_cast
    simp [h]

/-- At a leaf (`G.degree u = 1`) adjacent to `v`, `friendshipBias G u = G.degree v - 1`. -/
theorem friendshipBias_of_degree_eq_one {u v : V} (hu : G.degree u = 1) (hadj : G.Adj u v) :
    friendshipBias G u = (G.degree v : ℝ) - 1 := by
  have hcard : (G.neighborFinset u).card = 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hu]
  have hmem : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u v).mpr hadj
  have hsing : G.neighborFinset u = {v} := Finset.card_eq_one.mp hcard |>.elim fun w hw ↦ by
    rw [hw] at hmem
    rw [hw, Finset.mem_singleton.mp hmem]
  rw [friendshipBias_of_degree_pos G (by omega), hsing, hu]
  simp

/-- The type (`neg`, `neutral`, or `pos`) of vertex `u` in `G`. -/
noncomputable def vertexType (u : V) : VertexType :=
  signType (friendshipBias G u)

/-- Definitional unfolding of `vertexType`. -/
theorem vertexType_def (u : V) : vertexType G u = signType (friendshipBias G u) := by rfl

/-- Characterization of `vertexType G u = .pos` when `0 < G.degree u`. -/
@[simp]
theorem vertexType_eq_pos_iff {u : V} (h : 0 < G.degree u) :
    vertexType G u = .pos ↔ G.degree u ^ 2 < ∑ v ∈ G.neighborFinset u, G.degree v := by
  rw [vertexType_def, signType_eq_pos_iff, friendshipBias_pos_iff G h]

/-- Characterization of `vertexType G u = .neg` when `0 < G.degree u`. -/
@[simp]
theorem vertexType_eq_neg_iff {u : V} (h : 0 < G.degree u) :
    vertexType G u = .neg ↔ ∑ v ∈ G.neighborFinset u, G.degree v < G.degree u ^ 2 := by
  rw [vertexType_def, signType_eq_neg_iff, friendshipBias_neg_iff G h]

/-- Characterization of `vertexType G u = .neutral`. -/
theorem vertexType_eq_neutral_iff (u : V) :
    vertexType G u = .neutral ↔
      G.degree u = 0 ∨ ∑ v ∈ G.neighborFinset u, G.degree v = G.degree u ^ 2 := by
  rw [vertexType_def, signType_eq_neutral_iff, friendshipBias_eq_zero_iff G u]

/-- A leaf (`G.degree u = 1`) whose unique neighbor `v` has degree `≥ 2` is positive. -/
theorem vertexType_of_degree_eq_one_of_two_le {u v : V} (hu : G.degree u = 1)
    (hadj : G.Adj u v) (hv : 2 ≤ G.degree v) :
    vertexType G u = .pos := by
  rw [vertexType_def, friendshipBias_of_degree_eq_one G hu hadj, signType_eq_pos_iff]
  have hvR : (2 : ℝ) ≤ G.degree v := Nat.cast_le.mpr hv
  linarith

/-- Number $N^\chi$ of vertices of type $\chi \in \{-, 0, +\}$ in `G`. -/
noncomputable def typeCount (χ : VertexType) : ℕ :=
  (Finset.univ.filter fun u ↦ vertexType G u = χ).card

/-- Definitional unfolding of `typeCount`. -/
theorem typeCount_def (χ : VertexType) :
    typeCount G χ = (Finset.univ.filter fun u ↦ vertexType G u = χ).card := by rfl

/-- Number $N^+$ of positive vertices in `G`. -/
noncomputable def posCount : ℕ := typeCount G .pos

/-- Number $N^-$ of negative vertices in `G`. -/
noncomputable def negCount : ℕ := typeCount G .neg

/-- Number $N^0$ of neutral vertices in `G`. -/
noncomputable def neutralCount : ℕ := typeCount G .neutral

/-- Unfolding of `posCount`. -/
@[simp]
theorem posCount_def : posCount G = typeCount G .pos := by rfl

/-- Unfolding of `negCount`. -/
@[simp]
theorem negCount_def : negCount G = typeCount G .neg := by rfl

/-- Unfolding of `neutralCount`. -/
@[simp]
theorem neutralCount_def : neutralCount G = typeCount G .neutral := by rfl

/-- The counts of negative, neutral, and positive vertices sum to `Fintype.card V`. -/
theorem sum_typeCount : ∑ χ : VertexType, typeCount G χ = Fintype.card V := by
  classical
  simp only [typeCount_def]
  rw [← Finset.card_biUnion]
  · congr 1
    ext u
    simp
  · intro χ₁ _ χ₂ _ hne
    exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)

/-- $N^+ + N^- + N^0 = |V(G)|$. -/
theorem posCount_add_negCount_add_neutralCount :
    posCount G + negCount G + neutralCount G = Fintype.card V := by
  have h := sum_typeCount G
  rw [sum_vertexType] at h
  simp only [posCount_def, negCount_def, neutralCount_def]
  linarith

/-- A finite simple graph `G` is *significant* when $N^+ \ge N^-$. -/
def IsSignificantTree : Prop :=
  negCount G ≤ posCount G

/-- A finite simple graph `G` is *strictly significant* when $N^+ > N^-$. -/
def IsStrictlySignificantTree : Prop :=
  negCount G < posCount G

/-- Unfolding of `IsSignificantTree`. -/
theorem isSignificantTree_iff : IsSignificantTree G ↔ negCount G ≤ posCount G := by rfl

/-- Unfolding of `IsStrictlySignificantTree`. -/
theorem isStrictlySignificantTree_iff : IsStrictlySignificantTree G ↔ negCount G < posCount G := by
  rfl

/-- Strict significance implies significance. -/
theorem IsStrictlySignificantTree.isSignificantTree (h : IsStrictlySignificantTree G) :
    IsSignificantTree G :=
  le_of_lt h

/-- A vertex `u` of `G` is a *branching point* when its degree satisfies $d_u \ge 3$. -/
def IsBranchingPoint (u : V) : Prop :=
  3 ≤ G.degree u

/-- Unfolding of `IsBranchingPoint`. -/
theorem isBranchingPoint_iff (u : V) : IsBranchingPoint G u ↔ 3 ≤ G.degree u := by rfl

end FiniteGraphs

/-! ### 3. Infinite Ulam–Harris / Galton–Watson tree statistics -/

section InfiniteTrees

/-- Degree of an alive vertex `u` in the Ulam–Harris tree generated by `ω : List ℕ → ℕ`:
`ω []` at the root `[]` and `ω u + 1` at any non-root vertex `u ≠ []`. -/
def gwDegree (ω : List ℕ → ℕ) (u : List ℕ) : ℕ :=
  if u = [] then ω [] else ω u + 1

/-- Definitional unfolding of `gwDegree`. -/
theorem gwDegree_def (ω : List ℕ → ℕ) (u : List ℕ) :
    gwDegree ω u = if u = [] then ω [] else ω u + 1 := by rfl

/-- At the root `[]`, `gwDegree ω [] = ω []`. -/
@[simp]
theorem gwDegree_nil (ω : List ℕ → ℕ) : gwDegree ω [] = ω [] := by rfl

/-- At any non-root word `u ≠ []`, `gwDegree ω u = ω u + 1`. -/
@[simp]
theorem gwDegree_of_ne_nil (ω : List ℕ → ℕ) {u : List ℕ} (hu : u ≠ []) :
    gwDegree ω u = ω u + 1 := by
  simp [gwDegree_def, hu]

/-- For every alive word `u`, `gwDegree ω u` coincides with `(configTreeGraph ω).degree u`. -/
theorem gwDegree_eq_degree_configTreeGraph {ω : List ℕ → ℕ} {u : List ℕ}
    (hu : ulamHarrisAlive ω u = true) :
    gwDegree ω u = (configTreeGraph ω).degree u := by
  by_cases h : u = []
  · subst h
    rw [gwDegree_nil, degree_configTreeGraph_nil]
  · rw [gwDegree_of_ne_nil ω h, degree_configTreeGraph_of_alive_ne_nil hu h]

/-- Friendship-bias of an alive vertex `u` in the infinite Ulam–Harris tree `configTreeGraph ω`. -/
noncomputable def gwVertexBias (ω : List ℕ → ℕ) (u : List ℕ) : ℝ :=
  if gwDegree ω u = 0 then 0
  else ((∑ v ∈ configTreeNeighborFinset ω u, (gwDegree ω v : ℝ)) / (gwDegree ω u : ℝ)) -
    (gwDegree ω u : ℝ)

/-- Definitional unfolding of `gwVertexBias`. -/
theorem gwVertexBias_def (ω : List ℕ → ℕ) (u : List ℕ) :
    gwVertexBias ω u =
      if gwDegree ω u = 0 then 0
      else ((∑ v ∈ configTreeNeighborFinset ω u, (gwDegree ω v : ℝ)) / (gwDegree ω u : ℝ)) -
        (gwDegree ω u : ℝ) := by rfl

/-- Vertex type (`neg`, `neutral`, or `pos`) of `u` in the infinite tree `configTreeGraph ω`. -/
noncomputable def gwVertexType (ω : List ℕ → ℕ) (u : List ℕ) : VertexType :=
  signType (gwVertexBias ω u)

/-- Definitional unfolding of `gwVertexType`. -/
theorem gwVertexType_def (ω : List ℕ → ℕ) (u : List ℕ) :
    gwVertexType ω u = signType (gwVertexBias ω u) := by rfl

/-- Explicit friendship-bias formula for an alive non-root child `p ++ [i]` (`i < ω p`). -/
theorem gwVertexBias_snoc {ω : List ℕ → ℕ} {p : List ℕ} (hp : ulamHarrisAlive ω p = true)
    {i : ℕ} (hi : i < ω p) :
    gwVertexBias ω (p ++ [i]) =
      (((gwDegree ω p : ℝ) +
          ∑ j ∈ Finset.range (ω (p ++ [i])), ((ω (p ++ [i] ++ [j]) : ℝ) + 1)) /
        ((ω (p ++ [i]) : ℝ) + 1)) - ((ω (p ++ [i]) : ℝ) + 1) := by
  have halive : ulamHarrisAlive ω (p ++ [i]) = true := by
    rw [ulamHarrisAlive_snoc, hp, Bool.true_and, decide_eq_true_eq]
    exact hi
  have hne : p ++ [i] ≠ [] := by simp
  have hdeg : gwDegree ω (p ++ [i]) = ω (p ++ [i]) + 1 := gwDegree_of_ne_nil ω hne
  have hdeg_ne : gwDegree ω (p ++ [i]) ≠ 0 := by omega
  have hdrop : (p ++ [i]).dropLast = p := by simp
  have hnotMem : p ∉ (Finset.range (ω (p ++ [i]))).image (fun j ↦ (p ++ [i]) ++ [j]) := by
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro j _ heq
    have hlen := congrArg List.length heq
    simp at hlen
  have hinj : Set.InjOn (fun j ↦ (p ++ [i]) ++ [j]) (Finset.range (ω (p ++ [i]))) := by
    intro j₁ _ j₂ _ heq
    exact List.singleton_inj.mp (List.append_cancel_left heq)
  have hsum : ∑ j ∈ Finset.range (ω (p ++ [i])), (gwDegree ω (p ++ [i] ++ [j]) : ℝ) =
      ∑ j ∈ Finset.range (ω (p ++ [i])), ((ω (p ++ [i] ++ [j]) : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjne : (p ++ [i]) ++ [j] ≠ [] := by simp
    rw [gwDegree_of_ne_nil ω hjne, Nat.cast_add, Nat.cast_one]
  simp only [gwVertexBias_def, configTreeNeighborFinset_def, hdeg, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, ↓reduceIte, halive, hne, Nat.cast_add, Nat.cast_one, hdrop,
    Finset.sum_insert hnotMem, Finset.sum_image hinj, hsum]

/-- Explicit `signType` formula for an alive child `p ++ [i]` (`i < ω p`). -/
theorem gwVertexType_snoc {ω : List ℕ → ℕ} {p : List ℕ} (hp : ulamHarrisAlive ω p = true)
    {i : ℕ} (hi : i < ω p) :
    gwVertexType ω (p ++ [i]) =
      signType (((gwDegree ω p : ℝ) - 1) +
        (∑ j ∈ Finset.range (ω (p ++ [i])), (ω (p ++ [i] ++ [j]) : ℝ)) -
        (ω (p ++ [i]) : ℝ) * ((ω (p ++ [i]) : ℝ) + 1)) := by
  have hpos : (0 : ℝ) < (ω (p ++ [i]) : ℝ) + 1 := by positivity
  rw [gwVertexType_def, gwVertexBias_snoc hp hi, ← signType_mul_pos hpos]
  congr 1
  field_simp [hpos.ne']
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  ring

/-- When the parent `p` is non-root (`p ≠ []`), the type of `p ++ [i]` simplifies to
`signType (ω p + ∑_{j < ω (p ++ [i])} ω (p ++ [i] ++ [j]) - ω (p ++ [i]) * (ω (p ++ [i]) + 1))`. -/
theorem gwVertexType_snoc_of_ne_nil {ω : List ℕ → ℕ} {p : List ℕ}
    (hp : ulamHarrisAlive ω p = true) (hpne : p ≠ []) {i : ℕ} (hi : i < ω p) :
    gwVertexType ω (p ++ [i]) =
      signType ((ω p : ℝ) +
        (∑ j ∈ Finset.range (ω (p ++ [i])), (ω (p ++ [i] ++ [j]) : ℝ)) -
        (ω (p ++ [i]) : ℝ) * ((ω (p ++ [i]) : ℝ) + 1)) := by
  rw [gwVertexType_snoc hp hi, gwDegree_of_ne_nil ω hpne, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_right]

/-- Shift representation for the type of the `i`-th child `v ++ [i]` of a non-root alive vertex
`v ≠ []`: it depends solely on the shifted configuration `ulamHarrisShift v ω`. -/
theorem gwVertexType_append_snoc_eq {ω : List ℕ → ℕ} {v : List ℕ}
    (hv : ulamHarrisAlive ω v = true) (hvne : v ≠ []) {i : ℕ} (hi : i < ω v) :
    gwVertexType ω (v ++ [i]) =
      signType (((ulamHarrisShift v ω) [] : ℝ) +
        (∑ j ∈ Finset.range ((ulamHarrisShift v ω) [i]),
          ((ulamHarrisShift v ω) [i, j] : ℝ)) -
        ((ulamHarrisShift v ω) [i] : ℝ) * (((ulamHarrisShift v ω) [i] : ℝ) + 1)) := by
  rw [gwVertexType_snoc_of_ne_nil hv hvne hi]
  simp [ulamHarrisShift_apply, List.append_assoc]

/-- Number $N_m^\chi$ of vertices in the ball $\mathcal{T}_\infty^m$ having type $\chi \in S$ in
the infinite tree $\mathcal{T}_\infty$. -/
noncomputable def ballTypeCount (ω : List ℕ → ℕ) (m : ℕ) (χ : VertexType) : ℕ :=
  ((ulamHarrisBallFinset ω m).filter fun u ↦ gwVertexType ω u = χ).card

/-- Definitional unfolding of `ballTypeCount`. -/
theorem ballTypeCount_def (ω : List ℕ → ℕ) (m : ℕ) (χ : VertexType) :
    ballTypeCount ω m χ =
      ((ulamHarrisBallFinset ω m).filter fun u ↦ gwVertexType ω u = χ).card := by rfl

/-- Summing `ballTypeCount ω m χ` over `χ ∈ {-, 0, +}` gives `ulamHarrisBallSize ω m`. -/
theorem sum_ballTypeCount (ω : List ℕ → ℕ) (m : ℕ) :
    ∑ χ : VertexType, ballTypeCount ω m χ = ulamHarrisBallSize ω m := by
  rw [ulamHarrisBallSize_apply]
  simp only [ballTypeCount_def]
  rw [← Finset.card_biUnion]
  · congr 1
    ext u
    simp
  · intro χ₁ _ χ₂ _ hne
    exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)

/-- $N_m^+ + N_m^- + N_m^0 = N_m$. -/
theorem ballTypeCount_pos_add_neg_add_neutral (ω : List ℕ → ℕ) (m : ℕ) :
    ballTypeCount ω m .pos + ballTypeCount ω m .neg + ballTypeCount ω m .neutral =
      ulamHarrisBallSize ω m := by
  have h := sum_ballTypeCount ω m
  rw [sum_vertexType] at h
  linarith

/-- Number $N_m^{\tilde{\chi}\chi}$ of directed parent-to-child edges $(u, u \mathbin{++} [i])$ in
$\mathcal{T}_\infty^m$ where $u$ has type $\tilde{\chi}$ and $u \mathbin{++} [i]$ has type $\chi$
in $\mathcal{T}_\infty$. -/
noncomputable def ballEdgeTypeCount (ω : List ℕ → ℕ) : ℕ → VertexType → VertexType → ℕ
  | 0, _, _ => 0
  | m + 1, χ₁, χ₂ =>
    ∑ u ∈ ulamHarrisBallFinset ω m,
      if gwVertexType ω u = χ₁ then
        ((Finset.range (ω u)).filter fun i ↦ gwVertexType ω (u ++ [i]) = χ₂).card
      else 0

/-- At radius `0`, there are no edges, so `ballEdgeTypeCount ω 0 χ₁ χ₂ = 0`. -/
@[simp]
theorem ballEdgeTypeCount_zero (ω : List ℕ → ℕ) (χ₁ χ₂ : VertexType) :
    ballEdgeTypeCount ω 0 χ₁ χ₂ = 0 := by rfl

/-- Step formula for `ballEdgeTypeCount` at radius `m + 1`. -/
theorem ballEdgeTypeCount_succ (ω : List ℕ → ℕ) (m : ℕ) (χ₁ χ₂ : VertexType) :
    ballEdgeTypeCount ω (m + 1) χ₁ χ₂ =
      ∑ u ∈ ulamHarrisBallFinset ω m,
        if gwVertexType ω u = χ₁ then
          ((Finset.range (ω u)).filter fun i ↦ gwVertexType ω (u ++ [i]) = χ₂).card
        else 0 := by rfl

/-- Left marginal of `ballEdgeTypeCount ω (m + 1)`: summing over parent types $\tilde{\chi}$
counts all non-root vertices in $\mathcal{T}_\infty^{m+1}$ of type $\chi$. -/
theorem sum_left_ballEdgeTypeCount (ω : List ℕ → ℕ) (m : ℕ) (χ₂ : VertexType) :
    ∑ χ₁ : VertexType, ballEdgeTypeCount ω (m + 1) χ₁ χ₂ =
      ballTypeCount ω (m + 1) χ₂ - (if gwVertexType ω [] = χ₂ then 1 else 0) := by
  simp only [ballEdgeTypeCount_succ]
  rw [← Finset.sum_comm]
  have hinner (u : List ℕ) :
      ∑ χ₁ : VertexType, (if gwVertexType ω u = χ₁ then
        ((Finset.range (ω u)).filter fun i ↦ gwVertexType ω (u ++ [i]) = χ₂).card else 0) =
      ((Finset.range (ω u)).filter fun i ↦ gwVertexType ω (u ++ [i]) = χ₂).card := by
    simp
  simp_rw [hinner]
  have hbi : (ulamHarrisBallFinset ω (m + 1)).erase [] =
      (ulamHarrisBallFinset ω m).biUnion fun u ↦
        (Finset.range (ω u)).image (fun i ↦ u ++ [i]) := by
    ext w
    simp only [Finset.mem_erase, mem_ulamHarrisBallFinset, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨hwne, hwlen, hwalive⟩
      obtain ⟨u, i, rfl⟩ : ∃ u i, w = u ++ [i] := by
        cases w using List.reverseRecOn with
        | nil => exact absurd rfl hwne
        | append_singleton u i => exact ⟨u, i, rfl⟩
      rw [ulamHarrisAlive_snoc, Bool.and_eq_true, decide_eq_true_eq] at hwalive
      simp only [List.length_append, List.length_singleton] at hwlen
      exact ⟨u, ⟨by omega, hwalive.1⟩, i, hwalive.2, rfl⟩
    · rintro ⟨u, ⟨hulen, hualive⟩, i, hi, rfl⟩
      refine ⟨by simp, by simp; omega, ?_⟩
      rw [ulamHarrisAlive_snoc, hualive, Bool.true_and, decide_eq_true_eq]
      exact hi
  have hdisj : ((ulamHarrisBallFinset ω m : Set (List ℕ))).PairwiseDisjoint
      fun u ↦ (Finset.range (ω u)).image (fun i ↦ u ++ [i]) := by
    intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_range]
    rintro _ ⟨i₁, _, rfl⟩ ⟨i₂, _, heq⟩
    exact hne (List.append_inj_left' heq (by simp)).symm
  have hinj (u : List ℕ) : Set.InjOn (fun i ↦ u ++ [i]) (Finset.range (ω u)) := by
    intro i₁ _ i₂ _ heq
    exact List.singleton_inj.mp (List.append_cancel_left heq)
  have hcard_eq : (((ulamHarrisBallFinset ω (m + 1)).erase []).filter
      fun w ↦ gwVertexType ω w = χ₂).card =
      ∑ u ∈ ulamHarrisBallFinset ω m,
        ((Finset.range (ω u)).filter fun i ↦ gwVertexType ω (u ++ [i]) = χ₂).card := by
    rw [hbi, Finset.filter_biUnion, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.filter_image, Finset.card_image_of_injOn
        ((hinj u).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    · intro u₁ hu₁ u₂ hu₂ hne
      exact (hdisj hu₁ hu₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [← hcard_eq, ballTypeCount_def]
  have hnil_mem : [] ∈ ulamHarrisBallFinset ω (m + 1) := by
    simp [mem_ulamHarrisBallFinset]
  have hfe : ((ulamHarrisBallFinset ω (m + 1)).erase []).filter (fun w ↦ gwVertexType ω w = χ₂) =
      ((ulamHarrisBallFinset ω (m + 1)).filter (fun w ↦ gwVertexType ω w = χ₂)).erase [] := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [hfe]
  by_cases hnil : gwVertexType ω [] = χ₂
  · simp only [hnil, ↓reduceIte]
    rw [Finset.card_erase_of_mem]
    simp [hnil_mem, hnil]
  · simp only [hnil, ↓reduceIte, Nat.sub_zero]
    rw [Finset.erase_eq_of_notMem]
    simp [hnil]

/-- Right marginal of `ballEdgeTypeCount ω (m + 1)`: summing over child types $\chi$ weights each
parent $u \in \mathcal{T}_\infty^m$ of type $\tilde{\chi}$ by its offspring count $\omega(u)$. -/
theorem sum_right_ballEdgeTypeCount (ω : List ℕ → ℕ) (m : ℕ) (χ₁ : VertexType) :
    ∑ χ₂ : VertexType, ballEdgeTypeCount ω (m + 1) χ₁ χ₂ =
      ∑ u ∈ (ulamHarrisBallFinset ω m).filter (fun u ↦ gwVertexType ω u = χ₁), ω u := by
  simp only [ballEdgeTypeCount_succ]
  simp_rw [← Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.card_biUnion]
  · have hunion : (Finset.univ.biUnion fun χ₂ : VertexType ↦
        (Finset.range (ω u)).filter fun i ↦ gwVertexType ω (u ++ [i]) = χ₂) =
        Finset.range (ω u) := by
      ext i
      simp
    rw [hunion, Finset.card_range]
  · intro χ₂ _ χ₂' _ hne
    exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)

/-- The friendship paradox on an infinite Ulam–Harris tree `ω` is *significant*
when $\liminf_{m \to \infty} (N_m^+ - N_m^-) / N_m \ge 0$. -/
noncomputable def IsInfiniteTreeSignificant (ω : List ℕ → ℕ) : Prop :=
  0 ≤ Filter.liminf
    (fun m ↦ ((ballTypeCount ω m .pos : ℝ) - (ballTypeCount ω m .neg : ℝ)) /
      (ulamHarrisBallSize ω m : ℝ)) Filter.atTop

/-- The friendship paradox on an infinite Ulam–Harris tree `ω` is
*strictly significant* when $\liminf_{m \to \infty} (N_m^+ - N_m^-) / N_m > 0$. -/
noncomputable def IsInfiniteTreeStrictlySignificant (ω : List ℕ → ℕ) : Prop :=
  0 < Filter.liminf
    (fun m ↦ ((ballTypeCount ω m .pos : ℝ) - (ballTypeCount ω m .neg : ℝ)) /
      (ulamHarrisBallSize ω m : ℝ)) Filter.atTop

/-- Unfolding of `IsInfiniteTreeSignificant`. -/
theorem isInfiniteTreeSignificant_iff (ω : List ℕ → ℕ) :
    IsInfiniteTreeSignificant ω ↔
      0 ≤ Filter.liminf
        (fun m ↦ ((ballTypeCount ω m .pos : ℝ) - (ballTypeCount ω m .neg : ℝ)) /
          (ulamHarrisBallSize ω m : ℝ)) Filter.atTop := by rfl

/-- Unfolding of `IsInfiniteTreeStrictlySignificant`. -/
theorem isInfiniteTreeStrictlySignificant_iff (ω : List ℕ → ℕ) :
    IsInfiniteTreeStrictlySignificant ω ↔
      0 < Filter.liminf
        (fun m ↦ ((ballTypeCount ω m .pos : ℝ) - (ballTypeCount ω m .neg : ℝ)) /
          (ulamHarrisBallSize ω m : ℝ)) Filter.atTop := by rfl

/-- Strict significance implies significance for infinite trees. -/
theorem IsInfiniteTreeStrictlySignificant.isInfiniteTreeSignificant {ω : List ℕ → ℕ}
    (h : IsInfiniteTreeStrictlySignificant ω) :
    IsInfiniteTreeSignificant ω :=
  le_of_lt h

private lemma tendsto_ballTypeCount_pos_sub_neg {ω : List ℕ → ℕ} {fPos fNeg : ℝ}
    (hPos : Tendsto (fun m ↦ (ballTypeCount ω m .pos : ℝ) / (ulamHarrisBallSize ω m : ℝ))
      atTop (nhds fPos))
    (hNeg : Tendsto (fun m ↦ (ballTypeCount ω m .neg : ℝ) / (ulamHarrisBallSize ω m : ℝ))
      atTop (nhds fNeg)) :
    Tendsto
      (fun m ↦ ((ballTypeCount ω m .pos : ℝ) - (ballTypeCount ω m .neg : ℝ)) /
        (ulamHarrisBallSize ω m : ℝ))
      atTop (nhds (fPos - fNeg)) := by
  simpa only [sub_div] using hPos.sub hNeg

/-- If the densities of positive and negative vertices converge to `fPos` and `fNeg` with
`0 ≤ fPos - fNeg`, then `ω` is significant. -/
theorem isInfiniteTreeSignificant_of_tendsto {ω : List ℕ → ℕ} {fPos fNeg : ℝ}
    (hPos : Tendsto (fun m ↦ (ballTypeCount ω m .pos : ℝ) / (ulamHarrisBallSize ω m : ℝ))
      atTop (nhds fPos))
    (hNeg : Tendsto (fun m ↦ (ballTypeCount ω m .neg : ℝ) / (ulamHarrisBallSize ω m : ℝ))
      atTop (nhds fNeg))
    (hle : 0 ≤ fPos - fNeg) :
    IsInfiniteTreeSignificant ω := by
  rw [isInfiniteTreeSignificant_iff, (tendsto_ballTypeCount_pos_sub_neg hPos hNeg).liminf_eq]
  exact hle

/-- If the densities of positive and negative vertices converge to `fPos` and `fNeg` with
`0 < fPos - fNeg`, then `ω` is strictly significant. -/
theorem isInfiniteTreeStrictlySignificant_of_tendsto {ω : List ℕ → ℕ} {fPos fNeg : ℝ}
    (hPos : Tendsto (fun m ↦ (ballTypeCount ω m .pos : ℝ) / (ulamHarrisBallSize ω m : ℝ))
      atTop (nhds fPos))
    (hNeg : Tendsto (fun m ↦ (ballTypeCount ω m .neg : ℝ) / (ulamHarrisBallSize ω m : ℝ))
      atTop (nhds fNeg))
    (hlt : 0 < fPos - fNeg) :
    IsInfiniteTreeStrictlySignificant ω := by
  rw [isInfiniteTreeStrictlySignificant_iff,
    (tendsto_ballTypeCount_pos_sub_neg hPos hNeg).liminf_eq]
  exact hlt

/-- If the densities of positive and negative vertices converge to `fPos` and `fNeg` with
`fPos - fNeg < 0`, then `ω` is not significant. -/
theorem not_isInfiniteTreeSignificant_of_tendsto {ω : List ℕ → ℕ} {fPos fNeg : ℝ}
    (hPos : Tendsto (fun m ↦ (ballTypeCount ω m .pos : ℝ) / (ulamHarrisBallSize ω m : ℝ))
      atTop (nhds fPos))
    (hNeg : Tendsto (fun m ↦ (ballTypeCount ω m .neg : ℝ) / (ulamHarrisBallSize ω m : ℝ))
      atTop (nhds fNeg))
    (hlt : fPos - fNeg < 0) :
    ¬ IsInfiniteTreeSignificant ω := by
  rw [isInfiniteTreeSignificant_iff, (tendsto_ballTypeCount_pos_sub_neg hPos hNeg).liminf_eq]
  exact not_le.mpr hlt

end InfiniteTrees

/-! ### 4. Offspring standing assumption and limiting formulas -/

section OffspringAndDensities

/-- Standing offspring condition on a measure `μ` on `ℕ`: `μ` is a probability measure with
$\sum_{k \in \mathbb{N}} (k \log k)\,p_k < \infty$, $p_0 = 0$, and $p_1 < 1$. -/
def SatisfiesOffspringCond (μ : Measure ℕ) : Prop :=
  IsProbabilityMeasure μ ∧
    Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) μ ∧
    μ {0} = 0 ∧
    μ.real {1} < 1

/-- Characterization of `SatisfiesOffspringCond`. -/
theorem satisfiesOffspringCond_iff (μ : Measure ℕ) :
    SatisfiesOffspringCond μ ↔
      IsProbabilityMeasure μ ∧
        Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) μ ∧
        μ {0} = 0 ∧
        μ.real {1} < 1 := by rfl

/-- Under `SatisfiesOffspringCond μ`, `μ` is a probability measure. -/
theorem SatisfiesOffspringCond.isProbabilityMeasure {μ : Measure ℕ}
    (h : SatisfiesOffspringCond μ) : IsProbabilityMeasure μ := h.1

/-- Under `SatisfiesOffspringCond μ`, `k ↦ k * log k` is `μ`-integrable. -/
theorem SatisfiesOffspringCond.integrable_mul_log {μ : Measure ℕ}
    (h : SatisfiesOffspringCond μ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) μ := h.2.1

/-- Under `SatisfiesOffspringCond μ`, `μ {0} = 0`. -/
theorem SatisfiesOffspringCond.measure_zero {μ : Measure ℕ}
    (h : SatisfiesOffspringCond μ) : μ {0} = 0 := h.2.2.1

/-- Under `SatisfiesOffspringCond μ`, `μ.real {1} < 1`. -/
theorem SatisfiesOffspringCond.real_measure_one_lt {μ : Measure ℕ}
    (h : SatisfiesOffspringCond μ) : μ.real {1} < 1 := h.2.2.2

/-- Under `SatisfiesOffspringCond μ`, `μ` has finite offspring mean (`HasFiniteOffspringMean μ`). -/
theorem SatisfiesOffspringCond.hasFiniteOffspringMean {μ : Measure ℕ}
    (h : SatisfiesOffspringCond μ) : HasFiniteOffspringMean μ := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  refine ⟨h.isProbabilityMeasure, ?_⟩
  have hlog3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hdom : Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k + 2) μ :=
    h.integrable_mul_log.add (integrable_const 2)
  refine hdom.mono' (Measurable.of_discrete.aestronglyMeasurable) (ae_of_all _ fun k ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg k)]
  rcases le_or_gt k 2 with hk | hk
  · have hkR : (k : ℝ) ≤ 2 := Nat.cast_le.mpr hk
    have hnonneg : 0 ≤ (k : ℝ) * Real.log k :=
      mul_nonneg (Nat.cast_nonneg k) (Real.log_natCast_nonneg k)
    linarith
  · have hk3 : (3 : ℝ) ≤ k := Nat.cast_le.mpr hk
    have hlogk : 1 ≤ Real.log k := hlog3.trans (Real.log_le_log (by norm_num) hk3)
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- Under `SatisfiesOffspringCond μ`, the offspring mean is strictly greater than `1`. -/
theorem SatisfiesOffspringCond.one_lt_offspringMean {μ : Measure ℕ}
    (h : SatisfiesOffspringCond μ) : 1 < offspringMean μ := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hfin := h.hasFiniteOffspringMean
  rw [offspringMean_def]
  have hsub : (1 : ℝ) = ∫ _ : ℕ, (1 : ℝ) ∂μ := by simp
  rw [hsub]
  have hlt : 0 < ∫ k : ℕ, ((k : ℝ) - 1) ∂μ := by
    have hint : Integrable (fun k : ℕ ↦ (k : ℝ) - 1) μ :=
      hfin.integrable_natCast.sub (integrable_const 1)
    have hdecomp : ∫ k : ℕ, ((k : ℝ) - 1) ∂μ =
        (∫ k in ({0, 1} : Set ℕ), ((k : ℝ) - 1) ∂μ) +
        ∫ k in ({0, 1} : Set ℕ)ᶜ, ((k : ℝ) - 1) ∂μ := by
      rw [← integral_add_compl (MeasurableSet.of_discrete (s := ({0, 1} : Set ℕ))) hint]
    have h01 : ∫ k in ({0, 1} : Set ℕ), ((k : ℝ) - 1) ∂μ = 0 := by
      have hunion_set : ({0, 1} : Set ℕ) = ({0} : Set ℕ) ∪ {1} := by ext k; simp [or_comm]
      have h0 : ∫ k in ({0} : Set ℕ), ((k : ℝ) - 1) ∂μ = 0 := by
        simp [Measure.restrict_eq_zero.mpr h.measure_zero]
      have h1 : ∫ k in ({1} : Set ℕ), ((k : ℝ) - 1) ∂μ = 0 := by
        rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac]
        simp
      rw [hunion_set, setIntegral_union (by simp) MeasurableSet.of_discrete hint.integrableOn
        hint.integrableOn, h0, h1, zero_add]
    have hcompl_pos : 0 < μ ({0, 1} : Set ℕ)ᶜ := by
      rw [measure_compl (MeasurableSet.of_discrete (s := ({0, 1} : Set ℕ))) (measure_ne_top μ _),
        measure_univ]
      have hunion : μ ({0, 1} : Set ℕ) ≤ μ ({0} : Set ℕ) + μ ({1} : Set ℕ) :=
        measure_union_le ({0} : Set ℕ) {1}
      rw [h.measure_zero, zero_add] at hunion
      have h1lt : μ ({1} : Set ℕ) < 1 := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ {1}), ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr h.real_measure_one_lt
      exact tsub_pos_of_lt (hunion.trans_lt h1lt)
    have hcompl_ge : (μ ({0, 1} : Set ℕ)ᶜ).toReal ≤
        ∫ k in ({0, 1} : Set ℕ)ᶜ, ((k : ℝ) - 1) ∂μ := by
      have h1 : (μ ({0, 1} : Set ℕ)ᶜ).toReal =
          ∫ _ in ({0, 1} : Set ℕ)ᶜ, (1 : ℝ) ∂μ := by
        simp [Measure.real]
      rw [h1]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
        hint.integrableOn (MeasurableSet.of_discrete (s := ({0, 1} : Set ℕ)ᶜ)) fun k hk ↦ ?_
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk
      have hk2 : (2 : ℝ) ≤ k := Nat.cast_le.mpr (by omega : 2 ≤ k)
      linarith
    have htoReal_pos : 0 < (μ ({0, 1} : Set ℕ)ᶜ).toReal :=
      ENNReal.toReal_pos hcompl_pos.ne' (measure_ne_top μ _)
    linarith
  rw [integral_sub hfin.integrable_natCast (integrable_const 1)] at hlt
  linarith

/-- Under `SatisfiesOffspringCond μ`, `μ` is supercritical (`IsSupercriticalOffspring μ`). -/
theorem SatisfiesOffspringCond.isSupercriticalOffspring {μ : Measure ℕ}
    (h : SatisfiesOffspringCond μ) : IsSupercriticalOffspring μ :=
  ⟨h.hasFiniteOffspringMean, h.one_lt_offspringMean⟩

/-- Under `SatisfiesOffspringCond μ`, `natSizeBias μ` is a probability measure. -/
theorem SatisfiesOffspringCond.isProbabilityMeasure_natSizeBias {μ : Measure ℕ}
    (h : SatisfiesOffspringCond μ) : IsProbabilityMeasure (natSizeBias μ) := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hfin := h.hasFiniteOffspringMean
  have hmean := h.one_lt_offspringMean
  have heq : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ) = ENNReal.ofReal (offspringMean μ) := by
    rw [offspringMean_def]
    have hfun : (fun k : ℕ ↦ (k : ℝ≥0∞)) = fun k : ℕ ↦ ENNReal.ofReal (k : ℝ) := by
      funext k; simp
    rw [hfun, ← ofReal_integral_eq_lintegral_ofReal hfin.integrable_natCast
      (ae_of_all _ fun k ↦ Nat.cast_nonneg k)]
  refine ProbabilityTheory.isProbabilityMeasure_natSizeBias ?_ ?_
  · rw [heq]
    exact ENNReal.ofReal_pos.mpr (zero_lt_one.trans hmean)
  · rw [heq]
    exact ENNReal.ofReal_ne_top

/-- Limiting vertex type density $f^\chi$:
$$f^\chi = \sum_{k \in \mathbb{N}_0} p_k\,
\mathbb{P}\big(\mathrm{sign}[\tilde{X} + S_k - k(k+1)] = \chi\big).$$ -/
noncomputable def vertexTypeDensity (μ : Measure ℕ) (χ : VertexType) : ℝ :=
  ∑' k : ℕ, μ.real {k} *
    ((natSizeBias μ).prod (μ.convolutionPower k)).real
      {p : ℕ × ℕ | signType ((p.1 : ℝ) + (p.2 : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ}

/-- Definitional unfolding of `vertexTypeDensity`. -/
theorem vertexTypeDensity_def (μ : Measure ℕ) (χ : VertexType) :
    vertexTypeDensity μ χ =
      ∑' k : ℕ, μ.real {k} *
        ((natSizeBias μ).prod (μ.convolutionPower k)).real
          {p : ℕ × ℕ | signType ((p.1 : ℝ) + (p.2 : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ} := by rfl

/-- Limiting size-biased parent type density $\tilde{f}^\chi$:
$$\tilde{f}^\chi = \sum_{\tilde{k} \in \mathbb{N}_0} \tilde{p}_{\tilde{k}}\,
\mathbb{P}\big(\mathrm{sign}[\tilde{X} + S_{\tilde{k}} - \tilde{k}(\tilde{k}+1)] = \chi\big).$$ -/
noncomputable def parentTypeDensity (μ : Measure ℕ) (χ : VertexType) : ℝ :=
  ∑' tk : ℕ, (natSizeBias μ).real {tk} *
    ((natSizeBias μ).prod (μ.convolutionPower tk)).real
      {p : ℕ × ℕ | signType ((p.1 : ℝ) + (p.2 : ℝ) - (tk : ℝ) * ((tk : ℝ) + 1)) = χ}

/-- Definitional unfolding of `parentTypeDensity`. -/
theorem parentTypeDensity_def (μ : Measure ℕ) (χ : VertexType) :
    parentTypeDensity μ χ =
      ∑' tk : ℕ, (natSizeBias μ).real {tk} *
        ((natSizeBias μ).prod (μ.convolutionPower tk)).real
          {p : ℕ × ℕ | signType ((p.1 : ℝ) + (p.2 : ℝ) - (tk : ℝ) * ((tk : ℝ) + 1)) = χ} := by
  rfl

/-- Limiting directed edge type correlation $f^{\tilde{\chi}\chi}$:
$$f^{\tilde{\chi}\chi} = \sum_{\tilde{k} \in \mathbb{N}_0} \sum_{k \in \mathbb{N}_0}
\tilde{p}_{\tilde{k}}\,p_k\,
\mathbb{P}\big(\mathrm{sign}[\tilde{X} + S_{\tilde{k}-1} + k - \tilde{k}(\tilde{k}+1)] =
\tilde{\chi}\big)\,\mathbb{P}\big(\mathrm{sign}[\tilde{k} + S_k - k(k+1)] = \chi\big).$$ -/
noncomputable def edgeTypeCorrelation (μ : Measure ℕ) (χ₁ χ₂ : VertexType) : ℝ :=
  ∑' tk : ℕ, ∑' k : ℕ,
    (natSizeBias μ).real {tk} * μ.real {k} *
      ((natSizeBias μ).prod (μ.convolutionPower (tk - 1))).real
        {p : ℕ × ℕ |
          signType ((p.1 : ℝ) + (p.2 : ℝ) + (k : ℝ) - (tk : ℝ) * ((tk : ℝ) + 1)) = χ₁} *
      (μ.convolutionPower k).real
        {s : ℕ | signType ((tk : ℝ) + (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ₂}

/-- Definitional unfolding of `edgeTypeCorrelation`. -/
theorem edgeTypeCorrelation_def (μ : Measure ℕ) (χ₁ χ₂ : VertexType) :
    edgeTypeCorrelation μ χ₁ χ₂ =
      ∑' tk : ℕ, ∑' k : ℕ,
        (natSizeBias μ).real {tk} * μ.real {k} *
          ((natSizeBias μ).prod (μ.convolutionPower (tk - 1))).real
            {p : ℕ × ℕ |
              signType ((p.1 : ℝ) + (p.2 : ℝ) + (k : ℝ) - (tk : ℝ) * ((tk : ℝ) + 1)) = χ₁} *
          (μ.convolutionPower k).real
            {s : ℕ | signType ((tk : ℝ) + (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ₂} := by rfl

/-- Conditional probability $f(\tilde{k}, k) = \mathbb{P}(\tilde{k} + S_k - k(k+1) > 0)$ that a
child with $k$ offspring whose parent has $\tilde{k}$ offspring is positive. -/
noncomputable def childPosProb (μ : Measure ℕ) (tk k : ℕ) : ℝ :=
  (μ.convolutionPower k).real {s : ℕ | (k : ℝ) * ((k : ℝ) + 1) < (tk : ℝ) + (s : ℝ)}

/-- Definitional unfolding of `childPosProb`. -/
theorem childPosProb_def (μ : Measure ℕ) (tk k : ℕ) :
    childPosProb μ tk k =
      (μ.convolutionPower k).real {s : ℕ | (k : ℝ) * ((k : ℝ) + 1) < (tk : ℝ) + (s : ℝ)} := by rfl

/-- Equivalent `signType = .pos` characterization of `childPosProb`. -/
theorem childPosProb_eq_signType (μ : Measure ℕ) (tk k : ℕ) :
    childPosProb μ tk k =
      (μ.convolutionPower k).real
        {s : ℕ | signType ((tk : ℝ) + (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = .pos} := by
  rw [childPosProb_def]
  congr 1
  ext s
  simp [sub_pos]

/-- Sufficient monotonicity condition on an offspring distribution `μ`: for each $\tilde{k}$ in
the support of $\tilde{p}$, the map $k \mapsto \mathbb{P}(\tilde{k} + S_k - k(k+1) > 0)$ is
non-increasing on the support of `μ`. -/
def MonotonePositiveCriterion (μ : Measure ℕ) : Prop :=
  ∀ tk : ℕ, 0 < natSizeBias μ {tk} →
    AntitoneOn (fun k : ℕ ↦ childPosProb μ tk k) {k : ℕ | 0 < μ {k}}

/-- Characterization of `MonotonePositiveCriterion`. -/
theorem monotonePositiveCriterion_iff (μ : Measure ℕ) :
    MonotonePositiveCriterion μ ↔
      ∀ tk : ℕ, 0 < natSizeBias μ {tk} →
        AntitoneOn (fun k : ℕ ↦ childPosProb μ tk k) {k : ℕ | 0 < μ {k}} := by rfl

end OffspringAndDensities

end Papers.arxiv_2505_21774
