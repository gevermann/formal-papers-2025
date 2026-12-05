module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarizadeh, "Fastest mixing
   reversible Markov chain on friendship graph: Trade-off between transition probabilities among
   friends and convergence rate", arXiv:2501.02117 (v1), https://arxiv.org/abs/2501.02117, DOI:
   https://doi.org/10.1016/j.sysconle.2019.07.001. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.CycleMultiples
public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import PaperLib.Combinatorics.Ramsey.FriendshipGraph
public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Mathlib.Analysis.Normed.Field.Basic

/-!
# Definitions: Friendship Graph, Reversible Markov Chains, Laplacian, and Multi-Objective Problem

This module formalizes Section 2.1, Section 2.2 (Problem (3)-(4)), and Section 2.3 (Equations
(5)-(7) and Laplacian feasibility) of Saber Jafarizadeh, *"Fastest mixing reversible Markov chain on
friendship graph: Trade-off between transition probabilities among friends and convergence rate"*
(arXiv:2501.02117v1) in Lean under standard Lean axioms, built directly on canonical upstream
`Mathlib` and `PaperLib` carriers.

## Main declarations

* `Papers.arxiv_2501_02117.centerVertex`, `bladeLeft`, `bladeRight`,
  `eq_center_or_bladeLeft_or_bladeRight`, `sum_fin_two_mul_add_one`: vertex indexing of
  $\mathcal{F}_m$ on `Fin (2 * m + 1)`.
* `Papers.arxiv_2501_02117.friendshipGraph`, `starGraph`: aliases of the canonical
  `SimpleGraph.windmillGraph (2 * m + 1)` and `SimpleGraph.starGraph (0 : Fin (m + 1))`, with
  isomorphism `friendshipGraphIso` to `SimpleGraph.friendshipGraph m`, edge partition
  `isSpokeEdge` / `isFriendEdge`, and `friendshipGraph_unique_common_neighbor`.
* `Papers.arxiv_2501_02117.IsPositiveDist`, `SatisfiesDetailedBalance`, `diagPi`, `diagInvPi`,
  `diagSqrtPi`, `diagInvSqrtPi`: equilibrium weights and detailed balance equations (Eq. (1)).
* `Papers.arxiv_2501_02117.asymmLaplacian`, `symmLaplacian`, `symmLaplacian_eq_weightedLapMatrix`,
  `symmLaplacian_eq_sum_edges`, `dotProduct_symmLaplacian_mulVec`, `transitionMatrix`: asymmetric
  and symmetric Laplacians, edge rank-1 decomposition (Eq. (7)), and transition matrix
  $P = I - D^{-1} L(q)$ (Eq. (6)).
* `Papers.arxiv_2501_02117.IsFeasibleTransitionMatrix`, `IsFeasibleFriendshipWeights`,
  `isFeasibleTransitionMatrix_iff_exists_weights`, `IsFeasibleGivenFriends`: exact equivalence
  between row-stochastic reversible transition matrices (Problem (3)-(4)) and symmetric edge
  weights (Problem (10)).
* `Papers.arxiv_2501_02117.fmrmcObjVec`, `IsParetoOptimalOn`, `IsParetoOptimal`,
  `IsMinimumPointOn`, `IsMinimumPoint`, `image_paretoOptimal_eq_singleton_of_isMinimumPoint`:
  multi-objective FMRMC objective and Pareto optimality via `Multiobjective.IsEfficient`.

## Source correspondence

* Section 2.1 (`\subsection{Friendship Graph}`): `centerVertex`, `bladeLeft`, `bladeRight`,
  `isSpokeEdge`, `isFriendEdge`, `friendshipGraph`, `friendshipGraphIso`,
  `friendshipGraph_unique_common_neighbor`, `starGraph`.
* Section 2.2 (`\subsection{Reversible Markov Chain on Friendship Graph}`, Eqs. (1), (3), (4)):
  `IsPositiveDist`, `SatisfiesDetailedBalance`, `satisfiesDetailedBalance_iff_diagPi_mul_eq`,
  `IsFeasibleTransitionMatrix`, `IsParetoOptimal`, `IsMinimumPoint`.
* Section 2.3 (`\subsection{FMRMC in terms of Symmetric Laplacian}`, Eqs. (5)-(7)):
  `asymmLaplacian`, `symmLaplacian`, `symmLaplacian_eq_sum_edges`,
  `dotProduct_symmLaplacian_mulVec`, `transitionMatrix`, `IsFeasibleFriendshipWeights`,
  `isFeasibleTransitionMatrix_iff_exists_weights`, `IsFeasibleGivenFriends`.

## Formalization Notes

None for Section 2 definitions and Section 2.1-2.3 identities.
-/

public section

open Matrix Finset

namespace Papers.arxiv_2501_02117

/-! ### Section 2.1: Friendship Graph $\mathcal{F}_m$ and Star Graph $\mathcal{G}_S$ -/

/-- The central vertex `0` of the friendship graph $\mathcal{F}_m$ on `Fin (2 * m + 1)`. -/
@[expose] def centerVertex (m : ℕ) : Fin (2 * m + 1) := ⟨0, Nat.succ_pos _⟩

/-- The first non-central vertex `2i - 1` (indexed by `i : Fin m` as `2i + 1`) in blade `i`. -/
@[expose] def bladeLeft {m : ℕ} (i : Fin m) : Fin (2 * m + 1) := ⟨2 * i.val + 1, by omega⟩

/-- The second non-central vertex `2i` (indexed by `i : Fin m` as `2i + 2`) in blade `i`. -/
@[expose] def bladeRight {m : ℕ} (i : Fin m) : Fin (2 * m + 1) := ⟨2 * i.val + 2, by omega⟩

@[simp, grind =] theorem centerVertex_eq_zero (m : ℕ) : centerVertex m = 0 := rfl

@[simp, grind =] theorem centerVertex_val (m : ℕ) : (centerVertex m).val = 0 := rfl

@[simp, grind =]
theorem bladeLeft_val {m : ℕ} (i : Fin m) : (bladeLeft i).val = 2 * i.val + 1 := rfl

@[simp, grind =]
theorem bladeRight_val {m : ℕ} (i : Fin m) : (bladeRight i).val = 2 * i.val + 2 := rfl

/-- The central vertex is distinct from every left blade vertex. -/
theorem centerVertex_ne_bladeLeft {m : ℕ} (i : Fin m) : centerVertex m ≠ bladeLeft i := by
  intro h; have hval := congrArg Fin.val h; simp at hval

/-- Every left blade vertex is distinct from the central vertex. -/
theorem bladeLeft_ne_centerVertex {m : ℕ} (i : Fin m) : bladeLeft i ≠ centerVertex m :=
  (centerVertex_ne_bladeLeft i).symm

@[simp]
theorem bladeLeft_ne_zero {m : ℕ} (i : Fin m) : bladeLeft i ≠ 0 := bladeLeft_ne_centerVertex i

/-- The central vertex is distinct from every right blade vertex. -/
theorem centerVertex_ne_bladeRight {m : ℕ} (i : Fin m) : centerVertex m ≠ bladeRight i := by
  intro h; have hval := congrArg Fin.val h; simp at hval

/-- Every right blade vertex is distinct from the central vertex. -/
theorem bladeRight_ne_centerVertex {m : ℕ} (i : Fin m) : bladeRight i ≠ centerVertex m :=
  (centerVertex_ne_bladeRight i).symm

@[simp]
theorem bladeRight_ne_zero {m : ℕ} (i : Fin m) : bladeRight i ≠ 0 := bladeRight_ne_centerVertex i

/-- In any blade, the left vertex and the right vertex are distinct. -/
theorem bladeLeft_ne_bladeRight {m : ℕ} (i : Fin m) : bladeLeft i ≠ bladeRight i := by
  intro h; have hval := congrArg Fin.val h; simp only [bladeLeft_val, bladeRight_val] at hval; omega

/-- No left blade vertex coincides with any right blade vertex, by parity of indices. -/
theorem bladeLeft_ne_bladeRight_of_all {m : ℕ} (i j : Fin m) : bladeLeft i ≠ bladeRight j := by
  intro h; have hval := congrArg Fin.val h; simp only [bladeLeft_val, bladeRight_val] at hval; omega

/-- No right blade vertex coincides with any left blade vertex, by parity of indices. -/
theorem bladeRight_ne_bladeLeft_of_all {m : ℕ} (i j : Fin m) : bladeRight i ≠ bladeLeft j :=
  (bladeLeft_ne_bladeRight_of_all j i).symm

/-- The left blade vertex embedding `bladeLeft` is injective. -/
theorem bladeLeft_injective (m : ℕ) : Function.Injective (@bladeLeft m) := by
  intro i j h; have hval := congrArg Fin.val h; simp only [bladeLeft_val] at hval
  exact Fin.ext (by omega)

@[simp, grind =] theorem bladeLeft_inj {m : ℕ} {i j : Fin m} : bladeLeft i = bladeLeft j ↔ i = j :=
  (bladeLeft_injective m).eq_iff

/-- The right blade vertex embedding `bladeRight` is injective. -/
theorem bladeRight_injective (m : ℕ) : Function.Injective (@bladeRight m) := by
  intro i j h; have hval := congrArg Fin.val h; simp only [bladeRight_val] at hval
  exact Fin.ext (by omega)

@[simp, grind =]
theorem bladeRight_inj {m : ℕ} {i j : Fin m} : bladeRight i = bladeRight j ↔ i = j :=
  (bladeRight_injective m).eq_iff

/-- Every vertex of $\mathcal{F}_m$ is either `centerVertex m`, a `bladeLeft i`, or a
`bladeRight i`. -/
theorem eq_center_or_bladeLeft_or_bladeRight {m : ℕ} (v : Fin (2 * m + 1)) :
    v = centerVertex m ∨ (∃ i : Fin m, v = bladeLeft i) ∨ (∃ i : Fin m, v = bladeRight i) := by
  rcases Nat.eq_zero_or_pos v.val with h0 | hpos
  · exact Or.inl (Fin.ext h0)
  · right
    rcases Nat.even_or_odd' v.val with ⟨k, hk | hk⟩
    · exact Or.inr ⟨⟨k - 1, by omega⟩, Fin.ext (by simp only [bladeRight_val]; omega)⟩
    · exact Or.inl ⟨⟨k, by omega⟩, Fin.ext (by simp only [bladeLeft_val]; omega)⟩

/-- Decomposition of a sum over `Fin (2 * m + 1)` into the central vertex term and the sum over
the `m` blades. -/
theorem sum_fin_two_mul_add_one {M : Type*} [AddCommMonoid M] {m : ℕ} (f : Fin (2 * m + 1) → M) :
    ∑ v : Fin (2 * m + 1), f v =
      f (centerVertex m) + ∑ i : Fin m, (f (bladeLeft i) + f (bladeRight i)) := by
  induction m with
  | zero => rw [Fin.sum_univ_one]; simp [centerVertex]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ v : Fin (2 * m + 1 + 1), f (Fin.castSucc v)) + f (Fin.last (2 * (m + 1))) = _
    rw [Fin.sum_univ_castSucc]
    let g : Fin (2 * m + 1) → M := fun v ↦ f ⟨v.val, by omega⟩
    have hg : ∑ v : Fin (2 * m + 1), f (Fin.castSucc (Fin.castSucc v)) =
        ∑ v : Fin (2 * m + 1), g v := rfl
    rw [hg, ih g, Fin.sum_univ_castSucc]
    simp only [g, centerVertex, bladeLeft, bladeRight, Fin.val_castSucc, Fin.val_last]
    have hlast1 : (⟨2 * m + 1, by omega⟩ : Fin (2 * (m + 1) + 1)) =
        Fin.castSucc (Fin.last (2 * m + 1)) := Fin.ext rfl
    have hlast2 : (⟨2 * m + 2, by omega⟩ : Fin (2 * (m + 1) + 1)) =
        Fin.last (2 * (m + 1)) := Fin.ext rfl
    rw [hlast1, hlast2]; abel

/-- Predicate for spoke edges $\mathcal{E}_V = \{\{0, 2i-1\}, \{0, 2i\} \mid i = 1, \dots, m\}$
connecting the central vertex `0` to non-central vertices. -/
def isSpokeEdge {m : ℕ} (u v : Fin (2 * m + 1)) : Prop := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)

/-- Predicate for friend edges $\mathcal{E}_F = \{\{2i-1, 2i\} \mid i = 1, \dots, m\}$ connecting
the two non-central vertices within the same blade. -/
def isFriendEdge {m : ℕ} (u v : Fin (2 * m + 1)) : Prop :=
  ∃ i : Fin m, (u = bladeLeft i ∧ v = bladeRight i) ∨ (u = bladeRight i ∧ v = bladeLeft i)

/-- Unfolding lemma for `isSpokeEdge`. -/
theorem isSpokeEdge_def {m : ℕ} (u v : Fin (2 * m + 1)) :
    isSpokeEdge u v ↔ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) := Iff.rfl

/-- Unfolding lemma for `isFriendEdge`. -/
theorem isFriendEdge_def {m : ℕ} (u v : Fin (2 * m + 1)) : isFriendEdge u v ↔
    ∃ i : Fin m, (u = bladeLeft i ∧ v = bladeRight i) ∨ (u = bladeRight i ∧ v = bladeLeft i) :=
  Iff.rfl

/-- The spoke-edge relation is symmetric. -/
theorem isSpokeEdge_symm {m : ℕ} {u v : Fin (2 * m + 1)} (h : isSpokeEdge u v) :
    isSpokeEdge v u := Or.symm h

/-- Symmetry equivalence for `isSpokeEdge`. -/
theorem isSpokeEdge_comm {m : ℕ} (u v : Fin (2 * m + 1)) :
    isSpokeEdge u v ↔ isSpokeEdge v u := ⟨isSpokeEdge_symm, isSpokeEdge_symm⟩

@[simp] theorem isSpokeEdge_irrefl {m : ℕ} (u : Fin (2 * m + 1)) : ¬ isSpokeEdge u u := by
  rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact h rfl

/-- The central vertex and any left blade vertex form a spoke edge. -/
theorem isSpokeEdge_center_bladeLeft {m : ℕ} (i : Fin m) :
    isSpokeEdge (centerVertex m) (bladeLeft i) := Or.inl ⟨rfl, bladeLeft_ne_zero i⟩

/-- The central vertex and any right blade vertex form a spoke edge. -/
theorem isSpokeEdge_center_bladeRight {m : ℕ} (i : Fin m) :
    isSpokeEdge (centerVertex m) (bladeRight i) := Or.inl ⟨rfl, bladeRight_ne_zero i⟩

/-- The friend-edge relation is symmetric. -/
theorem isFriendEdge_symm {m : ℕ} {u v : Fin (2 * m + 1)} (h : isFriendEdge u v) :
    isFriendEdge v u := by
  rcases h with ⟨i, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
  · exact ⟨i, Or.inr ⟨hv, hu⟩⟩
  · exact ⟨i, Or.inl ⟨hv, hu⟩⟩

/-- Symmetry equivalence for `isFriendEdge`. -/
theorem isFriendEdge_comm {m : ℕ} (u v : Fin (2 * m + 1)) :
    isFriendEdge u v ↔ isFriendEdge v u := ⟨isFriendEdge_symm, isFriendEdge_symm⟩

@[simp] theorem isFriendEdge_irrefl {m : ℕ} (u : Fin (2 * m + 1)) : ¬ isFriendEdge u u := by
  rintro ⟨i, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
  · exact bladeLeft_ne_bladeRight i (hu.symm.trans hv)
  · exact bladeLeft_ne_bladeRight i (hv.symm.trans hu)

/-- The left and right vertices of blade `i` form a friend edge. -/
theorem isFriendEdge_bladeLeft_bladeRight {m : ℕ} (i : Fin m) :
    isFriendEdge (bladeLeft i) (bladeRight i) := ⟨i, Or.inl ⟨rfl, rfl⟩⟩

/-- The right and left vertices of blade `i` form a friend edge. -/
theorem isFriendEdge_bladeRight_bladeLeft {m : ℕ} (i : Fin m) :
    isFriendEdge (bladeRight i) (bladeLeft i) := ⟨i, Or.inr ⟨rfl, rfl⟩⟩

/-- The spoke-edge set $\mathcal{E}_V$ and friend-edge set $\mathcal{E}_F$ are disjoint. -/
theorem not_isSpokeEdge_and_isFriendEdge {m : ℕ} (u v : Fin (2 * m + 1)) :
    ¬ (isSpokeEdge u v ∧ isFriendEdge u v) := by
  rintro ⟨⟨rfl, _⟩ | ⟨rfl, _⟩, i, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
  · exact centerVertex_ne_bladeLeft i hu
  · exact centerVertex_ne_bladeRight i hu
  · exact centerVertex_ne_bladeRight i hv
  · exact centerVertex_ne_bladeLeft i hv

/-- The friendship graph $\mathcal{F}_m$ on `Fin (2 * m + 1)`, defined using the canonical
`SimpleGraph.windmillGraph (2 * m + 1)`. -/
@[expose] def friendshipGraph (m : ℕ) : SimpleGraph (Fin (2 * m + 1)) :=
  SimpleGraph.windmillGraph (2 * m + 1)

/-- Definitional expansion of `friendshipGraph`. -/
theorem friendshipGraph_def (m : ℕ) :
    friendshipGraph m = SimpleGraph.windmillGraph (2 * m + 1) := rfl

/-- Canonical graph isomorphism between `SimpleGraph.friendshipGraph m` and
`friendshipGraph m`. -/
noncomputable def friendshipGraphIso (m : ℕ) :
    SimpleGraph.friendshipGraph m ≃g friendshipGraph m :=
  SimpleGraph.friendshipGraphIsoWindmillGraph m

private lemma div_two_eq_iff_blade {m : ℕ} {u v : Fin (2 * m + 1)} (hu : u.val ≠ 0)
    (hv : v.val ≠ 0) :
    u ≠ v ∧ (u.val + 1) / 2 = (v.val + 1) / 2 ↔ isFriendEdge u v := by
  constructor
  · rintro ⟨hne, hdiv⟩
    rcases eq_center_or_bladeLeft_or_bladeRight u with h0 | ⟨⟨i, rfl⟩ | ⟨i, rfl⟩⟩
    · exact (hu (congrArg Fin.val h0)).elim
    · rcases eq_center_or_bladeLeft_or_bladeRight v with h0' | ⟨⟨j, rfl⟩ | ⟨j, rfl⟩⟩
      · exact (hv (congrArg Fin.val h0')).elim
      · simp only [bladeLeft_val] at hdiv
        have hij : i = j := Fin.ext (by omega)
        subst hij; exact (hne rfl).elim
      · simp only [bladeLeft_val, bladeRight_val] at hdiv
        have hij : i = j := Fin.ext (by omega)
        subst hij; exact isFriendEdge_bladeLeft_bladeRight i
    · rcases eq_center_or_bladeLeft_or_bladeRight v with h0' | ⟨⟨j, rfl⟩ | ⟨j, rfl⟩⟩
      · exact (hv (congrArg Fin.val h0')).elim
      · simp only [bladeRight_val, bladeLeft_val] at hdiv
        have hij : i = j := Fin.ext (by omega)
        subst hij; exact isFriendEdge_bladeRight_bladeLeft i
      · simp only [bladeRight_val] at hdiv
        have hij : i = j := Fin.ext (by omega)
        subst hij; exact (hne rfl).elim
  · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨bladeLeft_ne_bladeRight i, by simp [bladeLeft_val, bladeRight_val]; omega⟩
    · exact ⟨(bladeLeft_ne_bladeRight i).symm, by simp [bladeLeft_val, bladeRight_val]; omega⟩

/-- Adjacency in `friendshipGraph m` holds if and only if the pair is a spoke edge or a friend
edge. -/
theorem friendshipGraph_adj_iff {m : ℕ} (u v : Fin (2 * m + 1)) :
    (friendshipGraph m).Adj u v ↔ isSpokeEdge u v ∨ isFriendEdge u v := by
  rw [friendshipGraph_def, SimpleGraph.windmillGraph_adj]
  constructor
  · rintro ⟨hne, h0 | h0 | hdiv⟩
    · exact Or.inl (Or.inl ⟨Fin.ext h0, fun hv ↦ hne (Fin.ext (by simp [h0, hv]))⟩)
    · exact Or.inl (Or.inr ⟨Fin.ext h0, fun hu ↦ hne (Fin.ext (by simp [h0, hu]))⟩)
    · by_cases hu : u.val = 0
      · exact Or.inl (Or.inl ⟨Fin.ext hu, fun hv ↦ hne (Fin.ext (by simp [hu, hv]))⟩)
      · by_cases hv : v.val = 0
        · exact Or.inl (Or.inr ⟨Fin.ext hv, fun hu' ↦ hne (Fin.ext (by simp [hu', hv]))⟩)
        · exact Or.inr ((div_two_eq_iff_blade hu hv).mp ⟨hne, hdiv⟩)
  · rintro ((⟨rfl, hv⟩ | ⟨rfl, hu⟩) | hf)
    · exact ⟨hv.symm, Or.inl rfl⟩
    · exact ⟨hu, Or.inr (Or.inl rfl)⟩
    · rcases hf with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨bladeLeft_ne_bladeRight i,
          Or.inr (Or.inr (by simp [bladeLeft_val, bladeRight_val]; omega))⟩
      · exact ⟨(bladeLeft_ne_bladeRight i).symm,
          Or.inr (Or.inr (by simp [bladeLeft_val, bladeRight_val]; omega))⟩

/-- The central vertex of $\mathcal{F}_m$ is adjacent to every other vertex. -/
theorem friendshipGraph_adj_center {m : ℕ} (v : Fin (2 * m + 1)) :
    (friendshipGraph m).Adj (centerVertex m) v ↔ v ≠ centerVertex m := by
  rw [friendshipGraph_adj_iff]
  refine ⟨fun h h0 ↦ ?_, fun hv ↦ Or.inl (Or.inl ⟨rfl, hv⟩)⟩
  subst h0
  rcases h with hs | hf
  · exact isSpokeEdge_irrefl _ hs
  · exact isFriendEdge_irrefl _ hf

/-- Any vertex `v` is adjacent to the central vertex if and only if `v ≠ centerVertex m`. -/
theorem friendshipGraph_adj_center_right {m : ℕ} (v : Fin (2 * m + 1)) :
    (friendshipGraph m).Adj v (centerVertex m) ↔ v ≠ centerVertex m := by
  rw [SimpleGraph.adj_comm, friendshipGraph_adj_center]

/-- In each blade `i`, `bladeLeft i` and `bladeRight i` are adjacent in $\mathcal{F}_m$. -/
theorem friendshipGraph_adj_blade {m : ℕ} (i : Fin m) :
    (friendshipGraph m).Adj (bladeLeft i) (bladeRight i) :=
  (friendshipGraph_adj_iff _ _).mpr (Or.inr (isFriendEdge_bladeLeft_bladeRight i))

/-- The neighbors of `bladeLeft i` in $\mathcal{F}_m$ are precisely `centerVertex m` and
`bladeRight i`. -/
theorem friendshipGraph_adj_bladeLeft_iff {m : ℕ} (i : Fin m) (w : Fin (2 * m + 1)) :
    (friendshipGraph m).Adj (bladeLeft i) w ↔ w = centerVertex m ∨ w = bladeRight i := by
  rw [friendshipGraph_adj_iff]
  constructor
  · rintro ((⟨h1, _⟩ | ⟨hw, _⟩) | ⟨j, ⟨h1, h2⟩ | ⟨h1, _⟩⟩)
    · exact (bladeLeft_ne_zero i h1).elim
    · exact Or.inl hw
    · rw [bladeLeft_inj] at h1; subst h1; exact Or.inr h2
    · exact (bladeLeft_ne_bladeRight_of_all i j h1).elim
  · rintro (rfl | rfl)
    · exact Or.inl (isSpokeEdge_symm (isSpokeEdge_center_bladeLeft i))
    · exact Or.inr (isFriendEdge_bladeLeft_bladeRight i)

/-- The neighbors of `bladeRight i` in $\mathcal{F}_m$ are precisely `centerVertex m` and
`bladeLeft i`. -/
theorem friendshipGraph_adj_bladeRight_iff {m : ℕ} (i : Fin m) (w : Fin (2 * m + 1)) :
    (friendshipGraph m).Adj (bladeRight i) w ↔ w = centerVertex m ∨ w = bladeLeft i := by
  rw [friendshipGraph_adj_iff]
  constructor
  · rintro ((⟨h1, _⟩ | ⟨hw, _⟩) | ⟨j, ⟨h1, _⟩ | ⟨h1, h2⟩⟩)
    · exact (bladeRight_ne_zero i h1).elim
    · exact Or.inl hw
    · exact (bladeRight_ne_bladeLeft_of_all i j h1).elim
    · rw [bladeRight_inj] at h1; subst h1; exact Or.inr h2
  · rintro (rfl | rfl)
    · exact Or.inl (isSpokeEdge_symm (isSpokeEdge_center_bladeRight i))
    · exact Or.inr (isFriendEdge_bladeRight_bladeLeft i)

private theorem isFriendEdge_unique_left {m : ℕ} {u v w : Fin (2 * m + 1)}
    (hu : isFriendEdge u w) (hv : isFriendEdge v w) : u = v := by
  rcases hu with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    rcases hv with ⟨j, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
  · rw [bladeRight_inj] at h; rw [h]
  · exact (bladeLeft_ne_bladeRight_of_all j i h.symm).elim
  · exact (bladeLeft_ne_bladeRight_of_all i j h).elim
  · rw [bladeLeft_inj] at h; rw [h]

private theorem isFriendEdge_of_adj_of_ne_center {m : ℕ} {u w : Fin (2 * m + 1)}
    (hu : u ≠ centerVertex m) (hw : w ≠ centerVertex m) (h : (friendshipGraph m).Adj u w) :
    isFriendEdge u w := by
  rw [friendshipGraph_adj_iff] at h
  rcases h with (⟨h1, _⟩ | ⟨h1, _⟩) | hf
  · exact (hu h1).elim
  · exact (hw h1).elim
  · exact hf

/-- The friendship graph universal property: every pair of distinct vertices in $\mathcal{F}_m$
has a unique common neighbor. -/
theorem friendshipGraph_unique_common_neighbor {m : ℕ} {u v : Fin (2 * m + 1)} (huv : u ≠ v) :
    ∃! w : Fin (2 * m + 1), (friendshipGraph m).Adj u w ∧ (friendshipGraph m).Adj v w := by
  by_cases hu : u = centerVertex m
  · subst hu
    rcases eq_center_or_bladeLeft_or_bladeRight v with rfl | ⟨⟨j, rfl⟩ | ⟨j, rfl⟩⟩
    · exact (huv rfl).elim
    · refine ⟨bladeRight j, ⟨(friendshipGraph_adj_center _).mpr (bladeRight_ne_centerVertex j),
        friendshipGraph_adj_blade j⟩, fun w ⟨hw1, hw2⟩ ↦ ?_⟩
      exact ((friendshipGraph_adj_bladeLeft_iff j w).mp hw2).resolve_left
        ((friendshipGraph_adj_center w).mp hw1)
    · refine ⟨bladeLeft j, ⟨(friendshipGraph_adj_center _).mpr (bladeLeft_ne_centerVertex j),
        (friendshipGraph_adj_bladeRight_iff j _).mpr (Or.inr rfl)⟩, fun w ⟨hw1, hw2⟩ ↦ ?_⟩
      exact ((friendshipGraph_adj_bladeRight_iff j w).mp hw2).resolve_left
        ((friendshipGraph_adj_center w).mp hw1)
  · by_cases hv : v = centerVertex m
    · subst hv
      rcases eq_center_or_bladeLeft_or_bladeRight u with rfl | ⟨⟨i, rfl⟩ | ⟨i, rfl⟩⟩
      · exact (hu rfl).elim
      · refine ⟨bladeRight i, ⟨friendshipGraph_adj_blade i,
          (friendshipGraph_adj_center _).mpr (bladeRight_ne_centerVertex i)⟩, fun w ⟨hw1, hw2⟩ ↦ ?_⟩
        exact ((friendshipGraph_adj_bladeLeft_iff i w).mp hw1).resolve_left
          ((friendshipGraph_adj_center w).mp hw2)
      · refine ⟨bladeLeft i, ⟨(friendshipGraph_adj_bladeRight_iff i _).mpr (Or.inr rfl),
          (friendshipGraph_adj_center _).mpr (bladeLeft_ne_centerVertex i)⟩, fun w ⟨hw1, hw2⟩ ↦ ?_⟩
        exact ((friendshipGraph_adj_bladeRight_iff i w).mp hw1).resolve_left
          ((friendshipGraph_adj_center w).mp hw2)
    · refine ⟨centerVertex m,
        ⟨(friendshipGraph_adj_center_right _).mpr hu, (friendshipGraph_adj_center_right _).mpr hv⟩,
        fun w ⟨hw1, hw2⟩ ↦ ?_⟩
      by_contra hne
      exact huv (isFriendEdge_unique_left (isFriendEdge_of_adj_of_ne_center hu hne hw1)
        (isFriendEdge_of_adj_of_ne_center hv hne hw2))

/-- The star graph $\mathcal{G}_S$ on `Fin (m + 1)` with hub `0`, instantiated using the
canonical `SimpleGraph.starGraph (0 : Fin (m + 1))`. -/
@[expose] def starGraph (m : ℕ) : SimpleGraph (Fin (m + 1)) :=
  SimpleGraph.starGraph (0 : Fin (m + 1))

/-- Definitional expansion of `starGraph`. -/
theorem starGraph_def (m : ℕ) : starGraph m = SimpleGraph.starGraph (0 : Fin (m + 1)) := rfl

/-- Adjacency in `starGraph m` holds if and only if one endpoint is `0` and the other is nonzero. -/
theorem starGraph_adj_iff {m : ℕ} (u v : Fin (m + 1)) :
    (starGraph m).Adj u v ↔ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) := by
  rw [starGraph_def, SimpleGraph.starGraph_adj]
  constructor
  · rintro ⟨hne, rfl | rfl⟩
    · exact Or.inl ⟨rfl, hne.symm⟩
    · exact Or.inr ⟨rfl, hne⟩
  · rintro (⟨rfl, hv⟩ | ⟨rfl, hu⟩)
    · exact ⟨hv.symm, Or.inl rfl⟩
    · exact ⟨hu, Or.inr rfl⟩

@[simp, grind =] theorem starGraph_adj_zero {m : ℕ} (v : Fin (m + 1)) :
    (starGraph m).Adj 0 v ↔ v ≠ 0 := by
  rw [starGraph_def, SimpleGraph.starGraph_adj_center_iff, ne_comm]

/-! ### Section 2.2 & 2.3: Reversible Markov Chains and Symmetric Laplacian -/

section GeneralGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Positive equilibrium distribution weights $\pi : V \to \mathbb{R}$ ($\pi_v > 0$ for all $v$,
without requiring $\sum_v \pi_v = 1$). -/
def IsPositiveDist (π : V → ℝ) : Prop := ∀ v : V, 0 < π v

omit [Fintype V] [DecidableEq V] in
/-- Unfolding lemma for `IsPositiveDist`. -/
theorem isPositiveDist_def (π : V → ℝ) : IsPositiveDist π ↔ ∀ v : V, 0 < π v := Iff.rfl

omit [Fintype V] [DecidableEq V] in
/-- Every component of a positive distribution is strictly positive. -/
theorem IsPositiveDist.pos {π : V → ℝ} (hπ : IsPositiveDist π) (v : V) : 0 < π v := hπ v

omit [Fintype V] [DecidableEq V] in
/-- Every component of a positive distribution is nonnegative. -/
theorem IsPositiveDist.nonneg {π : V → ℝ} (hπ : IsPositiveDist π) (v : V) : 0 ≤ π v := (hπ v).le

omit [Fintype V] [DecidableEq V] in
/-- Every component of a positive distribution is nonzero. -/
theorem IsPositiveDist.ne_zero {π : V → ℝ} (hπ : IsPositiveDist π) (v : V) : π v ≠ 0 := (hπ v).ne'

omit [Fintype V] [DecidableEq V] in
/-- Every component of a positive distribution has strictly positive square root. -/
theorem IsPositiveDist.sqrt_pos {π : V → ℝ} (hπ : IsPositiveDist π) (v : V) :
    0 < Real.sqrt (π v) := Real.sqrt_pos.mpr (hπ v)

omit [Fintype V] [DecidableEq V] in
/-- Every component of a positive distribution has nonzero square root. -/
theorem IsPositiveDist.sqrt_ne_zero {π : V → ℝ} (hπ : IsPositiveDist π) (v : V) :
    Real.sqrt (π v) ≠ 0 := (hπ.sqrt_pos v).ne'

omit [DecidableEq V] in
/-- Over a nonempty vertex set, the total weight $\sum_v \pi_v$ of a positive distribution is
strictly positive. -/
theorem IsPositiveDist.sum_pos [Nonempty V] {π : V → ℝ} (hπ : IsPositiveDist π) :
    0 < ∑ v : V, π v := Finset.sum_pos (fun v _ ↦ hπ v) Finset.univ_nonempty

/-- The detailed balance condition $\pi_i P_{i,j} = \pi_j P_{j,i}$ for all $i, j \in V$ (Eq. (1)).
-/
def SatisfiesDetailedBalance (π : V → ℝ) (P : Matrix V V ℝ) : Prop :=
  ∀ i j : V, π i * P i j = π j * P j i

omit [Fintype V] [DecidableEq V] in
/-- Unfolding lemma for `SatisfiesDetailedBalance`. -/
theorem satisfiesDetailedBalance_def (π : V → ℝ) (P : Matrix V V ℝ) :
    SatisfiesDetailedBalance π P ↔ ∀ i j : V, π i * P i j = π j * P j i := Iff.rfl

/-- The diagonal matrix $D = \mathrm{diag}(\pi)$. -/
def diagPi (π : V → ℝ) : Matrix V V ℝ := Matrix.diagonal π

/-- The inverse diagonal matrix $D^{-1} = \mathrm{diag}(\pi^{-1})$. -/
noncomputable def diagInvPi (π : V → ℝ) : Matrix V V ℝ := Matrix.diagonal fun i ↦ (π i)⁻¹

/-- The square-root diagonal matrix $D^{1/2} = \mathrm{diag}(\sqrt{\pi})$. -/
noncomputable def diagSqrtPi (π : V → ℝ) : Matrix V V ℝ := Matrix.diagonal fun i ↦ Real.sqrt (π i)

/-- The inverse square-root diagonal matrix $D^{-1/2} = \mathrm{diag}(\sqrt{\pi}^{-1})$. -/
noncomputable def diagInvSqrtPi (π : V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal fun i ↦ (Real.sqrt (π i))⁻¹

omit [Fintype V] in
/-- Definitional formula for `diagPi`. -/
theorem diagPi_def (π : V → ℝ) : diagPi π = Matrix.diagonal π := by rfl

omit [Fintype V] in
/-- Definitional formula for `diagInvPi`. -/
theorem diagInvPi_def (π : V → ℝ) : diagInvPi π = Matrix.diagonal fun i ↦ (π i)⁻¹ := by rfl

omit [Fintype V] in
/-- Definitional formula for `diagSqrtPi`. -/
theorem diagSqrtPi_def (π : V → ℝ) : diagSqrtPi π = Matrix.diagonal fun i ↦ Real.sqrt (π i) := by
  rfl

omit [Fintype V] in
/-- Definitional formula for `diagInvSqrtPi`. -/
theorem diagInvSqrtPi_def (π : V → ℝ) :
    diagInvSqrtPi π = Matrix.diagonal fun i ↦ (Real.sqrt (π i))⁻¹ := by rfl

omit [Fintype V] in
@[simp, grind =] theorem diagPi_apply_self (π : V → ℝ) (i : V) : diagPi π i i = π i := by
  simp [diagPi]

omit [Fintype V] in
@[simp, grind =] theorem diagPi_apply_ne (π : V → ℝ) {i j : V} (hij : i ≠ j) :
    diagPi π i j = 0 := by simp [diagPi, hij]

omit [Fintype V] in
@[simp, grind =] theorem diagInvPi_apply_self (π : V → ℝ) (i : V) : diagInvPi π i i = (π i)⁻¹ := by
  simp [diagInvPi]

omit [Fintype V] in
@[simp, grind =] theorem diagInvPi_apply_ne (π : V → ℝ) {i j : V} (hij : i ≠ j) :
    diagInvPi π i j = 0 := by simp [diagInvPi, hij]

omit [Fintype V] in
@[simp, grind =] theorem diagSqrtPi_apply_self (π : V → ℝ) (i : V) :
    diagSqrtPi π i i = Real.sqrt (π i) := by simp [diagSqrtPi]

omit [Fintype V] in
@[simp, grind =] theorem diagSqrtPi_apply_ne (π : V → ℝ) {i j : V} (hij : i ≠ j) :
    diagSqrtPi π i j = 0 := by simp [diagSqrtPi, hij]

omit [Fintype V] in
@[simp, grind =] theorem diagInvSqrtPi_apply_self (π : V → ℝ) (i : V) :
    diagInvSqrtPi π i i = (Real.sqrt (π i))⁻¹ := by simp [diagInvSqrtPi]

omit [Fintype V] in
@[simp, grind =] theorem diagInvSqrtPi_apply_ne (π : V → ℝ) {i j : V} (hij : i ≠ j) :
    diagInvSqrtPi π i j = 0 := by simp [diagInvSqrtPi, hij]

omit [Fintype V] in
/-- `diagPi π` is symmetric. -/
theorem isSymm_diagPi (π : V → ℝ) : (diagPi π).IsSymm := isSymm_diagonal π

omit [Fintype V] in
/-- `diagInvPi π` is symmetric. -/
theorem isSymm_diagInvPi (π : V → ℝ) : (diagInvPi π).IsSymm := isSymm_diagonal _

omit [Fintype V] in
/-- `diagSqrtPi π` is symmetric. -/
theorem isSymm_diagSqrtPi (π : V → ℝ) : (diagSqrtPi π).IsSymm := isSymm_diagonal _

omit [Fintype V] in
/-- `diagInvSqrtPi π` is symmetric. -/
theorem isSymm_diagInvSqrtPi (π : V → ℝ) : (diagInvSqrtPi π).IsSymm := isSymm_diagonal _

@[simp] theorem diagPi_mul_diagInvPi {π : V → ℝ} (hπ : IsPositiveDist π) :
    diagPi π * diagInvPi π = 1 := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [diagPi, diagInvPi, mul_inv_cancel₀ (hπ.ne_zero i)]
  · simp [diagPi, diagInvPi, hij]

@[simp] theorem diagInvPi_mul_diagPi {π : V → ℝ} (hπ : IsPositiveDist π) :
    diagInvPi π * diagPi π = 1 := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [diagPi, diagInvPi, inv_mul_cancel₀ (hπ.ne_zero i)]
  · simp [diagPi, diagInvPi, hij]

@[simp] theorem diagSqrtPi_mul_diagSqrtPi {π : V → ℝ} (hπ : IsPositiveDist π) :
    diagSqrtPi π * diagSqrtPi π = diagPi π := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [diagSqrtPi, diagPi, Real.mul_self_sqrt (hπ.nonneg i)]
  · simp [diagSqrtPi, diagPi, hij]

@[simp] theorem diagInvSqrtPi_mul_diagInvSqrtPi {π : V → ℝ} (hπ : IsPositiveDist π) :
    diagInvSqrtPi π * diagInvSqrtPi π = diagInvPi π := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [diagInvSqrtPi, diagInvPi, ← mul_inv, Real.mul_self_sqrt (hπ.nonneg i)]
  · simp [diagInvSqrtPi, diagInvPi, hij]

@[simp] theorem diagSqrtPi_mul_diagInvSqrtPi {π : V → ℝ} (hπ : IsPositiveDist π) :
    diagSqrtPi π * diagInvSqrtPi π = 1 := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [diagSqrtPi, diagInvSqrtPi, mul_inv_cancel₀ (hπ.sqrt_ne_zero i)]
  · simp [diagSqrtPi, diagInvSqrtPi, hij]

@[simp] theorem diagInvSqrtPi_mul_diagSqrtPi {π : V → ℝ} (hπ : IsPositiveDist π) :
    diagInvSqrtPi π * diagSqrtPi π = 1 := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [diagSqrtPi, diagInvSqrtPi, inv_mul_cancel₀ (hπ.sqrt_ne_zero i)]
  · simp [diagSqrtPi, diagInvSqrtPi, hij]

/-- Matrix characterization of detailed balance: $\pi_i P_{i,j} = \pi_j P_{j,i}$ for all $i, j$
if and only if $D P = P^T D$. -/
theorem satisfiesDetailedBalance_iff_diagPi_mul_eq (π : V → ℝ) (P : Matrix V V ℝ) :
    SatisfiesDetailedBalance π P ↔ diagPi π * P = Pᵀ * diagPi π := by
  constructor
  · intro h; ext i j
    simp only [diagPi, diagonal_mul, mul_diagonal, transpose_apply]
    rw [mul_comm (P j i) (π j)]; exact h i j
  · intro h i j
    have hij := congr_fun (congr_fun h i) j
    simp only [diagPi, diagonal_mul, mul_diagonal, transpose_apply] at hij
    rw [mul_comm (π j) (P j i)]; exact hij

omit [DecidableEq V] in
/-- If $P$ is row-stochastic and satisfies detailed balance with respect to $\pi$, then $\pi$ is
stationary for $P$. -/
theorem sum_pi_mul_eq_of_satisfiesDetailedBalance {π : V → ℝ} {P : Matrix V V ℝ}
    (hP : ∀ i : V, ∑ j : V, P i j = 1) (hDB : SatisfiesDetailedBalance π P) (j : V) :
    ∑ i : V, π i * P i j = π j := by
  calc
    ∑ i : V, π i * P i j = ∑ i : V, π j * P j i := Finset.sum_congr rfl fun i _ ↦ hDB i j
    _ = π j * ∑ i : V, P j i := by rw [← Finset.mul_sum]
    _ = π j := by rw [hP j, mul_one]

omit [DecidableEq V] in
/-- Vector form $\pi^T P = \pi^T$ of stationarity for a row-stochastic matrix satisfying detailed
balance. -/
theorem vecMul_eq_self_of_satisfiesDetailedBalance {π : V → ℝ} {P : Matrix V V ℝ}
    (hP : ∀ i : V, ∑ j : V, P i j = 1) (hDB : SatisfiesDetailedBalance π P) :
    Matrix.vecMul π P = π := by
  ext j; exact sum_pi_mul_eq_of_satisfiesDetailedBalance hP hDB j

/-- The asymmetric Laplacian $L(P) = I - P$ of a transition probability matrix $P$. -/
def asymmLaplacian (P : Matrix V V ℝ) : Matrix V V ℝ := 1 - P

omit [Fintype V] in
/-- Definitional formula for `asymmLaplacian`. -/
theorem asymmLaplacian_def (P : Matrix V V ℝ) : asymmLaplacian P = 1 - P := by rfl

omit [Fintype V] in
@[simp, grind =] theorem one_sub_asymmLaplacian (P : Matrix V V ℝ) : 1 - asymmLaplacian P = P :=
  sub_sub_cancel 1 P

omit [Fintype V] in
@[simp] theorem asymmLaplacian_apply_of_ne (P : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    asymmLaplacian P i j = -P i j := by simp [asymmLaplacian, Matrix.one_apply_ne hij]

omit [Fintype V] in
@[simp] theorem asymmLaplacian_apply_self (P : Matrix V V ℝ) (i : V) :
    asymmLaplacian P i i = 1 - P i i := by simp [asymmLaplacian]

/-- The symmetric Laplacian $L(q)$ associated with edge-weight matrix $q$, defined by $L(q)_{i,i}
= \sum_{k \ne i} q_{i,k}$ and $L(q)_{i,j} = -q_{i,j}$ for $i \ne j$. -/
def symmLaplacian (q : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i = j then ∑ k with k ≠ i, q i k else -q i j

/-- Definitional formula for `symmLaplacian`. -/
theorem symmLaplacian_def (q : Matrix V V ℝ) :
    symmLaplacian q = Matrix.of fun i j ↦ if i = j then ∑ k with k ≠ i, q i k else -q i j := by
  rfl

/-- Entrywise formula for `symmLaplacian`. -/
theorem symmLaplacian_apply (q : Matrix V V ℝ) (i j : V) :
    symmLaplacian q i j = if i = j then ∑ k with k ≠ i, q i k else -q i j := by rfl

@[simp, grind =] theorem symmLaplacian_apply_self (q : Matrix V V ℝ) (i : V) :
    symmLaplacian q i i = ∑ k with k ≠ i, q i k := by simp [symmLaplacian]

@[simp, grind =] theorem symmLaplacian_apply_of_ne (q : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    symmLaplacian q i j = -q i j := by simp [symmLaplacian, hij]

/-- When `q` is symmetric and vanishes off the edges of a simple graph `G`, `symmLaplacian q`
coincides identically with the canonical `SimpleGraph.weightedLapMatrix G q`. -/
theorem symmLaplacian_eq_weightedLapMatrix (G : SimpleGraph V) (q : Matrix V V ℝ)
    (hq : q.IsSymm) (hsupp : ∀ i j : V, ¬G.Adj i j → q i j = 0) :
    symmLaplacian q = SimpleGraph.weightedLapMatrix G q := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let w : V → V → ℝ := q
  change symmLaplacian q = SimpleGraph.weightedLapMatrix G w
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [symmLaplacian_apply_self, SimpleGraph.weightedLapMatrix_apply_same G w i, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hki : k = i
    · subst hki; simp
    · simp only [hki, ne_eq, not_false_eq_true, ↓reduceIte, w]
      by_cases hadj : G.Adj k i
      · simp [hadj, hq.apply k i]
      · simp [hadj, hsupp i k (fun h ↦ hadj h.symm)]
  · rw [symmLaplacian_apply_of_ne q hij, SimpleGraph.weightedLapMatrix_apply_of_ne G w hij]
    by_cases hadj : G.Adj i j
    · simp [hadj, w]
    · simp [hadj, hsupp i j hadj]

/-- Edge rank-1 matrix representation of the symmetric Laplacian (Eq. (7)):
$L(q) = \frac{1}{2} \sum_{i, j} q_{i,j} (e_i - e_j)(e_i - e_j)^T$. -/
theorem symmLaplacian_eq_sum_edges {q : Matrix V V ℝ} (hq : q.IsSymm) :
    symmLaplacian q = (1 / 2 : ℝ) • ∑ i : V, ∑ j : V,
      q i j • Matrix.vecMulVec (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
        (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)) := by
  ext a b
  rw [symmLaplacian_apply]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    Pi.sub_apply, Pi.single_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have hsq : ∀ i j : V,
        q i j * (((if a = i then (1 : ℝ) else 0) - if a = j then 1 else 0) *
          ((if a = i then (1 : ℝ) else 0) - if a = j then 1 else 0)) =
        q i j * ((if a = i then (1 : ℝ) else 0) - if a = j then 1 else 0) ^ 2 := fun _ _ ↦ by ring
    simp_rw [hsq]
    have hrow : ∀ i : V, ∑ j : V,
        q i j * ((if a = i then (1 : ℝ) else 0) - if a = j then 1 else 0) ^ 2 =
        if i = a then ∑ j with j ≠ a, q a j else q i a := by
      intro i
      by_cases hia : i = a
      · subst hia
        simp only [↓reduceIte, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hja : j = i
        · subst hja; simp
        · simp [hja, Ne.symm hja]
      · have hai : a ≠ i := Ne.symm hia
        simp only [hia, ↓reduceIte, hai, zero_sub]
        rw [Finset.sum_eq_single a]
        · simp
        · intro j _ hja
          have haj : a ≠ j := Ne.symm hja
          simp [haj]
        · intro ha; exact absurd (Finset.mem_univ a) ha
    simp_rw [hrow]
    have hsplit : (∑ i : V, if i = a then ∑ j with j ≠ a, q a j else q i a) =
        (∑ j with j ≠ a, q a j) + ∑ i with i ≠ a, q i a := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ if i = a then ∑ j with j ≠ a, q a j
          else q i a) (Finset.mem_univ a)]
      simp only [↓reduceIte, Finset.sum_filter]
      congr 1
      rw [← Finset.add_sum_erase Finset.univ (fun x ↦ if x ≠ a then q x a else 0)
        (Finset.mem_univ a)]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hia := Finset.ne_of_mem_erase hi
      simp [hia]
    have hsym : ∑ i with i ≠ a, q i a = ∑ k with k ≠ a, q a k :=
      Finset.sum_congr rfl fun k _ ↦ (hq.apply k a).symm
    rw [hsplit, hsym]; ring
  · have hba : b ≠ a := Ne.symm hab
    simp only [hab, ↓reduceIte]
    have hrow : ∀ i : V, ∑ j : V, q i j *
        (((if a = i then (1 : ℝ) else 0) - if a = j then 1 else 0) *
          ((if b = i then (1 : ℝ) else 0) - if b = j then 1 else 0)) =
        if i = a then -q a b else if i = b then -q b a else 0 := by
      intro i
      by_cases hia : i = a
      · subst hia
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single b]
        · simp [hab, hba]
        · intro j _ hjb
          have hbj : b ≠ j := Ne.symm hjb
          simp [hbj, hba]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · by_cases hib : i = b
        · subst hib
          simp only [hia, ↓reduceIte]
          rw [Finset.sum_eq_single a]
          · simp [hba, hab]
          · intro j _ hja
            have haj : a ≠ j := Ne.symm hja
            simp [haj, hab]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · have hai : a ≠ i := Ne.symm hia
          have hbi : b ≠ i := Ne.symm hib
          simp only [hia, hib, ↓reduceIte, hai, hbi, zero_sub, neg_mul]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hja : j = a
          · subst hja; simp [hba]
          · have haj : a ≠ j := Ne.symm hja
            by_cases hjb : j = b
            · subst hjb; simp [hab]
            · have hbj : b ≠ j := Ne.symm hjb
              simp [haj, hbj]
    simp_rw [hrow]
    have ha1 : (∑ i : V, if i = a then -q a b else if i = b then -q b a else 0) =
        -q a b + -q b a := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      simp only [↓reduceIte]
      congr 1
      rw [Finset.sum_eq_single b]
      · simp [hba]
      · intro i hi hib
        have hia := Finset.ne_of_mem_erase hi
        simp [hia, hib]
      · intro hb; exact absurd (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩) hb
    rw [ha1, (hq.apply b a).symm]; ring

private theorem sum_ite_eq_add_sum_ne_local (i : V) (a : ℝ) (f : V → ℝ) :
    (∑ j : V, if i = j then a else f j) = a + ∑ j with j ≠ i, f j := by
  rw [Finset.sum_filter]
  have ha : a = ∑ j : V, if i = j then a else 0 := by simp
  rw [ha, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji]

/-- When `q` is symmetric, its Laplacian $L(q)$ is symmetric. -/
theorem symmLaplacian_isSymm {q : Matrix V V ℝ} (hq : q.IsSymm) : (symmLaplacian q).IsSymm := by
  ext i j; simp only [transpose_apply, symmLaplacian_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, neg_inj]; exact hq.apply i j

/-- When `q` is symmetric, its Laplacian $L(q)$ is Hermitian over $\mathbb{R}$. -/
theorem symmLaplacian_isHermitian {q : Matrix V V ℝ} (hq : q.IsSymm) :
    (symmLaplacian q).IsHermitian := by simpa using symmLaplacian_isSymm hq

/-- Action of the symmetric Laplacian on a vector: $(L(q) x)_i = \sum_j q_{i,j} (x_i - x_j)$. -/
theorem symmLaplacian_mulVec_apply (q : Matrix V V ℝ) (x : V → ℝ) (i : V) :
    (symmLaplacian q *ᵥ x) i = ∑ j : V, q i j * (x i - x j) := by
  simp only [mulVec, dotProduct, symmLaplacian_apply]
  have h1 : (∑ j : V, (if i = j then ∑ k with k ≠ i, q i k else -q i j) * x j) =
      ∑ j : V, if i = j then (∑ k with k ≠ i, q i k) * x i else -q i j * x j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j <;> simp [hij]
  rw [h1, sum_ite_eq_add_sum_ne_local, Finset.sum_mul, ← Finset.sum_add_distrib]
  have h2 : ∑ j with j ≠ i, (q i j * x i + -q i j * x j) =
      ∑ j with j ≠ i, q i j * (x i - x j) := Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h2, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : j = i <;> simp [hij]

@[simp] theorem symmLaplacian_mulVec_one (q : Matrix V V ℝ) :
    symmLaplacian q *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  ext i; rw [symmLaplacian_mulVec_apply]; simp

@[simp] theorem one_vecMul_symmLaplacian {q : Matrix V V ℝ} (hq : q.IsSymm) :
    Matrix.vecMul (fun _ ↦ (1 : ℝ)) (symmLaplacian q) = 0 := by
  rw [← mulVec_transpose, (symmLaplacian_isSymm hq).eq, symmLaplacian_mulVec_one]

/-- Quadratic form identity for the symmetric Laplacian: for symmetric $q$,
$x^T L(q) x = \frac{1}{2} \sum_{i, j} q_{i,j} (x_i - x_j)^2$. -/
theorem dotProduct_symmLaplacian_mulVec {q : Matrix V V ℝ} (hq : q.IsSymm) (x : V → ℝ) :
    dotProduct x (symmLaplacian q *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, q i j * (x i - x j) ^ 2 := by
  have hL : dotProduct x (symmLaplacian q *ᵥ x) =
      ∑ i : V, ∑ j : V, q i j * (x i * (x i - x j)) := by
    simp only [dotProduct, symmLaplacian_mulVec_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hR : dotProduct x (symmLaplacian q *ᵥ x) =
      ∑ i : V, ∑ j : V, q i j * (x j * (x j - x i)) := by
    rw [hL, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hq.apply j i]
  have hsum : ∑ i : V, ∑ j : V, q i j * (x i - x j) ^ 2 =
      (∑ i : V, ∑ j : V, q i j * (x i * (x i - x j))) +
        (∑ i : V, ∑ j : V, q i j * (x j * (x j - x i))) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- If $q$ is symmetric with nonnegative entries, then $L(q)$ is positive semidefinite. -/
theorem symmLaplacian_posSemidef {q : Matrix V V ℝ} (hq : q.IsSymm)
    (hq_nonneg : ∀ i j : V, 0 ≤ q i j) :
    (symmLaplacian q).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (symmLaplacian_isHermitian hq) fun x ↦ ?_
  change 0 ≤ dotProduct x (symmLaplacian q *ᵥ x)
  rw [dotProduct_symmLaplacian_mulVec hq]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hq_nonneg i j) (sq_nonneg _))

/-- The transition probability matrix $P = I - D^{-1} L(q)$ parameterized by equilibrium weights
$\pi$ and edge weights $q$ (Eq. (6)). -/
noncomputable def transitionMatrix (π : V → ℝ) (q : Matrix V V ℝ) : Matrix V V ℝ :=
  1 - diagInvPi π * symmLaplacian q

/-- Definitional formula for `transitionMatrix`. -/
theorem transitionMatrix_def (π : V → ℝ) (q : Matrix V V ℝ) :
    transitionMatrix π q = 1 - diagInvPi π * symmLaplacian q := by rfl

@[simp, grind =] theorem transitionMatrix_apply_self (π : V → ℝ) (q : Matrix V V ℝ) (i : V) :
    transitionMatrix π q i i = 1 - (∑ k with k ≠ i, q i k) / π i := by
  simp [transitionMatrix, diagInvPi, div_eq_inv_mul]

@[simp, grind =]
theorem transitionMatrix_apply_of_ne (π : V → ℝ) (q : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    transitionMatrix π q i j = q i j / π i := by
  simp [transitionMatrix, diagInvPi, Matrix.one_apply_ne hij, hij, div_eq_inv_mul]

/-- For a positive distribution $\pi$ and $i \ne j$, $\pi_i P_{i,j} = q_{i,j}$. -/
theorem pi_mul_transitionMatrix_apply_of_ne {π : V → ℝ} (hπ : IsPositiveDist π)
    (q : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    π i * transitionMatrix π q i j = q i j := by
  rw [transitionMatrix_apply_of_ne π q hij, mul_div_cancel₀ _ (hπ.ne_zero i)]

@[simp] theorem transitionMatrix_mulVec_one (π : V → ℝ) (q : Matrix V V ℝ) :
    transitionMatrix π q *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
  simp [transitionMatrix, sub_mulVec, ← mulVec_mulVec]

/-- Row sum identity $\sum_j P_{i,j} = 1$ for `transitionMatrix π q`. -/
theorem sum_transitionMatrix_row (π : V → ℝ) (q : Matrix V V ℝ) (i : V) :
    ∑ j : V, transitionMatrix π q i j = 1 := by
  have h := congr_fun (transitionMatrix_mulVec_one π q) i
  simpa [mulVec, dotProduct] using h

/-- Detailed balance holds for `transitionMatrix π q` whenever $\pi > 0$ and $q$ is symmetric. -/
theorem satisfiesDetailedBalance_transitionMatrix {π : V → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix V V ℝ} (hq : q.IsSymm) :
    SatisfiesDetailedBalance π (transitionMatrix π q) := by
  intro i j; by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    rw [pi_mul_transitionMatrix_apply_of_ne hπ q hij,
      pi_mul_transitionMatrix_apply_of_ne hπ q hji, hq.apply j i]

@[simp] theorem vecMul_pi_transitionMatrix {π : V → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix V V ℝ} (hq : q.IsSymm) :
    Matrix.vecMul π (transitionMatrix π q) = π :=
  vecMul_eq_self_of_satisfiesDetailedBalance (sum_transitionMatrix_row π q)
    (satisfiesDetailedBalance_transitionMatrix hπ hq)

end GeneralGraph

/-! ### Multi-Objective FMRMC Problem, Feasibility Equivalence, and Pareto Optimality -/

/-- Transition-matrix feasibility in Problems (3) and (4) using canonical `Matrix.rowStochastic`
on $\mathcal{F}_m$: $P \in \mathrm{rowStochastic}(\mathbb{R}, V)$, $\pi^T P = \pi^T$,
$D P = P^T D$, and $P_{i,j} = 0$ for distinct non-adjacent $\{i, j\} \notin \mathcal{E}$. -/
structure IsFeasibleTransitionMatrix {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (P : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) : Prop where
  /-- $P$ is entrywise nonnegative with unit row sums ($P \ge 0$, $P \mathbf{1} = \mathbf{1}$). -/
  rowStochastic : P ∈ Matrix.rowStochastic ℝ (Fin (2 * m + 1))
  /-- Stationarity $\pi^T P = \pi^T$. -/
  stationary : Matrix.vecMul π P = π
  /-- Detailed balance $D P = P^T D$. -/
  detailedBalance : diagPi π * P = Pᵀ * diagPi π
  /-- Graph support constraint $P_{i,j} = 0$ for $\{i, j\} \notin \mathcal{E}(\mathcal{F}_m)$. -/
  zero_of_not_adj : ∀ i j : Fin (2 * m + 1), i ≠ j → ¬ (friendshipGraph m).Adj i j → P i j = 0

/-- Feasibility of a symmetric edge-weight matrix $q$ on $\mathcal{F}_m$ (Problem (10)). -/
structure IsFeasibleFriendshipWeights {m : ℕ} (π : Fin (2 * m + 1) → ℝ)
    (q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) : Prop where
  /-- Symmetry $q_{i,j} = q_{j,i}$. -/
  isSymm : q.IsSymm
  /-- Entrywise nonnegativity $q_{i,j} \ge 0$. -/
  nonneg : ∀ i j : Fin (2 * m + 1), 0 ≤ q i j
  /-- Support constraint $q_{i,j} = 0$ whenever $\{i, j\} \notin \mathcal{E}(\mathcal{F}_m)$. -/
  zero_of_not_adj : ∀ i j : Fin (2 * m + 1), ¬ (friendshipGraph m).Adj i j → q i j = 0
  /-- Degree weight bound $\sum_{k \ne i} q_{i,k} \le \pi_i$ ensuring $P_{i,i} \ge 0$. -/
  sum_le_pi : ∀ i : Fin (2 * m + 1), (∑ k with k ≠ i, q i k) ≤ π i

/-- Every feasible friendship weight matrix has zero diagonal entries $q_{i,i} = 0$. -/
theorem IsFeasibleFriendshipWeights.diag_zero {m : ℕ} {π : Fin (2 * m + 1) → ℝ}
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ}
    (hq : IsFeasibleFriendshipWeights π q) (i : Fin (2 * m + 1)) : q i i = 0 :=
  hq.zero_of_not_adj i i ((friendshipGraph m).loopless.irrefl i)

/-- Every entry of `transitionMatrix π q` is nonnegative when $\pi > 0$ and $q$ is feasible. -/
theorem IsFeasibleFriendshipWeights.transitionMatrix_nonneg {m : ℕ}
    {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ}
    (hq : IsFeasibleFriendshipWeights π q) (i j : Fin (2 * m + 1)) :
    0 ≤ transitionMatrix π q i j := by
  by_cases hij : i = j
  · subst hij
    rw [transitionMatrix_apply_self, sub_nonneg, div_le_one (hπ i)]
    exact hq.sum_le_pi i
  · rw [transitionMatrix_apply_of_ne π q hij]
    exact div_nonneg (hq.nonneg i j) (hπ.nonneg i)

/-- Off-graph entries of `transitionMatrix π q` vanish when $q$ is feasible. -/
theorem IsFeasibleFriendshipWeights.transitionMatrix_zero_of_not_adj {m : ℕ}
    {π : Fin (2 * m + 1) → ℝ} {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ}
    (hq : IsFeasibleFriendshipWeights π q) {i j : Fin (2 * m + 1)} (hij : i ≠ j)
    (hnadj : ¬ (friendshipGraph m).Adj i j) :
    transitionMatrix π q i j = 0 := by
  rw [transitionMatrix_apply_of_ne π q hij, hq.zero_of_not_adj i j hnadj, zero_div]

/-- Forward implication from Problem (10) to Problem (3)/(4): every feasible weight matrix $q$
induces a feasible reversible transition matrix $P = I - D^{-1} L(q)$. -/
theorem IsFeasibleFriendshipWeights.transitionMatrix_feasible {m : ℕ}
    {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ}
    (hq : IsFeasibleFriendshipWeights π q) :
    IsFeasibleTransitionMatrix π (transitionMatrix π q) where
  rowStochastic := Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨hq.transitionMatrix_nonneg hπ, sum_transitionMatrix_row π q⟩
  stationary := vecMul_pi_transitionMatrix hπ hq.isSymm
  detailedBalance := (satisfiesDetailedBalance_iff_diagPi_mul_eq π _).mp
    (satisfiesDetailedBalance_transitionMatrix hπ hq.isSymm)
  zero_of_not_adj := fun _ _ hij hnadj ↦ hq.transitionMatrix_zero_of_not_adj hij hnadj

/-- Exact bijection between Problems (3)-(4) and Problem (10): a matrix $P$ satisfies
`IsFeasibleTransitionMatrix π P` if and only if $P = \mathrm{transitionMatrix}\,\pi\,q$ for a
unique feasible symmetric weight matrix $q$ (`Eq. (5)`). -/
theorem isFeasibleTransitionMatrix_iff_exists_weights {m : ℕ}
    {π : Fin (2 * m + 1) → ℝ} (hπ : IsPositiveDist π)
    (P : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) :
    IsFeasibleTransitionMatrix π P ↔
      ∃ q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ,
        IsFeasibleFriendshipWeights π q ∧ P = transitionMatrix π q := by
  constructor
  · intro hP
    let q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ :=
      Matrix.of fun i j ↦ if i = j then 0 else π i * P i j
    have hq_nonneg : ∀ i j, 0 ≤ q i j := fun i j ↦ by
      dsimp [q]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (hπ.nonneg i) (Matrix.nonneg_of_mem_rowStochastic hP.rowStochastic)
    have hq_symm : q.IsSymm := by
      ext i j
      have hDB := (satisfiesDetailedBalance_iff_diagPi_mul_eq π P).mpr hP.detailedBalance i j
      dsimp [q]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ↓reduceIte]; exact hDB.symm
    have hq_zero : ∀ i j, ¬ (friendshipGraph m).Adj i j → q i j = 0 := fun i j hnadj ↦ by
      dsimp [q]; split_ifs with hij
      · rfl
      · rw [hP.zero_of_not_adj i j hij hnadj, mul_zero]
    have hq_sum : ∀ i, (∑ k with k ≠ i, q i k) ≤ π i := fun i ↦ by
      have hrow : ∑ j : Fin (2 * m + 1), P i j = 1 :=
        Matrix.sum_row_of_mem_rowStochastic hP.rowStochastic i
      have hpii : 0 ≤ P i i := Matrix.nonneg_of_mem_rowStochastic hP.rowStochastic
      have hsub : ∑ k with k ≠ i, P i k ≤ 1 := by
        have hsplit : P i i + ∑ k with k ≠ i, P i k = ∑ j : Fin (2 * m + 1), P i j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          congr 1; exact Finset.sum_congr (by ext k; simp [and_comm]) fun _ _ ↦ rfl
        linarith
      calc
        ∑ k with k ≠ i, q i k = ∑ k with k ≠ i, π i * P i k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          simp [q, Ne.symm hk]
        _ = π i * ∑ k with k ≠ i, P i k := (Finset.mul_sum _ _ _).symm
        _ ≤ π i * 1 := mul_le_mul_of_nonneg_left hsub (hπ.nonneg i)
        _ = π i := mul_one _
    refine ⟨q, ⟨hq_symm, hq_nonneg, hq_zero, hq_sum⟩, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [transitionMatrix_apply_self]
      have hqsum : ∑ k with k ≠ i, q i k = π i * ∑ k with k ≠ i, P i k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp [q, Ne.symm hk]
      have hrow : P i i + ∑ k with k ≠ i, P i k = 1 := by
        rw [← Matrix.sum_row_of_mem_rowStochastic hP.rowStochastic i,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1; exact Finset.sum_congr (by ext k; simp [and_comm]) fun _ _ ↦ rfl
      rw [hqsum, mul_div_cancel_left₀ _ (hπ.ne_zero i)]
      linarith
    · rw [transitionMatrix_apply_of_ne π q hij]
      simp [q, hij, mul_div_cancel_left₀ _ (hπ.ne_zero i)]
  · rintro ⟨q, hq, rfl⟩
    exact hq.transitionMatrix_feasible hπ

/-- Feasibility of $q$ on $\mathcal{F}_m$ with prescribed friend-edge weights
$q_{2i-1, 2i} = q_{\mathrm{friend}, i}$ for $i = 1, \dots, m$. -/
def IsFeasibleGivenFriends {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (qFriend : Fin m → ℝ)
    (q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) : Prop :=
  IsFeasibleFriendshipWeights π q ∧ ∀ i : Fin m, q (bladeLeft i) (bladeRight i) = qFriend i

/-- Unfolding lemma for `IsFeasibleGivenFriends`. -/
theorem isFeasibleGivenFriends_def {m : ℕ} (π : Fin (2 * m + 1) → ℝ) (qFriend : Fin m → ℝ)
    (q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) : IsFeasibleGivenFriends π qFriend q ↔
      IsFeasibleFriendshipWeights π q ∧ ∀ i : Fin m, q (bladeLeft i) (bladeRight i) = qFriend i :=
  Iff.rfl

/-- Helper indexing the `(m + 1)`-component multi-objective vector `Fin (m + 1) → ℝ` using
`Fin.cases`: coordinate `0` is the scalar value `s` (SLEM) and coordinate `i.succ` is the friend
transition probability $P_{2i-1, 2i} = q_{2i-1, 2i} / \pi_{2i-1}$. -/
@[expose] def fmrmcObjVec {m : ℕ} (s : ℝ) (pFriend : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cases s pFriend

@[simp, grind =]
theorem fmrmcObjVec_zero {m : ℕ} (s : ℝ) (pFriend : Fin m → ℝ) :
    fmrmcObjVec s pFriend 0 = s := rfl

@[simp, grind =]
theorem fmrmcObjVec_succ {m : ℕ} (s : ℝ) (pFriend : Fin m → ℝ) (i : Fin m) :
    fmrmcObjVec s pFriend i.succ = pFriend i := rfl

/-- Pointwise inequality characterization of `fmrmcObjVec`: `fmrmcObjVec s₁ f₁ ≤ fmrmcObjVec s₂ f₂`
holds if and only if `s₁ ≤ s₂` and `∀ i, f₁ i ≤ f₂ i`. -/
theorem fmrmcObjVec_le_iff {m : ℕ} {s₁ s₂ : ℝ} {f₁ f₂ : Fin m → ℝ} :
    fmrmcObjVec s₁ f₁ ≤ fmrmcObjVec s₂ f₂ ↔ s₁ ≤ s₂ ∧ ∀ i : Fin m, f₁ i ≤ f₂ i := by
  constructor
  · intro h
    exact ⟨h 0, fun i ↦ h i.succ⟩
  · rintro ⟨hs, hf⟩
    refine Fin.cases hs hf

/-- Pareto optimality over a set `S` with respect to an objective map `obj : _ → Fin (m + 1) → ℝ`,
instantiated directly via the canonical `Multiobjective.IsEfficient`. -/
def IsParetoOptimalOn {m : ℕ} (S : Set (Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ))
    (obj : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ → Fin (m + 1) → ℝ)
    (q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) : Prop :=
  Multiobjective.IsEfficient S obj q

/-- Unfolding lemma for `IsParetoOptimalOn`. -/
theorem isParetoOptimalOn_def {m : ℕ}
    (S : Set (Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ))
    (obj : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ → Fin (m + 1) → ℝ)
    (q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) :
    IsParetoOptimalOn S obj q ↔ Multiobjective.IsEfficient S obj q := Iff.rfl

/-- Characterization of `IsParetoOptimalOn`: `q ∈ S` and any `q' ∈ S` with `obj q' ≤ obj q`
satisfies `obj q' = obj q`. -/
theorem isParetoOptimalOn_iff {m : ℕ}
    {S : Set (Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ)}
    {obj : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ → Fin (m + 1) → ℝ}
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ} :
    IsParetoOptimalOn S obj q ↔ q ∈ S ∧ ∀ q' ∈ S, obj q' ≤ obj q → obj q' = obj q :=
  Multiobjective.isEfficient_iff_eq_of_le

/-- A minimum element `q ∈ S` in objective space: `∀ q' ∈ S, obj q ≤ obj q'`. -/
def IsMinimumPointOn {m : ℕ} (S : Set (Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ))
    (obj : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ → Fin (m + 1) → ℝ)
    (q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) : Prop :=
  q ∈ S ∧ ∀ q' ∈ S, obj q ≤ obj q'

/-- Unfolding lemma for `IsMinimumPointOn`. -/
theorem isMinimumPointOn_def {m : ℕ}
    (S : Set (Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ))
    (obj : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ → Fin (m + 1) → ℝ)
    (q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) :
    IsMinimumPointOn S obj q ↔ q ∈ S ∧ ∀ q' ∈ S, obj q ≤ obj q' := Iff.rfl

/-- Every minimum point on `S` is Pareto optimal on `S`. -/
theorem isParetoOptimalOn_of_isMinimumPointOn {m : ℕ}
    {S : Set (Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ)}
    {obj : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ → Fin (m + 1) → ℝ}
    {q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ}
    (hq : IsMinimumPointOn S obj q) : IsParetoOptimalOn S obj q :=
  isParetoOptimalOn_iff.mpr ⟨hq.1, fun q' hq' hle ↦ le_antisymm hle (hq.2 q' hq')⟩

/-- If `q₀` is a minimum point on `S`, then every Pareto optimal point on `S` has the same
objective vector as `q₀`. -/
theorem obj_eq_of_isMinimumPointOn_of_isParetoOptimalOn {m : ℕ}
    {S : Set (Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ)}
    {obj : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ → Fin (m + 1) → ℝ}
    {q₀ q : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ}
    (hq₀ : IsMinimumPointOn S obj q₀) (hq : IsParetoOptimalOn S obj q) :
    obj q = obj q₀ :=
  ((isParetoOptimalOn_iff.mp hq).2 q₀ hq₀.1 (hq₀.2 q (isParetoOptimalOn_iff.mp hq).1)).symm

/-- When a minimum point `q₀` exists on `S`, the Pareto frontier in objective space collapses to
the singleton `{obj q₀}`. -/
theorem image_paretoOptimalOn_eq_singleton_of_isMinimumPointOn {m : ℕ}
    {S : Set (Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ)}
    {obj : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ → Fin (m + 1) → ℝ}
    {q₀ : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ}
    (hq₀ : IsMinimumPointOn S obj q₀) :
    obj '' {q | IsParetoOptimalOn S obj q} = {obj q₀} := by
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨?_, by rintro rfl; exact ⟨q₀, isParetoOptimalOn_of_isMinimumPointOn hq₀, rfl⟩⟩
  rintro ⟨q, hq, rfl⟩
  exact obj_eq_of_isMinimumPointOn_of_isParetoOptimalOn hq₀ hq

end Papers.arxiv_2501_02117
