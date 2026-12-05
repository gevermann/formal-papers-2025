module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen H. Fukuda, Satoru Iwata, Itsuki
   Nakagawa, "Biobjective optimization with M-convex functions", arXiv:2507.23423,
   https://arxiv.org/abs/2507.23423, DOI: https://doi.org/10.1007/s10107-026-02393-7. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_23423.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Biobjective Optimization with M$^\natural$-Convex and Lexicographic Functions

Formalization of the lexicographic biobjective optimization theory and algorithm for generalized
matroids from Ellen H. Fukuda, Satoru Iwata, and Itsuki Nakagawa, *"Biobjective optimization
with M-convex functions"* (`arXiv:2507.23423`, Section `\label{sec:MLB}`), with concrete
non-vacuity witnesses on `Fin 2` exercising `(M^♮BB)`, `(MBB)`, and `(MLB)`:

- **Pareto optimality (`\label{th:LexPareto}`, Theorem 5.1)**: `theorem_LexPareto`.
- **Cylinder partitions and box g-matroids**: `lexCyl_partition_le`, `lexCyl_partition_lt`,
  `pairwise_disjoint_lexCylSlice`, `disjoint_lexCylSlice`, `lexCylSlice_eq_categoryBoxFamily`,
  `isGMatroid_lexCylSlice`, `isMNatConvex_indicatorTop_lexCylSlice`.
- **Subproblem `(MLB_{μ,k})` smallest-index selection**:
  `mlb_subproblem_smallest_index_pareto`, `exists_mlb_subproblem_smallest_index_sol`.
- **Algorithm `MLB`**: `MLBTraj`, `MLBTraj.isBiobjEfficient`,
  `MLBTraj.g_strict_mono_step`, `MLBTraj.lex_strict_anti_step`, `MLBTraj.complete`,
  `exists_mlbTraj_of_isGMatroid`.
- **Concrete witnesses on `Fin 2`**: `fin_two_mnatBB_witness`, `fin_two_mbb_witness`,
  `fin_two_mlb_witness`.

## Source correspondence

Anchored to `main_paper.tex` (`arXiv:2507.23423`, Section 5):

- Theorem 5.1: `theorem_LexPareto`.
- Cylinder decomposition (`\mathcal{L}_0, \mathcal{L}_k`, `\mathcal{I}(\lambda, \xi)`):
  `lexCyl_partition_le`, `lexCyl_partition_lt`, `lexCylSlice_eq_categoryBoxFamily`,
  `isGMatroid_lexCylSlice`, `isMNatConvex_indicatorTop_lexCylSlice`.
- Subproblem smallest-index selection:
  `mlb_subproblem_smallest_index_pareto`, `exists_mlb_subproblem_smallest_index_sol`.
- Algorithm 3: `MLBTraj`, `MLBTraj.isBiobjEfficient`, `MLBTraj.complete`,
  `exists_mlbTraj_of_isGMatroid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_23423

open DiscreteConvex Multiobjective

/-! ### Pareto optimality of `(MLB_μ)` solutions -/

section LexParetoOptimality

variable {α : Type*} {m : ℕ}

/-- If `XStar` lexicographically minimizes `lexCountVec cat` among all optimal solutions of
`(MLB_μ)`, then `XStar` is Pareto optimal for `(MLB)` (Theorem 5.1). -/
theorem theorem_LexPareto {P : Set (Finset α)} {g : Finset α → ℝ}
    {cat : α → Fin m} {μ : Fin m → ℤ} {XStar : Finset α}
    (hXStar : XStar ∈ strictSecondConstraintSet P (fun X ↦ toLex (lexCountVec cat X)) (toLex μ))
    (hmin : IsMinOn g
      (strictSecondConstraintSet P (fun X ↦ toLex (lexCountVec cat X)) (toLex μ)) XStar)
    (hlex : IsMinOn (fun X ↦ toLex (lexCountVec cat X))
      {X ∈ strictSecondConstraintSet P (fun X ↦ toLex (lexCountVec cat X)) (toLex μ) |
        IsMinOn g
          (strictSecondConstraintSet P (fun X ↦ toLex (lexCountVec cat X)) (toLex μ)) X}
      XStar) :
    IsBiobjEfficient P g (fun X ↦ toLex (lexCountVec cat X)) XStar :=
  isBiobjEfficient_of_isMinOn_strictSecondConstraintSet hXStar hmin hlex

end LexParetoOptimality

/-! ### Lexicographic cylinder partitions and box g-matroid structure -/

section CylinderBoxStructure

variable {α : Type*} {m : ℕ}

/-- Decomposition of `{X | toLex (lexCountVec cat X) ≤ toLex μ}` into `lexCylZero cat μ` and
the strict slices `lexCylSlice cat μ k`. -/
theorem lexCyl_partition_le (cat : α → Fin m) (μ : Fin m → ℤ) :
    {X : Finset α | toLex (lexCountVec cat X) ≤ toLex μ} =
      lexCylZero cat μ ∪ ⋃ k : Fin m, lexCylSlice cat μ k := by
  ext X
  have h := Set.ext_iff.mp (setOf_toLex_le_eq_lexCylinderEq_union_iUnion μ) (lexCountVec cat X)
  simpa only [Set.mem_ofPred_eq, Set.mem_union, mem_lexCylZero_iff, mem_lexCylinderEq_iff,
    Set.mem_iUnion, mem_lexCylSlice_iff] using h

/-- Decomposition of the `(MLB_μ)` feasible set into `⋃ k : Fin m, (P ∩ lexCylSlice cat μ k)`. -/
theorem lexCyl_partition_lt (P : Set (Finset α)) (cat : α → Fin m)
    (μ : Fin m → ℤ) :
    strictSecondConstraintSet P (fun X ↦ toLex (lexCountVec cat X)) (toLex μ) =
      ⋃ k : Fin m, (P ∩ lexCylSlice cat μ k) := by
  ext X
  have h := Set.ext_iff.mp
    (strictSecondConstraintSet_toLex_eq_iUnion_lexCylinderLt P (lexCountVec cat) μ) X
  simpa only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_lexCylSlice_iff] using h

/-- Distinct strict lexicographic slices `lexCylSlice cat μ k₁` and `lexCylSlice cat μ k₂` are
pairwise disjoint. -/
theorem pairwise_disjoint_lexCylSlice (cat : α → Fin m) (μ : Fin m → ℤ) :
    Pairwise (Function.onFun Disjoint (lexCylSlice cat μ)) := by
  intro k₁ k₂ hne; rw [Function.onFun, Set.disjoint_left]
  intro X hX₁ hX₂; rw [mem_lexCylSlice_iff] at hX₁ hX₂
  exact Set.disjoint_left.mp (pairwise_disjoint_lexCylinderLt μ hne) hX₁ hX₂

/-- For `k₁ ≠ k₂`, `lexCylSlice cat μ k₁` and `lexCylSlice cat μ k₂` are disjoint. -/
theorem disjoint_lexCylSlice (cat : α → Fin m) (μ : Fin m → ℤ)
    {k₁ k₂ : Fin m} (hne : k₁ ≠ k₂) :
    Disjoint (lexCylSlice cat μ k₁) (lexCylSlice cat μ k₂) :=
  pairwise_disjoint_lexCylSlice cat μ hne

/-- `lexCylZero cat μ` is disjoint from every strict slice `lexCylSlice cat μ k`. -/
theorem disjoint_lexCylZero_lexCylSlice (cat : α → Fin m) (μ : Fin m → ℤ)
    (k : Fin m) :
    Disjoint (lexCylZero cat μ) (lexCylSlice cat μ k) := by
  rw [Set.disjoint_left]; intro X hX0 hXk
  rw [mem_lexCylZero_iff] at hX0; rw [mem_lexCylSlice_iff] at hXk
  exact Set.disjoint_left.mp (disjoint_lexCylinderEq_lexCylinderLt μ k) hX0 hXk

/-- When `μ` is componentwise nonnegative, `lexSliceLo μ k` is componentwise nonnegative. -/
theorem lexSliceLo_nonneg {μ : Fin m → ℤ} (hμ : ∀ i : Fin m, 0 ≤ μ i) (k i : Fin m) :
    0 ≤ lexSliceLo μ k i := by
  rw [lexSliceLo_def]; split_ifs <;> [exact hμ i; exact le_rfl]

/-- Box-constraint equivalence for `lexCylZero`: for `X ⊆ E`, `X ∈ lexCylZero cat μ` holds if and
only if `X ∈ categoryBoxFamily E cat μ μ`. -/
theorem lexCylZero_eq_categoryBoxFamily {E : Finset α} {cat : α → Fin m}
    {μ : Fin m → ℤ} {X : Finset α} (hXE : X ⊆ E) :
    X ∈ lexCylZero cat μ ↔ X ∈ categoryBoxFamily E cat μ μ := by
  rw [mem_lexCylZero_iff, mem_categoryBoxFamily_iff, funext_iff]
  refine ⟨fun h ↦ ⟨hXE, fun i ↦ ?_⟩, fun ⟨_, h⟩ i ↦ ?_⟩
  · have hi := h i; rw [lexCountVec_apply] at hi; exact ⟨hi.ge, hi.le⟩
  · rw [lexCountVec_apply]; exact le_antisymm (h i).2 (h i).1

/-- Box-constraint equivalence for `lexCylSlice`: for `X ⊆ E`, `X ∈ lexCylSlice cat μ k` holds if
and only if `X ∈ categoryBoxFamily E cat (lexSliceLo μ k) (lexSliceHi (E.card : ℤ) μ k)`. -/
theorem lexCylSlice_eq_categoryBoxFamily {E : Finset α} {cat : α → Fin m}
    {μ : Fin m → ℤ} {k : Fin m} {X : Finset α} (hXE : X ⊆ E) :
    X ∈ lexCylSlice cat μ k ↔
      X ∈ categoryBoxFamily E cat (lexSliceLo μ k) (lexSliceHi (E.card : ℤ) μ k) := by
  rw [mem_lexCylSlice_iff, mem_lexCylinderLt_int_iff, mem_categoryBoxFamily_iff]
  refine ⟨fun ⟨hprev, hk⟩ ↦ ⟨hXE, fun i ↦ ?_⟩, fun ⟨_, hbox⟩ ↦ ⟨fun i hi ↦ ?_, ?_⟩⟩
  · rcases lt_trichotomy i k with hilt | rfl | higt
    · have hi := hprev i hilt; rw [lexCountVec_apply] at hi
      simp only [lexSliceLo_def, lexSliceHi_def, hilt, ↓reduceIte]; exact ⟨hi.ge, hi.le⟩
    · simp only [lexSliceLo_def, lexSliceHi_def, lt_irrefl, ↓reduceIte]
      exact ⟨Nat.cast_nonneg _, by simpa only [lexCountVec_apply] using hk⟩
    · have hnotlt : ¬ i < k := not_lt_of_gt higt
      simp only [lexSliceLo_def, lexSliceHi_def, hnotlt, higt.ne', ↓reduceIte]
      exact ⟨Nat.cast_nonneg _,
        by simpa only [lexCountVec_apply] using lexCountVec_le_card_of_subset cat hXE i⟩
  · have hb := hbox i; simp only [lexSliceLo_def, lexSliceHi_def, hi, ↓reduceIte] at hb
    rw [lexCountVec_apply]; exact le_antisymm hb.2 hb.1
  · have hb := hbox k; simp only [lexSliceLo_def, lexSliceHi_def, lt_irrefl, ↓reduceIte] at hb
    rw [lexCountVec_apply]; exact hb.2

/-- Set identity between `lexCylSlice cat μ k ∩ {X | X ⊆ E}` and `categoryBoxFamily`. -/
theorem lexCylSlice_inter_powerset_eq_categoryBoxFamily (E : Finset α)
    (cat : α → Fin m) (μ : Fin m → ℤ) (k : Fin m) :
    lexCylSlice cat μ k ∩ {X : Finset α | X ⊆ E} =
      categoryBoxFamily E cat (lexSliceLo μ k) (lexSliceHi (E.card : ℤ) μ k) := by
  ext X; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hk, hXE⟩ ↦ (lexCylSlice_eq_categoryBoxFamily hXE).mp hk,
    fun hbox ↦ ⟨(lexCylSlice_eq_categoryBoxFamily hbox.1).mpr hbox, hbox.1⟩⟩

/-- When nonempty, `lexCylSlice cat μ k ∩ {X | X ⊆ E}` is a generalized matroid on `E`. -/
theorem isGMatroid_lexCylSlice [DecidableEq α] {E : Finset α} {cat : α → Fin m}
    {μ : Fin m → ℤ} {k : Fin m}
    (hne : (lexCylSlice cat μ k ∩ {X : Finset α | X ⊆ E}).Nonempty) :
    IsGMatroid E (lexCylSlice cat μ k ∩ {X : Finset α | X ⊆ E}) := by
  rw [lexCylSlice_inter_powerset_eq_categoryBoxFamily] at hne ⊢; exact isGMatroid_categoryBox hne

/-- The `{0, +∞}` indicator function of `charVec '' (lexCylSlice cat μ k ∩ {X | X ⊆ E})` is
M$^\natural$-convex whenever the slice family is nonempty. -/
theorem isMNatConvex_indicatorTop_lexCylSlice [DecidableEq α] {E : Finset α} {cat : α → Fin m}
    {μ : Fin m → ℤ} {k : Fin m}
    (hne : (lexCylSlice cat μ k ∩ {X : Finset α | X ⊆ E}).Nonempty) :
    IsMNatConvex (indicatorTop (charVec '' (lexCylSlice cat μ k ∩ {X : Finset α | X ⊆ E}))) :=
  isMNatConvexSet_image_charVec_of_isGMatroid (isGMatroid_lexCylSlice hne)

end CylinderBoxStructure

/-! ### Subproblem `(MLB_{μ,k})` smallest-index tie-breaking -/

section SubproblemTieBreaking

variable {α : Type*} {m : ℕ}

private theorem mem_strictSecondConstraintSet_of_mem_inter_lexCylSlice
    {P : Set (Finset α)} {cat : α → Fin m} {μ : Fin m → ℤ} {k : Fin m} {X : Finset α}
    (hX : X ∈ P ∩ lexCylSlice cat μ k) :
    X ∈ strictSecondConstraintSet P (fun Y ↦ toLex (lexCountVec cat Y)) (toLex μ) := by
  rw [lexCyl_partition_lt, Set.mem_iUnion]; exact ⟨k, hX⟩

private theorem isMinOn_strictSecondConstraintSet_of_slices
    {P : Set (Finset α)} {g : Finset α → ℝ} {cat : α → Fin m} {μ : Fin m → ℤ}
    {XStar : Finset α}
    (hmin_all : ∀ k : Fin m, ∀ X ∈ P ∩ lexCylSlice cat μ k, g XStar ≤ g X) :
    IsMinOn g
      (strictSecondConstraintSet P (fun X ↦ toLex (lexCountVec cat X)) (toLex μ)) XStar := by
  intro X hX; rw [lexCyl_partition_lt, Set.mem_iUnion] at hX
  obtain ⟨k, hXk⟩ := hX; exact hmin_all k X hXk

private theorem isMinOn_lex_strictSecondConstraintSet_of_smallest_slice
    {P : Set (Finset α)} {g : Finset α → ℝ} {cat : α → Fin m} {μ : Fin m → ℤ}
    {ℓ : Fin m} {XStar : Finset α}
    (hXStar : XStar ∈ P ∩ lexCylSlice cat μ ℓ)
    (hmin_all : ∀ k : Fin m, ∀ X ∈ P ∩ lexCylSlice cat μ k, g XStar ≤ g X)
    (hsmallest : ∀ k : Fin m, k < ℓ → ∀ X ∈ P ∩ lexCylSlice cat μ k, g XStar < g X)
    (hlex : IsMinOn (fun X ↦ toLex (lexCountVec cat X))
      {X ∈ P ∩ lexCylSlice cat μ ℓ | IsMinOn g (P ∩ lexCylSlice cat μ ℓ) X} XStar) :
    IsMinOn (fun X ↦ toLex (lexCountVec cat X))
      {X ∈ strictSecondConstraintSet P (fun Y ↦ toLex (lexCountVec cat Y)) (toLex μ) |
        IsMinOn g
          (strictSecondConstraintSet P (fun Y ↦ toLex (lexCountVec cat Y)) (toLex μ)) X}
      XStar := by
  rintro X ⟨hXC, hXmin⟩; rw [lexCyl_partition_lt, Set.mem_iUnion] at hXC
  obtain ⟨k, hXk⟩ := hXC
  have hle : g X ≤ g XStar := hXmin (mem_strictSecondConstraintSet_of_mem_inter_lexCylSlice hXStar)
  rcases lt_trichotomy k ℓ with hlt | heq | hgt
  · exact (not_lt_of_ge hle (hsmallest k hlt X hXk)).elim
  · subst heq; exact hlex ⟨hXk, fun Y hY ↦ hle.trans (hmin_all k Y hY)⟩
  · exact (toLex_lt_of_lexCylinderLt hgt
      (mem_lexCylSlice_iff.mp hXStar.2) (mem_lexCylSlice_iff.mp hXk.2)).le

/-- Selecting the smallest slice index `ℓ : Fin m` achieving the minimum of `g` over
`P ∩ lexCylSlice cat μ k` and then lexicographically minimizing `lexCountVec cat` among optimal
solutions of `(MLB_{μ,ℓ})` produces a Pareto optimal solution `XStar` for `(MLB)`. -/
theorem mlb_subproblem_smallest_index_pareto {P : Set (Finset α)}
    {g : Finset α → ℝ} {cat : α → Fin m} {μ : Fin m → ℤ} {ℓ : Fin m} {XStar : Finset α}
    (hXStar : XStar ∈ P ∩ lexCylSlice cat μ ℓ)
    (hmin_all : ∀ k : Fin m, ∀ X ∈ P ∩ lexCylSlice cat μ k, g XStar ≤ g X)
    (hsmallest : ∀ k : Fin m, k < ℓ → ∀ X ∈ P ∩ lexCylSlice cat μ k, g XStar < g X)
    (hlex : IsMinOn (fun X ↦ toLex (lexCountVec cat X))
      {X ∈ P ∩ lexCylSlice cat μ ℓ | IsMinOn g (P ∩ lexCylSlice cat μ ℓ) X} XStar) :
    IsBiobjEfficient P g (fun X ↦ toLex (lexCountVec cat X)) XStar :=
  theorem_LexPareto
    (mem_strictSecondConstraintSet_of_mem_inter_lexCylSlice hXStar)
    (isMinOn_strictSecondConstraintSet_of_slices hmin_all)
    (isMinOn_lex_strictSecondConstraintSet_of_smallest_slice hXStar hmin_all hsmallest hlex)

/-- On any finite feasible family `P`, whenever `(MLB_μ)` is feasible, there exist a smallest
optimal slice index `ℓ : Fin m` and an iterate `XStar ∈ P ∩ lexCylSlice cat μ ℓ` satisfying all
optimality and lexicographic tie-breaking conditions of the `(MLB_μ)` subproblem. -/
theorem exists_mlb_subproblem_smallest_index_sol {P : Set (Finset α)}
    (hPfin : P.Finite) (g : Finset α → ℝ) (cat : α → Fin m) (μ : Fin m → ℤ)
    (hne : (strictSecondConstraintSet P (fun X ↦ toLex (lexCountVec cat X)) (toLex μ)).Nonempty) :
    ∃ (ℓ : Fin m) (XStar : Finset α),
      XStar ∈ P ∩ lexCylSlice cat μ ℓ ∧
      (∀ k : Fin m, ∀ X ∈ P ∩ lexCylSlice cat μ k, g XStar ≤ g X) ∧
      (∀ k : Fin m, k < ℓ → ∀ X ∈ P ∩ lexCylSlice cat μ k, g XStar < g X) ∧
      IsMinOn (fun X ↦ toLex (lexCountVec cat X))
        {X ∈ P ∩ lexCylSlice cat μ ℓ | IsMinOn g (P ∩ lexCylSlice cat μ ℓ) X} XStar := by
  let C := strictSecondConstraintSet P (fun X ↦ toLex (lexCountVec cat X)) (toLex μ)
  have hCfin : C.Finite := hPfin.subset (strictSecondConstraintSet_subset _ _ _)
  obtain ⟨X₀, hX₀C, hX₀min⟩ := hCfin.exists_minimalFor g C hne
  let M : Set (Finset α) := {X ∈ C | IsMinOn g C X}
  have hMne : M.Nonempty := ⟨X₀, hX₀C, fun _ hY ↦ le_of_not_gt fun hlt ↦
    not_le_of_gt hlt (hX₀min hY hlt.le)⟩
  obtain ⟨XStar, hXStarM, hXStar_lex⟩ := (hCfin.subset (t := M) fun _ h ↦ h.1).exists_minimalFor
    (fun X ↦ toLex (lexCountVec cat X)) M hMne
  have hXStarC : XStar ∈ C := hXStarM.1
  dsimp only [C] at hXStarC; rw [lexCyl_partition_lt, Set.mem_iUnion] at hXStarC
  obtain ⟨ℓ, hXStar_slice⟩ := hXStarC
  refine ⟨ℓ, XStar, hXStar_slice,
    fun k X hXk ↦ hXStarM.2 (mem_strictSecondConstraintSet_of_mem_inter_lexCylSlice hXk), ?_, ?_⟩
  · intro k hlt X hXk; by_contra hnot
    have hle : g X ≤ g XStar := le_of_not_gt hnot
    have hXM : X ∈ M := ⟨mem_strictSecondConstraintSet_of_mem_inter_lexCylSlice hXk,
      fun _ hY ↦ hle.trans (hXStarM.2 hY)⟩
    have hlex_gt := toLex_lt_of_lexCylinderLt hlt
      (mem_lexCylSlice_iff.mp hXk.2) (mem_lexCylSlice_iff.mp hXStar_slice.2)
    exact not_le_of_gt hlex_gt (hXStar_lex hXM hlex_gt.le)
  · rintro X ⟨hXℓ, hXminℓ⟩
    have hle : g X ≤ g XStar := hXminℓ hXStar_slice
    have hXM : X ∈ M := ⟨mem_strictSecondConstraintSet_of_mem_inter_lexCylSlice hXℓ,
      fun _ hY ↦ hle.trans (hXStarM.2 hY)⟩
    by_contra hnot
    have hlt : toLex (lexCountVec cat X) < toLex (lexCountVec cat XStar) := lt_of_not_ge hnot
    exact not_le_of_gt hlt (hXStar_lex hXM hlt.le)

end SubproblemTieBreaking

/-! ### Algorithm `MLB`: trajectory invariants, monotonicity, and completeness -/

section AlgorithmMLB

variable {α : Type*} {m : ℕ}

/-- A finite execution trajectory `X 0, ..., X steps` of Algorithm `MLB`: `X 0` lexicographically
minimizes `lexCountVec cat` among global `g`-minimizers on `P`; each subsequent iterate
`X (t + 1)` (`t < steps`) solves `(MLB_{η(X t)})` via smallest-index slice selection `sliceIdx t`
and lexicographic tie-breaking; and at termination `steps`, `(MLB_{η(X steps)})` is infeasible. -/
structure MLBTraj (P : Set (Finset α)) (g : Finset α → ℝ) (cat : α → Fin m) where
  /-- Number of iterative steps `T`. -/
  steps : ℕ
  /-- Sequence of generated subsets `X 0, ..., X steps`. -/
  X : ℕ → Finset α
  /-- Smallest optimal slice index `ℓ_t` chosen at step `t < steps`. -/
  sliceIdx : ℕ → Fin m
  /-- Initial feasibility `X 0 ∈ P`. -/
  init_mem : X 0 ∈ P
  /-- Initial `g`-optimality over `P`. -/
  init_min_g : IsMinOn g P (X 0)
  /-- Initial lexicographic tie-breaking over global `g`-minimizers in `P`. -/
  init_min_lex : IsMinOn (fun Y ↦ toLex (lexCountVec cat Y)) {Y ∈ P | IsMinOn g P Y} (X 0)
  /-- Step feasibility in `P ∩ lexCylSlice cat (lexCountVec cat (X t)) (sliceIdx t)`. -/
  step_mem : ∀ t : ℕ, t < steps →
    X (t + 1) ∈ P ∩ lexCylSlice cat (lexCountVec cat (X t)) (sliceIdx t)
  /-- Step `g`-minimality across all slices of `(MLB_{η(X t)})`. -/
  step_min_all : ∀ t : ℕ, t < steps →
    ∀ k : Fin m, ∀ Y ∈ P ∩ lexCylSlice cat (lexCountVec cat (X t)) k, g (X (t + 1)) ≤ g Y
  /-- Smallest-index optimality for `sliceIdx t`. -/
  step_smallest_idx : ∀ t : ℕ, t < steps →
    ∀ k : Fin m, k < sliceIdx t →
      ∀ Y ∈ P ∩ lexCylSlice cat (lexCountVec cat (X t)) k, g (X (t + 1)) < g Y
  /-- Lexicographic tie-breaking among optimal solutions of the `sliceIdx t`-th subproblem. -/
  step_min_lex : ∀ t : ℕ, t < steps →
    IsMinOn (fun Y ↦ toLex (lexCountVec cat Y))
      {Y ∈ P ∩ lexCylSlice cat (lexCountVec cat (X t)) (sliceIdx t) |
        IsMinOn g (P ∩ lexCylSlice cat (lexCountVec cat (X t)) (sliceIdx t)) Y}
      (X (t + 1))
  /-- Termination condition: no feasible `Y ∈ P` satisfies `η(Y) < η(X steps)`. -/
  terminal : ∀ Y ∈ P, ¬ (toLex (lexCountVec cat Y) < toLex (lexCountVec cat (X steps)))

/-- Every iterate `traj.X t` with `t ≤ traj.steps` belongs to `P`. -/
theorem MLBTraj.mem_of_le {P : Set (Finset α)} {g : Finset α → ℝ}
    {cat : α → Fin m} (traj : MLBTraj P g cat) {t : ℕ} (ht : t ≤ traj.steps) :
    traj.X t ∈ P := by
  cases t with | zero => exact traj.init_mem | succ s => exact (traj.step_mem s (by omega)).1

/-- At every step `t < traj.steps`, `traj.X (t + 1)` lies in the strict sublevel feasible set
`strictSecondConstraintSet P (fun Y ↦ toLex (lexCountVec cat Y))` at `traj.X t`. -/
theorem MLBTraj.step_mem_strictSecondConstraintSet {P : Set (Finset α)}
    {g : Finset α → ℝ} {cat : α → Fin m} (traj : MLBTraj P g cat) {t : ℕ}
    (ht : t < traj.steps) :
    traj.X (t + 1) ∈
      strictSecondConstraintSet P (fun Y ↦ toLex (lexCountVec cat Y))
        (toLex (lexCountVec cat (traj.X t))) :=
  mem_strictSecondConstraintSet_of_mem_inter_lexCylSlice (traj.step_mem t ht)

/-- Single-step strict lexicographic decrease `η(X_{t+1}) < η(X_t)`. -/
theorem MLBTraj.lex_strict_anti_step {P : Set (Finset α)} {g : Finset α → ℝ}
    {cat : α → Fin m} (traj : MLBTraj P g cat) {t : ℕ} (ht : t < traj.steps) :
    toLex (lexCountVec cat (traj.X (t + 1))) < toLex (lexCountVec cat (traj.X t)) :=
  (traj.step_mem_strictSecondConstraintSet ht).2

/-- Multi-step strict lexicographic decrease `η(X_{t₂}) < η(X_{t₁})` for `t₁ < t₂ ≤ traj.steps`. -/
theorem MLBTraj.lex_strict_anti {P : Set (Finset α)} {g : Finset α → ℝ}
    {cat : α → Fin m} (traj : MLBTraj P g cat) {t₁ t₂ : ℕ} (hlt : t₁ < t₂)
    (ht₂ : t₂ ≤ traj.steps) :
    toLex (lexCountVec cat (traj.X t₂)) < toLex (lexCountVec cat (traj.X t₁)) := by
  induction t₂ with
  | zero => omega
  | succ s ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
    · exact (traj.lex_strict_anti_step (by omega)).trans (ih hlt' (by omega))
    · exact traj.lex_strict_anti_step (by omega)

/-- Single-step strict primary-objective increase `g(X_t) < g(X_{t+1})`. -/
theorem MLBTraj.g_strict_mono_step {P : Set (Finset α)} {g : Finset α → ℝ}
    {cat : α → Fin m} (traj : MLBTraj P g cat) {t : ℕ} (ht : t < traj.steps) :
    g (traj.X t) < g (traj.X (t + 1)) := by
  cases t with
  | zero =>
    exact lt_of_isMinOn_univ_step traj.init_min_g traj.init_min_lex
      (traj.step_mem_strictSecondConstraintSet ht)
  | succ s =>
    have hs : s < traj.steps := by omega
    exact lt_of_isMinOn_strictSecondConstraintSet_step
      (traj.step_mem_strictSecondConstraintSet hs)
      (isMinOn_strictSecondConstraintSet_of_slices (traj.step_min_all s hs))
      (isMinOn_lex_strictSecondConstraintSet_of_smallest_slice
        (traj.step_mem s hs) (traj.step_min_all s hs) (traj.step_smallest_idx s hs)
        (traj.step_min_lex s hs))
      (traj.step_mem_strictSecondConstraintSet ht)

/-- Multi-step strict primary-objective increase `g(X_{t₁}) < g(X_{t₂})` for
`t₁ < t₂ ≤ traj.steps`. -/
theorem MLBTraj.g_strict_mono {P : Set (Finset α)} {g : Finset α → ℝ}
    {cat : α → Fin m} (traj : MLBTraj P g cat) {t₁ t₂ : ℕ} (hlt : t₁ < t₂)
    (ht₂ : t₂ ≤ traj.steps) :
    g (traj.X t₁) < g (traj.X t₂) := by
  induction t₂ with
  | zero => omega
  | succ s ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
    · exact (ih hlt' (by omega)).trans (traj.g_strict_mono_step (by omega))
    · exact traj.g_strict_mono_step (by omega)

/-- Every iterate `traj.X t` (`t ≤ traj.steps`) is Pareto optimal for `(MLB)`. -/
theorem MLBTraj.isBiobjEfficient {P : Set (Finset α)} {g : Finset α → ℝ}
    {cat : α → Fin m} (traj : MLBTraj P g cat) {t : ℕ} (ht : t ≤ traj.steps) :
    IsBiobjEfficient P g (fun Y ↦ toLex (lexCountVec cat Y)) (traj.X t) := by
  cases t with
  | zero =>
    exact (isBiobjEfficient_of_isMinOn_and_minOn_second
      traj.init_mem traj.init_min_g traj.init_min_lex).1
  | succ s =>
    have hs : s < traj.steps := by omega
    exact mlb_subproblem_smallest_index_pareto
      (traj.step_mem s hs) (traj.step_min_all s hs) (traj.step_smallest_idx s hs)
      (traj.step_min_lex s hs)

private lemma toLex_lt_of_not_le {x y : Fin m → ℤ} (h : ¬ (toLex x ≤ toLex y)) :
    toLex y < toLex x :=
  (le_iff_eq_or_lt.mp (le_of_not_ge h)).resolve_left fun heq ↦ h (le_of_eq heq.symm)

private lemma MLBTraj.exists_bracket_of_le {P : Set (Finset α)}
    {g : Finset α → ℝ} {cat : α → Fin m} (traj : MLBTraj P g cat)
    {Y : Finset α} {s : ℕ} (hs : s ≤ traj.steps)
    (hlo : toLex (lexCountVec cat (traj.X s)) ≤ toLex (lexCountVec cat Y)) :
    ∃ t : ℕ, t ≤ s ∧ toLex (lexCountVec cat (traj.X t)) ≤ toLex (lexCountVec cat Y) ∧
      (t = 0 ∨ toLex (lexCountVec cat Y) < toLex (lexCountVec cat (traj.X (t - 1)))) := by
  induction s with
  | zero => exact ⟨0, le_rfl, hlo, Or.inl rfl⟩
  | succ r ih =>
    by_cases hr : toLex (lexCountVec cat (traj.X r)) ≤ toLex (lexCountVec cat Y)
    · obtain ⟨t, htr, ht_lo, ht_hi⟩ := ih (by omega) hr; exact ⟨t, by omega, ht_lo, ht_hi⟩
    · refine ⟨r + 1, le_rfl, hlo, Or.inr ?_⟩
      simpa only [Nat.add_sub_cancel] using toLex_lt_of_not_le hr

/-- Completeness of Algorithm `MLB`: every Pareto optimal solution `Y ∈ P` achieves the exact
same objective vector `(g Y, lexCountVec cat Y) = (g (traj.X t), lexCountVec cat (traj.X t))` as
some iterate `traj.X t` (`t ≤ traj.steps`). -/
theorem MLBTraj.complete {P : Set (Finset α)} {g : Finset α → ℝ}
    {cat : α → Fin m} (traj : MLBTraj P g cat) {Y : Finset α}
    (hY : IsBiobjEfficient P g (fun Z ↦ toLex (lexCountVec cat Z)) Y) :
    ∃ t : ℕ, t ≤ traj.steps ∧
      (g Y, lexCountVec cat Y) = (g (traj.X t), lexCountVec cat (traj.X t)) := by
  let η : Finset α → Lex (Fin m → ℤ) := fun Z ↦ toLex (lexCountVec cat Z)
  have hYP : Y ∈ P := hY.mem
  obtain ⟨t, ht_le, ht_lo, ht_hi⟩ :=
    traj.exists_bracket_of_le le_rfl (le_of_not_gt (traj.terminal Y hYP))
  rcases ht_hi with rfl | h_lt_prev
  · rcases eq_or_lt_of_le ht_lo with h_eq | h_gt
    · have hpair := hY.2 (traj.X 0) traj.init_mem (traj.init_min_g hYP) (le_of_eq h_eq)
      exact ⟨0, ht_le, Prod.ext hpair.1.symm (toLex_inj.mp hpair.2).symm⟩
    · exact ((isBiobjEfficient_of_isMinOn_and_minOn_second
        traj.init_mem traj.init_min_g traj.init_min_lex).2 Y hYP h_gt).2.2 hY |>.elim
  · cases t with
    | zero => simp only [Nat.zero_sub] at h_lt_prev; exact absurd h_lt_prev (not_lt_of_ge ht_lo)
    | succ s =>
      have hs : s < traj.steps := by omega
      simp only [Nat.add_sub_cancel] at h_lt_prev
      have hmin_s := isMinOn_strictSecondConstraintSet_of_slices (traj.step_min_all s hs)
      rcases eq_or_lt_of_le ht_lo with h_eq | h_gt
      · have hpair := hY.2 (traj.X (s + 1)) (traj.mem_of_le ht_le)
          (hmin_s ⟨hYP, h_lt_prev⟩) (le_of_eq h_eq)
        exact ⟨s + 1, ht_le, Prod.ext hpair.1.symm (toLex_inj.mp hpair.2).symm⟩
      · exact (dominates_between_of_isMinOn_strictSecondConstraintSet
          (traj.step_mem_strictSecondConstraintSet hs) hmin_s Y hYP h_gt h_lt_prev).2.2 hY |>.elim

private abbrev IsMLBTail (P : Set (Finset α)) (g : Finset α → ℝ) (cat : α → Fin m)
    (steps : ℕ) (X : ℕ → Finset α) (sliceIdx : ℕ → Fin m) : Prop :=
  (∀ t < steps, X (t + 1) ∈ P ∩ lexCylSlice cat (lexCountVec cat (X t)) (sliceIdx t)) ∧
  (∀ t < steps, ∀ k : Fin m,
    ∀ Y ∈ P ∩ lexCylSlice cat (lexCountVec cat (X t)) k, g (X (t + 1)) ≤ g Y) ∧
  (∀ t < steps, ∀ k < sliceIdx t,
    ∀ Y ∈ P ∩ lexCylSlice cat (lexCountVec cat (X t)) k, g (X (t + 1)) < g Y) ∧
  (∀ t < steps, IsMinOn (fun Y ↦ toLex (lexCountVec cat Y))
    {Y ∈ P ∩ lexCylSlice cat (lexCountVec cat (X t)) (sliceIdx t) |
      IsMinOn g (P ∩ lexCylSlice cat (lexCountVec cat (X t)) (sliceIdx t)) Y} (X (t + 1))) ∧
  (∀ Y ∈ P, ¬ (toLex (lexCountVec cat Y) < toLex (lexCountVec cat (X steps))))

private lemma isMLBTail_zero {P : Set (Finset α)} {g : Finset α → ℝ}
    {cat : α → Fin m} (hm : 0 < m) (X₀ : Finset α)
    (hterm : ∀ Y ∈ P, ¬ (toLex (lexCountVec cat Y) < toLex (lexCountVec cat X₀))) :
    IsMLBTail P g cat 0 (fun _ ↦ X₀) (fun _ ↦ ⟨0, hm⟩) :=
  ⟨fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
   fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ h ↦ (Nat.not_lt_zero _ h).elim, hterm⟩

private lemma exists_mlbTraj_tail_of_finite {P : Set (Finset α)}
    (hPfin : P.Finite) (g : Finset α → ℝ) {cat : α → Fin m} (hm : 0 < m) :
    ∀ (n : ℕ) (X₀ : Finset α),
      (hPfin.subset (t := {Y ∈ P | toLex (lexCountVec cat Y) < toLex (lexCountVec cat X₀)})
        fun _ h ↦ h.1).toFinset.card ≤ n →
      ∃ (steps : ℕ) (X : ℕ → Finset α) (sliceIdx : ℕ → Fin m),
        X 0 = X₀ ∧ IsMLBTail P g cat steps X sliceIdx
  | 0, X₀, hcard => by
    refine ⟨0, fun _ ↦ X₀, fun _ ↦ ⟨0, hm⟩, rfl, isMLBTail_zero hm X₀ fun Y hYP hlt ↦ ?_⟩
    have hfin0 := hPfin.subset
      (t := {Z ∈ P | toLex (lexCountVec cat Z) < toLex (lexCountVec cat X₀)}) fun _ h ↦ h.1
    have hpos := Finset.card_pos.mpr ⟨Y, hfin0.mem_toFinset.mpr ⟨hYP, hlt⟩⟩; omega
  | n + 1, X₀, hcard => by
    by_cases hex : (strictSecondConstraintSet P
        (fun Y ↦ toLex (lexCountVec cat Y)) (toLex (lexCountVec cat X₀))).Nonempty
    · obtain ⟨ℓ, X₁, hX₁_mem, hX₁_all, hX₁_small, hX₁_lex⟩ :=
        exists_mlb_subproblem_smallest_index_sol hPfin g cat (lexCountVec cat X₀) hex
      have hlt₁ := (mem_strictSecondConstraintSet_of_mem_inter_lexCylSlice hX₁_mem).2
      have hfin0 := hPfin.subset
        (t := {Z ∈ P | toLex (lexCountVec cat Z) < toLex (lexCountVec cat X₀)}) fun _ h ↦ h.1
      have hfin1 := hPfin.subset
        (t := {Z ∈ P | toLex (lexCountVec cat Z) < toLex (lexCountVec cat X₁)}) fun _ h ↦ h.1
      have hsub : hfin1.toFinset ⊂ hfin0.toFinset := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun Z hZ ↦ ?_, fun heq ↦ ?_⟩
        · obtain ⟨hZP, hZlt⟩ := hfin1.mem_toFinset.mp hZ
          exact hfin0.mem_toFinset.mpr ⟨hZP, hZlt.trans hlt₁⟩
        · have hX₁_in0 : X₁ ∈ hfin0.toFinset := hfin0.mem_toFinset.mpr ⟨hX₁_mem.1, hlt₁⟩
          rw [← heq] at hX₁_in0; exact lt_irrefl _ (hfin1.mem_toFinset.mp hX₁_in0).2
      have hcard₁ : hfin1.toFinset.card ≤ n := by have := Finset.card_lt_card hsub; omega
      obtain ⟨steps', X', sliceIdx', hX'0, hX'mem, hX'all, hX'small, hX'lex, hX'term⟩ :=
        exists_mlbTraj_tail_of_finite hPfin g hm n X₁ hcard₁
      let X : ℕ → Finset α := fun t ↦ match t with | 0 => X₀ | s + 1 => X' s
      let sliceIdx : ℕ → Fin m := fun t ↦ match t with | 0 => ℓ | s + 1 => sliceIdx' s
      refine ⟨steps' + 1, X, sliceIdx, rfl, ?_, ?_, ?_, ?_, hX'term⟩
      · intro t ht
        cases t with
        | zero => dsimp only [X, sliceIdx]; rw [hX'0]; exact hX₁_mem
        | succ s => exact hX'mem s (by omega)
      · intro t ht
        cases t with
        | zero => dsimp only [X]; rw [hX'0]; exact hX₁_all
        | succ s => exact hX'all s (by omega)
      · intro t ht
        cases t with
        | zero => dsimp only [X, sliceIdx]; rw [hX'0]; exact hX₁_small
        | succ s => exact hX'small s (by omega)
      · intro t ht
        cases t with
        | zero => dsimp only [X, sliceIdx]; rw [hX'0]; exact hX₁_lex
        | succ s => exact hX'lex s (by omega)
    · exact ⟨0, fun _ ↦ X₀, fun _ ↦ ⟨0, hm⟩, rfl,
        isMLBTail_zero hm X₀ fun Y hYP hlt ↦ hex ⟨Y, hYP, hlt⟩⟩

/-- For any g-matroid `(E, P)`, objective `g : Finset α → ℝ`, and category map `cat : α → Fin m`
(`0 < m`), there exists a complete finite execution trajectory `MLBTraj P g cat` of Algorithm
`MLB`. -/
theorem exists_mlbTraj_of_isGMatroid [DecidableEq α] {E : Finset α} {P : Set (Finset α)}
    (hP : IsGMatroid E P) (g : Finset α → ℝ) (cat : α → Fin m) (hm : 0 < m) :
    Nonempty (MLBTraj P g cat) := by
  have hPfin : P.Finite := E.powerset.finite_toSet.subset
    fun X hX ↦ Finset.mem_powerset.mpr (hP.2.1 X hX)
  obtain ⟨X₀, hX₀P, hX₀min⟩ := hPfin.exists_minimalFor g P hP.1
  let M₀ : Set (Finset α) := {Y ∈ P | IsMinOn g P Y}
  have hM₀ne : M₀.Nonempty := ⟨X₀, hX₀P, fun _ hY ↦ le_of_not_gt fun hlt ↦
    not_le_of_gt hlt (hX₀min hY hlt.le)⟩
  obtain ⟨XInit, hXInitM, hXInitLex⟩ := (hPfin.subset (t := M₀) fun _ h ↦ h.1).exists_minimalFor
    (fun Y ↦ toLex (lexCountVec cat Y)) M₀ hM₀ne
  have hfin0 := hPfin.subset
    (t := {Z ∈ P | toLex (lexCountVec cat Z) < toLex (lexCountVec cat XInit)}) fun _ h ↦ h.1
  obtain ⟨steps, X, sliceIdx, hX0, hmem, hall, hsmall, hlex, hterm⟩ :=
    exists_mlbTraj_tail_of_finite hPfin g hm hfin0.toFinset.card XInit le_rfl
  refine ⟨{
    steps := steps, X := X, sliceIdx := sliceIdx
    init_mem := hX0 ▸ hXInitM.1, init_min_g := hX0 ▸ hXInitM.2
    init_min_lex := by
      rw [hX0]; intro Y hYM; by_contra hnot
      have hlt : toLex (lexCountVec cat Y) < toLex (lexCountVec cat XInit) := lt_of_not_ge hnot
      exact not_le_of_gt hlt (hXInitLex hYM hlt.le)
    step_mem := hmem, step_min_all := hall, step_smallest_idx := hsmall
    step_min_lex := hlex, terminal := hterm
  }⟩

end AlgorithmMLB

/-! ### Concrete non-vacuity witnesses on `Fin 2` -/

section FinTwoWitnesses

private lemma effDom_indicatorTop_add_linear {E : Type*} [Fintype E] (S : Set (E → ℤ))
    (c : E → ℝ) :
    effDom (fun x ↦ indicatorTop S x + ((∑ e : E, c e * (x e : ℝ) : ℝ) : WithTop ℝ)) = S := by
  ext x; by_cases hx : x ∈ S <;> simp [mem_effDom_iff, hx]

private lemma isSliceIndexBounds_of_fin_two {g : (Fin 2 → ℤ) → WithTop ℝ} {b : Fin 2 → ℤ}
    {x₀ x₁ : Fin 2 → ℤ} (h0 : x₀ ∈ optSliceSet g b 0) (h1 : x₁ ∈ optSliceSet g b 1)
    (hrange : ∀ x ∈ effDom g, intDot b x = 0 ∨ intDot b x = 1) :
    IsSliceIndexBounds g b 0 1 := by
  rw [isSliceIndexBounds_iff]
  refine ⟨⟨x₀, h0⟩, ⟨x₁, h1⟩, fun k ⟨x, hx⟩ ↦ ?_⟩
  rw [mem_optSliceSet_iff, mem_sliceSet_iff] at hx
  rcases hrange x hx.1.1 with hb0 | hb1 <;> have hk := hx.1.2 <;> omega

private lemma isGMatroid_fin_two_subbasis :
    IsGMatroid Finset.univ ({∅, {0}, {1}} : Set (Finset (Fin 2))) := by
  rw [isGMatroid_iff]
  refine ⟨⟨∅, Or.inl rfl⟩, fun X _ ↦ Finset.subset_univ X, fun P₁ hP₁ P₂ hP₂ v hv ↦ ?_⟩
  rcases hP₁ with rfl | rfl | rfl <;> rcases hP₂ with rfl | rfl | rfl <;>
    fin_cases v <;> simp at hv
  · left; exact ⟨Or.inl (by decide), Or.inr (Or.inl (by decide))⟩
  · right; refine ⟨1, by decide, Or.inr (Or.inr (by decide)), Or.inr (Or.inl (by decide))⟩
  · left; exact ⟨Or.inl (by decide), Or.inr (Or.inr (by decide))⟩
  · right; refine ⟨0, by decide, Or.inr (Or.inl (by decide)), Or.inr (Or.inr (by decide))⟩

/-- Concrete non-vacuity witness for `(M^♮BB)` on `Fin 2 → ℤ`: an M$^\natural$-convex objective
`g` that is not M-convex, binary weight `b = ![1, 1]`, slice bounds `0` and `1`, minimum
transition `(1, none)`, and supported Pareto optimal points `singleVec 1` and `0`. -/
theorem fin_two_mnatBB_witness :
    ∃ (g : (Fin 2 → ℤ) → WithTop ℝ) (b : Fin 2 → ℤ),
      IsMNatConvex g ∧ ¬ IsMConvex g ∧ IsBinaryWeight b ∧
      IsSliceIndexBounds g b 0 1 ∧
      singleVec (1 : Fin 2) ∈ optSliceSet g b 1 ∧
      (0 : Fin 2 → ℤ) ∈ optSliceSet g b 0 ∧
      IsMinTransition g b (singleVec (1 : Fin 2)) 1 none ∧
      0 < transCost g (singleVec (1 : Fin 2)) 1 none ∧
      IsSupportedBiobjEfficient g b (singleVec (1 : Fin 2)) ∧
      IsSupportedBiobjEfficient g b (0 : Fin 2 → ℤ) ∧
      IsBiobjEfficient (effDom g) g (fun x ↦ intDot b x) (singleVec (1 : Fin 2)) ∧
      IsBiobjEfficient (effDom g) g (fun x ↦ intDot b x) (0 : Fin 2 → ℤ) ∧
      ¬ IsBiobjEfficient (effDom g) g (fun x ↦ intDot b x) (singleVec (0 : Fin 2)) := by
  let S : Set (Fin 2 → ℤ) := {0, singleVec 0, singleVec 1}
  have hS_eq : charVec '' ({∅, {0}, {1}} : Set (Finset (Fin 2))) = S := by
    ext x; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, S]
    refine ⟨?_, ?_⟩
    · rintro ⟨X, rfl | rfl | rfl, rfl⟩
      · exact Or.inl charVec_empty
      · exact Or.inr (Or.inl (charVec_singleton 0))
      · exact Or.inr (Or.inr (charVec_singleton 1))
    · rintro (rfl | rfl | rfl)
      · exact ⟨∅, Or.inl rfl, charVec_empty⟩
      · exact ⟨{0}, Or.inr (Or.inl rfl), charVec_singleton 0⟩
      · exact ⟨{1}, Or.inr (Or.inr rfl), charVec_singleton 1⟩
  have hS_mnat : IsMNatConvexSet S :=
    hS_eq ▸ isMNatConvexSet_image_charVec_of_isGMatroid isGMatroid_fin_two_subbasis
  let c : Fin 2 → ℝ := ![-2, -3]
  let g : (Fin 2 → ℤ) → WithTop ℝ :=
    fun x ↦ indicatorTop S x + ((∑ e : Fin 2, c e * (x e : ℝ) : ℝ) : WithTop ℝ)
  let b : Fin 2 → ℤ := ![1, 1]
  have hdom : effDom g = S := effDom_indicatorTop_add_linear S c
  have hg_not_m : ¬ IsMConvex g := by
    intro hm; have heff := hm.isMConvexSet_effDom; rw [hdom] at heff
    have hsum := IsMConvexSet.sum_eq heff (x := 0) (y := singleVec 0)
      (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    revert hsum; decide
  have hb : IsBinaryWeight b := by rw [isBinaryWeight_iff]; intro e; fin_cases e <;> simp [b]
  have hg0 : g 0 = (0 : ℝ) := by simp [g, S, Fin.sum_univ_two]
  have hgv0 : g (singleVec 0) = (-2 : ℝ) := by simp [g, S, c, Fin.sum_univ_two]
  have hgv1 : g (singleVec 1) = (-3 : ℝ) := by simp [g, S, c, Fin.sum_univ_two]
  have hb0 : intDot b 0 = 0 := by simp [b]
  have hbv0 : intDot b (singleVec 0) = 1 := by simp [b]
  have hbv1 : intDot b (singleVec 1) = 1 := by simp [b]
  have hslice1 : singleVec (1 : Fin 2) ∈ sliceSet g b 1 :=
    mem_sliceSet_iff.mpr ⟨by rw [hdom]; exact Or.inr (Or.inr rfl), hbv1⟩
  have hopt1 : singleVec (1 : Fin 2) ∈ optSliceSet g b 1 := by
    rw [mem_optSliceSet_iff]; refine ⟨hslice1, fun y hy ↦ ?_⟩
    rw [mem_sliceSet_iff, hdom] at hy; rcases hy with ⟨rfl | rfl | rfl, hby⟩
    · rw [hb0] at hby; omega
    · rw [hgv1, hgv0]; exact WithTop.coe_le_coe.mpr (by norm_num)
    · exact le_rfl
  have hopt0 : (0 : Fin 2 → ℤ) ∈ optSliceSet g b 0 := by
    rw [mem_optSliceSet_iff]
    refine ⟨mem_sliceSet_iff.mpr ⟨by rw [hdom]; exact Or.inl rfl, hb0⟩, fun y hy ↦ ?_⟩
    rw [mem_sliceSet_iff, hdom] at hy; rcases hy with ⟨rfl | rfl | rfl, hby⟩
    · exact le_rfl
    · rw [hbv0] at hby; omega
    · rw [hbv1] at hby; omega
  have hbounds : IsSliceIndexBounds g b 0 1 :=
    isSliceIndexBounds_of_fin_two hopt0 hopt1 fun x hx ↦ by
      rw [hdom] at hx; rcases hx with rfl | rfl | rfl
      · exact Or.inl hb0
      · exact Or.inr hbv0
      · exact Or.inr hbv1
  have hstep_eq : singleVec (1 : Fin 2) - singleVec 1 + transVec none = 0 := by
    ext i; fin_cases i <;> simp
  have htrans : IsMinTransition g b (singleVec (1 : Fin 2)) 1 none := by
    rw [isMinTransition_iff, isTransition_iff, mem_oneIndexSet_iff]
    refine ⟨⟨by simp [b], (fun _ h ↦ nomatch h), by rw [hstep_eq, hdom]; exact Or.inl rfl⟩,
      fun u' v' huv' ↦ ?_⟩
    have hmem' := huv'.mem_effDom; rw [hdom] at hmem'
    have hdot' := (mem_sliceSet_iff.mp (huv'.mem_sliceSet hslice1)).2
    rcases hmem' with heq | heq | heq
    · simp only [transCost_def, hstep_eq, heq, le_rfl]
    · rw [heq, hbv0] at hdot'; omega
    · rw [heq, hbv1] at hdot'; omega
  have hcost_pos : 0 < transCost g (singleVec (1 : Fin 2)) 1 none := by
    simp only [transCost_def, hstep_eq, hg0, hgv1, WithTop.untopD_coe]; norm_num
  have hsupp1 : IsSupportedBiobjEfficient g b (singleVec (1 : Fin 2)) := by
    rw [isSupportedBiobjEfficient_iff]
    refine ⟨by rw [hdom]; exact Or.inr (Or.inr rfl), 1, 1, zero_lt_one, zero_lt_one, fun y hy ↦ ?_⟩
    rw [hdom] at hy; rcases hy with rfl | rfl | rfl <;>
      simp only [hg0, hgv0, hgv1, hb0, hbv0, hbv1, WithTop.untopD_coe] <;> norm_num
  have hsupp0 : IsSupportedBiobjEfficient g b (0 : Fin 2 → ℤ) := by
    rw [isSupportedBiobjEfficient_iff]
    refine ⟨by rw [hdom]; exact Or.inl rfl, 1, 4, zero_lt_one, by norm_num, fun y hy ↦ ?_⟩
    rw [hdom] at hy; rcases hy with rfl | rfl | rfl <;>
      simp only [hg0, hgv0, hgv1, hb0, hbv0, hbv1, WithTop.untopD_coe] <;> norm_num
  have hnot_eff : ¬ IsBiobjEfficient (effDom g) g (fun x ↦ intDot b x) (singleVec (0 : Fin 2)) := by
    intro heff
    have h1dom : singleVec (1 : Fin 2) ∈ effDom g := by rw [hdom]; exact Or.inr (Or.inr rfl)
    have hg_le : g (singleVec 1) ≤ g (singleVec 0) := by
      rw [hgv1, hgv0]; exact WithTop.coe_le_coe.mpr (by norm_num)
    have hpair := heff.2 (singleVec 1) h1dom hg_le (by dsimp only; rw [hbv1, hbv0])
    rw [hgv1, hgv0, WithTop.coe_inj] at hpair; norm_num at hpair
  exact ⟨g, b, hS_mnat.add_linear c, hg_not_m, hb, hbounds, hopt1, hopt0,
    htrans, hcost_pos, hsupp1, hsupp0, hsupp1.isBiobjEfficient, hsupp0.isBiobjEfficient, hnot_eff⟩

/-- Concrete non-vacuity witness for `(MBB)` on `Fin 2 → ℤ`: an M-convex objective `h` on the
basis `{singleVec 0, singleVec 1}`, binary weight `b = ![1, 0]`, restricted support membership,
minimum transition `(0, some 1)`, and supported Pareto efficiency of both bases. -/
theorem fin_two_mbb_witness :
    ∃ (h : (Fin 2 → ℤ) → WithTop ℝ) (b : Fin 2 → ℤ),
      IsMConvex h ∧ IsBinaryWeight b ∧
      IsSliceIndexBounds h b 0 1 ∧
      singleVec (0 : Fin 2) ∈ optSliceSet h b 1 ∧
      singleVec (1 : Fin 2) ∈ optSliceSet h b 0 ∧
      (0 : Fin 2) ∈ oneIndexSet b ∩ posSupp (singleVec 0 - singleVec 1) ∧
      (1 : Fin 2) ∈ zeroIndexSet b ∩ posSupp (singleVec 1 - singleVec 0) ∧
      IsMinTransition h b (singleVec (0 : Fin 2)) 0 (some 1) ∧
      0 < transCost h (singleVec (0 : Fin 2)) 0 (some 1) ∧
      IsSupportedBiobjEfficient h b (singleVec (0 : Fin 2)) ∧
      IsSupportedBiobjEfficient h b (singleVec (1 : Fin 2)) := by
  let B : Set (Fin 2 → ℤ) := {singleVec (0 : Fin 2), singleVec (1 : Fin 2)}
  let c : Fin 2 → ℝ := ![0, 2]
  let h : (Fin 2 → ℤ) → WithTop ℝ :=
    fun x ↦ indicatorTop B x + ((∑ e : Fin 2, c e * (x e : ℝ) : ℝ) : WithTop ℝ)
  let b : Fin 2 → ℤ := ![1, 0]
  have hb : IsBinaryWeight b := by rw [isBinaryWeight_iff]; intro e; fin_cases e <;> simp [b]
  have hdom : effDom h = B := effDom_indicatorTop_add_linear B c
  have hh0 : h (singleVec 0) = (0 : ℝ) := by simp [h, B, c, Fin.sum_univ_two]
  have hh1 : h (singleVec 1) = (2 : ℝ) := by simp [h, B, c, Fin.sum_univ_two]
  have hb0 : intDot b (singleVec 0) = 1 := by simp [b]
  have hb1 : intDot b (singleVec 1) = 0 := by simp [b]
  have hslice0 : singleVec (0 : Fin 2) ∈ sliceSet h b 1 :=
    mem_sliceSet_iff.mpr ⟨by rw [hdom]; exact Or.inl rfl, hb0⟩
  have hopt1 : singleVec (0 : Fin 2) ∈ optSliceSet h b 1 := by
    rw [mem_optSliceSet_iff]; refine ⟨hslice0, fun y hy ↦ ?_⟩
    rw [mem_sliceSet_iff, hdom] at hy; rcases hy with ⟨rfl | rfl, hby⟩
    · exact le_rfl
    · rw [hb1] at hby; omega
  have hopt0 : singleVec (1 : Fin 2) ∈ optSliceSet h b 0 := by
    rw [mem_optSliceSet_iff]
    refine ⟨mem_sliceSet_iff.mpr ⟨by rw [hdom]; exact Or.inr rfl, hb1⟩, fun y hy ↦ ?_⟩
    rw [mem_sliceSet_iff, hdom] at hy; rcases hy with ⟨rfl | rfl, hby⟩
    · rw [hb0] at hby; omega
    · exact le_rfl
  have hbounds : IsSliceIndexBounds h b 0 1 :=
    isSliceIndexBounds_of_fin_two hopt0 hopt1 fun x hx ↦ by
      rw [hdom] at hx; rcases hx with rfl | rfl <;> [exact Or.inr hb0; exact Or.inl hb1]
  have hstep_eq : singleVec (0 : Fin 2) - singleVec 0 + transVec (some 1) = singleVec 1 := by
    ext i; fin_cases i <;> simp
  have htrans : IsMinTransition h b (singleVec (0 : Fin 2)) 0 (some 1) := by
    rw [isMinTransition_iff, isTransition_iff, mem_oneIndexSet_iff]
    refine ⟨⟨by simp [b], fun e he ↦ by cases he; rw [mem_zeroIndexSet_iff]; simp [b],
      by rw [hstep_eq, hdom]; exact Or.inr rfl⟩, fun u' v' huv' ↦ ?_⟩
    have hmem' := huv'.mem_effDom; rw [hdom] at hmem'
    have hdot' := (mem_sliceSet_iff.mp (huv'.mem_sliceSet hslice0)).2
    rcases hmem' with heq | heq
    · rw [heq, hb0] at hdot'; omega
    · rw [Set.mem_singleton_iff] at heq; simp only [transCost_def, hstep_eq, heq, le_rfl]
  have hcost_pos : 0 < transCost h (singleVec (0 : Fin 2)) 0 (some 1) := by
    simp only [transCost_def, hstep_eq, hh1, hh0, WithTop.untopD_coe]; norm_num
  have hsupp0 : IsSupportedBiobjEfficient h b (singleVec (0 : Fin 2)) := by
    rw [isSupportedBiobjEfficient_iff]
    refine ⟨by rw [hdom]; exact Or.inl rfl, 1, 1, zero_lt_one, zero_lt_one, fun y hy ↦ ?_⟩
    rw [hdom] at hy; rcases hy with rfl | rfl <;>
      simp only [hh0, hh1, hb0, hb1, WithTop.untopD_coe] <;> norm_num
  have hsupp1 : IsSupportedBiobjEfficient h b (singleVec (1 : Fin 2)) := by
    rw [isSupportedBiobjEfficient_iff]
    refine ⟨by rw [hdom]; exact Or.inr rfl, 1, 3, zero_lt_one, by norm_num, fun y hy ↦ ?_⟩
    rw [hdom] at hy; rcases hy with rfl | rfl <;>
      simp only [hh0, hh1, hb0, hb1, WithTop.untopD_coe] <;> norm_num
  exact ⟨h, b, isMConvexSet_basis_fin_two.add_linear c, hb, hbounds, hopt1, hopt0,
    ⟨by rw [mem_oneIndexSet_iff]; simp [b], by rw [posSupp_sub_iff]; decide⟩,
    ⟨by rw [mem_zeroIndexSet_iff]; simp [b], by rw [posSupp_sub_iff]; decide⟩,
    htrans, hcost_pos, hsupp0, hsupp1⟩

/-- Concrete non-vacuity witness for `(MLB)` on `Finset.univ : Finset (Fin 2)`: the g-matroid
`P = {∅, {0}, {1}}` (not a matroid base family), category map `id`, a 2-step `MLBTraj`
enumerating `{0} → {1} → ∅`, and g-matroid / M$^\natural$-convexity of the first slice. -/
theorem fin_two_mlb_witness :
    ∃ (P : Set (Finset (Fin 2))) (g : Finset (Fin 2) → ℝ) (traj : MLBTraj P g id),
      IsGMatroid Finset.univ P ∧
      ¬ IsMatroidBaseFamily Finset.univ P ∧
      traj.steps = 2 ∧
      traj.X 0 = {0} ∧ traj.X 1 = {1} ∧ traj.X 2 = ∅ ∧
      IsBiobjEfficient P g (fun X ↦ toLex (lexCountVec id X)) {0} ∧
      IsBiobjEfficient P g (fun X ↦ toLex (lexCountVec id X)) {1} ∧
      IsBiobjEfficient P g (fun X ↦ toLex (lexCountVec id X)) ∅ ∧
      g {0} < g {1} ∧ g {1} < g ∅ ∧
      IsGMatroid Finset.univ (lexCylSlice id (lexCountVec id {0}) 0 ∩
        {X : Finset (Fin 2) | X ⊆ Finset.univ}) ∧
      IsMNatConvex (indicatorTop (charVec '' (lexCylSlice id (lexCountVec id {0}) 0 ∩
        {X : Finset (Fin 2) | X ⊆ Finset.univ}))) := by
  let P : Set (Finset (Fin 2)) := {∅, {0}, {1}}
  let g : Finset (Fin 2) → ℝ := fun X ↦ (2 : ℝ) - 2 * (X.card : ℝ) +
    if (1 : Fin 2) ∈ X then (1 : ℝ) else 0
  have hPnotBase : ¬ IsMatroidBaseFamily Finset.univ P := by
    intro hb
    rcases hb.2.2 {0} (Or.inr (Or.inl rfl)) ∅ (Or.inl rfl) 0 (by decide) with ⟨v, hv, _⟩
    exact Finset.notMem_empty v (Finset.mem_sdiff.mp hv).1
  have hη0 : lexCountVec id ({0} : Finset (Fin 2)) = ![1, 0] := by
    ext i; simp only [lexCountVec_apply]; fin_cases i <;> decide
  have hη1 : lexCountVec id ({1} : Finset (Fin 2)) = ![0, 1] := by
    ext i; simp only [lexCountVec_apply]; fin_cases i <;> decide
  have hηe : lexCountVec id (∅ : Finset (Fin 2)) = ![0, 0] := by
    ext i; simp only [lexCountVec_apply]; fin_cases i <;> decide
  have hno_slice : ∀ (X Y : Finset (Fin 2)) (k : Fin 2),
      X ∈ lexCylSlice id (lexCountVec id Y) k →
      ¬ (lexCountVec id X k < lexCountVec id Y k) → False :=
    fun _ _ _ h hnot ↦ hnot (mem_lexCylSlice_iff.mp h).2
  have hno_slice0 : ∀ (X Y : Finset (Fin 2)),
      X ∈ lexCylSlice id (lexCountVec id Y) 1 →
      lexCountVec id X 0 ≠ lexCountVec id Y 0 → False :=
    fun _ _ h hne ↦ hne ((mem_lexCylSlice_iff.mp h).1 0 (by decide))
  have hslice_1_0 : ({1} : Finset (Fin 2)) ∈ lexCylSlice id (lexCountVec id {0}) 0 := by
    rw [mem_lexCylSlice_iff, mem_lexCylinderLt_iff]
    refine ⟨fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, ?_⟩; rw [hη1, hη0]; decide
  have hslice_e_1 : (∅ : Finset (Fin 2)) ∈ lexCylSlice id (lexCountVec id {1}) 1 := by
    rw [mem_lexCylSlice_iff, mem_lexCylinderLt_iff]
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · fin_cases i <;> [rw [hηe, hη1]; exact (lt_irrefl (1 : Fin 2) hi).elim]; decide
    · rw [hηe, hη1]; decide
  let Xseq : ℕ → Finset (Fin 2) := fun t ↦ match t with | 0 => {0} | 1 => {1} | _ => ∅
  let idxSeq : ℕ → Fin 2 := fun t ↦ match t with | 0 => 0 | _ => 1
  let traj : MLBTraj P g id := {
    steps := 2, X := Xseq, sliceIdx := idxSeq, init_mem := Or.inr (Or.inl rfl)
    init_min_g := by rintro Y (rfl | rfl | rfl) <;> norm_num [g, Xseq]
    init_min_lex := by
      rintro Y ⟨rfl | rfl | rfl, hminY⟩
      · have hle := hminY (Or.inr (Or.inl rfl) : ({0} : Finset (Fin 2)) ∈ P); norm_num [g] at hle
      · exact show toLex (lexCountVec id {0}) ≤ toLex (lexCountVec id {0}) from le_rfl
      · have hle := hminY (Or.inr (Or.inl rfl) : ({0} : Finset (Fin 2)) ∈ P); norm_num [g] at hle
    step_mem := fun t ht ↦ match t, ht with
      | 0, _ => ⟨Or.inr (Or.inr rfl), hslice_1_0⟩
      | 1, _ => ⟨Or.inl rfl, hslice_e_1⟩
      | _ + 2, ht => by omega
    step_min_all := fun t ht k Y ⟨hYP, hYk⟩ ↦ match t, ht with
      | 0, _ => by
        simp only [Xseq] at hYk ⊢; rcases hYP with rfl | rfl | rfl
        · norm_num [g]
        · fin_cases k <;> exact absurd hYk fun h ↦ hno_slice _ _ _ h (by rw [hη0]; decide)
        · norm_num [g]
      | 1, _ => by
        simp only [Xseq] at hYk ⊢; rcases hYP with rfl | rfl | rfl
        · norm_num [g]
        · fin_cases k
          · exact absurd hYk fun h ↦ hno_slice _ _ _ h (by rw [hη0, hη1]; decide)
          · exact absurd hYk fun h ↦ hno_slice0 _ _ h (by rw [hη0, hη1]; decide)
        · fin_cases k <;> exact absurd hYk fun h ↦ hno_slice _ _ _ h (by rw [hη1]; decide)
      | _ + 2, ht => by omega
    step_smallest_idx := fun t ht k hlt Y ⟨hYP, hYk⟩ ↦ match t, ht with
      | 0, _ => (Nat.not_lt_zero _ hlt).elim
      | 1, _ => by
        simp only [Xseq, idxSeq] at hlt hYk ⊢
        have hk0 : k = 0 := by fin_cases k <;> [rfl; exact (lt_irrefl (1 : Fin 2) hlt).elim]
        subst hk0; rcases hYP with rfl | rfl | rfl
        · exact absurd hYk fun h ↦ hno_slice _ _ _ h (by rw [hηe, hη1]; decide)
        · exact absurd hYk fun h ↦ hno_slice _ _ _ h (by rw [hη0, hη1]; decide)
        · exact absurd hYk fun h ↦ hno_slice _ _ _ h (by rw [hη1]; decide)
      | _ + 2, ht => by omega
    step_min_lex := fun t ht ↦ match t, ht with
      | 0, _ => by
        simp only [Xseq, idxSeq]; rintro Y ⟨⟨rfl | rfl | rfl, hY0⟩, hminY⟩
        · have hle := hminY ⟨Or.inr (Or.inr rfl), hslice_1_0⟩; norm_num [g] at hle
        · exact absurd hY0 fun h ↦ hno_slice _ _ _ h (by rw [hη0]; decide)
        · exact show toLex (lexCountVec id {1}) ≤ toLex (lexCountVec id {1}) from le_rfl
      | 1, _ => by
        simp only [Xseq, idxSeq]; rintro Y ⟨⟨rfl | rfl | rfl, hY1⟩, _⟩
        · exact show toLex (lexCountVec id ∅) ≤ toLex (lexCountVec id ∅) from le_rfl
        · exact absurd hY1 fun h ↦ hno_slice0 _ _ h (by rw [hη0, hη1]; decide)
        · exact absurd hY1 fun h ↦ hno_slice _ _ _ h (by rw [hη1]; decide)
      | _ + 2, ht => by omega
    terminal := by
      simp only [Xseq]; rintro Y (rfl | rfl | rfl) hlt
      · exact lt_irrefl _ hlt
      · rw [toLex_lt_iff] at hlt; obtain ⟨k, hk, _⟩ := hlt
        fin_cases k <;> (rw [hη0, hηe] at hk; exfalso; revert hk; decide)
      · rw [toLex_lt_iff] at hlt; obtain ⟨k, hk, _⟩ := hlt
        fin_cases k <;> (rw [hη1, hηe] at hk; exfalso; revert hk; decide)
  }
  have hslice_ne : (lexCylSlice id (lexCountVec id {0}) 0 ∩
      {X : Finset (Fin 2) | X ⊆ Finset.univ}).Nonempty :=
    ⟨{1}, hslice_1_0, Finset.subset_univ _⟩
  exact ⟨P, g, traj, isGMatroid_fin_two_subbasis, hPnotBase, rfl, rfl, rfl, rfl,
    traj.isBiobjEfficient (Nat.zero_le _),
    traj.isBiobjEfficient (Nat.le_succ _),
    traj.isBiobjEfficient le_rfl,
    by norm_num [g], by norm_num [g],
    isGMatroid_lexCylSlice hslice_ne,
    isMNatConvex_indicatorTop_lexCylSlice hslice_ne⟩

end FinTwoWitnesses

end Papers.arxiv_2507_23423
