module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Villuendas, Mathieu Besançon,
   Jérôme Malick, "Knapsack with compactness: a semidefinite approach", arXiv:2504.17543,
   https://arxiv.org/abs/2504.17543. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Qubo.Basic
public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Min-Knapsack Formulations with Compactness Constraints and Quality Indicators

Formalization under standard Lean axioms of the optimization formulations and solution quality
indicators from Sections 1.1 and 2.3 of Villuendas, Besançon, and Malick,
"Knapsack with compactness: a semidefinite approach" (`arXiv:2504.17543`).

## Main declarations

- **Classical min-knapsack and complement bijection**: `IsMinKnapsackFeasible`,
  `IsMinKnapsackOptimal`, `IsMaxKnapsackFeasible`, `IsMaxKnapsackOptimal`, `complementVec`,
  `complementEquiv`, `dotProduct_complementVec`, `isMaxKnapsackFeasible_complementVec_iff`,
  `isMaxKnapsackOptimal_complementVec_iff`, `exists_isMinKnapsackOptimal_of_feasible`,
  `exists_isMaxKnapsackOptimal_of_feasible`.
- **Compactness constraints and equivalences**: `IsConsecutiveIn`, `IsCompactSelection`,
  `selectedSet`, `IsLinearPairCompact`, `IsQuadPairCompact`, `compactnessCoeff`,
  `IsLinearCompact`, `isCompactSelection_selectedSet_iff_isLinearPairCompact`,
  `isLinearPairCompact_iff_isQuadPairCompact`,
  `isCompactSelection_selectedSet_iff_isLinearCompact`, `isLinearCompact_iff_isQuadPairCompact`,
  and concrete selection witnesses `not_isCompactSelection_fig1` and `isCompactSelection_fig2`.
- **`(mKPC)` and `(mKPC)_LP` formulations**: `IsMKPCFeasible`, `IsMKPCOptimal`,
  `mkpcFeasibleSet`, `mkpcOptVal`, `IsMKPCLPRelaxFeasible`, `IsMKPCLPRelaxOptimal`,
  `mkpcLPFeasibleSet`, `mkpcLPOptVal`, `isCompact_mkpcLPFeasibleSet`, `convex_mkpcLPFeasibleSet`,
  `exists_isMKPCOptimal_of_feasible`, `exists_isMKPCLPRelaxOptimal_of_feasible`, and
  `mkpcLPOptVal_le_mkpcOptVal`.
- **Solution quality indicators**: `imprecisionIndicator`, `imprecisionIndicator_mem_Icc`,
  `consecutivePairs`, `maxConsecutiveGap`, `compactnessIndicator`,
  `compactnessIndicator_mem_Icc`, `isCompactSelection_iff_maxConsecutiveGap_le`, `roundedFloorVec`,
  `isBinaryVec_roundedFloorVec`, `sum_sq_sub_roundedFloorVec_le_of_isBinaryVec`,
  `fractionalityIndicator`, `fractionalityIndicator_eq_norm`, `fractionalityIndicator_mem_Icc`,
  `fractionalityIndicator_eq_zero_iff`, `fractionalityIndicator_eq_one_iff`.

## Source correspondence

Corresponds to the source paper
`Knapsack_with_compactness,_a_semidefinite_approach.tex`:

- Section 1.1:
  classical `(mKP)`, complement bijection, and optimal-solution existence.
- Section 1.1: consecutive selection gaps,
  Figures 1 and 2 (`n = 7`, `Δ = 2`), pairwise linear/quadratic compactness, strengthened `(mKPC)`
  compactness, binary equivalences, `(mKPC)`, and `(mKPC)_LP`.
- Section 2.3:
  imprecision `imp`, compactness `comp`, and fractionality `frac` indicators with `[0, 1]` bounds,
  closest binary-vector property, and exact `0`/`1` characterizations.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_17543

open PaperLib

/-! ### Classical min-knapsack `(mKP)` and complement bijection -/

section MinKnapsack

variable {n : ℕ}

/-- Feasibility predicate for the classical min-knapsack problem: `x` is a binary `{0, 1}`
vector satisfying the weight threshold `q ≤ w ⬝ᵥ x`. -/
def IsMinKnapsackFeasible (w : Fin n → ℝ) (q : ℝ) (x : Fin n → ℝ) : Prop :=
  UnitCommitment.IsBinaryVec x ∧ q ≤ w ⬝ᵥ x

/-- Definitional equality for `IsMinKnapsackFeasible`. -/
lemma isMinKnapsackFeasible_def (w : Fin n → ℝ) (q : ℝ) (x : Fin n → ℝ) :
    IsMinKnapsackFeasible w q x = (UnitCommitment.IsBinaryVec x ∧ q ≤ w ⬝ᵥ x) := rfl

/-- Characterization of `IsMinKnapsackFeasible`. -/
@[simp, grind =]
lemma isMinKnapsackFeasible_iff (w : Fin n → ℝ) (q : ℝ) (x : Fin n → ℝ) :
    IsMinKnapsackFeasible w q x ↔ UnitCommitment.IsBinaryVec x ∧ q ≤ w ⬝ᵥ x := Iff.rfl

/-- Optimality predicate for the classical min-knapsack problem: `x` is feasible and achieves
minimum cost `c ⬝ᵥ x` among all feasible vectors. -/
def IsMinKnapsackOptimal (c w : Fin n → ℝ) (q : ℝ) (x : Fin n → ℝ) : Prop :=
  IsMinKnapsackFeasible w q x ∧ ∀ y, IsMinKnapsackFeasible w q y → c ⬝ᵥ x ≤ c ⬝ᵥ y

/-- Definitional equality for `IsMinKnapsackOptimal`. -/
lemma isMinKnapsackOptimal_def (c w : Fin n → ℝ) (q : ℝ) (x : Fin n → ℝ) :
    IsMinKnapsackOptimal c w q x =
      (IsMinKnapsackFeasible w q x ∧ ∀ y, IsMinKnapsackFeasible w q y → c ⬝ᵥ x ≤ c ⬝ᵥ y) := rfl

/-- Characterization of `IsMinKnapsackOptimal`. -/
@[simp, grind =]
lemma isMinKnapsackOptimal_iff (c w : Fin n → ℝ) (q : ℝ) (x : Fin n → ℝ) :
    IsMinKnapsackOptimal c w q x ↔
      IsMinKnapsackFeasible w q x ∧ ∀ y, IsMinKnapsackFeasible w q y → c ⬝ᵥ x ≤ c ⬝ᵥ y :=
  Iff.rfl

/-- Feasibility predicate for the classical maximization knapsack problem: `z` is binary and
satisfies the capacity bound `w ⬝ᵥ z ≤ B`. -/
def IsMaxKnapsackFeasible (w : Fin n → ℝ) (B : ℝ) (z : Fin n → ℝ) : Prop :=
  UnitCommitment.IsBinaryVec z ∧ w ⬝ᵥ z ≤ B

/-- Definitional equality for `IsMaxKnapsackFeasible`. -/
lemma isMaxKnapsackFeasible_def (w : Fin n → ℝ) (B : ℝ) (z : Fin n → ℝ) :
    IsMaxKnapsackFeasible w B z = (UnitCommitment.IsBinaryVec z ∧ w ⬝ᵥ z ≤ B) := rfl

/-- Characterization of `IsMaxKnapsackFeasible`. -/
@[simp, grind =]
lemma isMaxKnapsackFeasible_iff (w : Fin n → ℝ) (B : ℝ) (z : Fin n → ℝ) :
    IsMaxKnapsackFeasible w B z ↔ UnitCommitment.IsBinaryVec z ∧ w ⬝ᵥ z ≤ B := Iff.rfl

/-- Optimality predicate for the classical maximization knapsack problem: `z` is feasible and
maximizes `c ⬝ᵥ z` among all feasible vectors. -/
def IsMaxKnapsackOptimal (c w : Fin n → ℝ) (B : ℝ) (z : Fin n → ℝ) : Prop :=
  IsMaxKnapsackFeasible w B z ∧ ∀ u, IsMaxKnapsackFeasible w B u → c ⬝ᵥ u ≤ c ⬝ᵥ z

/-- Definitional equality for `IsMaxKnapsackOptimal`. -/
lemma isMaxKnapsackOptimal_def (c w : Fin n → ℝ) (B : ℝ) (z : Fin n → ℝ) :
    IsMaxKnapsackOptimal c w B z =
      (IsMaxKnapsackFeasible w B z ∧ ∀ u, IsMaxKnapsackFeasible w B u → c ⬝ᵥ u ≤ c ⬝ᵥ z) := rfl

/-- Characterization of `IsMaxKnapsackOptimal`. -/
@[simp, grind =]
lemma isMaxKnapsackOptimal_iff (c w : Fin n → ℝ) (B : ℝ) (z : Fin n → ℝ) :
    IsMaxKnapsackOptimal c w B z ↔
      IsMaxKnapsackFeasible w B z ∧ ∀ u, IsMaxKnapsackFeasible w B u → c ⬝ᵥ u ≤ c ⬝ᵥ z :=
  Iff.rfl

end MinKnapsack

section ComplementBijection

variable {ι : Type*}

/-- Entrywise complement vector `1 - x`. -/
def complementVec (x : ι → ℝ) : ι → ℝ := 1 - x

/-- Definitional equality for `complementVec`. -/
lemma complementVec_def (x : ι → ℝ) : complementVec x = 1 - x := rfl

/-- Coordinate evaluation of `complementVec`. -/
@[simp, grind =]
lemma complementVec_apply (x : ι → ℝ) (i : ι) : complementVec x i = 1 - x i := rfl

/-- Applying `complementVec` twice recovers the original vector. -/
@[simp]
lemma complementVec_complementVec (x : ι → ℝ) : complementVec (complementVec x) = x := by
  ext i
  simp [complementVec]

/-- `complementVec` is an involution. -/
lemma complementVec_involutive : Function.Involutive (complementVec : (ι → ℝ) → (ι → ℝ)) :=
  complementVec_complementVec

/-- `complementVec x` is binary if and only if `x` is binary. -/
lemma isBinaryVec_complementVec_iff (x : ι → ℝ) :
    UnitCommitment.IsBinaryVec (complementVec x) ↔ UnitCommitment.IsBinaryVec x := by
  constructor
  · intro hx
    have h := hx.one_sub
    rwa [← complementVec_def, complementVec_complementVec] at h
  · intro hx
    exact hx.one_sub

/-- `complementVec x` lies in `[0, 1]^ι` if and only if `x` lies in `[0, 1]^ι`. -/
lemma isUnitBoxVec_complementVec_iff (x : ι → ℝ) :
    UnitCommitment.IsUnitBoxVec (complementVec x) ↔ UnitCommitment.IsUnitBoxVec x := by
  simp only [UnitCommitment.isUnitBoxVec_iff, complementVec_apply]
  refine forall_congr' fun i ↦ ?_
  constructor <;> intro ⟨h0, h1⟩ <;> constructor <;> linarith

/-- Explicit involutive equivalence `x ↦ 1 - x` on `ι → ℝ`. -/
def complementEquiv (ι : Type*) : (ι → ℝ) ≃ (ι → ℝ) where
  toFun := complementVec
  invFun := complementVec
  left_inv := complementVec_complementVec
  right_inv := complementVec_complementVec

/-- Application of `complementEquiv`. -/
@[simp, grind =]
lemma complementEquiv_apply (x : ι → ℝ) : complementEquiv ι x = complementVec x := rfl

/-- Symmetry of `complementEquiv` is `complementEquiv` itself. -/
@[simp, grind =]
lemma complementEquiv_symm : (complementEquiv ι).symm = complementEquiv ι := rfl

/-- Linear objective relation under complementation: `c ⬝ᵥ (1 - x) = (∑ i, c i) - c ⬝ᵥ x`. -/
theorem dotProduct_complementVec [Fintype ι] (c x : ι → ℝ) :
    c ⬝ᵥ complementVec x = (∑ i, c i) - c ⬝ᵥ x := by
  simp only [dotProduct, complementVec_apply, mul_sub, mul_one, Finset.sum_sub_distrib]

end ComplementBijection

section ComplementEquivalence

variable {n : ℕ}

/-- Complement feasibility equivalence between classical min-knapsack and max-knapsack. -/
theorem isMaxKnapsackFeasible_complementVec_iff (w : Fin n → ℝ) (q : ℝ) (x : Fin n → ℝ) :
    IsMaxKnapsackFeasible w ((∑ i, w i) - q) (complementVec x) ↔ IsMinKnapsackFeasible w q x := by
  simp only [isMaxKnapsackFeasible_iff, isMinKnapsackFeasible_iff, isBinaryVec_complementVec_iff,
    dotProduct_complementVec]
  constructor <;> rintro ⟨hx, hq⟩ <;> exact ⟨hx, by linarith⟩

/-- Complement optimality equivalence between classical min-knapsack and max-knapsack. -/
theorem isMaxKnapsackOptimal_complementVec_iff (c w : Fin n → ℝ) (q : ℝ) (x : Fin n → ℝ) :
    IsMaxKnapsackOptimal c w ((∑ i, w i) - q) (complementVec x) ↔
      IsMinKnapsackOptimal c w q x := by
  simp only [isMaxKnapsackOptimal_iff, isMinKnapsackOptimal_iff,
    isMaxKnapsackFeasible_complementVec_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hopt y hy
    have hcomp := hopt (complementVec y) ((isMaxKnapsackFeasible_complementVec_iff w q y).mpr hy)
    rw [dotProduct_complementVec, dotProduct_complementVec] at hcomp
    linarith
  · intro hopt u hu
    have hcomp := hopt (complementVec u) ?_
    · rw [dotProduct_complementVec] at hcomp
      rw [dotProduct_complementVec]
      linarith
    · rw [← isMaxKnapsackFeasible_complementVec_iff, complementVec_complementVec]
      exact hu

/-- Every nonempty classical min-knapsack instance attains an optimal binary solution. -/
theorem exists_isMinKnapsackOptimal_of_feasible (c w : Fin n → ℝ) (q : ℝ)
    (hne : ∃ x₀, IsMinKnapsackFeasible w q x₀) :
    ∃ x, IsMinKnapsackOptimal c w q x := by
  classical
  have hfin : {x : Fin n → ℝ | IsMinKnapsackFeasible w q x}.Finite :=
    UnitCommitment.finite_isBinaryVec.subset fun _ hx ↦ hx.1
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨xStar, hxStar, hmin⟩ :=
    Finset.exists_min_image hfin.toFinset (fun x ↦ c ⬝ᵥ x)
      (hfin.toFinset_nonempty.mpr ⟨x₀, hx₀⟩)
  exact ⟨xStar, hfin.mem_toFinset.mp hxStar,
    fun y hy ↦ hmin y (hfin.mem_toFinset.mpr hy)⟩

/-- Every nonempty classical max-knapsack instance attains an optimal binary solution. -/
theorem exists_isMaxKnapsackOptimal_of_feasible (c w : Fin n → ℝ) (B : ℝ)
    (hne : ∃ z₀, IsMaxKnapsackFeasible w B z₀) :
    ∃ z, IsMaxKnapsackOptimal c w B z := by
  classical
  have hfin : {z : Fin n → ℝ | IsMaxKnapsackFeasible w B z}.Finite :=
    UnitCommitment.finite_isBinaryVec.subset fun _ hz ↦ hz.1
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨zStar, hzStar, hmax⟩ :=
    Finset.exists_max_image hfin.toFinset (fun z ↦ c ⬝ᵥ z)
      (hfin.toFinset_nonempty.mpr ⟨z₀, hz₀⟩)
  exact ⟨zStar, hfin.mem_toFinset.mp hzStar,
    fun u hu ↦ hmax u (hfin.mem_toFinset.mpr hu)⟩

end ComplementEquivalence

/-! ### Compactness constraints, Figures 1–2, and binary equivalences -/

section CompactnessConstraints

variable {n : ℕ}

/-- Two indices `i` and `j` are consecutive in `S : Finset (Fin n)` if `i ∈ S`, `j ∈ S`,
`i < j`, and no element of `S` lies strictly between `i` and `j`. -/
def IsConsecutiveIn (S : Finset (Fin n)) (i j : Fin n) : Prop :=
  i ∈ S ∧ j ∈ S ∧ i < j ∧ ∀ k ∈ S, ¬ (i < k ∧ k < j)

/-- Definitional equality for `IsConsecutiveIn`. -/
lemma isConsecutiveIn_def (S : Finset (Fin n)) (i j : Fin n) :
    IsConsecutiveIn S i j = (i ∈ S ∧ j ∈ S ∧ i < j ∧ ∀ k ∈ S, ¬ (i < k ∧ k < j)) := rfl

/-- Characterization of `IsConsecutiveIn`. -/
@[simp, grind =]
lemma isConsecutiveIn_iff (S : Finset (Fin n)) (i j : Fin n) :
    IsConsecutiveIn S i j ↔ i ∈ S ∧ j ∈ S ∧ i < j ∧ ∀ k ∈ S, ¬ (i < k ∧ k < j) := Iff.rfl

/-- Decidability instance for `IsConsecutiveIn`. -/
instance decidableIsConsecutiveIn (S : Finset (Fin n)) (i j : Fin n) :
    Decidable (IsConsecutiveIn S i j) :=
  decidable_of_iff' _ (isConsecutiveIn_iff S i j)

/-- A subset `S : Finset (Fin n)` is `Δ`-compact if every pair of consecutive elements in `S`
has index gap at most `Δ`. -/
def IsCompactSelection (Δ : ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ i j : Fin n, IsConsecutiveIn S i j → j.1 - i.1 ≤ Δ

/-- Definitional equality for `IsCompactSelection`. -/
lemma isCompactSelection_def (Δ : ℕ) (S : Finset (Fin n)) :
    IsCompactSelection Δ S = (∀ i j : Fin n, IsConsecutiveIn S i j → j.1 - i.1 ≤ Δ) := rfl

/-- Characterization of `IsCompactSelection`. -/
@[simp, grind =]
lemma isCompactSelection_iff (Δ : ℕ) (S : Finset (Fin n)) :
    IsCompactSelection Δ S ↔ ∀ i j : Fin n, IsConsecutiveIn S i j → j.1 - i.1 ≤ Δ := Iff.rfl

/-- Decidability instance for `IsCompactSelection`. -/
instance decidableIsCompactSelection (Δ : ℕ) (S : Finset (Fin n)) :
    Decidable (IsCompactSelection Δ S) :=
  decidable_of_iff' _ (isCompactSelection_iff Δ S)

/-- Rounded selection set `{i | 1 / 2 ≤ x i}` matching the threshold rounding rule; for binary
vectors this is the exact support `{i | x i = 1}`. -/
noncomputable def selectedSet (x : Fin n → ℝ) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i ↦ (1 / 2 : ℝ) ≤ x i) (Classical.decPred _) Finset.univ

/-- Definitional equality for `selectedSet`. -/
lemma selectedSet_def (x : Fin n → ℝ) :
    selectedSet x =
      @Finset.filter (Fin n) (fun i ↦ (1 / 2 : ℝ) ≤ x i) (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `selectedSet`. -/
@[simp, grind =]
lemma mem_selectedSet_iff (x : Fin n → ℝ) (i : Fin n) :
    i ∈ selectedSet x ↔ (1 / 2 : ℝ) ≤ x i := by
  simp [selectedSet]

/-- On a binary vector, membership in `selectedSet x` is equivalent to `x i = 1`. -/
lemma mem_selectedSet_iff_eq_one_of_isBinaryVec {x : Fin n → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) (i : Fin n) :
    i ∈ selectedSet x ↔ x i = 1 := by
  rw [mem_selectedSet_iff]
  rcases hx i with h0 | h1
  · simp [h0]
  · norm_num [h1]

/-- On a binary vector, non-membership in `selectedSet x` is equivalent to `x i = 0`. -/
lemma notMem_selectedSet_iff_eq_zero_of_isBinaryVec {x : Fin n → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) (i : Fin n) :
    i ∉ selectedSet x ↔ x i = 0 := by
  rw [mem_selectedSet_iff_eq_one_of_isBinaryVec hx]
  rcases hx i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Pairwise linear compactness inequality: whenever `j.1 - i.1 > Δ`, `x i + x j - 1` is at most
the sum of intermediate entries `x k` for `i < k < j`. -/
def IsLinearPairCompact (Δ : ℕ) (x : Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, i.1 + Δ < j.1 → x i + x j - 1 ≤ ∑ k ∈ Finset.Ioo i j, x k

/-- Definitional equality for `IsLinearPairCompact`. -/
lemma isLinearPairCompact_def (Δ : ℕ) (x : Fin n → ℝ) :
    IsLinearPairCompact Δ x =
      (∀ i j : Fin n, i.1 + Δ < j.1 → x i + x j - 1 ≤ ∑ k ∈ Finset.Ioo i j, x k) := rfl

/-- Characterization of `IsLinearPairCompact`. -/
@[simp, grind =]
lemma isLinearPairCompact_iff (Δ : ℕ) (x : Fin n → ℝ) :
    IsLinearPairCompact Δ x ↔
      ∀ i j : Fin n, i.1 + Δ < j.1 → x i + x j - 1 ≤ ∑ k ∈ Finset.Ioo i j, x k := Iff.rfl

/-- Pairwise quadratic compactness inequality: whenever `j.1 - i.1 > Δ`, `x i * x j` is at most
the sum of intermediate entries `x k` for `i < k < j`. -/
def IsQuadPairCompact (Δ : ℕ) (x : Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, i.1 + Δ < j.1 → x i * x j ≤ ∑ k ∈ Finset.Ioo i j, x k

/-- Definitional equality for `IsQuadPairCompact`. -/
lemma isQuadPairCompact_def (Δ : ℕ) (x : Fin n → ℝ) :
    IsQuadPairCompact Δ x =
      (∀ i j : Fin n, i.1 + Δ < j.1 → x i * x j ≤ ∑ k ∈ Finset.Ioo i j, x k) := rfl

/-- Characterization of `IsQuadPairCompact`. -/
@[simp, grind =]
lemma isQuadPairCompact_iff (Δ : ℕ) (x : Fin n → ℝ) :
    IsQuadPairCompact Δ x ↔
      ∀ i j : Fin n, i.1 + Δ < j.1 → x i * x j ≤ ∑ k ∈ Finset.Ioo i j, x k := Iff.rfl

/-- Integer multiplier `⌊(j - i - 1) / Δ⌋` appearing in the strengthened compactness constraint.
Callers requiring exact division semantics must supply `0 < Δ`. -/
def compactnessCoeff (Δ : ℕ) (i j : Fin n) : ℕ := (j.1 - i.1 - 1) / Δ

/-- Definitional equality for `compactnessCoeff`. -/
lemma compactnessCoeff_def (Δ : ℕ) (i j : Fin n) :
    compactnessCoeff Δ i j = (j.1 - i.1 - 1) / Δ := rfl

/-- Evaluation of `compactnessCoeff`. -/
@[simp, grind =]
lemma compactnessCoeff_apply (Δ : ℕ) (i j : Fin n) :
    compactnessCoeff Δ i j = (j.1 - i.1 - 1) / Δ := rfl

/-- When `0 < Δ` and `i.1 + Δ < j.1`, the compactness multiplier is at least `1`. -/
lemma one_le_compactnessCoeff {Δ : ℕ} (hΔ : 0 < Δ) {i j : Fin n} (hij : i.1 + Δ < j.1) :
    1 ≤ compactnessCoeff Δ i j := by
  rw [compactnessCoeff_apply]
  exact Nat.div_pos (by omega) hΔ

/-- Strengthened linear compactness constraint: for all `i, j` with `j.1 - i.1 > Δ`,
`⌊(j - i - 1) / Δ⌋ * (x i + x j - 1) ≤ ∑_{i < k < j} x k`. -/
def IsLinearCompact (Δ : ℕ) (x : Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, i.1 + Δ < j.1 →
    (compactnessCoeff Δ i j : ℝ) * (x i + x j - 1) ≤ ∑ k ∈ Finset.Ioo i j, x k

/-- Definitional equality for `IsLinearCompact`. -/
lemma isLinearCompact_def (Δ : ℕ) (x : Fin n → ℝ) :
    IsLinearCompact Δ x =
      (∀ i j : Fin n, i.1 + Δ < j.1 →
        (compactnessCoeff Δ i j : ℝ) * (x i + x j - 1) ≤ ∑ k ∈ Finset.Ioo i j, x k) := rfl

/-- Characterization of `IsLinearCompact`. -/
@[simp, grind =]
lemma isLinearCompact_iff (Δ : ℕ) (x : Fin n → ℝ) :
    IsLinearCompact Δ x ↔
      ∀ i j : Fin n, i.1 + Δ < j.1 →
        (compactnessCoeff Δ i j : ℝ) * (x i + x j - 1) ≤ ∑ k ∈ Finset.Ioo i j, x k := Iff.rfl

/-- For values bounded above by `1`, `a + b - 1 ≤ a * b` since `(1 - a) * (1 - b) ≥ 0`. -/
private lemma add_sub_one_le_mul_of_le_one {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) :
    a + b - 1 ≤ a * b := by
  nlinarith

/-- On the unit box `[0, 1]^n`, quadratic pairwise compactness implies linear pairwise
compactness. -/
theorem isLinearPairCompact_of_isQuadPairCompact {Δ : ℕ} {x : Fin n → ℝ}
    (hx : UnitCommitment.IsUnitBoxVec x) (hq : IsQuadPairCompact Δ x) :
    IsLinearPairCompact Δ x := fun i j hij ↦
  (add_sub_one_le_mul_of_le_one (hx i).2 (hx j).2).trans (hq i j hij)

/-- When `0 < Δ` and `x` is entrywise nonnegative, strengthened linear compactness implies
pairwise linear compactness. -/
theorem isLinearPairCompact_of_isLinearCompact {Δ : ℕ} (hΔ : 0 < Δ) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hc : IsLinearCompact Δ x) : IsLinearPairCompact Δ x := by
  intro i j hij
  by_cases hsign : 0 ≤ x i + x j - 1
  · have hcoeff : (1 : ℝ) ≤ compactnessCoeff Δ i j := by
      exact_mod_cast one_le_compactnessCoeff hΔ hij
    have hmul : x i + x j - 1 ≤ (compactnessCoeff Δ i j : ℝ) * (x i + x j - 1) := by
      nlinarith
    exact hmul.trans (hc i j hij)
  · have hsum : 0 ≤ ∑ k ∈ Finset.Ioo i j, x k := Finset.sum_nonneg fun k _ ↦ hx k
    linarith

/-- Binary equivalence between consecutive-gap compactness on `selectedSet x` and pairwise linear
compactness. -/
theorem isCompactSelection_selectedSet_iff_isLinearPairCompact {Δ : ℕ} {x : Fin n → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) :
    IsCompactSelection Δ (selectedSet x) ↔ IsLinearPairCompact Δ x := by
  constructor
  · intro hcomp i j hij
    rcases hx i with hi0 | hi1
    · have hle : x i + x j - 1 ≤ 0 := by linarith [hx.le_one j]
      have hsum : 0 ≤ ∑ k ∈ Finset.Ioo i j, x k :=
        Finset.sum_nonneg fun k _ ↦ hx.nonneg k
      exact hle.trans hsum
    · rcases hx j with hj0 | hj1
      · have hle : x i + x j - 1 ≤ 0 := by linarith [hx.le_one i]
        have hsum : 0 ≤ ∑ k ∈ Finset.Ioo i j, x k :=
          Finset.sum_nonneg fun k _ ↦ hx.nonneg k
        exact hle.trans hsum
      · have hiS : i ∈ selectedSet x := (mem_selectedSet_iff_eq_one_of_isBinaryVec hx i).mpr hi1
        have hjS : j ∈ selectedSet x := (mem_selectedSet_iff_eq_one_of_isBinaryVec hx j).mpr hj1
        have hilt : i < j := Fin.lt_def.mpr (by omega)
        have hmid : ∃ k ∈ Finset.Ioo i j, x k = 1 := by
          by_contra hnone
          push Not at hnone
          have hconsec : IsConsecutiveIn (selectedSet x) i j := by
            refine ⟨hiS, hjS, hilt, fun k hkS hk ↦ ?_⟩
            have hk1 : x k = 1 := (mem_selectedSet_iff_eq_one_of_isBinaryVec hx k).mp hkS
            exact hnone k (Finset.mem_Ioo.mpr hk) hk1
          have hgap := hcomp i j hconsec
          omega
        obtain ⟨k₀, hk₀, hk₀1⟩ := hmid
        have hsingle : x k₀ ≤ ∑ k ∈ Finset.Ioo i j, x k :=
          Finset.single_le_sum (fun k _ ↦ hx.nonneg k) hk₀
        linarith
  · intro hlin i j hconsec
    rcases hconsec with ⟨hiS, hjS, hilt, hnone⟩
    have hi1 : x i = 1 := (mem_selectedSet_iff_eq_one_of_isBinaryVec hx i).mp hiS
    have hj1 : x j = 1 := (mem_selectedSet_iff_eq_one_of_isBinaryVec hx j).mp hjS
    by_contra hbig
    have hij : i.1 + Δ < j.1 := by
      have hilt' : i.1 < j.1 := Fin.lt_def.mp hilt
      omega
    have hsum_zero : ∑ k ∈ Finset.Ioo i j, x k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkS : k ∉ selectedSet x := fun hmem ↦ hnone k hmem (Finset.mem_Ioo.mp hk)
      exact (notMem_selectedSet_iff_eq_zero_of_isBinaryVec hx k).mp hkS
    have hIneq := hlin i j hij
    linarith

/-- On binary vectors, pairwise linear compactness and pairwise quadratic compactness are
equivalent. -/
theorem isLinearPairCompact_iff_isQuadPairCompact {Δ : ℕ} {x : Fin n → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) :
    IsLinearPairCompact Δ x ↔ IsQuadPairCompact Δ x := by
  constructor
  · intro hlin i j hij
    rcases hx i with hi0 | hi1
    · rw [hi0, zero_mul]
      exact Finset.sum_nonneg fun k _ ↦ hx.nonneg k
    · rcases hx j with hj0 | hj1
      · rw [hj0, mul_zero]
        exact Finset.sum_nonneg fun k _ ↦ hx.nonneg k
      · have h := hlin i j hij
        rw [hi1, hj1] at h ⊢
        linarith
  · exact isLinearPairCompact_of_isQuadPairCompact hx.isUnitBoxVec

private lemma nat_sub_le_card_filter_Ioo_succ_mul {Δ : ℕ} (S : Finset (Fin n))
    (hS : IsCompactSelection Δ S) :
    ∀ c : ℕ, ∀ i j : Fin n, i ∈ S → j ∈ S → i < j →
      ((Finset.Ioo i j).filter (· ∈ S)).card = c → j.1 - i.1 ≤ (c + 1) * Δ := by
  intro c
  induction c with
  | zero =>
    intro i j hi hj hij hcard
    have hempty : (Finset.Ioo i j).filter (· ∈ S) = ∅ := Finset.card_eq_zero.mp hcard
    have hconsec : IsConsecutiveIn S i j := by
      refine ⟨hi, hj, hij, fun k hkS hk ↦ ?_⟩
      have hmem : k ∈ (Finset.Ioo i j).filter (· ∈ S) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr hk, hkS⟩
      rw [hempty] at hmem
      simp at hmem
    simpa using hS i j hconsec
  | succ c ih =>
    intro i j hi hj hij hcard
    set T := (Finset.Ioo i j).filter (· ∈ S)
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    let k₀ := T.min' hTne
    have hk₀_mem : k₀ ∈ T := Finset.min'_mem T hTne
    have hk₀_Ioo : i < k₀ ∧ k₀ < j := Finset.mem_Ioo.mp (Finset.mem_filter.mp hk₀_mem).1
    have hk₀_S : k₀ ∈ S := (Finset.mem_filter.mp hk₀_mem).2
    have hconsec_left : IsConsecutiveIn S i k₀ := by
      refine ⟨hi, hk₀_S, hk₀_Ioo.1, fun k hkS hk ↦ ?_⟩
      have hk_T : k ∈ T := Finset.mem_filter.mpr
        ⟨Finset.mem_Ioo.mpr ⟨hk.1, hk.2.trans hk₀_Ioo.2⟩, hkS⟩
      have hle : k₀ ≤ k := Finset.min'_le T k hk_T
      exact not_lt_of_ge hle hk.2
    have hleft : k₀.1 - i.1 ≤ Δ := hS i k₀ hconsec_left
    have hT' : (Finset.Ioo k₀ j).filter (· ∈ S) = T.erase k₀ := by
      ext k
      simp only [T, Finset.mem_erase, Finset.mem_filter, Finset.mem_Ioo]
      constructor
      · rintro ⟨⟨hk0, hkj⟩, hkS⟩
        exact ⟨ne_of_gt hk0, ⟨hk₀_Ioo.1.trans hk0, hkj⟩, hkS⟩
      · rintro ⟨hne, ⟨hik, hkj⟩, hkS⟩
        have hk_T : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hik, hkj⟩, hkS⟩
        have hle : k₀ ≤ k := Finset.min'_le T k hk_T
        exact ⟨⟨lt_of_le_of_ne hle hne.symm, hkj⟩, hkS⟩
    have hcard' : ((Finset.Ioo k₀ j).filter (· ∈ S)).card = c := by
      rw [hT', Finset.card_erase_of_mem hk₀_mem, hcard]
      simp
    have hright : j.1 - k₀.1 ≤ (c + 1) * Δ := ih k₀ j hk₀_S hj hk₀_Ioo.2 hcard'
    have h1 : i.1 < k₀.1 := Fin.lt_def.mp hk₀_Ioo.1
    have h2 : k₀.1 < j.1 := Fin.lt_def.mp hk₀_Ioo.2
    calc
      j.1 - i.1 = (k₀.1 - i.1) + (j.1 - k₀.1) := by omega
      _ ≤ Δ + (c + 1) * Δ := Nat.add_le_add hleft hright
      _ = (c + 1 + 1) * Δ := by ring

/-- When `0 < Δ`, a binary vector satisfies the strengthened linear compactness constraint if and
only if its support `selectedSet x` has consecutive gaps at most `Δ`. -/
theorem isCompactSelection_selectedSet_iff_isLinearCompact {Δ : ℕ} (hΔ : 0 < Δ)
    {x : Fin n → ℝ} (hx : UnitCommitment.IsBinaryVec x) :
    IsCompactSelection Δ (selectedSet x) ↔ IsLinearCompact Δ x := by
  constructor
  · intro hcomp i j hij
    rcases hx i with hi0 | hi1
    · have hle : x i + x j - 1 ≤ 0 := by linarith [hx.le_one j]
      have hmul : (compactnessCoeff Δ i j : ℝ) * (x i + x j - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hle
      exact hmul.trans (Finset.sum_nonneg fun k _ ↦ hx.nonneg k)
    · rcases hx j with hj0 | hj1
      · have hle : x i + x j - 1 ≤ 0 := by linarith [hx.le_one i]
        have hmul : (compactnessCoeff Δ i j : ℝ) * (x i + x j - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hle
        exact hmul.trans (Finset.sum_nonneg fun k _ ↦ hx.nonneg k)
      · have hiS : i ∈ selectedSet x := (mem_selectedSet_iff_eq_one_of_isBinaryVec hx i).mpr hi1
        have hjS : j ∈ selectedSet x := (mem_selectedSet_iff_eq_one_of_isBinaryVec hx j).mpr hj1
        have hilt : i < j := Fin.lt_def.mpr (by omega)
        have hgap : j.1 - i.1 ≤ ((Finset.Ioo i j).filter (· ∈ selectedSet x)).card.succ * Δ :=
          nat_sub_le_card_filter_Ioo_succ_mul (selectedSet x) hcomp _ i j hiS hjS hilt rfl
        have hlt_mul : j.1 - i.1 - 1 <
            ((Finset.Ioo i j).filter (· ∈ selectedSet x)).card.succ * Δ := by
          have : i.1 < j.1 := Fin.lt_def.mp hilt
          omega
        have hdiv : compactnessCoeff Δ i j ≤ ((Finset.Ioo i j).filter (· ∈ selectedSet x)).card :=
          Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hΔ).mpr hlt_mul)
        have hsum_eq : ∑ k ∈ Finset.Ioo i j, x k =
            (((Finset.Ioo i j).filter (· ∈ selectedSet x)).card : ℝ) := by
          classical
          rw [Finset.card_filter]
          push_cast
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hkS : k ∈ selectedSet x
          · simp [hkS, (mem_selectedSet_iff_eq_one_of_isBinaryVec hx k).mp hkS]
          · simp [hkS, (notMem_selectedSet_iff_eq_zero_of_isBinaryVec hx k).mp hkS]
        rw [hi1, hj1, hsum_eq]
        have hdivR : (compactnessCoeff Δ i j : ℝ) ≤
            (((Finset.Ioo i j).filter (· ∈ selectedSet x)).card : ℝ) := by
          exact_mod_cast hdiv
        linarith
  · intro hlin
    rw [isCompactSelection_selectedSet_iff_isLinearPairCompact hx]
    exact isLinearPairCompact_of_isLinearCompact hΔ hx.nonneg hlin

/-- When `0 < Δ`, strengthened linear compactness and pairwise quadratic compactness are
equivalent on binary vectors. -/
theorem isLinearCompact_iff_isQuadPairCompact {Δ : ℕ} (hΔ : 0 < Δ) {x : Fin n → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) :
    IsLinearCompact Δ x ↔ IsQuadPairCompact Δ x := by
  rw [← isCompactSelection_selectedSet_iff_isLinearCompact hΔ hx,
    isCompactSelection_selectedSet_iff_isLinearPairCompact hx,
    isLinearPairCompact_iff_isQuadPairCompact hx]

/-! #### TikZ Figure 1 and Figure 2 selection witnesses (`n = 7`, `Δ = 2`) -/

/-- Figure 1 non-compact selection `{1, 4, 5, 7}` (0-indexed `{0, 3, 4, 6} : Finset (Fin 7)`):
items `0` and `3` are consecutive with distance `3 > 2`. -/
theorem not_isCompactSelection_fig1 :
    ¬ IsCompactSelection 2 ({0, 3, 4, 6} : Finset (Fin 7)) := by
  intro h
  have hconsec : IsConsecutiveIn ({0, 3, 4, 6} : Finset (Fin 7)) 0 3 := by
    refine ⟨by simp, by simp, by decide, fun k hk ⟨hk0, hk3⟩ ↦ ?_⟩
    fin_cases k <;> simp at hk hk0 hk3
  have hgap := h 0 3 hconsec
  norm_num at hgap

/-- Figure 2 compact selection `{1, 2, 4, 5, 7}` (0-indexed `{0, 1, 3, 4, 6} : Finset (Fin 7)`):
all consecutive gaps equal `1`, `2`, `1`, `2`, each at most `Δ = 2`. -/
theorem isCompactSelection_fig2 :
    IsCompactSelection 2 ({0, 1, 3, 4, 6} : Finset (Fin 7)) := by
  decide

end CompactnessConstraints

/-! ### `(mKPC)` and `(mKPC)_LP` formulations -/

section MKPCFormulations

variable {n : ℕ}

/-- Feasibility predicate for the min-knapsack problem with compactness constraints `(mKPC)`. -/
def IsMKPCFeasible (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (x : Fin n → ℝ) : Prop :=
  UnitCommitment.IsBinaryVec x ∧ q ≤ w ⬝ᵥ x ∧ IsLinearCompact Δ x

/-- Definitional equality for `IsMKPCFeasible`. -/
lemma isMKPCFeasible_def (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (x : Fin n → ℝ) :
    IsMKPCFeasible w q Δ x =
      (UnitCommitment.IsBinaryVec x ∧ q ≤ w ⬝ᵥ x ∧ IsLinearCompact Δ x) := rfl

/-- Characterization of `IsMKPCFeasible`. -/
@[simp, grind =]
lemma isMKPCFeasible_iff (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (x : Fin n → ℝ) :
    IsMKPCFeasible w q Δ x ↔
      UnitCommitment.IsBinaryVec x ∧ q ≤ w ⬝ᵥ x ∧ IsLinearCompact Δ x := Iff.rfl

/-- Optimality predicate for `(mKPC)`. -/
def IsMKPCOptimal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (x : Fin n → ℝ) : Prop :=
  IsMKPCFeasible w q Δ x ∧ ∀ y, IsMKPCFeasible w q Δ y → c ⬝ᵥ x ≤ c ⬝ᵥ y

/-- Definitional equality for `IsMKPCOptimal`. -/
lemma isMKPCOptimal_def (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (x : Fin n → ℝ) :
    IsMKPCOptimal c w q Δ x =
      (IsMKPCFeasible w q Δ x ∧ ∀ y, IsMKPCFeasible w q Δ y → c ⬝ᵥ x ≤ c ⬝ᵥ y) := rfl

/-- Characterization of `IsMKPCOptimal`. -/
@[simp, grind =]
lemma isMKPCOptimal_iff (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (x : Fin n → ℝ) :
    IsMKPCOptimal c w q Δ x ↔
      IsMKPCFeasible w q Δ x ∧ ∀ y, IsMKPCFeasible w q Δ y → c ⬝ᵥ x ≤ c ⬝ᵥ y := Iff.rfl

/-- Feasible set of `(mKPC)`. -/
def mkpcFeasibleSet (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) : Set (Fin n → ℝ) :=
  {x | IsMKPCFeasible w q Δ x}

/-- Membership characterization for `mkpcFeasibleSet`. -/
@[simp, grind =]
lemma mem_mkpcFeasibleSet_iff (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (x : Fin n → ℝ) :
    x ∈ mkpcFeasibleSet w q Δ ↔ IsMKPCFeasible w q Δ x := Iff.rfl

/-- Optimal objective value of `(mKPC)` via `sInf`. -/
noncomputable def mkpcOptVal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) : ℝ :=
  sInf ((fun x ↦ c ⬝ᵥ x) '' mkpcFeasibleSet w q Δ)

/-- Definitional equality for `mkpcOptVal`. -/
lemma mkpcOptVal_def (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    mkpcOptVal c w q Δ = sInf ((fun x ↦ c ⬝ᵥ x) '' mkpcFeasibleSet w q Δ) := rfl

/-- Feasibility predicate for the linear programming relaxation `(mKPC)_LP`. -/
def IsMKPCLPRelaxFeasible (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (x : Fin n → ℝ) : Prop :=
  UnitCommitment.IsUnitBoxVec x ∧ q ≤ w ⬝ᵥ x ∧ IsLinearCompact Δ x

/-- Definitional equality for `IsMKPCLPRelaxFeasible`. -/
lemma isMKPCLPRelaxFeasible_def (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (x : Fin n → ℝ) :
    IsMKPCLPRelaxFeasible w q Δ x =
      (UnitCommitment.IsUnitBoxVec x ∧ q ≤ w ⬝ᵥ x ∧ IsLinearCompact Δ x) := rfl

/-- Characterization of `IsMKPCLPRelaxFeasible`. -/
@[simp, grind =]
lemma isMKPCLPRelaxFeasible_iff (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (x : Fin n → ℝ) :
    IsMKPCLPRelaxFeasible w q Δ x ↔
      UnitCommitment.IsUnitBoxVec x ∧ q ≤ w ⬝ᵥ x ∧ IsLinearCompact Δ x := Iff.rfl

/-- Optimality predicate for `(mKPC)_LP`. -/
def IsMKPCLPRelaxOptimal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (x : Fin n → ℝ) : Prop :=
  IsMKPCLPRelaxFeasible w q Δ x ∧ ∀ y, IsMKPCLPRelaxFeasible w q Δ y → c ⬝ᵥ x ≤ c ⬝ᵥ y

/-- Definitional equality for `IsMKPCLPRelaxOptimal`. -/
lemma isMKPCLPRelaxOptimal_def (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (x : Fin n → ℝ) :
    IsMKPCLPRelaxOptimal c w q Δ x =
      (IsMKPCLPRelaxFeasible w q Δ x ∧ ∀ y, IsMKPCLPRelaxFeasible w q Δ y → c ⬝ᵥ x ≤ c ⬝ᵥ y) :=
  rfl

/-- Characterization of `IsMKPCLPRelaxOptimal`. -/
@[simp, grind =]
lemma isMKPCLPRelaxOptimal_iff (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (x : Fin n → ℝ) :
    IsMKPCLPRelaxOptimal c w q Δ x ↔
      IsMKPCLPRelaxFeasible w q Δ x ∧ ∀ y, IsMKPCLPRelaxFeasible w q Δ y → c ⬝ᵥ x ≤ c ⬝ᵥ y :=
  Iff.rfl

/-- Feasible set of `(mKPC)_LP`. -/
def mkpcLPFeasibleSet (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) : Set (Fin n → ℝ) :=
  {x | IsMKPCLPRelaxFeasible w q Δ x}

/-- Membership characterization for `mkpcLPFeasibleSet`. -/
@[simp, grind =]
lemma mem_mkpcLPFeasibleSet_iff (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (x : Fin n → ℝ) :
    x ∈ mkpcLPFeasibleSet w q Δ ↔ IsMKPCLPRelaxFeasible w q Δ x := Iff.rfl

/-- Optimal objective value of `(mKPC)_LP` via `sInf`. -/
noncomputable def mkpcLPOptVal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) : ℝ :=
  sInf ((fun x ↦ c ⬝ᵥ x) '' mkpcLPFeasibleSet w q Δ)

/-- Definitional equality for `mkpcLPOptVal`. -/
lemma mkpcLPOptVal_def (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    mkpcLPOptVal c w q Δ = sInf ((fun x ↦ c ⬝ᵥ x) '' mkpcLPFeasibleSet w q Δ) := rfl

/-- Every feasible point of `(mKPC)` is feasible for `(mKPC)_LP`. -/
theorem IsMKPCFeasible.isMKPCLPRelaxFeasible {w : Fin n → ℝ} {q : ℝ} {Δ : ℕ} {x : Fin n → ℝ}
    (hx : IsMKPCFeasible w q Δ x) : IsMKPCLPRelaxFeasible w q Δ x :=
  ⟨hx.1.isUnitBoxVec, hx.2.1, hx.2.2⟩

/-- The `(mKPC)` feasible set is a subset of the `(mKPC)_LP` feasible set. -/
theorem mkpcFeasibleSet_subset_mkpcLPFeasibleSet (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    mkpcFeasibleSet w q Δ ⊆ mkpcLPFeasibleSet w q Δ :=
  fun _ hx ↦ hx.isMKPCLPRelaxFeasible

/-- The `(mKPC)` feasible set is finite. -/
theorem finite_mkpcFeasibleSet (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    (mkpcFeasibleSet w q Δ).Finite :=
  UnitCommitment.finite_isBinaryVec.subset fun _ hx ↦ hx.1

private lemma continuous_dotProduct_left (c : Fin n → ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ c ⬝ᵥ x) := by
  simp only [dotProduct]
  fun_prop

/-- The `(mKPC)_LP` feasible set is compact in `Fin n → ℝ`. -/
theorem isCompact_mkpcLPFeasibleSet (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    IsCompact (mkpcLPFeasibleSet w q Δ) := by
  have hbox : IsCompact {x : Fin n → ℝ | UnitCommitment.IsUnitBoxVec x} := by
    have hEq : {x : Fin n → ℝ | UnitCommitment.IsUnitBoxVec x} =
        Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1 := by
      ext x
      simp only [Set.mem_ofPred_eq, UnitCommitment.isUnitBoxVec_iff, Set.mem_pi, Set.mem_univ,
        Set.mem_Icc, forall_true_left]
    rw [hEq]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hknap : IsClosed {x : Fin n → ℝ | q ≤ w ⬝ᵥ x} :=
    isClosed_Ici.preimage (continuous_dotProduct_left w)
  have hcomp : IsClosed {x : Fin n → ℝ | IsLinearCompact Δ x} := by
    have hEq : {x : Fin n → ℝ | IsLinearCompact Δ x} =
        ⋂ (i : Fin n) (j : Fin n) (_ : i.1 + Δ < j.1),
          {x : Fin n → ℝ | (compactnessCoeff Δ i j : ℝ) * (x i + x j - 1) ≤
            ∑ k ∈ Finset.Ioo i j, x k} := by
      ext x
      simp [IsLinearCompact]
    rw [hEq]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
    refine isClosed_le ?_ ?_ <;> fun_prop
  have hset : mkpcLPFeasibleSet w q Δ =
      ({x : Fin n → ℝ | UnitCommitment.IsUnitBoxVec x} ∩ {x : Fin n → ℝ | q ≤ w ⬝ᵥ x}) ∩
        {x : Fin n → ℝ | IsLinearCompact Δ x} := by
    ext x
    simp [mkpcLPFeasibleSet, and_assoc]
  rw [hset]
  exact (hbox.inter_right hknap).inter_right hcomp

/-- The `(mKPC)_LP` feasible set is convex. -/
theorem convex_mkpcLPFeasibleSet (w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    Convex ℝ (mkpcLPFeasibleSet w q Δ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨UnitCommitment.convex_isUnitBoxVec hx.1 hy.1 ha hb hab, ?_, ?_⟩
  · have hdot : w ⬝ᵥ (a • x + b • y) = a * (w ⬝ᵥ x) + b * (w ⬝ᵥ y) := by
      simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_ <;>
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    calc
      q = a * q + b * q := by rw [← add_mul, hab, one_mul]
      _ ≤ a * (w ⬝ᵥ x) + b * (w ⬝ᵥ y) :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.1 hb)
      _ = w ⬝ᵥ (a • x + b • y) := hdot.symm
  · intro i j hij
    have hix := hx.2.2 i j hij
    have hiy := hy.2.2 i j hij
    have hlhs : (compactnessCoeff Δ i j : ℝ) * ((a • x + b • y) i + (a • x + b • y) j - 1) =
        a * ((compactnessCoeff Δ i j : ℝ) * (x i + x j - 1)) +
          b * ((compactnessCoeff Δ i j : ℝ) * (y i + y j - 1)) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc
        (compactnessCoeff Δ i j : ℝ) * ((a * x i + b * y i) + (a * x j + b * y j) - 1) =
            (compactnessCoeff Δ i j : ℝ) *
              ((a * x i + b * y i) + (a * x j + b * y j) - (a + b)) := by rw [hab]
        _ = a * ((compactnessCoeff Δ i j : ℝ) * (x i + x j - 1)) +
              b * ((compactnessCoeff Δ i j : ℝ) * (y i + y j - 1)) := by ring
    have hrhs : ∑ k ∈ Finset.Ioo i j, (a • x + b • y) k =
        a * ∑ k ∈ Finset.Ioo i j, x k + b * ∑ k ∈ Finset.Ioo i j, y k := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
    calc
      (compactnessCoeff Δ i j : ℝ) * ((a • x + b • y) i + (a • x + b • y) j - 1)
          = a * ((compactnessCoeff Δ i j : ℝ) * (x i + x j - 1)) +
              b * ((compactnessCoeff Δ i j : ℝ) * (y i + y j - 1)) := hlhs
      _ ≤ a * ∑ k ∈ Finset.Ioo i j, x k + b * ∑ k ∈ Finset.Ioo i j, y k :=
          add_le_add (mul_le_mul_of_nonneg_left hix ha) (mul_le_mul_of_nonneg_left hiy hb)
      _ = ∑ k ∈ Finset.Ioo i j, (a • x + b • y) k := hrhs.symm

/-- Objective values on the `(mKPC)_LP` feasible set are bounded below. -/
theorem bddBelow_mkpcLPFeasibleSet_image (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    BddBelow ((fun x ↦ c ⬝ᵥ x) '' mkpcLPFeasibleSet w q Δ) := by
  refine ⟨∑ i : Fin n, -|c i|, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : -|c i| ≤ c i * x i := by
    rcases le_total 0 (c i) with hc | hc
    · rw [abs_of_nonneg hc]
      nlinarith [(hx.1 i).1, (hx.1 i).2]
    · rw [abs_of_nonpos hc]
      nlinarith [(hx.1 i).1, (hx.1 i).2]
  exact h1

/-- Objective values on the `(mKPC)` feasible set are bounded below. -/
theorem bddBelow_mkpcFeasibleSet_image (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) :
    BddBelow ((fun x ↦ c ⬝ᵥ x) '' mkpcFeasibleSet w q Δ) :=
  (bddBelow_mkpcLPFeasibleSet_image c w q Δ).mono
    (Set.image_mono (mkpcFeasibleSet_subset_mkpcLPFeasibleSet w q Δ))

/-- Every nonempty `(mKPC)` instance attains an optimal binary solution. -/
theorem exists_isMKPCOptimal_of_feasible (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (hne : ∃ x₀, IsMKPCFeasible w q Δ x₀) :
    ∃ x, IsMKPCOptimal c w q Δ x := by
  classical
  have hfin := finite_mkpcFeasibleSet w q Δ
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨xStar, hxStar, hmin⟩ :=
    Finset.exists_min_image hfin.toFinset (fun x ↦ c ⬝ᵥ x)
      (hfin.toFinset_nonempty.mpr ⟨x₀, hx₀⟩)
  exact ⟨xStar, hfin.mem_toFinset.mp hxStar,
    fun y hy ↦ hmin y (hfin.mem_toFinset.mpr hy)⟩

/-- Every nonempty `(mKPC)_LP` instance attains an optimal continuous solution. -/
theorem exists_isMKPCLPRelaxOptimal_of_feasible (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (hne : ∃ x₀, IsMKPCLPRelaxFeasible w q Δ x₀) :
    ∃ x, IsMKPCLPRelaxOptimal c w q Δ x := by
  obtain ⟨xStar, hxStar, hmin⟩ := (isCompact_mkpcLPFeasibleSet w q Δ).exists_isMinOn hne
    (continuous_dotProduct_left c).continuousOn
  exact ⟨xStar, hxStar, fun y hy ↦ hmin hy⟩

/-- An optimal `(mKPC)` solution achieves `mkpcOptVal`. -/
theorem IsMKPCOptimal.eq_mkpcOptVal {c w : Fin n → ℝ} {q : ℝ} {Δ : ℕ} {x : Fin n → ℝ}
    (hx : IsMKPCOptimal c w q Δ x) : c ⬝ᵥ x = mkpcOptVal c w q Δ := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨c ⬝ᵥ x, x, hx.1, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hx.2 y hy
  · exact csInf_le (bddBelow_mkpcFeasibleSet_image c w q Δ) ⟨x, hx.1, rfl⟩

/-- An optimal `(mKPC)_LP` solution achieves `mkpcLPOptVal`. -/
theorem IsMKPCLPRelaxOptimal.eq_mkpcLPOptVal {c w : Fin n → ℝ} {q : ℝ} {Δ : ℕ} {x : Fin n → ℝ}
    (hx : IsMKPCLPRelaxOptimal c w q Δ x) : c ⬝ᵥ x = mkpcLPOptVal c w q Δ := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨c ⬝ᵥ x, x, hx.1, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hx.2 y hy
  · exact csInf_le (bddBelow_mkpcLPFeasibleSet_image c w q Δ) ⟨x, hx.1, rfl⟩

/-- Under feasibility of `(mKPC)`, the LP relaxation optimum is a lower bound on the `(mKPC)`
optimum. -/
theorem mkpcLPOptVal_le_mkpcOptVal (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (hne : ∃ x₀, IsMKPCFeasible w q Δ x₀) :
    mkpcLPOptVal c w q Δ ≤ mkpcOptVal c w q Δ := by
  obtain ⟨x₀, hx₀⟩ := hne
  exact csInf_le_csInf (bddBelow_mkpcLPFeasibleSet_image c w q Δ) ⟨c ⬝ᵥ x₀, x₀, hx₀, rfl⟩
    (Set.image_mono (mkpcFeasibleSet_subset_mkpcLPFeasibleSet w q Δ))

/-- Concrete `Fin 4` integrality-gap witness for `Δ = 2`: `mkpcLPOptVal < mkpcOptVal` with
`c = 1`, `w = ![2, 0, 0, 2]`, `q = 3`. -/
theorem mkpcLPOptVal_lt_mkpcOptVal_witness :
    mkpcLPOptVal (1 : Fin 4 → ℝ) ![2, 0, 0, 2] 3 2 <
      mkpcOptVal (1 : Fin 4 → ℝ) ![2, 0, 0, 2] 3 2 := by
  let xLP : Fin 4 → ℝ := ![1, 1 / 2, 0, 1 / 2]
  have hxLP_feas : IsMKPCLPRelaxFeasible ![2, 0, 0, 2] 3 2 xLP := by
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · fin_cases i <;> simp [xLP] <;> norm_num
    · simp [xLP, dotProduct, Fin.sum_univ_four]
      norm_num
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      dsimp
      have hIoo : Finset.Ioo (0 : Fin 4) 3 = {1, 2} := by decide
      rw [hIoo]
      simp [xLP]
  have hxLP_val : mkpcLPOptVal (1 : Fin 4 → ℝ) ![2, 0, 0, 2] 3 2 ≤ 2 := by
    have hle : mkpcLPOptVal (1 : Fin 4 → ℝ) ![2, 0, 0, 2] 3 2 ≤ (1 : Fin 4 → ℝ) ⬝ᵥ xLP :=
      csInf_le (bddBelow_mkpcLPFeasibleSet_image _ _ _ _) ⟨xLP, hxLP_feas, rfl⟩
    have hdot : (1 : Fin 4 → ℝ) ⬝ᵥ xLP = 2 := by
      simp [xLP, dotProduct, Fin.sum_univ_four]
      norm_num
    linarith
  let xMIP : Fin 4 → ℝ := ![1, 1, 0, 1]
  have hxMIP_feas : IsMKPCFeasible ![2, 0, 0, 2] 3 2 xMIP := by
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · fin_cases i <;> simp [xMIP]
    · simp [xMIP, dotProduct, Fin.sum_univ_four]
      norm_num
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      dsimp
      have hIoo : Finset.Ioo (0 : Fin 4) 3 = {1, 2} := by decide
      rw [hIoo]
      simp [xMIP]
  have hxMIP_ge : (3 : ℝ) ≤ mkpcOptVal (1 : Fin 4 → ℝ) ![2, 0, 0, 2] 3 2 := by
    refine le_csInf ⟨(1 : Fin 4 → ℝ) ⬝ᵥ xMIP, xMIP, hxMIP_feas, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    have hy01 : ∀ i, y i = 0 ∨ y i = 1 := hy.1
    have hw : 3 ≤ ![2, 0, 0, 2] ⬝ᵥ y := hy.2.1
    simp only [dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hw
    have hy0 : y 0 = 1 := by
      rcases hy01 0 with h0 | h1
      · rcases hy01 3 with h30 | h31 <;> linarith
      · exact h1
    have hy3 : y 3 = 1 := by
      rcases hy01 3 with h30 | h31
      · rcases hy01 0 with h0 | h1 <;> linarith
      · exact h31
    have hcomp := hy.2.2 0 3 (by decide)
    have hIoo : Finset.Ioo (0 : Fin 4) 3 = {1, 2} := by decide
    rw [compactnessCoeff_apply, hIoo] at hcomp
    simp only [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), hy0, hy3] at hcomp
    norm_num at hcomp
    simp only [one_dotProduct, Fin.sum_univ_four, hy0, hy3]
    linarith
  linarith

end MKPCFormulations

/-! ### Solution quality indicators (`imp`, `comp`, `frac`) -/

section ImprecisionIndicator

variable {n : ℕ}

/-- Imprecision indicator `imp(x) = (c ⬝ᵥ x) / (c ⬝ᵥ 1)`. Callers requiring exact normalization
must ensure `0 < c ⬝ᵥ 1`. -/
noncomputable def imprecisionIndicator (c x : Fin n → ℝ) : ℝ :=
  (c ⬝ᵥ x) / (c ⬝ᵥ 1)

/-- Definitional equality for `imprecisionIndicator`. -/
lemma imprecisionIndicator_def (c x : Fin n → ℝ) :
    imprecisionIndicator c x = (c ⬝ᵥ x) / (c ⬝ᵥ 1) := rfl

/-- Under nonnegative costs and nonnegative vector entries, `imprecisionIndicator c x ≥ 0`. -/
theorem imprecisionIndicator_nonneg {c x : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ imprecisionIndicator c x := by
  rw [imprecisionIndicator_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hx i))
    (Finset.sum_nonneg fun i _ ↦ by simpa using hc i)

/-- Under nonnegative costs with positive sum and unit-box entries, `imprecisionIndicator c x ≤ 1`.
-/
theorem imprecisionIndicator_le_one {c x : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hc_pos : 0 < c ⬝ᵥ 1) (hx : UnitCommitment.IsUnitBoxVec x) :
    imprecisionIndicator c x ≤ 1 := by
  rw [imprecisionIndicator_def, div_le_one hc_pos]
  exact Finset.sum_le_sum fun i _ ↦ by simpa using mul_le_of_le_one_right (hc i) (hx i).2

/-- Under nonnegative costs with positive sum, the imprecision indicator of any vector in
`[0, 1]^n` lies in `[0, 1]`. -/
theorem imprecisionIndicator_mem_Icc {c x : Fin n → ℝ} (hc_nonneg : ∀ i, 0 ≤ c i)
    (hc_pos : 0 < c ⬝ᵥ 1) (hx : UnitCommitment.IsUnitBoxVec x) :
    0 ≤ imprecisionIndicator c x ∧ imprecisionIndicator c x ≤ 1 :=
  ⟨imprecisionIndicator_nonneg hc_nonneg fun i ↦ (hx i).1,
    imprecisionIndicator_le_one hc_nonneg hc_pos hx⟩

/-- The imprecision indicator of the zero vector is `0`. -/
@[simp]
theorem imprecisionIndicator_zero (c : Fin n → ℝ) : imprecisionIndicator c 0 = 0 := by
  simp [imprecisionIndicator_def]

/-- When `c ⬝ᵥ 1 ≠ 0`, the imprecision indicator of the all-ones vector is `1`. -/
theorem imprecisionIndicator_one {c : Fin n → ℝ} (hc : c ⬝ᵥ 1 ≠ 0) :
    imprecisionIndicator c 1 = 1 :=
  div_self hc

end ImprecisionIndicator

section CompactnessIndicator

variable {n : ℕ}

/-- The finite set of consecutive pairs `(i, j)` in `S : Finset (Fin n)`. -/
def consecutivePairs (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (S ×ˢ S).filter (fun p ↦ IsConsecutiveIn S p.1 p.2)

/-- Definitional equality for `consecutivePairs`. -/
lemma consecutivePairs_def (S : Finset (Fin n)) :
    consecutivePairs S = (S ×ˢ S).filter (fun p ↦ IsConsecutiveIn S p.1 p.2) := rfl

/-- Membership characterization for `consecutivePairs`. -/
@[simp, grind =]
lemma mem_consecutivePairs_iff (S : Finset (Fin n)) (p : Fin n × Fin n) :
    p ∈ consecutivePairs S ↔ IsConsecutiveIn S p.1 p.2 := by
  simp only [consecutivePairs, Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1, h.2.1⟩, h⟩⟩

/-- `consecutivePairs S` is nonempty if and only if `S` has at least two elements. -/
theorem nonempty_consecutivePairs_iff (S : Finset (Fin n)) :
    (consecutivePairs S).Nonempty ↔ 2 ≤ S.card := by
  constructor
  · rintro ⟨⟨i, j⟩, hij⟩
    rw [mem_consecutivePairs_iff] at hij
    have hsub : {i, j} ⊆ S :=
      Finset.insert_subset_iff.mpr ⟨hij.1, Finset.singleton_subset_iff.mpr hij.2.1⟩
    calc
      2 = ({i, j} : Finset (Fin n)).card := (Finset.card_pair (ne_of_lt hij.2.2.1)).symm
      _ ≤ S.card := Finset.card_le_card hsub
  · intro hcard
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    let i := S.min' hS
    have hi : i ∈ S := Finset.min'_mem S hS
    have hS' : (S.erase i).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hi]
      omega
    let j := (S.erase i).min' hS'
    have hj' : j ∈ S.erase i := Finset.min'_mem (S.erase i) hS'
    have hj : j ∈ S := (Finset.mem_erase.mp hj').2
    have hne : j ≠ i := (Finset.mem_erase.mp hj').1
    have hij_lt : i < j := lt_of_le_of_ne (Finset.min'_le S j hj) hne.symm
    refine ⟨(i, j), (mem_consecutivePairs_iff S (i, j)).mpr ?_⟩
    refine ⟨hi, hj, hij_lt, fun k hkS ⟨hik, hkj⟩ ↦ ?_⟩
    have hk' : k ∈ S.erase i := Finset.mem_erase.mpr ⟨ne_of_gt hik, hkS⟩
    exact not_lt_of_ge (Finset.min'_le (S.erase i) k hk') hkj

/-- Maximum number of unselected indices strictly between two consecutive elements of `S`,
returning `0` when `S.card ≤ 1`. -/
def maxConsecutiveGap (S : Finset (Fin n)) : ℕ :=
  (consecutivePairs S).sup (fun p ↦ p.2.1 - p.1.1 - 1)

/-- Definitional equality for `maxConsecutiveGap`. -/
lemma maxConsecutiveGap_def (S : Finset (Fin n)) :
    maxConsecutiveGap S = (consecutivePairs S).sup (fun p ↦ p.2.1 - p.1.1 - 1) := rfl

/-- Every consecutive pair `(i, j)` in `S` has gap `j.1 - i.1 - 1 ≤ maxConsecutiveGap S`. -/
theorem le_maxConsecutiveGap_of_isConsecutiveIn {S : Finset (Fin n)} {i j : Fin n}
    (hij : IsConsecutiveIn S i j) : j.1 - i.1 - 1 ≤ maxConsecutiveGap S :=
  Finset.le_sup (f := fun p : Fin n × Fin n ↦ p.2.1 - p.1.1 - 1)
    ((mem_consecutivePairs_iff S (i, j)).mpr hij)

/-- When `consecutivePairs S` is nonempty (equivalently `2 ≤ S.card`), `maxConsecutiveGap S` is
attained by an actual consecutive pair in `S`. -/
theorem exists_isConsecutiveIn_eq_maxConsecutiveGap {S : Finset (Fin n)}
    (hne : (consecutivePairs S).Nonempty) :
    ∃ i j : Fin n, IsConsecutiveIn S i j ∧ maxConsecutiveGap S = j.1 - i.1 - 1 := by
  obtain ⟨⟨i, j⟩, hij, heq⟩ :=
    Finset.exists_mem_eq_sup (consecutivePairs S) hne (fun p ↦ p.2.1 - p.1.1 - 1)
  exact ⟨i, j, (mem_consecutivePairs_iff S (i, j)).mp hij, heq⟩

/-- When `S` has at most one element, `maxConsecutiveGap S = 0`. -/
theorem maxConsecutiveGap_eq_zero_of_card_le_one {S : Finset (Fin n)} (hS : S.card ≤ 1) :
    maxConsecutiveGap S = 0 := by
  have hempty : consecutivePairs S = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hne : (consecutivePairs S).Nonempty := ⟨p, hp⟩
    rw [nonempty_consecutivePairs_iff] at hne
    omega
  simp [maxConsecutiveGap, hempty]

/-- When `0 < n`, `maxConsecutiveGap S < n`. -/
theorem maxConsecutiveGap_lt_of_pos (hn : 0 < n) (S : Finset (Fin n)) :
    maxConsecutiveGap S < n := by
  by_cases hne : (consecutivePairs S).Nonempty
  · obtain ⟨i, j, hij, heq⟩ := exists_isConsecutiveIn_eq_maxConsecutiveGap hne
    rw [heq]
    have hilt : i.1 < j.1 := Fin.lt_def.mp hij.2.2.1
    have hj : j.1 < n := j.isLt
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [maxConsecutiveGap, hne, hn]

/-- When `0 < Δ`, `S` is `Δ`-compact if and only if `maxConsecutiveGap S ≤ Δ - 1`. -/
theorem isCompactSelection_iff_maxConsecutiveGap_le {Δ : ℕ} (hΔ : 0 < Δ) (S : Finset (Fin n)) :
    IsCompactSelection Δ S ↔ maxConsecutiveGap S ≤ Δ - 1 := by
  constructor
  · intro hcomp
    refine Finset.sup_le fun p hp ↦ ?_
    have hconsec : IsConsecutiveIn S p.1 p.2 := (mem_consecutivePairs_iff S p).mp hp
    have hgap := hcomp p.1 p.2 hconsec
    omega
  · intro hle i j hconsec
    have h1 : j.1 - i.1 - 1 ≤ maxConsecutiveGap S := le_maxConsecutiveGap_of_isConsecutiveIn hconsec
    have hlt : i.1 < j.1 := Fin.lt_def.mp hconsec.2.2.1
    omega

/-- Compactness indicator `comp(S) = maxConsecutiveGap S / n`. -/
noncomputable def compactnessIndicator (S : Finset (Fin n)) : ℝ :=
  (maxConsecutiveGap S : ℝ) / (n : ℝ)

/-- Definitional equality for `compactnessIndicator`. -/
lemma compactnessIndicator_def (S : Finset (Fin n)) :
    compactnessIndicator S = (maxConsecutiveGap S : ℝ) / (n : ℝ) := rfl

/-- For every selection `S : Finset (Fin n)`, `compactnessIndicator S` lies in `[0, 1]`. -/
theorem compactnessIndicator_mem_Icc (S : Finset (Fin n)) :
    0 ≤ compactnessIndicator S ∧ compactnessIndicator S ≤ 1 := by
  rw [compactnessIndicator_def]
  constructor
  · positivity
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hlt : (maxConsecutiveGap S : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (maxConsecutiveGap_lt_of_pos hn S).le
      exact (div_le_one (by exact_mod_cast hn)).mpr hlt

/-- If `0 < Δ` and `IsCompactSelection Δ S`, then `compactnessIndicator S ≤ (Δ - 1 : ℕ) / n`. -/
theorem compactnessIndicator_le_of_isCompactSelection {Δ : ℕ} (hΔ : 0 < Δ)
    {S : Finset (Fin n)} (hS : IsCompactSelection Δ S) :
    compactnessIndicator S ≤ ((Δ - 1 : ℕ) : ℝ) / (n : ℝ) := by
  rw [compactnessIndicator_def]
  have hle : maxConsecutiveGap S ≤ Δ - 1 := (isCompactSelection_iff_maxConsecutiveGap_le hΔ S).mp hS
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg n)

end CompactnessIndicator

section FractionalityIndicator

variable {n : ℕ}

/-- Coordinatewise floor-rounding map `i ↦ ⌊x i + 1 / 2⌋`. -/
noncomputable def roundedFloorVec (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (⌊x i + 1 / 2⌋ : ℝ)

/-- Definitional equality for `roundedFloorVec`. -/
lemma roundedFloorVec_def (x : Fin n → ℝ) :
    roundedFloorVec x = fun i ↦ (⌊x i + 1 / 2⌋ : ℝ) := rfl

/-- Coordinate evaluation of `roundedFloorVec`. -/
@[simp, grind =]
lemma roundedFloorVec_apply (x : Fin n → ℝ) (i : Fin n) :
    roundedFloorVec x i = (⌊x i + 1 / 2⌋ : ℝ) := rfl

/-- Every coordinate `t` satisfies `|t - ⌊t + 1 / 2⌋| ≤ 1 / 2` and `(t - ⌊t + 1 / 2⌋)^2 ≤ 1 / 4`.
-/
private lemma sq_sub_floor_add_half_le (t : ℝ) :
    (t - (⌊t + 1 / 2⌋ : ℝ)) ^ 2 ≤ (1 / 4 : ℝ) := by
  have hlo : (⌊t + 1 / 2⌋ : ℝ) ≤ t + 1 / 2 := Int.floor_le (t + 1 / 2)
  have hhi : t + 1 / 2 < (⌊t + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (t + 1 / 2)
  have habs : |t - (⌊t + 1 / 2⌋ : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith [sq_abs (t - (⌊t + 1 / 2⌋ : ℝ))]

/-- On `[0, 1]`, `⌊t + 1 / 2⌋` equals `1` if `1 / 2 ≤ t` and `0` otherwise. -/
lemma floor_add_half_eq_ite_of_mem_Icc {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ⌊t + 1 / 2⌋ = if (1 / 2 : ℝ) ≤ t then 1 else 0 := by
  split_ifs with ht
  · exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  · exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

/-- For `x ∈ [0, 1]^n`, `roundedFloorVec x` is a binary vector. -/
theorem isBinaryVec_roundedFloorVec {x : Fin n → ℝ} (hx : UnitCommitment.IsUnitBoxVec x) :
    UnitCommitment.IsBinaryVec (roundedFloorVec x) := by
  intro i
  rw [roundedFloorVec_apply, floor_add_half_eq_ite_of_mem_Icc (hx i).1 (hx i).2]
  split_ifs <;> simp

/-- For `x ∈ [0, 1]^n`, `roundedFloorVec x i = 1` if and only if `i ∈ selectedSet x`. -/
theorem roundedFloorVec_eq_one_iff_mem_selectedSet {x : Fin n → ℝ}
    (hx : UnitCommitment.IsUnitBoxVec x) (i : Fin n) :
    roundedFloorVec x i = 1 ↔ i ∈ selectedSet x := by
  rw [roundedFloorVec_apply, floor_add_half_eq_ite_of_mem_Icc (hx i).1 (hx i).2,
    mem_selectedSet_iff]
  split_ifs with ht
  · simp only [Int.cast_one, true_iff]
    exact ht
  · simp only [Int.cast_zero, zero_ne_one, false_iff]
    exact ht

/-- On `[0, 1]^n`, `roundedFloorVec x` minimizes Euclidean distance to `x` among all binary
vectors `b ∈ {0, 1}^n`. -/
theorem sum_sq_sub_roundedFloorVec_le_of_isBinaryVec {x b : Fin n → ℝ}
    (hx : UnitCommitment.IsUnitBoxVec x) (hb : UnitCommitment.IsBinaryVec b) :
    ∑ i : Fin n, (x i - roundedFloorVec x i) ^ 2 ≤ ∑ i : Fin n, (x i - b i) ^ 2 := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [roundedFloorVec_apply, floor_add_half_eq_ite_of_mem_Icc (hx i).1 (hx i).2]
  rcases hb i with hbi | hbi <;> split_ifs with ht <;> simp only [hbi, Int.cast_one,
    Int.cast_zero, sub_zero] <;> nlinarith

/-- Fractionality indicator `frac(x) = (2 / √n) * √(∑ i, (x i - ⌊x i + 1 / 2⌋)^2)`. -/
noncomputable def fractionalityIndicator (x : Fin n → ℝ) : ℝ :=
  (2 / Real.sqrt (n : ℝ)) * Real.sqrt (∑ i : Fin n, (x i - (⌊x i + 1 / 2⌋ : ℝ)) ^ 2)

/-- Definitional equality for `fractionalityIndicator`. -/
lemma fractionalityIndicator_def (x : Fin n → ℝ) :
    fractionalityIndicator x =
      (2 / Real.sqrt (n : ℝ)) * Real.sqrt (∑ i : Fin n, (x i - (⌊x i + 1 / 2⌋ : ℝ)) ^ 2) := rfl

/-- Expression of `fractionalityIndicator x` in terms of the `EuclideanSpace ℝ (Fin n)` norm. -/
theorem fractionalityIndicator_eq_norm (x : Fin n → ℝ) :
    fractionalityIndicator x =
      (2 / Real.sqrt (n : ℝ)) * ‖WithLp.toLp 2 (x - roundedFloorVec x)‖ := by
  rw [fractionalityIndicator_def, EuclideanSpace.norm_eq]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs, roundedFloorVec_apply]

/-- For every vector `x : Fin n → ℝ`, `0 ≤ fractionalityIndicator x`. -/
theorem fractionalityIndicator_nonneg (x : Fin n → ℝ) :
    0 ≤ fractionalityIndicator x := by
  rw [fractionalityIndicator_def]
  positivity

/-- For every vector `x : Fin n → ℝ`, `fractionalityIndicator x ≤ 1`. -/
theorem fractionalityIndicator_le_one (x : Fin n → ℝ) :
    fractionalityIndicator x ≤ 1 := by
  rw [fractionalityIndicator_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hsum : ∑ i : Fin n, (x i - (⌊x i + 1 / 2⌋ : ℝ)) ^ 2 ≤ (n : ℝ) / 4 := by
      calc
        ∑ i : Fin n, (x i - (⌊x i + 1 / 2⌋ : ℝ)) ^ 2 ≤ ∑ _i : Fin n, (1 / 4 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ sq_sub_floor_add_half_le (x i)
        _ = (n : ℝ) / 4 := by simp [div_eq_mul_inv]
    have hsqrt : Real.sqrt (∑ i : Fin n, (x i - (⌊x i + 1 / 2⌋ : ℝ)) ^ 2) ≤
        Real.sqrt (n : ℝ) / 2 := by
      calc
        Real.sqrt (∑ i : Fin n, (x i - (⌊x i + 1 / 2⌋ : ℝ)) ^ 2) ≤ Real.sqrt ((n : ℝ) / 4) :=
          Real.sqrt_le_sqrt hsum
        _ = Real.sqrt (n : ℝ) / 2 := by
          rw [Real.sqrt_div (Nat.cast_nonneg n), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    calc
      (2 / Real.sqrt (n : ℝ)) * Real.sqrt (∑ i : Fin n, (x i - (⌊x i + 1 / 2⌋ : ℝ)) ^ 2) ≤
          (2 / Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = 1 := by
        field_simp [hsqrt_pos.ne']

/-- For every vector `x : Fin n → ℝ`, `fractionalityIndicator x ∈ [0, 1]`. -/
theorem fractionalityIndicator_mem_Icc (x : Fin n → ℝ) :
    0 ≤ fractionalityIndicator x ∧ fractionalityIndicator x ≤ 1 :=
  ⟨fractionalityIndicator_nonneg x, fractionalityIndicator_le_one x⟩

/-- On `[0, 1]^n`, `fractionalityIndicator x = 0` if and only if `x` is a binary vector. -/
theorem fractionalityIndicator_eq_zero_iff {x : Fin n → ℝ} (hx : UnitCommitment.IsUnitBoxVec x) :
    fractionalityIndicator x = 0 ↔ UnitCommitment.IsBinaryVec x := by
  constructor
  · intro hfrac
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · intro i; exact Fin.elim0 i
    · rw [fractionalityIndicator_def] at hfrac
      have hcoef : (2 / Real.sqrt (n : ℝ)) ≠ 0 := by
        have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
        positivity
      have hsqrt_zero : Real.sqrt (∑ i : Fin n, (x i - (⌊x i + 1 / 2⌋ : ℝ)) ^ 2) = 0 :=
        (mul_eq_zero.mp hfrac).resolve_left hcoef
      have hsum_zero : ∑ i : Fin n, (x i - (⌊x i + 1 / 2⌋ : ℝ)) ^ 2 = 0 :=
        (Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)).mp hsqrt_zero
      have hcoord := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hsum_zero
      have hbin := isBinaryVec_roundedFloorVec hx
      intro i
      have hsq : (x i - (⌊x i + 1 / 2⌋ : ℝ)) ^ 2 = 0 := hcoord i (Finset.mem_univ i)
      have heq : x i = roundedFloorVec x i := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      rw [heq]
      exact hbin i
  · intro hxbin
    rw [fractionalityIndicator_def]
    have hsum_zero : ∑ i : Fin n, (x i - (⌊x i + 1 / 2⌋ : ℝ)) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases hxbin i with h0 | h1
      · norm_num [h0]
      · norm_num [h1]
    rw [hsum_zero]
    simp

/-- On `[0, 1]^n` with `0 < n`, `fractionalityIndicator x = 1` if and only if `x = (1 / 2) • 1`. -/
theorem fractionalityIndicator_eq_one_iff (hn : 0 < n) {x : Fin n → ℝ}
    (hx : UnitCommitment.IsUnitBoxVec x) :
    fractionalityIndicator x = 1 ↔ x = fun _ ↦ (1 / 2 : ℝ) := by
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  constructor
  · intro hfrac
    rw [fractionalityIndicator_def] at hfrac
    have hsqrt_eq : Real.sqrt (∑ i : Fin n, (x i - (⌊x i + 1 / 2⌋ : ℝ)) ^ 2) =
        Real.sqrt (n : ℝ) / 2 := by
      field_simp [hsqrt_pos.ne'] at hfrac ⊢
      linarith
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, (x i - (⌊x i + 1 / 2⌋ : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hsum_eq : ∑ i : Fin n, (x i - (⌊x i + 1 / 2⌋ : ℝ)) ^ 2 = (n : ℝ) / 4 := by
      have hsq := congrArg (· ^ 2) hsqrt_eq
      rw [Real.sq_sqrt hsum_nonneg, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
      linarith
    have hdiff_zero : ∑ i : Fin n, ((1 / 4 : ℝ) - (x i - (⌊x i + 1 / 2⌋ : ℝ)) ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum_eq]
      ring
    have hterm_zero : ∀ i : Fin n, (1 / 4 : ℝ) - (x i - (⌊x i + 1 / 2⌋ : ℝ)) ^ 2 = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        sub_nonneg.mpr (sq_sub_floor_add_half_le (x i))).mp hdiff_zero
      intro i
      exact h i (Finset.mem_univ i)
    ext i
    have hsq_quarter : (x i - (⌊x i + 1 / 2⌋ : ℝ)) ^ 2 = 1 / 4 := by
      linarith [hterm_zero i]
    have hlt_half : x i - (⌊x i + 1 / 2⌋ : ℝ) < 1 / 2 := by
      linarith [Int.lt_floor_add_one (x i + 1 / 2)]
    have hdiff_neg_half : x i - (⌊x i + 1 / 2⌋ : ℝ) = -(1 / 2) := by
      have hfac : ((x i - (⌊x i + 1 / 2⌋ : ℝ)) - 1 / 2) *
          ((x i - (⌊x i + 1 / 2⌋ : ℝ)) + 1 / 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hm | hp
      · linarith
      · linarith
    have hfloor_ge : (1 / 2 : ℝ) ≤ (⌊x i + 1 / 2⌋ : ℝ) := by linarith [(hx i).1]
    have hfloor_le : (⌊x i + 1 / 2⌋ : ℝ) ≤ 3 / 2 := by linarith [(hx i).2]
    have hfloor_int : ⌊x i + 1 / 2⌋ = 1 := by
      have hge1 : (1 : ℤ) ≤ ⌊x i + 1 / 2⌋ := by
        by_contra hlt1
        push Not at hlt1
        have hle0 : (⌊x i + 1 / 2⌋ : ℝ) ≤ 0 := by exact_mod_cast Int.le_sub_one_of_lt hlt1
        linarith
      have hle1 : ⌊x i + 1 / 2⌋ ≤ 1 := by
        by_contra hgt1
        push Not at hgt1
        have hge2 : (2 : ℝ) ≤ (⌊x i + 1 / 2⌋ : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt1
        linarith
      omega
    rw [hfloor_int] at hdiff_neg_half
    linarith
  · rintro rfl
    rw [fractionalityIndicator_def]
    have hsum : ∑ _i : Fin n, ((1 / 2 : ℝ) - (⌊(1 / 2 : ℝ) + 1 / 2⌋ : ℝ)) ^ 2 = (n : ℝ) / 4 := by
      have h1 : (⌊(1 / 2 : ℝ) + 1 / 2⌋ : ℝ) = 1 := by norm_num
      simp only [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
    rw [hsum, Real.sqrt_div (Nat.cast_nonneg n), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    field_simp [hsqrt_pos.ne']

end FractionalityIndicator

end Papers.arxiv_2504_17543
