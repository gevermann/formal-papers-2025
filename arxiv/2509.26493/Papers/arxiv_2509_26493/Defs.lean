module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaël Dillies, Matthew Johnson, Aleksandra
   Kowalska, "A Generalisation of Sperner's Theorem Using Weighted Chains", arXiv:2509.26493,
   https://arxiv.org/abs/2509.26493. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Chain.SymmetricChain
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.Binomial

import Mathlib.Tactic.Ring

/-!
# Core Definitions for Bounded-Width Antichains and Weighted Chains in Cubes

This module defines the combinatorial carriers, bounded-width antichain predicates, step
relations, ordered chains, basic and symmetric chains, layer and type classifications, and
recursive weight and binomial functions for the formalization of `arXiv:2509.26493` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_26493.coordSum`, `Papers.arxiv_2509_26493.strictDiffCoords`,
  `Papers.arxiv_2509_26493.strictDiffCount`, `Papers.arxiv_2509_26493.IsBoundedWidthAntichain`,
  `Papers.arxiv_2509_26493.IsCuboidBoundedWidthAntichain`,
  `Papers.arxiv_2509_26493.IsCuboidBoundedL1Antichain`.
- `Papers.arxiv_2509_26493.cubeLayer`, `Papers.arxiv_2509_26493.modSumLayer`,
  `Papers.arxiv_2509_26493.optimalTernarySet`, `Papers.arxiv_2509_26493.boolOptimalFloor`,
  `Papers.arxiv_2509_26493.boolOptimalCeil`.
- `Papers.arxiv_2509_26493.CubeStepAt`, `Papers.arxiv_2509_26493.CubeStep`,
  `Papers.arxiv_2509_26493.IsCubeChain`, `Papers.arxiv_2509_26493.IsSymmetricCubeChain`.
- `Papers.arxiv_2509_26493.IsBoolLowerLayer`, `Papers.arxiv_2509_26493.IsBoolUpperLayer`,
  `Papers.arxiv_2509_26493.IsBoolMiddleLayer`, `Papers.arxiv_2509_26493.IsBoolOuterLayer`,
  `Papers.arxiv_2509_26493.IsBoolInnerLayer`, `Papers.arxiv_2509_26493.IsInBoolChainFamily`,
  `Papers.arxiv_2509_26493.boolOrbitCovers`, `Papers.arxiv_2509_26493.boolLayerWeightW`,
  `Papers.arxiv_2509_26493.boolAuxU`.
- `Papers.arxiv_2509_26493.ternaryCount`, `Papers.arxiv_2509_26493.ternaryType`,
  `Papers.arxiv_2509_26493.ternaryTypeSet`, `Papers.arxiv_2509_26493.trinomial`,
  `Papers.arxiv_2509_26493.IsBasicTernaryChain`, `Papers.arxiv_2509_26493.chainStepCoords`,
  `Papers.arxiv_2509_26493.chainWidth`, `Papers.arxiv_2509_26493.IsInTernaryChainFamily`,
  `Papers.arxiv_2509_26493.ChainStartsAt`, `Papers.arxiv_2509_26493.IsTernaryLowerLayer`,
  `Papers.arxiv_2509_26493.IsTernaryUpperLayer`, `Papers.arxiv_2509_26493.IsTernaryOuterLayer`,
  `Papers.arxiv_2509_26493.IsTernaryInnerLayer`, `Papers.arxiv_2509_26493.ternaryOrbitCovers`.
- `Papers.arxiv_2509_26493.ternaryTypeWeightW`, `Papers.arxiv_2509_26493.ternaryAuxU`,
  `Papers.arxiv_2509_26493.figurateSumS`, `Papers.arxiv_2509_26493.figurateSumR`,
  `Papers.arxiv_2509_26493.figurateSumSPrime`, `Papers.arxiv_2509_26493.figurateSumRPrime`,
  `Papers.arxiv_2509_26493.ternaryF`.

## Source correspondence

Source file: `main.tex` (`arXiv:2509.26493`):

- `\label{the_main_problem}` (lines 82–85) and `\label{the_main_theorem}` (lines 109–116):
  `coordSum`, `strictDiffCount`, `IsBoundedWidthAntichain`, `optimalTernarySet`.
- `\label{another_problem}` (lines 141–144): `IsCuboidBoundedL1Antichain`.
- `\label{section_d1}` (lines 189–362) and `\label{b_definition}` (lines 194–200):
  `boolOptimalFloor`, `boolOptimalCeil`, `IsBoolLowerLayer`, `IsBoolUpperLayer`,
  `IsBoolMiddleLayer`, `IsBoolOuterLayer`, `IsBoolInnerLayer`, `IsInBoolChainFamily`,
  `boolLayerWeightW`, `boolAuxU`.
- `\label{section_d2_overview}` (lines 363–538), `\label{basic_definition}` (lines 403–415),
  and `\label{definition_outer_d2}` (lines 499–512): `ternaryType`, `trinomial`, `CubeStepAt`,
  `IsBasicTernaryChain`, `chainWidth`, `IsSymmetricCubeChain`, `IsInTernaryChainFamily`,
  `IsTernaryOuterLayer`, `IsTernaryInnerLayer`, `ChainStartsAt`, `ternaryTypeWeightW`.
- `\label{section_d2_outer}` (lines 539–729), `\label{x_definition}` (lines 734–741), and
  `\label{fknbc_def}` (lines 823–830): `figurateSumS`, `figurateSumR`, `figurateSumSPrime`,
  `figurateSumRPrime`, `ternaryAuxU`, `ternaryF`.

## Formalization notes

See `Papers/arxiv_2509_26493/README.md` (`## Formalization Notes`) for documented repairs to the
shifted figurate index in `figurateSumS`/`figurateSumR`, non-negative lower binomial indices in
`ternaryF`, and canonical orbit indexing in `boolLayerWeightW`.
-/

public section

namespace Papers.arxiv_2509_26493

open scoped Finset

/-! ### Cube coordinates, strict-difference counts, and bounded-width antichains -/

/-- Sum of coordinates $|x| = \sum_{i} x_i$ of a point in $\{0, 1, \dots, d\}^n$. -/
def coordSum {d n : ℕ} (x : Fin n → Fin (d + 1)) : ℕ :=
  ∑ i : Fin n, (x i).val

theorem coordSum_def {d n : ℕ} :
    coordSum (d := d) (n := n) = fun x ↦ ∑ i : Fin n, (x i).val := by rfl

@[simp]
theorem coordSum_apply {d n : ℕ} (x : Fin n → Fin (d + 1)) :
    coordSum x = ∑ i : Fin n, (x i).val := by rfl

theorem coordSum_eq_chainProdRank {d n : ℕ} (x : Fin n → Fin (d + 1)) :
    coordSum x = Order.chainProdRank (fun _ : Fin n ↦ d) x := by rfl

/-- Set of coordinates on which $x_i < y_i$ strictly holds. -/
def strictDiffCoords {d n : ℕ} (x y : Fin n → Fin (d + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ x i < y i

theorem strictDiffCoords_def {d n : ℕ} :
    strictDiffCoords (d := d) (n := n) =
      fun x y ↦ Finset.univ.filter fun i ↦ x i < y i := by rfl

@[simp]
theorem mem_strictDiffCoords {d n : ℕ} {x y : Fin n → Fin (d + 1)} {i : Fin n} :
    i ∈ strictDiffCoords x y ↔ x i < y i := by
  simp [strictDiffCoords]

/-- Number of coordinates on which $x_i < y_i$ strictly holds. -/
def strictDiffCount {d n : ℕ} (x y : Fin n → Fin (d + 1)) : ℕ :=
  #(strictDiffCoords x y)

theorem strictDiffCount_def {d n : ℕ} :
    strictDiffCount (d := d) (n := n) = fun x y ↦ #(strictDiffCoords x y) := by rfl

@[simp]
theorem strictDiffCount_apply {d n : ℕ} (x y : Fin n → Fin (d + 1)) :
    strictDiffCount x y = #(Finset.univ.filter fun i ↦ x i < y i) := by rfl

/-- A subset $A \subseteq \{0, 1, \dots, d\}^n$ is a bounded-width antichain of parameter $k$
if there are no two distinct elements $x, y \in A$ with $x \le y$ coordinatewise and $x_i < y_i$
on at most $k$ coordinates. -/
def IsBoundedWidthAntichain (d n k : ℕ) (A : Finset (Fin n → Fin (d + 1))) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x ≤ y → k < strictDiffCount x y

theorem isBoundedWidthAntichain_def (d n k : ℕ) (A : Finset (Fin n → Fin (d + 1))) :
    IsBoundedWidthAntichain d n k A =
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → x ≤ y → k < strictDiffCount x y) := by rfl

@[simp]
theorem isBoundedWidthAntichain_iff {d n k : ℕ} {A : Finset (Fin n → Fin (d + 1))} :
    IsBoundedWidthAntichain d n k A ↔
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x ≤ y → k < strictDiffCount x y := by rfl

theorem isBoundedWidthAntichain_iff_not_exists {d n k : ℕ}
    {A : Finset (Fin n → Fin (d + 1))} :
    IsBoundedWidthAntichain d n k A ↔
      ¬ ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x ≤ y ∧ strictDiffCount x y ≤ k := by
  simp [IsBoundedWidthAntichain, not_le]

/-- Bounded-width antichain condition on a general finite cuboid $\prod_{i} \{0, \dots, d_i\}$. -/
def IsCuboidBoundedWidthAntichain {ι : Type*} [Fintype ι] (d : ι → ℕ) (k : ℕ)
    (A : Finset ((i : ι) → Fin (d i + 1))) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x ≤ y → k < #(Finset.univ.filter fun i ↦ x i < y i)

theorem isCuboidBoundedWidthAntichain_def {ι : Type*} [Fintype ι] (d : ι → ℕ) (k : ℕ)
    (A : Finset ((i : ι) → Fin (d i + 1))) :
    IsCuboidBoundedWidthAntichain d k A =
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → x ≤ y → k < #(Finset.univ.filter fun i ↦ x i < y i)) := by rfl

@[simp]
theorem isCuboidBoundedWidthAntichain_iff {ι : Type*} [Fintype ι] {d : ι → ℕ} {k : ℕ}
    {A : Finset ((i : ι) → Fin (d i + 1))} :
    IsCuboidBoundedWidthAntichain d k A ↔
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x ≤ y → k < #(Finset.univ.filter fun i ↦ x i < y i) := by rfl

/-- Bounded-$\ell_1$-difference antichain condition on a general finite cuboid
$\prod_{i} \{0, \dots, d_i\}$: distinct comparable points have $\sum_i |x_i - y_i| > k$. -/
def IsCuboidBoundedL1Antichain {ι : Type*} [Fintype ι] (d : ι → ℕ) (k : ℕ)
    (A : Finset ((i : ι) → Fin (d i + 1))) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x ≤ y →
    (k : ℤ) < ∑ i : ι, |((x i).val : ℤ) - ((y i).val : ℤ)|

theorem isCuboidBoundedL1Antichain_def {ι : Type*} [Fintype ι] (d : ι → ℕ) (k : ℕ)
    (A : Finset ((i : ι) → Fin (d i + 1))) :
    IsCuboidBoundedL1Antichain d k A =
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → x ≤ y →
        (k : ℤ) < ∑ i : ι, |((x i).val : ℤ) - ((y i).val : ℤ)|) := by rfl

@[simp]
theorem isCuboidBoundedL1Antichain_iff {ι : Type*} [Fintype ι] {d : ι → ℕ} {k : ℕ}
    {A : Finset ((i : ι) → Fin (d i + 1))} :
    IsCuboidBoundedL1Antichain d k A ↔
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x ≤ y →
        (k : ℤ) < ∑ i : ι, |((x i).val : ℤ) - ((y i).val : ℤ)| := by rfl

/-! ### Cube layers and modular extremal sets -/

/-- Layer $L_m = \{x \in \{0, \dots, d\}^n : |x| = m\}$ of elements with coordinate sum $m$. -/
def cubeLayer (d n m : ℕ) : Finset (Fin n → Fin (d + 1)) :=
  Finset.univ.filter fun x ↦ coordSum x = m

theorem cubeLayer_def (d n m : ℕ) :
    cubeLayer d n m = Finset.univ.filter fun x ↦ coordSum x = m := by rfl

@[simp]
theorem mem_cubeLayer {d n m : ℕ} {x : Fin n → Fin (d + 1)} :
    x ∈ cubeLayer d n m ↔ coordSum x = m := by
  simp [cubeLayer]

/-- Subset $\{x \in \{0, \dots, d\}^n : |x| \equiv r \pmod{q}\}$ of elements whose coordinate
sum is congruent to $r$ modulo $q$. -/
def modSumLayer (d n q r : ℕ) : Finset (Fin n → Fin (d + 1)) :=
  Finset.univ.filter fun x ↦ coordSum x % q = r % q

theorem modSumLayer_def (d n q r : ℕ) :
    modSumLayer d n q r = Finset.univ.filter fun x ↦ coordSum x % q = r % q := by rfl

@[simp]
theorem mem_modSumLayer {d n q r : ℕ} {x : Fin n → Fin (d + 1)} :
    x ∈ modSumLayer d n q r ↔ coordSum x % q = r % q := by
  simp [modSumLayer]

/-- Extremal subset $\{x \in \{0, 1, 2\}^n : |x| \equiv n \pmod{2k + 1}\}$ of the ternary cube. -/
def optimalTernarySet (n k : ℕ) : Finset (Fin n → Fin 3) :=
  modSumLayer 2 n (2 * k + 1) n

theorem optimalTernarySet_def (n k : ℕ) :
    optimalTernarySet n k = modSumLayer 2 n (2 * k + 1) n := by rfl

@[simp]
theorem mem_optimalTernarySet {n k : ℕ} {x : Fin n → Fin 3} :
    x ∈ optimalTernarySet n k ↔ coordSum x % (2 * k + 1) = n % (2 * k + 1) := by
  simp [optimalTernarySet]

/-- Lower-middle modular extremal subset
$\{x \in \{0, 1\}^n : |x| \equiv \lfloor n / 2 \rfloor \pmod{k + 1}\}$ of the Boolean cube. -/
def boolOptimalFloor (n k : ℕ) : Finset (Fin n → Fin 2) :=
  modSumLayer 1 n (k + 1) (n / 2)

theorem boolOptimalFloor_def (n k : ℕ) :
    boolOptimalFloor n k = modSumLayer 1 n (k + 1) (n / 2) := by rfl

@[simp]
theorem mem_boolOptimalFloor {n k : ℕ} {x : Fin n → Fin 2} :
    x ∈ boolOptimalFloor n k ↔ coordSum x % (k + 1) = (n / 2) % (k + 1) := by
  simp [boolOptimalFloor]

/-- Upper-middle modular extremal subset
$\{x \in \{0, 1\}^n : |x| \equiv \lceil n / 2 \rceil \pmod{k + 1}\}$ of the Boolean cube. -/
def boolOptimalCeil (n k : ℕ) : Finset (Fin n → Fin 2) :=
  modSumLayer 1 n (k + 1) ((n + 1) / 2)

theorem boolOptimalCeil_def (n k : ℕ) :
    boolOptimalCeil n k = modSumLayer 1 n (k + 1) ((n + 1) / 2) := by rfl

@[simp]
theorem mem_boolOptimalCeil {n k : ℕ} {x : Fin n → Fin 2} :
    x ∈ boolOptimalCeil n k ↔ coordSum x % (k + 1) = ((n + 1) / 2) % (k + 1) := by
  simp [boolOptimalCeil]

/-! ### Step relations, ordered chains, and symmetric chains -/

/-- Coordinate step relation $x \prec_j y$ on $\{0, \dots, d\}^n$: $x$ and $y$ agree off $j$ and
$y_j = x_j + 1$. -/
def CubeStepAt {d n : ℕ} (j : Fin n) (x y : Fin n → Fin (d + 1)) : Prop :=
  (∀ i : Fin n, i ≠ j → x i = y i) ∧ (y j).val = (x j).val + 1

theorem cubeStepAt_def {d n : ℕ} (j : Fin n) (x y : Fin n → Fin (d + 1)) :
    CubeStepAt j x y = ((∀ i : Fin n, i ≠ j → x i = y i) ∧ (y j).val = (x j).val + 1) := by rfl

@[simp]
theorem cubeStepAt_iff {d n : ℕ} {j : Fin n} {x y : Fin n → Fin (d + 1)} :
    CubeStepAt j x y ↔ (∀ i : Fin n, i ≠ j → x i = y i) ∧ (y j).val = (x j).val + 1 := by rfl

/-- Unindexed covering step relation $x \prec y$ on $\{0, \dots, d\}^n$. -/
def CubeStep {d n : ℕ} (x y : Fin n → Fin (d + 1)) : Prop :=
  ∃ j : Fin n, CubeStepAt j x y

theorem cubeStep_def {d n : ℕ} (x y : Fin n → Fin (d + 1)) :
    CubeStep x y = ∃ j : Fin n, CubeStepAt j x y := by rfl

@[simp]
theorem cubeStep_iff {d n : ℕ} {x y : Fin n → Fin (d + 1)} :
    CubeStep x y ↔ ∃ j : Fin n, CubeStepAt j x y := by rfl

/-- An ordered nonempty tuple $\gamma = (x_1, \dots, x_l)$ in $\{0, \dots, d\}^n$ is a chain if
$x_1 \prec x_2 \prec \dots \prec x_l$. -/
def IsCubeChain (d n : ℕ) (γ : List (Fin n → Fin (d + 1))) : Prop :=
  γ ≠ [] ∧ ∀ (i : ℕ) (hi : i + 1 < γ.length), CubeStep (γ[i]) (γ[i + 1])

theorem isCubeChain_def (d n : ℕ) (γ : List (Fin n → Fin (d + 1))) :
    IsCubeChain d n γ =
      (γ ≠ [] ∧ ∀ (i : ℕ) (hi : i + 1 < γ.length), CubeStep (γ[i]) (γ[i + 1])) := by rfl

@[simp]
theorem isCubeChain_iff {d n : ℕ} {γ : List (Fin n → Fin (d + 1))} :
    IsCubeChain d n γ ↔
      γ ≠ [] ∧ ∀ (i : ℕ) (hi : i + 1 < γ.length), CubeStep (γ[i]) (γ[i + 1]) := by rfl

/-- A chain $\gamma = (x_1, \dots, x_l)$ in $\{0, \dots, d\}^n$ is symmetric if the coordinate
sums of its first and last elements add to $d n$. -/
def IsSymmetricCubeChain (d n : ℕ) (γ : List (Fin n → Fin (d + 1))) : Prop :=
  ∃ hne : γ ≠ [], coordSum (γ.head hne) + coordSum (γ.getLast hne) = d * n

theorem isSymmetricCubeChain_def (d n : ℕ) (γ : List (Fin n → Fin (d + 1))) :
    IsSymmetricCubeChain d n γ =
      ∃ hne : γ ≠ [], coordSum (γ.head hne) + coordSum (γ.getLast hne) = d * n := by rfl

@[simp]
theorem isSymmetricCubeChain_iff {d n : ℕ} {γ : List (Fin n → Fin (d + 1))} :
    IsSymmetricCubeChain d n γ ↔
      ∃ hne : γ ≠ [], coordSum (γ.head hne) + coordSum (γ.getLast hne) = d * n := by rfl

/-! ### Boolean cube ($d = 1$) layers, chain family, and recursive weights -/

/-- Lower layer predicate $m \le n / 2$ (written $2 m \le n$) in $\{0, 1\}^n$. -/
def IsBoolLowerLayer (n m : ℕ) : Prop := 2 * m ≤ n

theorem isBoolLowerLayer_def (n m : ℕ) : IsBoolLowerLayer n m = (2 * m ≤ n) := by rfl

@[simp]
theorem isBoolLowerLayer_iff {n m : ℕ} : IsBoolLowerLayer n m ↔ 2 * m ≤ n := by rfl

/-- Upper layer predicate $m \ge n / 2$ (written $n \le 2 m$) in $\{0, 1\}^n$. -/
def IsBoolUpperLayer (n m : ℕ) : Prop := n ≤ 2 * m

theorem isBoolUpperLayer_def (n m : ℕ) : IsBoolUpperLayer n m = (n ≤ 2 * m) := by rfl

@[simp]
theorem isBoolUpperLayer_iff {n m : ℕ} : IsBoolUpperLayer n m ↔ n ≤ 2 * m := by rfl

/-- Middle layer predicate in $\{0, 1\}^n$: $m = n / 2$ for $n$ even, and $\lfloor n / 2 \rfloor$
or $\lceil n / 2 \rceil$ for $n$ odd. -/
def IsBoolMiddleLayer (n m : ℕ) : Prop := m = n / 2 ∨ m = (n + 1) / 2

theorem isBoolMiddleLayer_def (n m : ℕ) :
    IsBoolMiddleLayer n m = (m = n / 2 ∨ m = (n + 1) / 2) := by rfl

@[simp]
theorem isBoolMiddleLayer_iff {n m : ℕ} :
    IsBoolMiddleLayer n m ↔ m = n / 2 ∨ m = (n + 1) / 2 := by rfl

/-- Outer layer predicate $|m - n / 2| \ge k / 2$ (written $k \le |2 m - n|$) in $\{0, 1\}^n$. -/
def IsBoolOuterLayer (n k m : ℕ) : Prop :=
  k ≤ Int.natAbs (2 * (m : ℤ) - (n : ℤ))

theorem isBoolOuterLayer_def (n k m : ℕ) :
    IsBoolOuterLayer n k m = (k ≤ Int.natAbs (2 * (m : ℤ) - (n : ℤ))) := by rfl

@[simp]
theorem isBoolOuterLayer_iff {n k m : ℕ} :
    IsBoolOuterLayer n k m ↔ k ≤ Int.natAbs (2 * (m : ℤ) - (n : ℤ)) := by rfl

/-- Inner layer predicate $|m - n / 2| < k / 2$ (written $|2 m - n| < k$) in $\{0, 1\}^n$. -/
def IsBoolInnerLayer (n k m : ℕ) : Prop :=
  Int.natAbs (2 * (m : ℤ) - (n : ℤ)) < k

theorem isBoolInnerLayer_def (n k m : ℕ) :
    IsBoolInnerLayer n k m = (Int.natAbs (2 * (m : ℤ) - (n : ℤ)) < k) := by rfl

@[simp]
theorem isBoolInnerLayer_iff {n k m : ℕ} :
    IsBoolInnerLayer n k m ↔ Int.natAbs (2 * (m : ℤ) - (n : ℤ)) < k := by rfl

/-- Candidate chain family $\mathcal{C}$ in $\{0, 1\}^n$: chains of length $k + 1$ together with
symmetric chains of length strictly less than $k + 1$. -/
def IsInBoolChainFamily (n k : ℕ) (γ : List (Fin n → Fin 2)) : Prop :=
  IsCubeChain 1 n γ ∧ (γ.length = k + 1 ∨ (IsSymmetricCubeChain 1 n γ ∧ γ.length < k + 1))

theorem isInBoolChainFamily_def (n k : ℕ) (γ : List (Fin n → Fin 2)) :
    IsInBoolChainFamily n k γ =
      (IsCubeChain 1 n γ ∧
        (γ.length = k + 1 ∨ (IsSymmetricCubeChain 1 n γ ∧ γ.length < k + 1))) := by rfl

@[simp]
theorem isInBoolChainFamily_iff {n k : ℕ} {γ : List (Fin n → Fin 2)} :
    IsInBoolChainFamily n k γ ↔
      IsCubeChain 1 n γ ∧
        (γ.length = k + 1 ∨ (IsSymmetricCubeChain 1 n γ ∧ γ.length < k + 1)) := by rfl

/-- Whether the canonical orbit of chains in $\{0, 1\}^n$ starting at layer $i$ passes through
layer $m$. Here $2 i \le n$ indexes lower/symmetric orbits covering $[i, \min(i + k, n - i)]$,
and $n + k < 2 i$ indexes strictly upper non-symmetric orbits covering $[i - k, i]$. -/
def boolOrbitCovers (n k i m : ℕ) : Prop :=
  (2 * i ≤ n ∧ i ≤ m ∧ m ≤ min (i + k) (n - i)) ∨
    (n + k < 2 * i ∧ i ≤ n ∧ m + k ≥ i ∧ m ≤ i)

theorem boolOrbitCovers_def (n k i m : ℕ) :
    boolOrbitCovers n k i m =
      ((2 * i ≤ n ∧ i ≤ m ∧ m ≤ min (i + k) (n - i)) ∨
        (n + k < 2 * i ∧ i ≤ n ∧ m + k ≥ i ∧ m ≤ i)) := by rfl

@[simp]
theorem boolOrbitCovers_iff {n k i m : ℕ} :
    boolOrbitCovers n k i m ↔
      (2 * i ≤ n ∧ i ≤ m ∧ m ≤ min (i + k) (n - i)) ∨
        (n + k < 2 * i ∧ i ≤ n ∧ m + k ≥ i ∧ m ≤ i) := by rfl

/-- Decidability of `boolOrbitCovers`. -/
instance instDecidableBoolOrbitCovers (n k i m : ℕ) : Decidable (boolOrbitCovers n k i m) :=
  decidable_of_iff _ boolOrbitCovers_iff.symm

private def boolDistMeasure (n : ℕ) (m : ℤ) : ℕ :=
  n - min n (Int.natAbs (2 * m - (n : ℤ)))

/-- Recursive total chain weight $W(m)$ assigned to chains starting at layer $L_m$ in
$\{0, 1\}^n$, equal to $0$ outside $0 \le m \le n$. -/
def boolLayerWeightW (n k : ℕ) (m : ℤ) : ℤ :=
  if hm : 0 ≤ m ∧ m ≤ (n : ℤ) then
    (n.choose m.toNat : ℤ) -
      ∑ i ∈ (Finset.range (n + 1)).attach,
        if hlt : Int.natAbs (2 * m - (n : ℤ)) < Int.natAbs (2 * (i.1 : ℤ) - (n : ℤ)) then
          if (2 * i.1 ≤ n ∨ n + k < 2 * i.1) ∧ boolOrbitCovers n k i.1 m.toNat then
            have : boolDistMeasure n (i.1 : ℤ) < boolDistMeasure n m := by
              have hi_le : i.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2)
              unfold boolDistMeasure
              omega
            boolLayerWeightW n k (i.1 : ℤ)
          else 0
        else 0
  else 0
termination_by boolDistMeasure n m

theorem boolLayerWeightW_of_neg {n k : ℕ} {m : ℤ} (hm : m < 0) :
    boolLayerWeightW n k m = 0 := by
  rw [boolLayerWeightW]
  split_ifs with h
  · omega
  · rfl

theorem boolLayerWeightW_of_gt {n k : ℕ} {m : ℤ} (hm : (n : ℤ) < m) :
    boolLayerWeightW n k m = 0 := by
  rw [boolLayerWeightW]
  split_ifs with h
  · omega
  · rfl

theorem boolLayerWeightW_eq_of_mem {n k m : ℕ} (hm : m ≤ n) :
    boolLayerWeightW n k (m : ℤ) =
      (n.choose m : ℤ) -
        ∑ i ∈ (Finset.range (n + 1)).filter (fun i : ℕ ↦
            Int.natAbs (2 * (m : ℤ) - (n : ℤ)) < Int.natAbs (2 * (i : ℤ) - (n : ℤ)) ∧
              (2 * i ≤ n ∨ n + k < 2 * i) ∧ boolOrbitCovers n k i m),
          boolLayerWeightW n k (i : ℤ) := by
  have hm' : 0 ≤ (m : ℤ) ∧ (m : ℤ) ≤ (n : ℤ) := ⟨by omega, by exact_mod_cast hm⟩
  conv_lhs => rw [boolLayerWeightW]
  rw [dite_eq_left_of_eq_true (eq_true hm')]
  congr 1
  rw [Finset.sum_filter, ← Finset.sum_attach (s := Finset.range (n + 1))
    (f := fun i : ℕ ↦
      if Int.natAbs (2 * (m : ℤ) - (n : ℤ)) < Int.natAbs (2 * (i : ℤ) - (n : ℤ)) ∧
          (2 * i ≤ n ∨ n + k < 2 * i) ∧ boolOrbitCovers n k i m then
        boolLayerWeightW n k (i : ℤ)
      else 0)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h1 : Int.natAbs (2 * (m : ℤ) - (n : ℤ)) < Int.natAbs (2 * (i.1 : ℤ) - (n : ℤ))
  · simp [h1]
  · simp [h1]

/-- Closed-form auxiliary sum $U(m)$ for $\{0, 1\}^n$ matching $W(m)$ on outer layers and
satisfying $W(m) = U(m) - U(m + k)$ on inner lower layers. -/
def boolAuxU (n k : ℕ) (m : ℤ) : ℤ :=
  if 0 ≤ m ∧ m ≤ (n : ℤ) then
    if 2 * m ≤ (n : ℤ) then
      ∑ i ∈ (Finset.range (m.toNat + 1)).filter
          (fun i : ℕ ↦ ((i : ℤ) ≡ m [ZMOD ((k + 1 : ℕ) : ℤ)])),
        ((n.choose i : ℤ) - if i = 0 then 0 else (n.choose (i - 1) : ℤ))
    else
      ∑ i ∈ (Finset.Icc m.toNat n).filter
          (fun i : ℕ ↦ ((i : ℤ) ≡ m [ZMOD ((k + 1 : ℕ) : ℤ)])),
        ((n.choose i : ℤ) - if i + 1 ≤ n then (n.choose (i + 1) : ℤ) else 0)
  else 0

theorem boolAuxU_def (n k : ℕ) (m : ℤ) :
    boolAuxU n k m =
      if 0 ≤ m ∧ m ≤ (n : ℤ) then
        if 2 * m ≤ (n : ℤ) then
          ∑ i ∈ (Finset.range (m.toNat + 1)).filter
              (fun i : ℕ ↦ ((i : ℤ) ≡ m [ZMOD ((k + 1 : ℕ) : ℤ)])),
            ((n.choose i : ℤ) - if i = 0 then 0 else (n.choose (i - 1) : ℤ))
        else
          ∑ i ∈ (Finset.Icc m.toNat n).filter
              (fun i : ℕ ↦ ((i : ℤ) ≡ m [ZMOD ((k + 1 : ℕ) : ℤ)])),
            ((n.choose i : ℤ) - if i + 1 ≤ n then (n.choose (i + 1) : ℤ) else 0)
      else 0 := by rfl

/-! ### Ternary cube ($d = 2$) types, basic chains, and chain widths -/

/-- Number of coordinates of $x \in \{0, 1, 2\}^n$ equal to $v \in \{0, 1, 2\}$. -/
def ternaryCount {n : ℕ} (v : Fin 3) (x : Fin n → Fin 3) : ℕ :=
  #(Finset.univ.filter fun i : Fin n ↦ x i = v)

theorem ternaryCount_def {n : ℕ} (v : Fin 3) :
    ternaryCount (n := n) v = fun x ↦ #(Finset.univ.filter fun i : Fin n ↦ x i = v) := by rfl

@[simp]
theorem ternaryCount_apply {n : ℕ} (v : Fin 3) (x : Fin n → Fin 3) :
    ternaryCount v x = #(Finset.univ.filter fun i : Fin n ↦ x i = v) := by rfl

/-- Type $(a, b, c)$ of $x \in \{0, 1, 2\}^n$, recording the counts of $0$s, $1$s, and $2$s. -/
def ternaryType {n : ℕ} (x : Fin n → Fin 3) : ℕ × ℕ × ℕ :=
  (ternaryCount 0 x, ternaryCount 1 x, ternaryCount 2 x)

theorem ternaryType_def {n : ℕ} :
    ternaryType (n := n) = fun x ↦ (ternaryCount 0 x, ternaryCount 1 x, ternaryCount 2 x) := by rfl

@[simp]
theorem ternaryType_apply {n : ℕ} (x : Fin n → Fin 3) :
    ternaryType x = (ternaryCount 0 x, ternaryCount 1 x, ternaryCount 2 x) := by rfl

/-- Subset of $\{0, 1, 2\}^n$ consisting of all points of type $(a, b, c)$. -/
def ternaryTypeSet (n a b c : ℕ) : Finset (Fin n → Fin 3) :=
  Finset.univ.filter fun x ↦ ternaryType x = (a, b, c)

theorem ternaryTypeSet_def (n a b c : ℕ) :
    ternaryTypeSet n a b c = Finset.univ.filter fun x ↦ ternaryType x = (a, b, c) := by rfl

@[simp]
theorem mem_ternaryTypeSet {n a b c : ℕ} {x : Fin n → Fin 3} :
    x ∈ ternaryTypeSet n a b c ↔ ternaryType x = (a, b, c) := by
  simp [ternaryTypeSet]

/-- Integer-indexed trinomial coefficient $\binom{n}{a, c} = \frac{n!}{a! c! (n - a - c)!}$,
equal to $0$ whenever $a < 0$, $c < 0$, or $a + c > n$. -/
def trinomial (n : ℕ) (a c : ℤ) : ℤ :=
  if 0 ≤ a ∧ 0 ≤ c ∧ a + c ≤ (n : ℤ) then
    (n.choose c.toNat : ℤ) * ((n - c.toNat).choose a.toNat : ℤ)
  else 0

theorem trinomial_def (n : ℕ) (a c : ℤ) :
    trinomial n a c =
      if 0 ≤ a ∧ 0 ≤ c ∧ a + c ≤ (n : ℤ) then
        (n.choose c.toNat : ℤ) * ((n - c.toNat).choose a.toNat : ℤ)
      else 0 := by rfl

@[simp]
theorem trinomial_natCast {n a c : ℕ} (h : a + c ≤ n) :
    trinomial n (a : ℤ) (c : ℤ) = (n.choose c : ℤ) * ((n - c).choose a : ℤ) := by
  rw [trinomial_def]
  split_ifs with hm
  · simp
  · omega

theorem trinomial_of_neg_left {n : ℕ} {a c : ℤ} (ha : a < 0) : trinomial n a c = 0 := by
  rw [trinomial_def]
  split_ifs with h
  · omega
  · rfl

theorem trinomial_of_neg_right {n : ℕ} {a c : ℤ} (hc : c < 0) : trinomial n a c = 0 := by
  rw [trinomial_def]
  split_ifs with h
  · omega
  · rfl

theorem trinomial_of_gt {n : ℕ} {a c : ℤ} (h : (n : ℤ) < a + c) : trinomial n a c = 0 := by
  rw [trinomial_def]
  split_ifs with h'
  · omega
  · rfl

/-- A chain $\gamma = (x_1, \dots, x_l)$ in $\{0, 1, 2\}^n$ is *basic* if its steps
$x_i \prec_{j_i} x_{i + 1}$ satisfy: (1) for each $2 \le i \le l - 1$, either
$x_{i, j_{i - 1}} = 2$ and $x_{i, j_i} = 0$, or $j_{i - 1} = j_i$; (2) $x_{1, j_1} = 0$; and
(3) $x_{l, j_{l - 1}} = 2$ (vacuously satisfied by singleton chains $l = 1$). -/
def IsBasicTernaryChain (n : ℕ) (γ : List (Fin n → Fin 3)) : Prop :=
  IsCubeChain 2 n γ ∧
    ∃ js : Fin (γ.length - 1) → Fin n,
      (∀ i : Fin (γ.length - 1), CubeStepAt (js i) (γ[i.val]) (γ[i.val + 1])) ∧
      (∀ (i : ℕ) (hi : i + 1 < γ.length - 1),
        ((γ[i + 1]) (js ⟨i, by omega⟩) = 2 ∧ (γ[i + 1]) (js ⟨i + 1, hi⟩) = 0) ∨
          js ⟨i, by omega⟩ = js ⟨i + 1, hi⟩) ∧
      (∀ h0 : 0 < γ.length - 1, (γ[0]) (js ⟨0, h0⟩) = 0) ∧
      (∀ h0 : 0 < γ.length - 1,
        (γ[γ.length - 1]) (js ⟨γ.length - 2, by omega⟩) = 2)

theorem isBasicTernaryChain_def (n : ℕ) (γ : List (Fin n → Fin 3)) :
    IsBasicTernaryChain n γ =
      (IsCubeChain 2 n γ ∧
        ∃ js : Fin (γ.length - 1) → Fin n,
          (∀ i : Fin (γ.length - 1), CubeStepAt (js i) (γ[i.val]) (γ[i.val + 1])) ∧
          (∀ (i : ℕ) (hi : i + 1 < γ.length - 1),
            ((γ[i + 1]) (js ⟨i, by omega⟩) = 2 ∧ (γ[i + 1]) (js ⟨i + 1, hi⟩) = 0) ∨
              js ⟨i, by omega⟩ = js ⟨i + 1, hi⟩) ∧
          (∀ h0 : 0 < γ.length - 1, (γ[0]) (js ⟨0, h0⟩) = 0) ∧
          (∀ h0 : 0 < γ.length - 1,
            (γ[γ.length - 1]) (js ⟨γ.length - 2, by omega⟩) = 2)) := by rfl

/-- Set of coordinates changed along consecutive steps of a tuple $\gamma = (x_1, \dots, x_l)$ in
$\{0, \dots, d\}^n$. When $\gamma$ is a chain, this equals $\{j_1, \dots, j_{l - 1}\}$. -/
def chainStepCoords {d n : ℕ} (γ : List (Fin n → Fin (d + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦
    ∃ i : Fin (γ.length - 1), (γ[i.val]) j ≠ (γ[i.val + 1]) j

theorem chainStepCoords_def {d n : ℕ} (γ : List (Fin n → Fin (d + 1))) :
    chainStepCoords γ =
      Finset.univ.filter fun j : Fin n ↦
        ∃ i : Fin (γ.length - 1), (γ[i.val]) j ≠ (γ[i.val + 1]) j := by rfl

@[simp]
theorem mem_chainStepCoords {d n : ℕ} {γ : List (Fin n → Fin (d + 1))} {j : Fin n} :
    j ∈ chainStepCoords γ ↔ ∃ i : Fin (γ.length - 1), (γ[i.val]) j ≠ (γ[i.val + 1]) j := by
  simp [chainStepCoords]

/-- Width of a chain $\gamma = (x_1, \dots, x_l)$, defined as the cardinality of the set of
coordinates modified along $\gamma$. -/
def chainWidth {d n : ℕ} (γ : List (Fin n → Fin (d + 1))) : ℕ :=
  #(chainStepCoords γ)

theorem chainWidth_def {d n : ℕ} :
    chainWidth (d := d) (n := n) = fun γ ↦ #(chainStepCoords γ) := by rfl

@[simp]
theorem chainWidth_apply {d n : ℕ} (γ : List (Fin n → Fin (d + 1))) :
    chainWidth γ = #(chainStepCoords γ) := by rfl

/-- Candidate chain family $\mathcal{C}$ in $\{0, 1, 2\}^n$: basic chains of width $k$ and length
$2k + 1$, together with basic symmetric chains of width at most $k$ and length strictly less than
$2k + 1$. -/
def IsInTernaryChainFamily (n k : ℕ) (γ : List (Fin n → Fin 3)) : Prop :=
  IsBasicTernaryChain n γ ∧
    ((chainWidth γ = k ∧ γ.length = 2 * k + 1) ∨
      (IsSymmetricCubeChain 2 n γ ∧ chainWidth γ ≤ k ∧ γ.length < 2 * k + 1))

theorem isInTernaryChainFamily_def (n k : ℕ) (γ : List (Fin n → Fin 3)) :
    IsInTernaryChainFamily n k γ =
      (IsBasicTernaryChain n γ ∧
        ((chainWidth γ = k ∧ γ.length = 2 * k + 1) ∨
          (IsSymmetricCubeChain 2 n γ ∧ chainWidth γ ≤ k ∧ γ.length < 2 * k + 1))) := by rfl

@[simp]
theorem isInTernaryChainFamily_iff {n k : ℕ} {γ : List (Fin n → Fin 3)} :
    IsInTernaryChainFamily n k γ ↔
      IsBasicTernaryChain n γ ∧
        ((chainWidth γ = k ∧ γ.length = 2 * k + 1) ∨
          (IsSymmetricCubeChain 2 n γ ∧ chainWidth γ ≤ k ∧ γ.length < 2 * k + 1)) := by rfl

/-- Lower layer predicate $m \le n$ in $\{0, 1, 2\}^n$. -/
def IsTernaryLowerLayer (n m : ℕ) : Prop := m ≤ n

theorem isTernaryLowerLayer_def (n m : ℕ) : IsTernaryLowerLayer n m = (m ≤ n) := by rfl

@[simp]
theorem isTernaryLowerLayer_iff {n m : ℕ} : IsTernaryLowerLayer n m ↔ m ≤ n := by rfl

/-- Upper layer predicate $n \le m$ in $\{0, 1, 2\}^n$. -/
def IsTernaryUpperLayer (n m : ℕ) : Prop := n ≤ m

theorem isTernaryUpperLayer_def (n m : ℕ) : IsTernaryUpperLayer n m = (n ≤ m) := by rfl

@[simp]
theorem isTernaryUpperLayer_iff {n m : ℕ} : IsTernaryUpperLayer n m ↔ n ≤ m := by rfl

/-- Outer layer predicate $m \le n - k$ or $m \ge n + k$ (written $k \le |m - n|$) in
$\{0, 1, 2\}^n$. -/
def IsTernaryOuterLayer (n k m : ℕ) : Prop :=
  k ≤ Int.natAbs ((m : ℤ) - (n : ℤ))

theorem isTernaryOuterLayer_def (n k m : ℕ) :
    IsTernaryOuterLayer n k m = (k ≤ Int.natAbs ((m : ℤ) - (n : ℤ))) := by rfl

@[simp]
theorem isTernaryOuterLayer_iff {n k m : ℕ} :
    IsTernaryOuterLayer n k m ↔ k ≤ Int.natAbs ((m : ℤ) - (n : ℤ)) := by rfl

/-- Inner layer predicate $n - k < m < n + k$ (written $|m - n| < k$) in $\{0, 1, 2\}^n$. -/
def IsTernaryInnerLayer (n k m : ℕ) : Prop :=
  Int.natAbs ((m : ℤ) - (n : ℤ)) < k

theorem isTernaryInnerLayer_def (n k m : ℕ) :
    IsTernaryInnerLayer n k m = (Int.natAbs ((m : ℤ) - (n : ℤ)) < k) := by rfl

@[simp]
theorem isTernaryInnerLayer_iff {n k m : ℕ} :
    IsTernaryInnerLayer n k m ↔ Int.natAbs ((m : ℤ) - (n : ℤ)) < k := by rfl

/-- A chain $\gamma = (x_1, \dots, x_l)$ in $\{0, 1, 2\}^n$ *starts at* $x$ if either $x = x_1$
and $x_1$ is at least as far from the middle layer $L_n$ as $x_l$, or $x = x_l$ and $x_l$ is at
least as far from $L_n$ as $x_1$. -/
def ChainStartsAt {n : ℕ} (γ : List (Fin n → Fin 3)) (x : Fin n → Fin 3) : Prop :=
  ∃ hne : γ ≠ [],
    (x = γ.head hne ∧
      Int.natAbs ((coordSum (γ.getLast hne) : ℤ) - (n : ℤ)) ≤
        Int.natAbs ((coordSum (γ.head hne) : ℤ) - (n : ℤ))) ∨
    (x = γ.getLast hne ∧
      Int.natAbs ((coordSum (γ.head hne) : ℤ) - (n : ℤ)) ≤
        Int.natAbs ((coordSum (γ.getLast hne) : ℤ) - (n : ℤ)))

theorem chainStartsAt_def {n : ℕ} (γ : List (Fin n → Fin 3)) (x : Fin n → Fin 3) :
    ChainStartsAt γ x =
      ∃ hne : γ ≠ [],
        (x = γ.head hne ∧
          Int.natAbs ((coordSum (γ.getLast hne) : ℤ) - (n : ℤ)) ≤
            Int.natAbs ((coordSum (γ.head hne) : ℤ) - (n : ℤ))) ∨
        (x = γ.getLast hne ∧
          Int.natAbs ((coordSum (γ.head hne) : ℤ) - (n : ℤ)) ≤
            Int.natAbs ((coordSum (γ.getLast hne) : ℤ) - (n : ℤ))) := by rfl

/-! ### Recursive ternary type weights, figurate sums, and generalized binomial sums -/

/-- Whether a basic chain orbit in $\mathcal{C}$ canonically starting at $(a_0, c_0)$ passes
through type $(a, c)$ in $\{0, 1, 2\}^n$. Orbits with $c_0 \le a_0$ have width
$w = \min(k, a_0 - c_0)$ and visit $(a_0, c_0)$ together with $(a_0 - t, c_0 + t - 1)$ and
$(a_0 - t, c_0 + t)$ for $1 \le t \le w$; strictly upper non-symmetric orbits ($a_0 + k < c_0$)
have width $k$ and visit $(a_0, c_0)$ together with $(a_0 + t - 1, c_0 - t)$ and
$(a_0 + t, c_0 - t)$ for $1 \le t \le k$. -/
def ternaryOrbitCovers (n k a₀ c₀ a c : ℕ) : Prop :=
  a₀ + c₀ ≤ n ∧
    ((c₀ ≤ a₀ ∧
        ((a = a₀ ∧ c = c₀) ∨
          ∃ t ∈ Finset.Icc 1 (min k (a₀ - c₀)),
            (a + t = a₀ ∧ c = c₀ + t - 1) ∨ (a + t = a₀ ∧ c = c₀ + t))) ∨
      (a₀ + k < c₀ ∧
        ((a = a₀ ∧ c = c₀) ∨
          ∃ t ∈ Finset.Icc 1 k,
            (a = a₀ + t - 1 ∧ c + t = c₀) ∨ (a = a₀ + t ∧ c + t = c₀))))

theorem ternaryOrbitCovers_def (n k a₀ c₀ a c : ℕ) :
    ternaryOrbitCovers n k a₀ c₀ a c =
      (a₀ + c₀ ≤ n ∧
        ((c₀ ≤ a₀ ∧
            ((a = a₀ ∧ c = c₀) ∨
              ∃ t ∈ Finset.Icc 1 (min k (a₀ - c₀)),
                (a + t = a₀ ∧ c = c₀ + t - 1) ∨ (a + t = a₀ ∧ c = c₀ + t))) ∨
          (a₀ + k < c₀ ∧
            ((a = a₀ ∧ c = c₀) ∨
              ∃ t ∈ Finset.Icc 1 k,
                (a = a₀ + t - 1 ∧ c + t = c₀) ∨ (a = a₀ + t ∧ c + t = c₀))))) := by rfl

@[simp]
theorem ternaryOrbitCovers_iff {n k a₀ c₀ a c : ℕ} :
    ternaryOrbitCovers n k a₀ c₀ a c ↔
      a₀ + c₀ ≤ n ∧
        ((c₀ ≤ a₀ ∧
            ((a = a₀ ∧ c = c₀) ∨
              ∃ t ∈ Finset.Icc 1 (min k (a₀ - c₀)),
                (a + t = a₀ ∧ c = c₀ + t - 1) ∨ (a + t = a₀ ∧ c = c₀ + t))) ∨
          (a₀ + k < c₀ ∧
            ((a = a₀ ∧ c = c₀) ∨
              ∃ t ∈ Finset.Icc 1 k,
                (a = a₀ + t - 1 ∧ c + t = c₀) ∨ (a = a₀ + t ∧ c + t = c₀)))) := by rfl

/-- Decidability of `ternaryOrbitCovers`. -/
instance instDecidableTernaryOrbitCovers (n k a₀ c₀ a c : ℕ) :
    Decidable (ternaryOrbitCovers n k a₀ c₀ a c) :=
  decidable_of_iff _ ternaryOrbitCovers_iff.symm

private def ternaryDistMeasure (n : ℕ) (a c : ℤ) : ℕ :=
  n - min n (Int.natAbs (a - c))

/-- Recursive total chain weight $W(a, c)$ assigned to chains in $\mathcal{C}$ starting at type
$(a, n - a - c, c)$ in $\{0, 1, 2\}^n$, equal to $0$ when $a < 0$, $c < 0$, or $a + c > n$. -/
def ternaryTypeWeightW (n k : ℕ) (a c : ℤ) : ℤ :=
  if hmem : 0 ≤ a ∧ 0 ≤ c ∧ a + c ≤ (n : ℤ) then
    trinomial n a c -
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).attach,
        if hlt : Int.natAbs (a - c) < Int.natAbs ((p.1.1 : ℤ) - (p.1.2 : ℤ)) then
          if hsum : p.1.1 + p.1.2 ≤ n then
            if ternaryOrbitCovers n k p.1.1 p.1.2 a.toNat c.toNat then
              have : ternaryDistMeasure n (p.1.1 : ℤ) (p.1.2 : ℤ) <
                  ternaryDistMeasure n a c := by
                unfold ternaryDistMeasure
                omega
              ternaryTypeWeightW n k (p.1.1 : ℤ) (p.1.2 : ℤ)
            else 0
          else 0
        else 0
  else 0
termination_by ternaryDistMeasure n a c

theorem ternaryTypeWeightW_of_invalid {n k : ℕ} {a c : ℤ}
    (h : ¬ (0 ≤ a ∧ 0 ≤ c ∧ a + c ≤ (n : ℤ))) :
    ternaryTypeWeightW n k a c = 0 := by
  rw [ternaryTypeWeightW]
  exact dite_eq_right_of_eq_false (eq_false h)

theorem ternaryTypeWeightW_eq_of_mem {n k a c : ℕ} (h : a + c ≤ n) :
    ternaryTypeWeightW n k (a : ℤ) (c : ℤ) =
      trinomial n (a : ℤ) (c : ℤ) -
        ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p : ℕ × ℕ ↦
            Int.natAbs ((a : ℤ) - (c : ℤ)) < Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) ∧
              ternaryOrbitCovers n k p.1 p.2 a c),
          ternaryTypeWeightW n k (p.1 : ℤ) (p.2 : ℤ) := by
  have hmem : 0 ≤ (a : ℤ) ∧ 0 ≤ (c : ℤ) ∧ (a : ℤ) + (c : ℤ) ≤ (n : ℤ) :=
    ⟨by omega, by omega, by exact_mod_cast h⟩
  conv_lhs => rw [ternaryTypeWeightW]
  rw [dite_eq_left_of_eq_true (eq_true hmem)]
  congr 1
  rw [Finset.sum_filter, ← Finset.sum_attach (s := Finset.range (n + 1) ×ˢ Finset.range (n + 1))
    (f := fun p : ℕ × ℕ ↦
      if Int.natAbs ((a : ℤ) - (c : ℤ)) < Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) ∧
          ternaryOrbitCovers n k p.1 p.2 a c then
        ternaryTypeWeightW n k (p.1 : ℤ) (p.2 : ℤ)
      else 0)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcov : ternaryOrbitCovers n k p.1.1 p.1.2 a c → p.1.1 + p.1.2 ≤ n :=
    fun hc ↦ (ternaryOrbitCovers_iff.mp hc).1
  simp only [Int.toNat_natCast]
  split_ifs <;> tauto

/-- Shifted figurate alternating trinomial sum
$S(d, a, c) = \sum_{i \ge a} \binom{i - a + d}{d} \binom{n}{i, c} (-1)^{i - a}$, supported on
$0 \le c \le n$ and $\max(0, a) \le i \le n - c$. -/
def figurateSumS (n d : ℕ) (a c : ℤ) : ℤ :=
  if c < 0 ∨ (n : ℤ) < c then 0
  else
    ∑ i ∈ Finset.Icc a.toNat (n - c.toNat),
      if a ≤ (i : ℤ) then
        (((i - a).toNat + d).choose d : ℤ) * trinomial n (i : ℤ) c *
          (-1 : ℤ) ^ (i - a).toNat
      else 0

theorem figurateSumS_def (n d : ℕ) (a c : ℤ) :
    figurateSumS n d a c =
      if c < 0 ∨ (n : ℤ) < c then 0
      else
        ∑ i ∈ Finset.Icc a.toNat (n - c.toNat),
          if a ≤ (i : ℤ) then
            (((i - a).toNat + d).choose d : ℤ) * trinomial n (i : ℤ) c *
              (-1 : ℤ) ^ (i - a).toNat
          else 0 := by rfl

/-- Shifted figurate alternating weight sum
$R(d, a, c) = \sum_{i \ge a} \binom{i - a + d}{d} W(i, c) (-1)^{i - a}$. -/
def figurateSumR (n k d : ℕ) (a c : ℤ) : ℤ :=
  if c < 0 ∨ (n : ℤ) < c then 0
  else
    ∑ i ∈ Finset.Icc a.toNat (n - c.toNat),
      if a ≤ (i : ℤ) then
        (((i - a).toNat + d).choose d : ℤ) * ternaryTypeWeightW n k (i : ℤ) c *
          (-1 : ℤ) ^ (i - a).toNat
      else 0

theorem figurateSumR_def (n k d : ℕ) (a c : ℤ) :
    figurateSumR n k d a c =
      if c < 0 ∨ (n : ℤ) < c then 0
      else
        ∑ i ∈ Finset.Icc a.toNat (n - c.toNat),
          if a ≤ (i : ℤ) then
            (((i - a).toNat + d).choose d : ℤ) * ternaryTypeWeightW n k (i : ℤ) c *
              (-1 : ℤ) ^ (i - a).toNat
          else 0 := by rfl

/-- Upper-side shifted figurate alternating trinomial sum
$S'(d, a, c) = \sum_{i \ge c} \binom{i - c + d}{d} \binom{n}{a, i} (-1)^{i - c}$. -/
def figurateSumSPrime (n d : ℕ) (a c : ℤ) : ℤ :=
  if a < 0 ∨ (n : ℤ) < a then 0
  else
    ∑ i ∈ Finset.Icc c.toNat (n - a.toNat),
      if c ≤ (i : ℤ) then
        (((i - c).toNat + d).choose d : ℤ) * trinomial n a (i : ℤ) *
          (-1 : ℤ) ^ (i - c).toNat
      else 0

theorem figurateSumSPrime_def (n d : ℕ) (a c : ℤ) :
    figurateSumSPrime n d a c =
      if a < 0 ∨ (n : ℤ) < a then 0
      else
        ∑ i ∈ Finset.Icc c.toNat (n - a.toNat),
          if c ≤ (i : ℤ) then
            (((i - c).toNat + d).choose d : ℤ) * trinomial n a (i : ℤ) *
              (-1 : ℤ) ^ (i - c).toNat
          else 0 := by rfl

/-- Upper-side shifted figurate alternating weight sum
$R'(d, a, c) = \sum_{i \ge c} \binom{i - c + d}{d} W(a, i) (-1)^{i - c}$. -/
def figurateSumRPrime (n k d : ℕ) (a c : ℤ) : ℤ :=
  if a < 0 ∨ (n : ℤ) < a then 0
  else
    ∑ i ∈ Finset.Icc c.toNat (n - a.toNat),
      if c ≤ (i : ℤ) then
        (((i - c).toNat + d).choose d : ℤ) * ternaryTypeWeightW n k a (i : ℤ) *
          (-1 : ℤ) ^ (i - c).toNat
      else 0

theorem figurateSumRPrime_def (n k d : ℕ) (a c : ℤ) :
    figurateSumRPrime n k d a c =
      if a < 0 ∨ (n : ℤ) < a then 0
      else
        ∑ i ∈ Finset.Icc c.toNat (n - a.toNat),
          if c ≤ (i : ℤ) then
            (((i - c).toNat + d).choose d : ℤ) * ternaryTypeWeightW n k a (i : ℤ) *
              (-1 : ℤ) ^ (i - c).toNat
          else 0 := by rfl

private def ternaryAuxUMeasure (n : ℕ) (a c : ℤ) : ℕ :=
  if 0 ≤ a ∧ 0 ≤ c ∧ a + c ≤ (n : ℤ) then
    2 * (n + 1 - max a.toNat c.toNat) + if a < c then 1 else 0
  else 0

/-- Recursive auxiliary weight function $U(a, c)$ for $\{0, 1, 2\}^n$: $0$ when $a < 0$, $c < 0$,
or $n - a - c < 0$, symmetric via $U(a, c) = U(c, a)$ for $a < c$, and satisfying the outer-lower
recurrence for $a \ge c$. -/
def ternaryAuxU (n k : ℕ) (a c : ℤ) : ℤ :=
  if hmem : 0 ≤ a ∧ 0 ≤ c ∧ a + c ≤ (n : ℤ) then
    if hlt : a < c then
      have : ternaryAuxUMeasure n c a < ternaryAuxUMeasure n a c := by
        unfold ternaryAuxUMeasure
        split_ifs <;> omega
      ternaryAuxU n k c a
    else
      have h1 : ternaryAuxUMeasure n (a + 1) c < ternaryAuxUMeasure n a c := by
        unfold ternaryAuxUMeasure
        split_ifs <;> omega
      have h2 : ternaryAuxUMeasure n (a + 1 + k) (c - 1 - k) < ternaryAuxUMeasure n a c := by
        unfold ternaryAuxUMeasure
        split_ifs <;> omega
      have h3 : ternaryAuxUMeasure n (a + 1 + k) (c - k) < ternaryAuxUMeasure n a c := by
        unfold ternaryAuxUMeasure
        split_ifs <;> omega
      trinomial n a c - trinomial n (a + 1) (c - 1) - ternaryAuxU n k (a + 1) c +
        ternaryAuxU n k (a + 1 + k) (c - 1 - k) + ternaryAuxU n k (a + 1 + k) (c - k)
  else 0
termination_by ternaryAuxUMeasure n a c

theorem ternaryAuxU_of_invalid {n k : ℕ} {a c : ℤ}
    (h : ¬ (0 ≤ a ∧ 0 ≤ c ∧ a + c ≤ (n : ℤ))) :
    ternaryAuxU n k a c = 0 := by
  rw [ternaryAuxU]
  exact dite_eq_right_of_eq_false (eq_false h)

theorem ternaryAuxU_of_lt {n k : ℕ} {a c : ℤ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hsum : a + c ≤ (n : ℤ))
    (hlt : a < c) :
    ternaryAuxU n k a c = ternaryAuxU n k c a := by
  conv_lhs => rw [ternaryAuxU]
  rw [dite_eq_left_of_eq_true (eq_true ⟨ha, hc, hsum⟩), dite_eq_left_of_eq_true (eq_true hlt)]

theorem ternaryAuxU_of_ge {n k : ℕ} {a c : ℤ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hsum : a + c ≤ (n : ℤ))
    (hge : c ≤ a) :
    ternaryAuxU n k a c =
      trinomial n a c - trinomial n (a + 1) (c - 1) - ternaryAuxU n k (a + 1) c +
        ternaryAuxU n k (a + 1 + k) (c - 1 - k) + ternaryAuxU n k (a + 1 + k) (c - k) := by
  conv_lhs => rw [ternaryAuxU]
  rw [dite_eq_left_of_eq_true (eq_true ⟨ha, hc, hsum⟩),
    dite_eq_right_of_eq_false (eq_false (not_lt.mpr hge))]

/-- Alternating generalized-binomial double sum $F_k(n, B, C)$: equal to $0$ when $B < 0$, and for
$B \ge 0$ summing over all $c \equiv C \pmod{k + 1}$ and $0 \le i \le B$ (meaning $-B \le c \le n$
where $0 \le c + i \le n$) with non-negative lower binomial indices $B - i$ and $i$. -/
def ternaryF (k n : ℕ) (B C : ℤ) : ℤ :=
  if B < 0 then 0
  else
    ∑ c ∈ (Finset.Icc (-B) (n : ℤ)).filter
        (fun c : ℤ ↦ (c ≡ C [ZMOD ((k + 1 : ℕ) : ℤ)])),
      let l : ℤ := (C - c) / ((k + 1 : ℕ) : ℤ)
      ∑ i ∈ Finset.range (B.toNat + 1),
        (if 0 ≤ c + (i : ℤ) ∧ c + (i : ℤ) ≤ (n : ℤ) then
          (n.choose (c + (i : ℤ)).toNat : ℤ)
        else 0) *
          Ring.choose (l + (B.toNat - i : ℕ)) (B.toNat - i) *
          Ring.choose (c + l + (i : ℤ)) i *
          (-1 : ℤ) ^ (B.toNat - i)

theorem ternaryF_def (k n : ℕ) (B C : ℤ) :
    ternaryF k n B C =
      if B < 0 then 0
      else
        ∑ c ∈ (Finset.Icc (-B) (n : ℤ)).filter
            (fun c : ℤ ↦ (c ≡ C [ZMOD ((k + 1 : ℕ) : ℤ)])),
          let l : ℤ := (C - c) / ((k + 1 : ℕ) : ℤ)
          ∑ i ∈ Finset.range (B.toNat + 1),
            (if 0 ≤ c + (i : ℤ) ∧ c + (i : ℤ) ≤ (n : ℤ) then
              (n.choose (c + (i : ℤ)).toNat : ℤ)
            else 0) *
              Ring.choose (l + (B.toNat - i : ℕ)) (B.toNat - i) *
              Ring.choose (c + l + (i : ℤ)) i *
              (-1 : ℤ) ^ (B.toNat - i) := by rfl

@[simp]
theorem ternaryF_of_neg {k n : ℕ} {B C : ℤ} (hB : B < 0) : ternaryF k n B C = 0 := by
  rw [ternaryF_def]
  split_ifs
  rfl

end Papers.arxiv_2509_26493
