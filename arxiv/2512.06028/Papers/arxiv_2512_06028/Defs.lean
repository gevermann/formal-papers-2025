module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamyar Sepehri Pirayvatloo, Kazem Haghnejad
   Azar, "The Relationship Between Euler Numbers and Bernoulli Numbers with Ordered Partitions",
   arXiv:2512.06028 (v1), https://arxiv.org/abs/2512.06028. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Field.Rat

/-! # Core Definitions for Ordered-Partition Identities of Bernoulli and Euler Numbers

This module defines the rational combinatorial sequences `K_b(n)` and `K_e(n)` over integer
compositions, their recursive counterparts, the hypergeometric/beta transition weights `f(n)`,
`B(2a, 2b)`, `j(a, b)`, `T_λ(m₀)`, `g(n, m₀)`, and `a_n`, and the Hessenberg determinant
matrices associated with `K_b(n)` and `K_e(n)`, formalized under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_06028

private instance instSubsingletonCompositionZero : Subsingleton (Composition 0) where
  allEq a b := by
    ext
    rw [a.blocks_eq_nil.mpr rfl, b.blocks_eq_nil.mpr rfl]

private instance instUniqueCompositionZero : Unique (Composition 0) where
  default := Composition.ones 0
  uniq a := Subsingleton.elim a (Composition.ones 0)

/-- The combinatorial Bernoulli auxiliary coefficient `K_b(n)` defined as a signed sum over
ordered partitions (compositions) of `n` weighted by reciprocal odd factorials. -/
def bernoulliAuxCoeff (n : ℕ) : ℚ :=
  ∑ c : Composition n,
    (-1 : ℚ) ^ c.length / ∏ i : Fin c.length, ((2 * c.blocksFun i + 1).factorial : ℚ)

/-- Unfolding formula for `bernoulliAuxCoeff`. -/
theorem bernoulliAuxCoeff_def (n : ℕ) :
    bernoulliAuxCoeff n =
      ∑ c : Composition n,
        (-1 : ℚ) ^ c.length / ∏ i : Fin c.length, ((2 * c.blocksFun i + 1).factorial : ℚ) := by
  rw [bernoulliAuxCoeff]

@[simp]
theorem bernoulliAuxCoeff_zero : bernoulliAuxCoeff 0 = 1 := by
  rw [bernoulliAuxCoeff_def, Fintype.sum_unique]
  simp [default, Composition.ones_length]

/-- The recursive Bernoulli auxiliary sequence `K_b(n)`, initialized at `1` for `n = 0` and
determined at `n + 1` by odd-factorial convolution with earlier values. -/
def bernoulliAuxCoeffRec : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
      -∑ n' ∈ (Finset.range (n + 1)).attach,
        bernoulliAuxCoeffRec n'.1 / ((2 * (n + 1 - n'.1) + 1).factorial : ℚ)
termination_by n => n
decreasing_by
  exact Finset.mem_range.mp n'.2

@[simp]
theorem bernoulliAuxCoeffRec_zero : bernoulliAuxCoeffRec 0 = 1 := by
  simp [bernoulliAuxCoeffRec]

@[simp]
theorem bernoulliAuxCoeffRec_succ (n : ℕ) :
    bernoulliAuxCoeffRec (n + 1) =
      -∑ n' ∈ Finset.range (n + 1),
        bernoulliAuxCoeffRec n' / ((2 * (n + 1 - n') + 1).factorial : ℚ) := by
  rw [bernoulliAuxCoeffRec]
  congr 1
  exact Finset.sum_attach (Finset.range (n + 1)) fun n' =>
    bernoulliAuxCoeffRec n' / ((2 * (n + 1 - n') + 1).factorial : ℚ)

/-- Piecewise recursive formula for `bernoulliAuxCoeffRec`. -/
theorem bernoulliAuxCoeffRec_def (n : ℕ) :
    bernoulliAuxCoeffRec n =
      if n = 0 then 1
      else
        -∑ n' ∈ Finset.range n,
          bernoulliAuxCoeffRec n' / ((2 * (n - n') + 1).factorial : ℚ) := by
  cases n with
  | zero => simp
  | succ n => simp

/-- The combinatorial Euler auxiliary coefficient `K_e(n)` defined as a signed sum over
ordered partitions (compositions) of `n` weighted by reciprocal even factorials. -/
def eulerAuxCoeff (n : ℕ) : ℚ :=
  ∑ c : Composition n,
    (-1 : ℚ) ^ c.length / ∏ i : Fin c.length, ((2 * c.blocksFun i).factorial : ℚ)

/-- Unfolding formula for `eulerAuxCoeff`. -/
theorem eulerAuxCoeff_def (n : ℕ) :
    eulerAuxCoeff n =
      ∑ c : Composition n,
        (-1 : ℚ) ^ c.length / ∏ i : Fin c.length, ((2 * c.blocksFun i).factorial : ℚ) := by
  rw [eulerAuxCoeff]

@[simp]
theorem eulerAuxCoeff_zero : eulerAuxCoeff 0 = 1 := by
  rw [eulerAuxCoeff_def, Fintype.sum_unique]
  simp [default, Composition.ones_length]

/-- The recursive Euler auxiliary sequence `K_e(n)`, initialized at `1` for `n = 0` and
determined at `n + 1` by even-factorial convolution with earlier values. -/
def eulerAuxCoeffRec : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
      -∑ n' ∈ (Finset.range (n + 1)).attach,
        eulerAuxCoeffRec n'.1 / ((2 * (n + 1 - n'.1)).factorial : ℚ)
termination_by n => n
decreasing_by
  exact Finset.mem_range.mp n'.2

@[simp]
theorem eulerAuxCoeffRec_zero : eulerAuxCoeffRec 0 = 1 := by
  simp [eulerAuxCoeffRec]

@[simp]
theorem eulerAuxCoeffRec_succ (n : ℕ) :
    eulerAuxCoeffRec (n + 1) =
      -∑ n' ∈ Finset.range (n + 1),
        eulerAuxCoeffRec n' / ((2 * (n + 1 - n')).factorial : ℚ) := by
  rw [eulerAuxCoeffRec]
  congr 1
  exact Finset.sum_attach (Finset.range (n + 1)) fun n' =>
    eulerAuxCoeffRec n' / ((2 * (n + 1 - n')).factorial : ℚ)

/-- Piecewise recursive formula for `eulerAuxCoeffRec`. -/
theorem eulerAuxCoeffRec_def (n : ℕ) :
    eulerAuxCoeffRec n =
      if n = 0 then 1
      else
        -∑ n' ∈ Finset.range n,
          eulerAuxCoeffRec n' / ((2 * (n - n')).factorial : ℚ) := by
  cases n with
  | zero => simp
  | succ n => simp

/-- The Gamma-series weight `f(n) = 1 / (2^(2n) * 2n * (2n + 1))` for `n ≥ 1`, extended by `0` at
`n = 0`. -/
def gammaSeriesWeight (n : ℕ) : ℚ :=
  if n = 0 then 0 else 1 / ((2 : ℚ) ^ (2 * n) * (2 * n : ℚ) * (2 * n + 1 : ℚ))

/-- Unfolding formula for `gammaSeriesWeight`. -/
theorem gammaSeriesWeight_def (n : ℕ) :
    gammaSeriesWeight n =
      if n = 0 then 0 else 1 / ((2 : ℚ) ^ (2 * n) * (2 * n : ℚ) * (2 * n + 1 : ℚ)) := by
  rw [gammaSeriesWeight]

@[simp]
theorem gammaSeriesWeight_zero : gammaSeriesWeight 0 = 0 := by
  rw [gammaSeriesWeight_def]
  simp

@[simp]
theorem gammaSeriesWeight_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    gammaSeriesWeight n = 1 / ((2 : ℚ) ^ (2 * n) * (2 * n : ℚ) * (2 * n + 1 : ℚ)) := by
  rw [gammaSeriesWeight_def]
  split_ifs with h
  · exact absurd h hn
  · rfl

/-- The even-argument rational Beta value `B(2a, 2b) = (2a - 1)! (2b - 1)! / (2a + 2b - 1)!`
for positive integers `a, b`, extended by `0` when `a = 0` or `b = 0`. -/
def natBeta (a b : ℕ) : ℚ :=
  if a = 0 ∨ b = 0 then 0
  else
    (((2 * a - 1).factorial * (2 * b - 1).factorial : ℕ) : ℚ) /
      ((2 * a + 2 * b - 1).factorial : ℚ)

/-- Unfolding formula for `natBeta`. -/
theorem natBeta_def (a b : ℕ) :
    natBeta a b =
      if a = 0 ∨ b = 0 then 0
      else
        (((2 * a - 1).factorial * (2 * b - 1).factorial : ℕ) : ℚ) /
          ((2 * a + 2 * b - 1).factorial : ℚ) := by
  rw [natBeta]

@[simp]
theorem natBeta_zero_left (b : ℕ) : natBeta 0 b = 0 := by
  rw [natBeta_def]
  simp

@[simp]
theorem natBeta_zero_right (a : ℕ) : natBeta a 0 = 0 := by
  rw [natBeta_def]
  simp

@[simp]
theorem natBeta_of_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    natBeta a b =
      (((2 * a - 1).factorial * (2 * b - 1).factorial : ℕ) : ℚ) /
        ((2 * a + 2 * b - 1).factorial : ℚ) := by
  rw [natBeta_def]
  split_ifs with h
  · omega
  · rfl

/-- Symmetry of the even-argument rational Beta function `B(2a, 2b) = B(2b, 2a)`. -/
theorem natBeta_comm (a b : ℕ) : natBeta a b = natBeta b a := by
  simp only [natBeta_def, or_comm]
  split_ifs
  · rfl
  · congr 1
    · exact congrArg Nat.cast (Nat.mul_comm _ _)
    · congr 2
      omega

/-- The Hurwitz-zeta expansion transition kernel `j(a, b) = -f(b) / B(2b, 2a)`. -/
def transitionKernel (a b : ℕ) : ℚ :=
  -gammaSeriesWeight b / natBeta b a

/-- Unfolding formula for `transitionKernel`. -/
theorem transitionKernel_def (a b : ℕ) :
    transitionKernel a b = -gammaSeriesWeight b / natBeta b a := by
  rw [transitionKernel]

@[simp]
theorem transitionKernel_apply (a b : ℕ) :
    transitionKernel a b = -gammaSeriesWeight b / natBeta b a := by
  rw [transitionKernel]

/-- The chain weight `T_λ(m₀)` of an ordered partition `c` starting from base index `m₀`, defined
as the product of transition kernels `j(m₀ + sizeUpTo c i, blocksFun c i)`. -/
def compositionChainWeight (m₀ : ℕ) {n : ℕ} (c : Composition n) : ℚ :=
  ∏ i : Fin c.length, transitionKernel (m₀ + c.sizeUpTo i) (c.blocksFun i)

/-- Unfolding formula for `compositionChainWeight`. -/
theorem compositionChainWeight_def (m₀ : ℕ) {n : ℕ} (c : Composition n) :
    compositionChainWeight m₀ c =
      ∏ i : Fin c.length, transitionKernel (m₀ + c.sizeUpTo i) (c.blocksFun i) := by
  rw [compositionChainWeight]

@[simp]
theorem compositionChainWeight_apply (m₀ : ℕ) {n : ℕ} (c : Composition n) :
    compositionChainWeight m₀ c =
      ∏ i : Fin c.length, transitionKernel (m₀ + c.sizeUpTo i) (c.blocksFun i) := by
  rw [compositionChainWeight]

/-- The chain weight `T_λ(m₀)` of an empty composition `0` is `1`. -/
theorem compositionChainWeight_zero (m₀ : ℕ) (c : Composition 0) :
    compositionChainWeight m₀ c = 1 := by
  have hc : c.length = 0 := c.length_eq_zero.mpr rfl
  rw [compositionChainWeight_apply]
  apply Finset.prod_eq_one
  intro i _
  exact absurd i.2 (by simp [hc])

/-- The Hurwitz-zeta expansion coefficient `g(n, m₀)` summing `T_λ(m₀)` over all compositions `λ`
of `n - m₀` when `m₀ ≤ n`, and `0` when `n < m₀`. -/
def expansionCoeff (n m₀ : ℕ) : ℚ :=
  if m₀ ≤ n then ∑ c : Composition (n - m₀), compositionChainWeight m₀ c else 0

/-- Unfolding formula for `expansionCoeff`. -/
theorem expansionCoeff_def (n m₀ : ℕ) :
    expansionCoeff n m₀ =
      if m₀ ≤ n then ∑ c : Composition (n - m₀), compositionChainWeight m₀ c else 0 := by
  rw [expansionCoeff]

@[simp]
theorem expansionCoeff_of_le {n m₀ : ℕ} (h : m₀ ≤ n) :
    expansionCoeff n m₀ = ∑ c : Composition (n - m₀), compositionChainWeight m₀ c := by
  rw [expansionCoeff_def]
  split_ifs
  rfl

@[simp]
theorem expansionCoeff_of_gt {n m₀ : ℕ} (h : n < m₀) :
    expansionCoeff n m₀ = 0 := by
  rw [expansionCoeff_def]
  split_ifs with hle
  · omega
  · rfl

/-- Diagonal evaluation `g(n, n) = 1`. -/
theorem expansionCoeff_self (n : ℕ) : expansionCoeff n n = 1 := by
  rw [expansionCoeff_of_le le_rfl, Nat.sub_self, Fintype.sum_unique]
  exact compositionChainWeight_zero n default

/-- The logarithmic Gamma expansion coefficient `a_n` combining `f(n)` with the lower-index
sum `∑_{m₀ = 1}^{n - 1} g(n, m₀) f(m₀)` for `n ≥ 1`, and `0` for `n = 0`. -/
def gammaExpansionCoeff (n : ℕ) : ℚ :=
  if n = 0 then 0
  else
    gammaSeriesWeight n +
      ∑ m₀ ∈ Finset.Icc 1 (n - 1), expansionCoeff n m₀ * gammaSeriesWeight m₀

/-- Unfolding formula for `gammaExpansionCoeff`. -/
theorem gammaExpansionCoeff_def (n : ℕ) :
    gammaExpansionCoeff n =
      if n = 0 then 0
      else
        gammaSeriesWeight n +
          ∑ m₀ ∈ Finset.Icc 1 (n - 1), expansionCoeff n m₀ * gammaSeriesWeight m₀ := by
  rw [gammaExpansionCoeff]

@[simp]
theorem gammaExpansionCoeff_zero : gammaExpansionCoeff 0 = 0 := by
  rw [gammaExpansionCoeff_def]
  simp

@[simp]
theorem gammaExpansionCoeff_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    gammaExpansionCoeff n =
      gammaSeriesWeight n +
        ∑ m₀ ∈ Finset.Icc 1 (n - 1), expansionCoeff n m₀ * gammaSeriesWeight m₀ := by
  rw [gammaExpansionCoeff_def]
  split_ifs with h
  · exact absurd h hn
  · rfl

/-- Successor evaluation formula for `gammaExpansionCoeff (n + 1)`. -/
theorem gammaExpansionCoeff_succ (n : ℕ) :
    gammaExpansionCoeff (n + 1) =
      gammaSeriesWeight (n + 1) +
        ∑ m₀ ∈ Finset.Icc 1 n, expansionCoeff (n + 1) m₀ * gammaSeriesWeight m₀ := by
  rw [gammaExpansionCoeff_of_ne_zero (Nat.add_one_ne_zero n), Nat.add_sub_cancel]

/-- The `(n + 1) × (n + 1)` Hessenberg matrix whose determinant equals `K_b(n)`. -/
def bernoulliDetMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  Matrix.of fun i j : Fin (n + 1) =>
    if j.val = n then
      if i.val = 0 then 1 else 0
    else if i.val < j.val then 0
    else if i.val = j.val then 1
    else 1 / ((2 * (i.val - j.val) + 1).factorial : ℚ)

/-- Unfolding formula for `bernoulliDetMatrix`. -/
theorem bernoulliDetMatrix_def (n : ℕ) :
    bernoulliDetMatrix n =
      Matrix.of fun i j : Fin (n + 1) =>
        if j.val = n then
          if i.val = 0 then 1 else 0
        else if i.val < j.val then 0
        else if i.val = j.val then 1
        else 1 / ((2 * (i.val - j.val) + 1).factorial : ℚ) := by
  rw [bernoulliDetMatrix]

@[simp]
theorem bernoulliDetMatrix_apply (n : ℕ) (i j : Fin (n + 1)) :
    bernoulliDetMatrix n i j =
      if j.val = n then
        if i.val = 0 then 1 else 0
      else if i.val < j.val then 0
      else if i.val = j.val then 1
      else 1 / ((2 * (i.val - j.val) + 1).factorial : ℚ) := by
  rw [bernoulliDetMatrix_def, Matrix.of_apply]

/-- The `(n + 1) × (n + 1)` Hessenberg matrix whose determinant equals `K_e(n)`. -/
def eulerDetMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  Matrix.of fun i j : Fin (n + 1) =>
    if j.val = n then
      if i.val = 0 then 1 else 0
    else if i.val < j.val then 0
    else if i.val = j.val then 1
    else 1 / ((2 * (i.val - j.val)).factorial : ℚ)

/-- Unfolding formula for `eulerDetMatrix`. -/
theorem eulerDetMatrix_def (n : ℕ) :
    eulerDetMatrix n =
      Matrix.of fun i j : Fin (n + 1) =>
        if j.val = n then
          if i.val = 0 then 1 else 0
        else if i.val < j.val then 0
        else if i.val = j.val then 1
        else 1 / ((2 * (i.val - j.val)).factorial : ℚ) := by
  rw [eulerDetMatrix]

@[simp]
theorem eulerDetMatrix_apply (n : ℕ) (i j : Fin (n + 1)) :
    eulerDetMatrix n i j =
      if j.val = n then
        if i.val = 0 then 1 else 0
      else if i.val < j.val then 0
      else if i.val = j.val then 1
      else 1 / ((2 * (i.val - j.val)).factorial : ℚ) := by
  rw [eulerDetMatrix_def, Matrix.of_apply]

end Papers.arxiv_2512_06028
