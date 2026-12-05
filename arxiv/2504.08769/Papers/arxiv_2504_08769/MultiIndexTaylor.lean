module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dario Izzo, Sebastien Origer, Giacomo
   Acciarini, Francesco Biscani, "High-order expansion of Neural Ordinary Differential Equations
   flows", arXiv:2504.08769 (v1), https://arxiv.org/abs/2504.08769v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Convex.Basic
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Sym.Card
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.GroupTheory.Perm.FiberSubgroup

/-!
# Multi-Index Calculus, ETT Combinatorics, and Multivariate Taylor Expansions

This module develops the multivariate multi-index calculus and Taylor expansion machinery
underlying the Event Transition Tensor (ETT) formalism of Izzo, Origer, Acciarini, and Biscani
(`arXiv:2504.08769v1`):

1. **State-parameter product equivalence** (`stateParamEquiv`): continuous linear equivalence
   between `(TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p)` and
   `TauCeti.CoordinateSpace (n + p)`, with `@[simp]` coordinate projections along `Fin.castAdd`
   and `Fin.natAdd`.
2. **Multi-index algebra on `Fin d → ℕ`** (`multiIndexDeg`, `multiIndexFactorial`,
   `multiIndexMonomial`): multi-index order `|α|`, multi-index factorial `α!`, monomial `δz^α`,
   smoothness `contDiff_multiIndexMonomial`, and the norm bound `|δz^α| ≤ ‖δz‖^|α|`.
3. **Exact ETT multi-index combinatorics** (`multiIndexExactSet`, `multiIndexLeSet`,
   `ettMultiIndexSet`): stars-and-bars count `Nat.choose (d + i - 1) i` for homogeneous degree
   `i`, cumulative hockey-stick count `Nat.choose (d + k) k` for total degree `≤ k`, exact ETT
   count `Nat.choose (n + p + k) k - 1`, and concrete discrepancy witnesses against the closed-form
   expression printed in `main.tex`.
4. **Multi-index partial derivatives and multivariate Taylor polynomials** (`multiIndexToWord`,
   `multiIndexPartial`, `mvTaylorCoeff`, `mvTaylorPoly`, `mvTaylorPolyVec`): monomial
   differentiation, equivalence with Mathlib's `iteratedFDeriv` Taylor expansion, the explicit
   bivariate second-order expansion, quantitative `(k + 1)`-st order Lagrange remainder bounds,
   Peano `o(‖δz‖^k)` characterization, and uniqueness of multivariate Taylor coefficients.

## Main declarations

* `Papers.arxiv_2504_08769.stateParamEquiv`: continuous linear equivalence identifying
  `(x, θ)` with concatenated Euclidean coordinates `[x, θ]`.
* `Papers.arxiv_2504_08769.multiIndexDeg`, `Papers.arxiv_2504_08769.multiIndexFactorial`,
  `Papers.arxiv_2504_08769.multiIndexMonomial`: multi-index degree, factorial, and monomials.
* `Papers.arxiv_2504_08769.multiIndexExactSet`, `Papers.arxiv_2504_08769.multiIndexLeSet`,
  `Papers.arxiv_2504_08769.ettMultiIndexSet`: finite multi-index index sets and exact
  cardinalities (`card_multiIndexExactSet`, `card_multiIndexLeSet`, `card_ettMultiIndexSet`,
  `card_ettMultiIndexSet_eq_sum`, `card_ettMultiIndexSet_eq_factorial`).
* `Papers.arxiv_2504_08769.ett_dim_discrepancy_bivariate`,
  `Papers.arxiv_2504_08769.ett_dim_discrepancy_lotkaVolterra`: exact counterexample witnesses
  for the closed-form ETT count formula.
* `Papers.arxiv_2504_08769.multiIndexToWord`, `Papers.arxiv_2504_08769.multiIndexPartial`,
  `Papers.arxiv_2504_08769.mvTaylorCoeff`, `Papers.arxiv_2504_08769.mvTaylorPoly`,
  `Papers.arxiv_2504_08769.mvTaylorPolyVec`: multi-index partial derivatives and Taylor
  polynomials.
* `Papers.arxiv_2504_08769.mvTaylorPoly_eq_sum_iteratedFDeriv`,
  `Papers.arxiv_2504_08769.mvTaylorPoly_two_bivariate_sub`,
  `Papers.arxiv_2504_08769.abs_sub_mvTaylorPoly_le`,
  `Papers.arxiv_2504_08769.abs_sub_mvTaylorPoly_le_of_contDiffOn`,
  `Papers.arxiv_2504_08769.isLittleO_sub_mvTaylorPoly`,
  `Papers.arxiv_2504_08769.isLittleO_sub_mvTaylorPolyVec`,
  `Papers.arxiv_2504_08769.eq_zero_of_sum_multiIndexLeSet_isLittleO`,
  `Papers.arxiv_2504_08769.eq_mvTaylorCoeff_of_isLittleO`,
  `Papers.arxiv_2504_08769.eq_mvTaylorPoly_of_isLittleO`.

## Source correspondence

From `main.tex` (`arXiv:2504.08769v1`):

* Eq. (4) (`eq:ETT`, lines 165–175): `stateParamEquiv`, `ettMultiIndexSet`,
  `card_ettMultiIndexSet`, `mvTaylorPoly`, `mvTaylorPolyVec`,
  `mvTaylorPoly_eq_sum_iteratedFDeriv`.
* Lines 370–374: `mvTaylorPoly_two_bivariate_sub`.

## Formalization Notes

* `main.tex` lines 170–175 (`arXiv:2504.08769v1`): the closed-form ETT component count
  `\sum_{i=1}^k \binom{n + |\theta| + i - 1}{i} =`
  `\frac{(n + |\theta| + k - 1)!}{k!(n + |\theta| - 1)!}`
  leaves `i` unbound on the right-hand side and omits the cumulative hockey-stick shift and
  `- 1` (the true cardinality of `ettMultiIndexSet (n + p) k` is
  `Nat.choose (n + p + k) k - 1 = (n + p + k)! / (k! (n + p)!) - 1`). Witnessed by
  `ett_dim_discrepancy_bivariate` and `ett_dim_discrepancy_lotkaVolterra`.
-/

public section

open Filter Set Topology
open scoped BigOperators ContDiff Nat

namespace Papers.arxiv_2504_08769

/-! ### 1. State-Parameter Product Equivalence -/

section StateParamEquiv

/-- Canonical continuous linear equivalence identifying `(x, θ)` in
`TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p` with the concatenated vector `[x, θ]`
in `TauCeti.CoordinateSpace (n + p)`. -/
noncomputable def stateParamEquiv (n p : ℕ) :
    (TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace p) ≃L[ℝ]
      TauCeti.CoordinateSpace (n + p) :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := p)).symm

lemma stateParamEquiv_def (n p : ℕ) :
    stateParamEquiv n p = (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := p)).symm := by
  rw [stateParamEquiv]

/-- Evaluation of `stateParamEquiv n p (x, θ)` on a state-block index `Fin.castAdd p i`. -/
@[simp, grind =]
lemma stateParamEquiv_apply_castAdd (n p : ℕ)
    (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (i : Fin n) :
    stateParamEquiv n p (x, θ) (Fin.castAdd p i) = x i := by simp [stateParamEquiv_def]

/-- Evaluation of `stateParamEquiv n p (x, θ)` on a parameter-block index `Fin.natAdd n j`. -/
@[simp, grind =]
lemma stateParamEquiv_apply_natAdd (n p : ℕ)
    (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (j : Fin p) :
    stateParamEquiv n p (x, θ) (Fin.natAdd n j) = θ j := by simp [stateParamEquiv_def]

/-- First (state) block coordinate projection of `(stateParamEquiv n p).symm z`. -/
@[simp, grind =]
lemma stateParamEquiv_symm_fst_apply (n p : ℕ)
    (z : TauCeti.CoordinateSpace (n + p)) (i : Fin n) :
    ((stateParamEquiv n p).symm z).1 i = z (Fin.castAdd p i) := by simp [stateParamEquiv_def]

/-- Second (parameter) block coordinate projection of `(stateParamEquiv n p).symm z`. -/
@[simp, grind =]
lemma stateParamEquiv_symm_snd_apply (n p : ℕ)
    (z : TauCeti.CoordinateSpace (n + p)) (j : Fin p) :
    ((stateParamEquiv n p).symm z).2 j = z (Fin.natAdd n j) := by simp [stateParamEquiv_def]

/-- Coordinatewise characterization of `stateParamEquiv n p (x, θ)` via `Fin.addCases`. -/
lemma stateParamEquiv_apply (n p : ℕ)
    (x : TauCeti.CoordinateSpace n) (θ : TauCeti.CoordinateSpace p) (k : Fin (n + p)) :
    stateParamEquiv n p (x, θ) k = Fin.addCases (fun i ↦ x i) (fun j ↦ θ j) k := by
  induction k using Fin.addCases with
  | left i => simp
  | right j => simp

end StateParamEquiv

/-! ### 2. Multi-Index Algebra on `Fin d → ℕ` -/

section MultiIndexAlgebra

/-- Total order (degree) `|α| = ∑ i, α i` of a multi-index `α : Fin d → ℕ`. -/
def multiIndexDeg {d : ℕ} (α : Fin d → ℕ) : ℕ := ∑ i : Fin d, α i

lemma multiIndexDeg_def {d : ℕ} (α : Fin d → ℕ) :
    multiIndexDeg α = ∑ i : Fin d, α i := by rw [multiIndexDeg]

@[simp, grind =]
lemma multiIndexDeg_zero (d : ℕ) : multiIndexDeg (0 : Fin d → ℕ) = 0 := by
  simp [multiIndexDeg_def]

@[simp, grind =]
lemma multiIndexDeg_add {d : ℕ} (α β : Fin d → ℕ) :
    multiIndexDeg (α + β) = multiIndexDeg α + multiIndexDeg β := by
  simp [multiIndexDeg_def, Finset.sum_add_distrib]

@[simp, grind =]
lemma multiIndexDeg_single {d : ℕ} (i : Fin d) (k : ℕ) :
    multiIndexDeg (Pi.single i k) = k := by simp [multiIndexDeg_def]

lemma multiIndexDeg_eq_zero_iff {d : ℕ} {α : Fin d → ℕ} :
    multiIndexDeg α = 0 ↔ α = 0 := by simp [multiIndexDeg_def, funext_iff]

lemma apply_le_multiIndexDeg {d : ℕ} (α : Fin d → ℕ) (i : Fin d) :
    α i ≤ multiIndexDeg α :=
  Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Multi-index factorial `α! = ∏ i, (α i)!`. -/
def multiIndexFactorial {d : ℕ} (α : Fin d → ℕ) : ℕ := ∏ i : Fin d, (α i).factorial

lemma multiIndexFactorial_def {d : ℕ} (α : Fin d → ℕ) :
    multiIndexFactorial α = ∏ i : Fin d, (α i).factorial := by rw [multiIndexFactorial]

@[simp, grind =]
lemma multiIndexFactorial_zero (d : ℕ) : multiIndexFactorial (0 : Fin d → ℕ) = 1 := by
  simp [multiIndexFactorial_def]

@[simp, grind =]
lemma multiIndexFactorial_single {d : ℕ} (i : Fin d) (k : ℕ) :
    multiIndexFactorial (Pi.single i k) = k.factorial := by
  rw [multiIndexFactorial_def, Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Every multi-index factorial is strictly positive. -/
lemma multiIndexFactorial_pos {d : ℕ} (α : Fin d → ℕ) : 0 < multiIndexFactorial α := by
  rw [multiIndexFactorial_def]; exact Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

/-- Every multi-index factorial is nonzero. -/
lemma multiIndexFactorial_ne_zero {d : ℕ} (α : Fin d → ℕ) : multiIndexFactorial α ≠ 0 :=
  (multiIndexFactorial_pos α).ne'

/-- Multivariate monomial `z^α = ∏ i, (z i) ^ (α i)` on `TauCeti.CoordinateSpace d`. -/
noncomputable def multiIndexMonomial {d : ℕ} (z : TauCeti.CoordinateSpace d)
    (α : Fin d → ℕ) : ℝ := ∏ i : Fin d, (z i) ^ (α i)

lemma multiIndexMonomial_def {d : ℕ} (z : TauCeti.CoordinateSpace d) (α : Fin d → ℕ) :
    multiIndexMonomial z α = ∏ i : Fin d, (z i) ^ (α i) := by rw [multiIndexMonomial]

@[simp, grind =]
lemma multiIndexMonomial_zero_right {d : ℕ} (z : TauCeti.CoordinateSpace d) :
    multiIndexMonomial z 0 = 1 := by simp [multiIndexMonomial_def]

lemma multiIndexMonomial_zero_left {d : ℕ} (α : Fin d → ℕ) :
    multiIndexMonomial (0 : TauCeti.CoordinateSpace d) α = if α = 0 then 1 else 0 := by
  split_ifs with hα
  · subst hα; exact multiIndexMonomial_zero_right _
  · have hne : ∃ i : Fin d, α i ≠ 0 := by by_contra h; push Not at h; exact hα (funext h)
    obtain ⟨i, hi⟩ := hne
    rw [multiIndexMonomial_def]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi])

@[simp]
lemma multiIndexMonomial_add {d : ℕ} (z : TauCeti.CoordinateSpace d) (α β : Fin d → ℕ) :
    multiIndexMonomial z (α + β) = multiIndexMonomial z α * multiIndexMonomial z β := by
  simp [multiIndexMonomial_def, pow_add, Finset.prod_mul_distrib]

@[simp]
lemma multiIndexMonomial_smul {d : ℕ} (c : ℝ) (z : TauCeti.CoordinateSpace d)
    (α : Fin d → ℕ) :
    multiIndexMonomial (c • z) α = c ^ multiIndexDeg α * multiIndexMonomial z α := by
  simp [multiIndexMonomial_def, multiIndexDeg_def, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

@[simp]
lemma multiIndexMonomial_single {d : ℕ} (z : TauCeti.CoordinateSpace d) (i : Fin d) (k : ℕ) :
    multiIndexMonomial z (Pi.single i k) = (z i) ^ k := by
  rw [multiIndexMonomial_def, Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Every multivariate monomial `z ↦ z^α` on `TauCeti.CoordinateSpace d` is smooth of arbitrary
order `k`. -/
theorem contDiff_multiIndexMonomial {d : ℕ} {k : WithTop ℕ∞} (α : Fin d → ℕ) :
    ContDiff ℝ k (fun z : TauCeti.CoordinateSpace d ↦ multiIndexMonomial z α) := by
  simp_rw [multiIndexMonomial_def]
  refine contDiff_prod fun i _ ↦ ?_
  have hcoord : ContDiff ℝ k (fun z : TauCeti.CoordinateSpace d ↦ z i) :=
    (EuclideanSpace.proj i : TauCeti.CoordinateSpace d →L[ℝ] ℝ).contDiff
  exact hcoord.pow (α i)

/-- Pointwise norm bound `|z^α| ≤ ‖z‖^|α|` on `TauCeti.CoordinateSpace d`. -/
theorem abs_multiIndexMonomial_le {d : ℕ} (z : TauCeti.CoordinateSpace d) (α : Fin d → ℕ) :
    |multiIndexMonomial z α| ≤ ‖z‖ ^ multiIndexDeg α := by
  rw [multiIndexMonomial_def, Finset.abs_prod, multiIndexDeg_def]
  calc ∏ i : Fin d, |z i ^ α i| = ∏ i : Fin d, |z i| ^ α i :=
      Finset.prod_congr rfl fun i _ ↦ abs_pow (z i) (α i)
    _ ≤ ∏ i : Fin d, ‖z‖ ^ α i := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ (α i)
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i
    _ = ‖z‖ ^ ∑ i : Fin d, α i := by rw [Finset.prod_pow_eq_pow_sum]

end MultiIndexAlgebra

/-! ### 3. Finite Multi-Index Sets and Exact ETT Combinatorics -/

section MultiIndexCombinatorics

/-- Finite set of all multi-indices `α : Fin d → ℕ` with exact total degree `|α| = i`. -/
def multiIndexExactSet (d i : ℕ) : Finset (Fin d → ℕ) := Finset.finAntidiagonal d i

lemma multiIndexExactSet_def (d i : ℕ) :
    multiIndexExactSet d i = Finset.finAntidiagonal d i := by rw [multiIndexExactSet]

@[simp, grind =]
lemma mem_multiIndexExactSet {d i : ℕ} {α : Fin d → ℕ} :
    α ∈ multiIndexExactSet d i ↔ multiIndexDeg α = i := by
  rw [multiIndexExactSet_def, Finset.mem_finAntidiagonal, multiIndexDeg_def]

private lemma multiIndexExactSet_pairwiseDisjoint (d : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (multiIndexExactSet d) := by
  intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]
  intro α hi hj; rw [mem_multiIndexExactSet] at hi hj; exact hij (hi.symm.trans hj)

/-- Finite set of all multi-indices `α : Fin d → ℕ` with total degree `|α| ≤ k`. -/
def multiIndexLeSet (d k : ℕ) : Finset (Fin d → ℕ) :=
  (Finset.range (k + 1)).biUnion (multiIndexExactSet d)

lemma multiIndexLeSet_def (d k : ℕ) :
    multiIndexLeSet d k = (Finset.range (k + 1)).biUnion (multiIndexExactSet d) := by
  rw [multiIndexLeSet]

@[simp, grind =]
lemma mem_multiIndexLeSet {d k : ℕ} {α : Fin d → ℕ} :
    α ∈ multiIndexLeSet d k ↔ multiIndexDeg α ≤ k := by simp [multiIndexLeSet_def]

/-- Finite set of all nontrivial multi-indices `α : Fin d → ℕ` with `1 ≤ |α| ≤ k`, indexing the
higher-order Event Transition Tensor components. -/
def ettMultiIndexSet (d k : ℕ) : Finset (Fin d → ℕ) :=
  (Finset.Icc 1 k).biUnion (multiIndexExactSet d)

lemma ettMultiIndexSet_def (d k : ℕ) :
    ettMultiIndexSet d k = (Finset.Icc 1 k).biUnion (multiIndexExactSet d) := by
  rw [ettMultiIndexSet]

@[simp, grind =]
lemma mem_ettMultiIndexSet {d k : ℕ} {α : Fin d → ℕ} :
    α ∈ ettMultiIndexSet d k ↔ 1 ≤ multiIndexDeg α ∧ multiIndexDeg α ≤ k := by
  simp [ettMultiIndexSet_def]

lemma zero_notMem_ettMultiIndexSet (d k : ℕ) :
    (0 : Fin d → ℕ) ∉ ettMultiIndexSet d k := by simp

lemma multiIndexLeSet_eq_insert_ettMultiIndexSet (d k : ℕ) :
    multiIndexLeSet d k = insert (0 : Fin d → ℕ) (ettMultiIndexSet d k) := by
  ext α; simp only [mem_multiIndexLeSet, Finset.mem_insert, mem_ettMultiIndexSet,
    ← multiIndexDeg_eq_zero_iff]; omega

private lemma card_multiIndexExactSet_eq_multichoose (d i : ℕ) :
    (multiIndexExactSet d i).card = d.multichoose i := by
  have hpi : multiIndexExactSet d i = Finset.piAntidiag (Finset.univ : Finset (Fin d)) i := by
    ext α; simp [multiIndexDeg_def]
  rw [hpi, ← Finset.map_sym_eq_piAntidiag Finset.univ i, Finset.card_map, Finset.sym_univ,
    ← Fintype.card_coe]
  simpa using Sym.card_sym_eq_multichoose (Fin d) i

/-- Stars-and-bars count for homogeneous multi-indices of degree `i` in `d` variables:
`|(multiIndexExactSet d i)| = Nat.choose (d + i - 1) i`. -/
theorem card_multiIndexExactSet (d i : ℕ) :
    (multiIndexExactSet d i).card = (d + i - 1).choose i := by
  rw [card_multiIndexExactSet_eq_multichoose, Nat.multichoose_eq]

/-- Cumulative hockey-stick count for multi-indices of total degree at most `k` in `d` variables:
`|(multiIndexLeSet d k)| = Nat.choose (d + k) k`. -/
theorem card_multiIndexLeSet (d k : ℕ) :
    (multiIndexLeSet d k).card = (d + k).choose k := by
  rw [multiIndexLeSet_def, Finset.card_biUnion (fun i _ j _ hij ↦
    multiIndexExactSet_pairwiseDisjoint d (Set.mem_univ i) (Set.mem_univ j) hij)]
  simp_rw [card_multiIndexExactSet_eq_multichoose]
  rw [Nat.sum_range_multichoose, Nat.add_comm k d, Nat.choose_symm_add]

/-- Sum-of-degrees ETT component count for `n + p` variables up to order `k`. -/
theorem card_ettMultiIndexSet_eq_sum (n p k : ℕ) :
    (ettMultiIndexSet (n + p) k).card =
      ∑ i ∈ Finset.Icc 1 k, (n + p + i - 1).choose i := by
  rw [ettMultiIndexSet_def, Finset.card_biUnion (fun i _ j _ hij ↦
    multiIndexExactSet_pairwiseDisjoint (n + p) (Set.mem_univ i) (Set.mem_univ j) hij)]
  refine Finset.sum_congr rfl fun i _ ↦ card_multiIndexExactSet (n + p) i

/-- Exact closed-form ETT component count:
`|(ettMultiIndexSet d k)| = Nat.choose (d + k) k - 1`. -/
theorem card_ettMultiIndexSet (d k : ℕ) :
    (ettMultiIndexSet d k).card = (d + k).choose k - 1 := by
  have hle := congrArg Finset.card (multiIndexLeSet_eq_insert_ettMultiIndexSet d k)
  rw [card_multiIndexLeSet, Finset.card_insert_of_notMem (zero_notMem_ettMultiIndexSet d k)] at hle
  omega

/-- Factorial form of the exact ETT component count:
`|(ettMultiIndexSet (n + p) k)| = (n + p + k)! / (k! * (n + p)!) - 1`. -/
theorem card_ettMultiIndexSet_eq_factorial (n p k : ℕ) :
    (ettMultiIndexSet (n + p) k).card =
      (n + p + k)! / (k ! * (n + p)!) - 1 := by
  rw [card_ettMultiIndexSet, Nat.choose_eq_factorial_div_factorial (Nat.le_add_left k (n + p)),
    Nat.add_sub_cancel]

/-- Bivariate (`n = 1, p = 1, k = 2`) counterexample showing that the true ETT count is `5`,
whereas `(n + p + k - 1)! / (k! * (n + p - 1)!)` evaluates to `3`. -/
theorem ett_dim_discrepancy_bivariate :
    (ettMultiIndexSet (1 + 1) 2).card = 5 ∧
      (∑ i ∈ Finset.Icc 1 2, (1 + 1 + i - 1).choose i) = 5 ∧
      (1 + 1 + 2 - 1)! / ((2)! * (1 + 1 - 1)!) = 3 ∧
      (ettMultiIndexSet (1 + 1) 2).card ≠
        (1 + 1 + 2 - 1)! / ((2)! * (1 + 1 - 1)!) := by
  rw [card_ettMultiIndexSet]
  norm_num [Finset.sum_Icc_succ_top, Nat.choose, Nat.factorial]

/-- Lotka–Volterra NeuralODE (`n = 4, p = 18, k = 4`) counterexample showing that the true ETT
count is `14949`, whereas `(4 + 18 + 4 - 1)! / (4! * (4 + 18 - 1)!)` evaluates to `12650`. -/
theorem ett_dim_discrepancy_lotkaVolterra :
    (ettMultiIndexSet (4 + 18) 4).card = 14949 ∧
      (4 + 18 + 4 - 1)! / ((4)! * (4 + 18 - 1)!) = 12650 ∧
      (ettMultiIndexSet (4 + 18) 4).card ≠
        (4 + 18 + 4 - 1)! / ((4)! * (4 + 18 - 1)!) := by
  have h1 : (ettMultiIndexSet (4 + 18) 4).card = 14949 := by
    rw [card_ettMultiIndexSet, show 4 + 18 + 4 = 26 by norm_num,
      Nat.choose_eq_descFactorial_div_factorial]
    norm_num [Nat.descFactorial_succ, Nat.factorial]
  have h2 : (4 + 18 + 4 - 1)! / ((4)! * (4 + 18 - 1)!) = 12650 := by
    rw [show 4 + 18 + 4 - 1 = 25 by norm_num, show 4 + 18 - 1 = 25 - 4 by norm_num,
      ← Nat.choose_eq_factorial_div_factorial (by norm_num),
      Nat.choose_eq_descFactorial_div_factorial]
    norm_num [Nat.descFactorial_succ, Nat.factorial]
  refine ⟨h1, h2, ?_⟩; omega

end MultiIndexCombinatorics

/-! ### 4. Multi-Index Partial Derivatives and Multivariate Taylor Polynomials -/

section LocalIteratedFDeriv

private lemma contDiffAt_iteratedFDerivAlong {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {z : E} (vs : List E) {m : ℕ}
    (hg : ContDiffAt ℝ ((m + vs.length : ℕ) : WithTop ℕ∞) g z) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (TauCeti.iteratedFDerivAlong ℝ vs g) z := by
  induction vs generalizing m with
  | nil => simpa using hg
  | cons v vs ih =>
    have hsucc : ContDiffAt ℝ (((m + 1) + vs.length : ℕ) : WithTop ℕ∞) g z := by
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 vs.length] using hg
    have ih' : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞)
        (TauCeti.iteratedFDerivAlong ℝ vs g) z := ih hsucc
    rw [TauCeti.iteratedFDerivAlong_cons v vs g]
    exact (ih'.fderiv_right (m := m) (by norm_cast)).clm_apply contDiffAt_const

private lemma iteratedFDerivAlong_cons_cons_apply_of_contDiffAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {z : E} (v w : E) (vs : List E)
    (hg : ContDiffAt ℝ ((v :: w :: vs).length : WithTop ℕ∞) g z) :
    TauCeti.iteratedFDerivAlong ℝ (v :: w :: vs) g z =
      fderiv ℝ (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ vs g)) z v w := by
  have h2 : ContDiffAt ℝ (2 : WithTop ℕ∞) (TauCeti.iteratedFDerivAlong ℝ vs g) z :=
    contDiffAt_iteratedFDerivAlong vs
      (by simpa [List.length_cons, Nat.add_comm vs.length 2] using hg)
  have hd : DifferentiableAt ℝ (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ vs g)) z :=
    (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons,
    fderiv_clm_apply hd (differentiableAt_const w)]
  simp

private lemma iteratedFDerivAlong_swap_of_contDiffAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {z : E} (v w : E) (vs : List E)
    (hg : ContDiffAt ℝ ((v :: w :: vs).length : WithTop ℕ∞) g z) :
    TauCeti.iteratedFDerivAlong ℝ (v :: w :: vs) g z =
      TauCeti.iteratedFDerivAlong ℝ (w :: v :: vs) g z := by
  rw [iteratedFDerivAlong_cons_cons_apply_of_contDiffAt v w vs hg,
    iteratedFDerivAlong_cons_cons_apply_of_contDiffAt w v vs (by simpa using hg)]
  have h2 : ContDiffAt ℝ (2 : WithTop ℕ∞) (TauCeti.iteratedFDerivAlong ℝ vs g) z :=
    contDiffAt_iteratedFDerivAlong vs
      (by simpa [List.length_cons, Nat.add_comm vs.length 2] using hg)
  exact (h2.isSymmSndFDerivAt (by simp)) v w

private lemma perm_iteratedFDerivAlong_eq_of_contDiffAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {vs ws : List E} (h : vs.Perm ws) {g : E → F} {z : E}
    (hg : ContDiffAt ℝ (vs.length : WithTop ℕ∞) g z) :
    TauCeti.iteratedFDerivAlong ℝ vs g z = TauCeti.iteratedFDerivAlong ℝ ws g z := by
  induction h generalizing z with
  | nil => rfl
  | @cons v l₁ l₂ _ ih =>
    have hev : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ (l₁.length : WithTop ℕ∞) g y := by
      have hne : ((v :: l₁).length : WithTop ℕ∞) ≠ ∞ := by simp
      filter_upwards [hg.eventually hne] with y hy
      exact hy.of_le (by exact_mod_cast Nat.le_succ l₁.length)
    have hfun : TauCeti.iteratedFDerivAlong ℝ l₁ g =ᶠ[𝓝 z]
        TauCeti.iteratedFDerivAlong ℝ l₂ g :=
      hev.mono fun y hy ↦ ih hy
    rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons_apply,
      hfun.fderiv_eq]
  | swap v w vs => exact (iteratedFDerivAlong_swap_of_contDiffAt v w vs (by simpa using hg)).symm
  | trans h₁₂ _ ih₁ ih₂ =>
    exact (ih₁ hg).trans (ih₂ (h₁₂.length_eq ▸ hg))

private lemma iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_of_contDiffAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {k : ℕ} {z : E} (hg : ContDiffAt ℝ (k : WithTop ℕ∞) g z) (m : Fin k → E) :
    TauCeti.iteratedFDerivAlong ℝ (List.ofFn m) g z = iteratedFDeriv ℝ k g z m := by
  induction k generalizing z with
  | zero => simp [Subsingleton.elim m Fin.elim0]
  | succ k ih =>
    have hev : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ (k : WithTop ℕ∞) g y := by
      have hne : ((k + 1 : ℕ) : WithTop ℕ∞) ≠ ∞ := by simp
      filter_upwards [hg.eventually hne] with y hy
      exact hy.of_le (by exact_mod_cast Nat.le_succ k)
    have hfun : TauCeti.iteratedFDerivAlong ℝ (List.ofFn fun i ↦ m i.succ) g =ᶠ[𝓝 z]
        fun y ↦ iteratedFDeriv ℝ k g y fun i ↦ m i.succ :=
      hev.mono fun y hy ↦ ih hy (fun i ↦ m i.succ)
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k g) z :=
      hg.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
    rw [List.ofFn_succ, TauCeti.iteratedFDerivAlong_cons_apply, hfun.fderiv_eq,
      fderiv_continuousMultilinear_apply_const_apply hdiff, iteratedFDeriv_succ_apply_left]
    rfl

end LocalIteratedFDeriv

section MultiIndexPartial

/-- Canonical word in `List (Fin d)` associated with a multi-index `α : Fin d → ℕ`, obtained by
repeating each coordinate `i ∈ List.finRange d` exactly `α i` times. -/
def multiIndexToWord {d : ℕ} (α : Fin d → ℕ) : List (Fin d) :=
  (List.finRange d).flatMap fun i ↦ List.replicate (α i) i

lemma multiIndexToWord_def {d : ℕ} (α : Fin d → ℕ) :
    multiIndexToWord α = (List.finRange d).flatMap fun i ↦ List.replicate (α i) i := by
  rw [multiIndexToWord]

@[simp]
lemma multiIndexToWord_zero (d : ℕ) : multiIndexToWord (0 : Fin d → ℕ) = [] := by
  simp [multiIndexToWord_def]

/-- The length of `multiIndexToWord α` equals `multiIndexDeg α`. -/
lemma length_multiIndexToWord {d : ℕ} (α : Fin d → ℕ) :
    (multiIndexToWord α).length = multiIndexDeg α := by
  rw [multiIndexToWord_def, List.length_flatMap, multiIndexDeg_def, Fin.sum_univ_def]; simp

private lemma count_flatMap_replicate {d : ℕ} (α : Fin d → ℕ) (i : Fin d) :
    ∀ l : List (Fin d), l.Nodup →
      (l.flatMap fun j ↦ List.replicate (α j) j).count i = if i ∈ l then α i else 0
  | [], _ => by simp
  | j :: js, hnodup => by
    rw [List.nodup_cons] at hnodup
    rw [List.flatMap_cons, List.count_append, count_flatMap_replicate α i js hnodup.2]
    by_cases hij : i = j
    · subst hij; simp [hnodup.1]
    · simp [hij, List.count_replicate, Ne.symm hij]

/-- Coordinate `i` occurs exactly `α i` times in `multiIndexToWord α`. -/
lemma count_multiIndexToWord {d : ℕ} (α : Fin d → ℕ) (i : Fin d) :
    (multiIndexToWord α).count i = α i := by
  rw [multiIndexToWord_def, count_flatMap_replicate α i (List.finRange d) (List.nodup_finRange d)]
  simp

/-- Mixed partial derivative operator `∂^α g` on `TauCeti.CoordinateSpace d`, defined via
`TauCeti.coordinateDeriv (multiIndexToWord α) g`. -/
noncomputable def multiIndexPartial {d : ℕ} (α : Fin d → ℕ)
    (g : TauCeti.CoordinateSpace d → ℝ) (z : TauCeti.CoordinateSpace d) : ℝ :=
  TauCeti.coordinateDeriv (multiIndexToWord α) g z

lemma multiIndexPartial_def {d : ℕ} (α : Fin d → ℕ)
    (g : TauCeti.CoordinateSpace d → ℝ) (z : TauCeti.CoordinateSpace d) :
    multiIndexPartial α g z = TauCeti.coordinateDeriv (multiIndexToWord α) g z := by
  rw [multiIndexPartial]

@[simp]
lemma multiIndexPartial_zero {d : ℕ} (g : TauCeti.CoordinateSpace d → ℝ)
    (z : TauCeti.CoordinateSpace d) : multiIndexPartial 0 g z = g z := by
  simp [multiIndexPartial_def]

private lemma coordinateDeriv_singleton_monomial {d : ℕ} (i : Fin d) (β : Fin d → ℕ) :
    TauCeti.coordinateDeriv [i] (fun z : TauCeti.CoordinateSpace d ↦ multiIndexMonomial z β) =
      (β i : ℝ) • fun z ↦ multiIndexMonomial z (Function.update β i (β i - 1)) := by
  funext z
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have hdiff : DifferentiableAt ℝ (fun y : TauCeti.CoordinateSpace d ↦ multiIndexMonomial y β) z :=
    ((contDiff_multiIndexMonomial (k := 1) β).differentiable one_ne_zero) z
  let e : ℝ → TauCeti.CoordinateSpace d := fun t ↦ z + t • EuclideanSpace.single i 1
  have he0 : e 0 = z := by simp [e]
  have he : HasDerivAt e (EuclideanSpace.single i 1) 0 := by
    simpa [e] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add z
  have hcomp : HasDerivAt (fun t ↦ multiIndexMonomial (e t) β)
      (fderiv ℝ (fun y : TauCeti.CoordinateSpace d ↦ multiIndexMonomial y β) z
        (EuclideanSpace.single i 1)) 0 := by
    have hfd := (he0 ▸ hdiff).hasFDerivAt.comp_hasDerivAt 0 he
    simpa only [Function.comp_def, he0] using hfd
  have hslice : (fun t : ℝ ↦ multiIndexMonomial (e t) β) =
      fun t ↦ (∏ j ∈ Finset.univ.erase i, (z j) ^ (β j)) * (z i + t) ^ (β i) := by
    funext t
    rw [multiIndexMonomial_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hterm : (e t i) ^ (β i) = (z i + t) ^ (β i) := by simp [e]
    have hrest : ∏ j ∈ Finset.univ.erase i, (e t j) ^ (β j) =
        ∏ j ∈ Finset.univ.erase i, (z j) ^ (β j) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [e, (Finset.mem_erase.mp hj).1]
    rw [hterm, hrest, mul_comm]
  let c : ℝ := ∏ j ∈ Finset.univ.erase i, (z j) ^ (β j)
  have hpow : HasDerivAt (fun t ↦ c * (z i + t) ^ (β i))
      (c * ((β i : ℝ) * (z i) ^ (β i - 1))) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ z i + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (z i)
    simpa using (HasDerivAt.fun_pow hlin (β i)).const_mul c
  have hderiv_eq : fderiv ℝ (fun y : TauCeti.CoordinateSpace d ↦ multiIndexMonomial y β) z
      (EuclideanSpace.single i 1) = c * ((β i : ℝ) * (z i) ^ (β i - 1)) := by
    rw [← hcomp.deriv, hslice]; exact hpow.deriv
  rw [hderiv_eq]; simp only [Pi.smul_apply, smul_eq_mul]
  rw [multiIndexMonomial_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hprod_upd : ∏ j ∈ Finset.univ.erase i, (z j) ^ (Function.update β i (β i - 1) j) = c :=
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hprod_upd, Function.update_self]; ring

private lemma coordinateDeriv_replicate_monomial {d : ℕ} (i : Fin d) (k : ℕ) (β : Fin d → ℕ) :
    TauCeti.coordinateDeriv (List.replicate k i)
        (fun z : TauCeti.CoordinateSpace d ↦ multiIndexMonomial z β) =
      (Nat.descFactorial (β i) k : ℝ) •
        fun z ↦ multiIndexMonomial z (Function.update β i (β i - k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, ← List.singleton_append, TauCeti.coordinateDeriv_append, ih,
      TauCeti.coordinateDeriv_const_smul, coordinateDeriv_singleton_monomial, smul_smul,
      Function.update_idem, Function.update_self, Nat.descFactorial_succ, Nat.cast_mul, mul_comm,
      Nat.sub_sub]

private lemma coordinateDeriv_flatMap_replicate_monomial {d : ℕ} (α β : Fin d → ℕ) :
    ∀ l : List (Fin d), l.Nodup →
      TauCeti.coordinateDeriv (l.flatMap fun i ↦ List.replicate (α i) i)
          (fun z : TauCeti.CoordinateSpace d ↦ multiIndexMonomial z β) =
        (∏ i ∈ l.toFinset, (Nat.descFactorial (β i) (α i) : ℝ)) •
          fun z ↦ multiIndexMonomial z (fun j ↦ if j ∈ l then β j - α j else β j)
  | [], _ => by simp
  | i :: ls, hnodup => by
    rw [List.nodup_cons] at hnodup; have hnot : i ∉ ls := hnodup.1
    rw [List.flatMap_cons, TauCeti.coordinateDeriv_append,
      coordinateDeriv_flatMap_replicate_monomial α β ls hnodup.2,
      TauCeti.coordinateDeriv_const_smul, coordinateDeriv_replicate_monomial i (α i)]
    simp only [hnot, ↓reduceIte, smul_smul, List.toFinset_cons,
      Finset.prod_insert (List.mem_toFinset.not.mpr hnot)]
    rw [mul_comm (Nat.descFactorial (β i) (α i) : ℝ)]
    congr 2; ext z; congr 1; ext j
    by_cases hji : j = i
    · subst hji; simp [Function.update_self]
    · simp [hji]

/-- Closed-form evaluation of `multiIndexPartial α` on any monomial `z ↦ multiIndexMonomial z β`. -/
theorem multiIndexPartial_multiIndexMonomial {d : ℕ} (α β : Fin d → ℕ)
    (z : TauCeti.CoordinateSpace d) :
    multiIndexPartial α (fun y ↦ multiIndexMonomial y β) z =
      (∏ i : Fin d, ((β i).descFactorial (α i) : ℝ)) *
        multiIndexMonomial z (fun i ↦ β i - α i) := by
  have h := congrFun
    (coordinateDeriv_flatMap_replicate_monomial α β (List.finRange d) (List.nodup_finRange d)) z
  rw [multiIndexPartial_def, multiIndexToWord_def, h]
  have hfin : (List.finRange d).toFinset = Finset.univ := by ext i; simp
  simp only [Pi.smul_apply, smul_eq_mul, hfin, List.mem_finRange, ↓reduceIte]

/-- Orthonormality of multi-index partial derivatives on monomials at the origin:
`∂^α (z^β)(0) = α!` if `α = β`, and `0` otherwise. -/
theorem multiIndexPartial_multiIndexMonomial_zero {d : ℕ} (α β : Fin d → ℕ) :
    multiIndexPartial α (fun z ↦ multiIndexMonomial z β) 0 =
      if α = β then (multiIndexFactorial α : ℝ) else 0 := by
  rw [multiIndexPartial_multiIndexMonomial, multiIndexMonomial_zero_left]
  by_cases hαβ : α = β
  · subst hαβ
    have h0 : (fun i : Fin d ↦ α i - α i) = 0 := funext fun _ ↦ Nat.sub_self _
    rw [h0]
    simp [Nat.descFactorial_self, multiIndexFactorial_def]
  · rw [ite_eq_right hαβ]
    split_ifs with hsub
    · have hlt : ∃ i : Fin d, β i < α i := by
        by_contra h
        push Not at h
        apply hαβ
        ext i
        have hi1 : α i ≤ β i := h i
        have hi2 : β i - α i = 0 := congrFun hsub i
        omega
      obtain ⟨i, hi⟩ := hlt
      have h0 : ((β i).descFactorial (α i) : ℝ) = 0 := by
        exact_mod_cast Nat.descFactorial_eq_zero_iff_lt.mpr hi
      have hprod : ∏ j : Fin d, ((β j).descFactorial (α j) : ℝ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) h0
      simp [hprod]
    · simp

private lemma multiIndexPartial_add {d : ℕ} (α : Fin d → ℕ)
    {g₁ g₂ : TauCeti.CoordinateSpace d → ℝ} {z₀ : TauCeti.CoordinateSpace d}
    (hg₁ : ContDiffAt ℝ (multiIndexDeg α : WithTop ℕ∞) g₁ z₀)
    (hg₂ : ContDiffAt ℝ (multiIndexDeg α : WithTop ℕ∞) g₂ z₀) :
    multiIndexPartial α (fun z ↦ g₁ z + g₂ z) z₀ =
      multiIndexPartial α g₁ z₀ + multiIndexPartial α g₂ z₀ := by
  rw [multiIndexPartial_def, multiIndexPartial_def, multiIndexPartial_def]
  have hlen : ((multiIndexToWord α).map fun i ↦ (EuclideanSpace.single i (1 : ℝ))).length =
      multiIndexDeg α := by
    rw [List.length_map, length_multiIndexToWord]
  suffices h : ∀ (vs : List (TauCeti.CoordinateSpace d))
      (f₁ f₂ : TauCeti.CoordinateSpace d → ℝ) (z : TauCeti.CoordinateSpace d),
      ContDiffAt ℝ (vs.length : WithTop ℕ∞) f₁ z →
      ContDiffAt ℝ (vs.length : WithTop ℕ∞) f₂ z →
      TauCeti.iteratedFDerivAlong ℝ vs (fun y ↦ f₁ y + f₂ y) z =
        TauCeti.iteratedFDerivAlong ℝ vs f₁ z + TauCeti.iteratedFDerivAlong ℝ vs f₂ z by
    simpa [TauCeti.coordinateDeriv_eq_iteratedFDerivAlong] using
      h ((multiIndexToWord α).map fun i ↦ EuclideanSpace.single i (1 : ℝ)) g₁ g₂ z₀
        (hlen ▸ hg₁) (hlen ▸ hg₂)
  intro vs
  induction vs with
  | nil =>
    intro f₁ f₂ z _ _
    simp only [TauCeti.iteratedFDerivAlong_nil]
  | cons v vs ih =>
    intro f₁ f₂ z hf₁ hf₂
    have hlt : (vs.length : WithTop ℕ∞) < ((v :: vs).length : WithTop ℕ∞) := by
      simp only [List.length_cons]
      norm_cast
      omega
    have hne : ((v :: vs).length : WithTop ℕ∞) ≠ ∞ := by simp
    have hev₁ : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ (vs.length : WithTop ℕ∞) f₁ y :=
      (hf₁.eventually hne).mono fun _ hy ↦ hy.of_le hlt.le
    have hev₂ : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ (vs.length : WithTop ℕ∞) f₂ y :=
      (hf₂.eventually hne).mono fun _ hy ↦ hy.of_le hlt.le
    have hfun : TauCeti.iteratedFDerivAlong ℝ vs (fun y ↦ f₁ y + f₂ y) =ᶠ[𝓝 z]
        fun y ↦ TauCeti.iteratedFDerivAlong ℝ vs f₁ y +
          TauCeti.iteratedFDerivAlong ℝ vs f₂ y :=
      (hev₁.and hev₂).mono fun y hy ↦ ih f₁ f₂ y hy.1 hy.2
    have hlen' : ContDiffAt ℝ ((1 + vs.length : ℕ) : WithTop ℕ∞) f₁ z := by
      simpa [List.length_cons, Nat.add_comm 1] using hf₁
    have hlen'' : ContDiffAt ℝ ((1 + vs.length : ℕ) : WithTop ℕ∞) f₂ z := by
      simpa [List.length_cons, Nat.add_comm 1] using hf₂
    have hd₁ : DifferentiableAt ℝ (TauCeti.iteratedFDerivAlong ℝ vs f₁) z :=
      (contDiffAt_iteratedFDerivAlong vs hlen').differentiableAt one_ne_zero
    have hd₂ : DifferentiableAt ℝ (TauCeti.iteratedFDerivAlong ℝ vs f₂) z :=
      (contDiffAt_iteratedFDerivAlong vs hlen'').differentiableAt one_ne_zero
    rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons_apply,
      TauCeti.iteratedFDerivAlong_cons_apply, hfun.fderiv_eq, fderiv_fun_add hd₁ hd₂]
    rfl

private lemma multiIndexPartial_const_smul {d : ℕ} (α : Fin d → ℕ) (c : ℝ)
    (g : TauCeti.CoordinateSpace d → ℝ) (z : TauCeti.CoordinateSpace d) :
    multiIndexPartial α (fun y ↦ c * g y) z = c * multiIndexPartial α g z := by
  rw [multiIndexPartial_def, multiIndexPartial_def]
  change TauCeti.coordinateDeriv (multiIndexToWord α) (c • g) z = _
  rw [TauCeti.coordinateDeriv_const_smul, Pi.smul_apply, smul_eq_mul]

private lemma multiIndexPartial_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (α : Fin d → ℕ) (f : ι → TauCeti.CoordinateSpace d → ℝ) (z₀ : TauCeti.CoordinateSpace d)
    (hf : ∀ i ∈ s, ContDiffAt ℝ (multiIndexDeg α : WithTop ℕ∞) (f i) z₀) :
    multiIndexPartial α (fun z ↦ ∑ i ∈ s, f i z) z₀ =
      ∑ i ∈ s, multiIndexPartial α (f i) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change TauCeti.coordinateDeriv (multiIndexToWord α) (0 : TauCeti.CoordinateSpace d → ℝ) z₀ = 0
    rw [TauCeti.coordinateDeriv_zero, Pi.zero_apply]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha' : ContDiffAt ℝ (multiIndexDeg α : WithTop ℕ∞) (f a) z₀ :=
      hf a (Finset.mem_insert_self a s)
    have hs' : ContDiffAt ℝ (multiIndexDeg α : WithTop ℕ∞) (fun z ↦ ∑ i ∈ s, f i z) z₀ :=
      ContDiffAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [multiIndexPartial_add α ha' hs', ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

end MultiIndexPartial

/-! ### 5. Multivariate Taylor Coefficients, Polynomials, Remainders, and Uniqueness -/

section MultivariateTaylor

open Finset

/-- Multivariate Taylor coefficient `∂^α g(z₀) / α!` of a scalar map
`g : TauCeti.CoordinateSpace d → ℝ`. -/
noncomputable def mvTaylorCoeff {d : ℕ} (α : Fin d → ℕ)
    (g : TauCeti.CoordinateSpace d → ℝ) (z₀ : TauCeti.CoordinateSpace d) : ℝ :=
  (multiIndexFactorial α : ℝ)⁻¹ * multiIndexPartial α g z₀

lemma mvTaylorCoeff_def {d : ℕ} (α : Fin d → ℕ)
    (g : TauCeti.CoordinateSpace d → ℝ) (z₀ : TauCeti.CoordinateSpace d) :
    mvTaylorCoeff α g z₀ = (multiIndexFactorial α : ℝ)⁻¹ * multiIndexPartial α g z₀ := by
  rw [mvTaylorCoeff]

@[simp, grind =]
lemma mvTaylorCoeff_zero {d : ℕ} (g : TauCeti.CoordinateSpace d → ℝ)
    (z₀ : TauCeti.CoordinateSpace d) : mvTaylorCoeff 0 g z₀ = g z₀ := by simp [mvTaylorCoeff_def]

lemma mvTaylorCoeff_multiIndexMonomial_zero {d : ℕ} (α β : Fin d → ℕ) :
    mvTaylorCoeff α (fun z ↦ multiIndexMonomial z β) 0 = if α = β then 1 else 0 := by
  rw [mvTaylorCoeff_def, multiIndexPartial_multiIndexMonomial_zero]
  split_ifs with h
  · exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (multiIndexFactorial_ne_zero α))
  · simp

/-- Multivariate Taylor polynomial of order `k` of `g : TauCeti.CoordinateSpace d → ℝ`
around `z₀` evaluated at displacement `δz`:
`T_k g(z₀; δz) = g(z₀) + ∑_{1 ≤ |α| ≤ k} (∂^α g(z₀) / α!) δz^α`. -/
noncomputable def mvTaylorPoly {d : ℕ} (k : ℕ)
    (g : TauCeti.CoordinateSpace d → ℝ) (z₀ δz : TauCeti.CoordinateSpace d) : ℝ :=
  g z₀ + ∑ α ∈ ettMultiIndexSet d k, mvTaylorCoeff α g z₀ * multiIndexMonomial δz α

lemma mvTaylorPoly_def {d : ℕ} (k : ℕ)
    (g : TauCeti.CoordinateSpace d → ℝ) (z₀ δz : TauCeti.CoordinateSpace d) :
    mvTaylorPoly k g z₀ δz =
      g z₀ + ∑ α ∈ ettMultiIndexSet d k, mvTaylorCoeff α g z₀ * multiIndexMonomial δz α := by
  rw [mvTaylorPoly]

/-- Equivalent form summing over all multi-indices `|α| ≤ k`. -/
lemma mvTaylorPoly_eq_sum_multiIndexLeSet {d : ℕ} (k : ℕ)
    (g : TauCeti.CoordinateSpace d → ℝ) (z₀ δz : TauCeti.CoordinateSpace d) :
    mvTaylorPoly k g z₀ δz =
      ∑ α ∈ multiIndexLeSet d k, mvTaylorCoeff α g z₀ * multiIndexMonomial δz α := by
  rw [mvTaylorPoly_def, multiIndexLeSet_eq_insert_ettMultiIndexSet,
    Finset.sum_insert (zero_notMem_ettMultiIndexSet d k)]
  simp

@[simp, grind =]
lemma mvTaylorPoly_zero {d : ℕ} (g : TauCeti.CoordinateSpace d → ℝ)
    (z₀ δz : TauCeti.CoordinateSpace d) :
    mvTaylorPoly 0 g z₀ δz = g z₀ := by simp [mvTaylorPoly_def, ettMultiIndexSet_def]

@[simp, grind =]
lemma mvTaylorPoly_at_zero {d : ℕ} (k : ℕ) (g : TauCeti.CoordinateSpace d → ℝ)
    (z₀ : TauCeti.CoordinateSpace d) :
    mvTaylorPoly k g z₀ 0 = g z₀ := by
  rw [mvTaylorPoly_def]
  have hsum : ∑ α ∈ ettMultiIndexSet d k,
      mvTaylorCoeff α g z₀ * multiIndexMonomial (0 : TauCeti.CoordinateSpace d) α = 0 := by
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hne : α ≠ 0 := by intro h0; subst h0; exact zero_notMem_ettMultiIndexSet d k hα
    rw [multiIndexMonomial_zero_left, ite_eq_right hne, mul_zero]
  rw [hsum, add_zero]

/-- Componentwise multivariate Taylor polynomial of order `k` for a vector-valued map
`G : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace q`. -/
noncomputable def mvTaylorPolyVec {d q : ℕ} (k : ℕ)
    (G : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace q)
    (z₀ δz : TauCeti.CoordinateSpace d) : TauCeti.CoordinateSpace q :=
  WithLp.toLp 2 fun j : Fin q ↦ mvTaylorPoly k (fun z ↦ G z j) z₀ δz

lemma mvTaylorPolyVec_def {d q : ℕ} (k : ℕ)
    (G : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace q)
    (z₀ δz : TauCeti.CoordinateSpace d) :
    mvTaylorPolyVec k G z₀ δz =
      WithLp.toLp 2 fun j : Fin q ↦ mvTaylorPoly k (fun z ↦ G z j) z₀ δz := by
  rw [mvTaylorPolyVec]

@[simp, grind =]
lemma mvTaylorPolyVec_apply {d q : ℕ} (k : ℕ)
    (G : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace q)
    (z₀ δz : TauCeti.CoordinateSpace d) (j : Fin q) :
    mvTaylorPolyVec k G z₀ δz j = mvTaylorPoly k (fun z ↦ G z j) z₀ δz := by
  rw [mvTaylorPolyVec_def, PiLp.toLp_apply]

@[simp, grind =]
lemma mvTaylorPolyVec_zero {d q : ℕ}
    (G : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace q)
    (z₀ δz : TauCeti.CoordinateSpace d) :
    mvTaylorPolyVec 0 G z₀ δz = G z₀ := by ext j; simp

@[simp, grind =]
lemma mvTaylorPolyVec_at_zero {d q : ℕ} (k : ℕ)
    (G : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace q)
    (z₀ : TauCeti.CoordinateSpace d) :
    mvTaylorPolyVec k G z₀ 0 = G z₀ := by ext j; simp

private lemma card_fiber_hist_mul_factorial {d m : ℕ} {α : Fin d → ℕ}
    (hα : α ∈ multiIndexExactSet d m) :
    (#(Finset.univ.filter fun w : Fin m → Fin d ↦ (fun i ↦ #{t : Fin m | w t = i}) = α)) *
      multiIndexFactorial α = m ! := by
  have hsum : ∑ i : Fin d, α i = Fintype.card (Fin m) := by
    rw [mem_multiIndexExactSet, multiIndexDeg_def] at hα
    simpa [Fintype.card_fin] using hα
  obtain ⟨w₀, hw₀⟩ := TauCeti.exists_forall_card_filter_eq (α := Fin m) (ι := Fin d) hsum
  have hq : #(Finset.univ.filter fun w : Fin m → Fin d ↦
      (fun i ↦ #{t : Fin m | w t = i}) = α) =
      Nat.card (Equiv.Perm (Fin m) ⧸ TauCeti.fiberSubgroup w₀) := by
    rw [Nat.card_congr (TauCeti.quotientFiberSubgroupEquiv w₀), ← Fintype.card_subtype,
      Nat.card_eq_fintype_card]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun w ↦ ?_)
    rw [funext_iff]
    refine forall_congr' fun i ↦ ?_
    rw [← hw₀ i]
    convert Iff.rfl
  have hfib : Nat.card (TauCeti.fiberSubgroup w₀) = multiIndexFactorial α := by
    rw [TauCeti.natCard_fiberSubgroup w₀, multiIndexFactorial_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hw₀ i]
  rw [hq, ← hfib, ← Subgroup.card_eq_card_quotient_mul_card_subgroup (TauCeti.fiberSubgroup w₀),
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

private lemma sum_exactSet_eq_iteratedFDeriv {d m : ℕ}
    {g : TauCeti.CoordinateSpace d → ℝ} {z₀ : TauCeti.CoordinateSpace d}
    (hg : ContDiffAt ℝ (m : WithTop ℕ∞) g z₀) (δz : TauCeti.CoordinateSpace d) :
    ∑ α ∈ multiIndexExactSet d m, mvTaylorCoeff α g z₀ * multiIndexMonomial δz α =
      (m ! : ℝ)⁻¹ * iteratedFDeriv ℝ m g z₀ (fun _ ↦ δz) := by
  let hist : (Fin m → Fin d) → (Fin d → ℕ) := fun w i ↦ #{t : Fin m | w t = i}
  have hhist_mem : ∀ w ∈ (Finset.univ : Finset (Fin m → Fin d)),
      hist w ∈ multiIndexExactSet d m := by
    intro w _
    rw [mem_multiIndexExactSet, multiIndexDeg_def]
    have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin m)))
      (t := (Finset.univ : Finset (Fin d))) (f := w) (fun _ _ ↦ Finset.mem_univ _)
    simpa [hist, Finset.card_fin] using hsum.symm
  have hterm : ∀ w : Fin m → Fin d,
      iteratedFDeriv ℝ m g z₀ (fun t ↦ δz (w t) • EuclideanSpace.single (w t) (1 : ℝ)) =
        multiIndexPartial (hist w) g z₀ * multiIndexMonomial δz (hist w) := by
    intro w
    have hsmul :
        iteratedFDeriv ℝ m g z₀ (fun t ↦ δz (w t) • EuclideanSpace.single (w t) (1 : ℝ)) =
          (∏ t : Fin m, δz (w t)) *
            iteratedFDeriv ℝ m g z₀ (fun t ↦ EuclideanSpace.single (w t) (1 : ℝ)) := by
      simpa [smul_eq_mul] using
        (iteratedFDeriv ℝ m g z₀).map_smul_univ (fun t ↦ δz (w t))
          (fun t ↦ EuclideanSpace.single (w t) (1 : ℝ))
    have hprod : ∏ t : Fin m, δz (w t) = multiIndexMonomial δz (hist w) := by
      rw [← Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin m)))
        (t := (Finset.univ : Finset (Fin d))) (g := w) (fun _ _ ↦ Finset.mem_univ _),
        multiIndexMonomial_def]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Finset.prod_congr rfl (fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2])]
      simp [hist, Finset.prod_const]
    have hperm_idx : (List.ofFn w).Perm (multiIndexToWord (hist w)) := by
      rw [List.perm_iff_count]
      intro i
      rw [count_multiIndexToWord, List.count_ofFn]
    have hperm_vec :
        ((List.ofFn w).map fun i ↦ EuclideanSpace.single i (1 : ℝ)).Perm
          ((multiIndexToWord (hist w)).map fun i ↦ EuclideanSpace.single i (1 : ℝ)) :=
      hperm_idx.map _
    have hhg : ContDiffAt ℝ
        (((List.ofFn w).map fun i ↦ EuclideanSpace.single i (1 : ℝ)).length : WithTop ℕ∞)
        g z₀ := by
      simpa using hg
    have hderiv :
        iteratedFDeriv ℝ m g z₀ (fun t ↦ EuclideanSpace.single (w t) (1 : ℝ)) =
          multiIndexPartial (hist w) g z₀ := by
      rw [← iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_of_contDiffAt hg,
        show List.ofFn (fun t ↦ EuclideanSpace.single (w t) (1 : ℝ)) =
          (List.ofFn w).map fun i ↦ EuclideanSpace.single i (1 : ℝ) by rw [List.map_ofFn]; rfl,
        perm_iteratedFDerivAlong_eq_of_contDiffAt hperm_vec hhg,
        multiIndexPartial_def, TauCeti.coordinateDeriv_eq_iteratedFDerivAlong]
    rw [hsmul, hprod, hderiv, mul_comm]
  have hdecomp :
      iteratedFDeriv ℝ m g z₀ (fun _ ↦ δz) =
        ∑ w : Fin m → Fin d,
          multiIndexPartial (hist w) g z₀ * multiIndexMonomial δz (hist w) := by
    have hbasis : ∀ t : Fin m,
        δz = ∑ i : Fin d, δz i • EuclideanSpace.single i (1 : ℝ) := fun _ ↦ by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr δz]
      simp
    conv_lhs =>
      rw [show (fun _ : Fin m ↦ δz) = fun _ : Fin m ↦
          ∑ i : Fin d, δz i • EuclideanSpace.single i (1 : ℝ) from funext hbasis]
    rw [(iteratedFDeriv ℝ m g z₀).map_sum_finset]
    refine Finset.sum_congr rfl fun w _ ↦ hterm w
  rw [hdecomp, Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to hhist_mem]
  symm
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hconst :
      ∑ w ∈ Finset.univ.filter (fun w : Fin m → Fin d ↦ hist w = α),
        (m ! : ℝ)⁻¹ * (multiIndexPartial (hist w) g z₀ * multiIndexMonomial δz (hist w)) =
      (#(Finset.univ.filter fun w : Fin m → Fin d ↦ hist w = α) : ℝ) * (m ! : ℝ)⁻¹ *
        (multiIndexPartial α g z₀ * multiIndexMonomial δz α) := by
    rw [Finset.sum_congr rfl (fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2])]
    simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rw [hconst, mvTaylorCoeff_def]
  have hcard : (#(Finset.univ.filter fun w : Fin m → Fin d ↦ hist w = α) : ℝ) *
      (multiIndexFactorial α : ℝ) = (m ! : ℝ) := by
    exact_mod_cast card_fiber_hist_mul_factorial hα
  have hm0 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hfac0 : (multiIndexFactorial α : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (multiIndexFactorial_ne_zero α)
  have hcoef : (#(Finset.univ.filter fun w : Fin m → Fin d ↦ hist w = α) : ℝ) * (m ! : ℝ)⁻¹ =
      (multiIndexFactorial α : ℝ)⁻¹ := by
    field_simp [hm0, hfac0]
    linarith [hcard]
  rw [mul_assoc, ← mul_assoc _ (m ! : ℝ)⁻¹, hcoef]
  ring

/-- **Equivalence with Mathlib's `iteratedFDeriv` Taylor expansion**: for a `C^k` scalar map `g`
at `z₀`, `mvTaylorPoly k g z₀ δz` equals `∑ m ≤ k, (m!)⁻¹ * D^m g(z₀)(δz, ..., δz)`. -/
theorem mvTaylorPoly_eq_sum_iteratedFDeriv {d k : ℕ} {g : TauCeti.CoordinateSpace d → ℝ}
    {z₀ : TauCeti.CoordinateSpace d} (hg : ContDiffAt ℝ k g z₀)
    (δz : TauCeti.CoordinateSpace d) :
    mvTaylorPoly k g z₀ δz =
      ∑ m ∈ Finset.range (k + 1),
        (m ! : ℝ)⁻¹ * iteratedFDeriv ℝ m g z₀ (fun _ ↦ δz) := by
  rw [mvTaylorPoly_eq_sum_multiIndexLeSet, multiIndexLeSet_def,
    Finset.sum_biUnion (fun i _ j _ hij ↦
      multiIndexExactSet_pairwiseDisjoint d (Set.mem_univ i) (Set.mem_univ j) hij)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmk : (m : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by
    exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  exact sum_exactSet_eq_iteratedFDeriv (hg.of_le hmk) δz

/-- Explicit bivariate (`d = 2`) second-order expansion `mvTaylorPoly 2 g z₀ δz - g z₀` in terms of
coordinate partial derivatives `TauCeti.coordinateDeriv`. -/
theorem mvTaylorPoly_two_bivariate_sub {g : TauCeti.CoordinateSpace 2 → ℝ}
    {z₀ : TauCeti.CoordinateSpace 2} (hg : ContDiffAt ℝ 2 g z₀)
    (δz : TauCeti.CoordinateSpace 2) :
    mvTaylorPoly 2 g z₀ δz - g z₀ =
      TauCeti.coordinateDeriv [0] g z₀ * δz 0 +
      TauCeti.coordinateDeriv [1] g z₀ * δz 1 +
      (1 / 2 : ℝ) * (TauCeti.coordinateDeriv [0, 0] g z₀ * (δz 0) ^ 2) +
      TauCeti.coordinateDeriv [0, 1] g z₀ * (δz 0 * δz 1) +
      (1 / 2 : ℝ) * (TauCeti.coordinateDeriv [1, 1] g z₀ * (δz 1) ^ 2) := by
  rw [mvTaylorPoly_eq_sum_iteratedFDeriv hg δz]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
    iteratedFDeriv_zero_apply]
  have hbasis : δz = δz 0 • EuclideanSpace.single 0 (1 : ℝ) +
      δz 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  have h1 : iteratedFDeriv ℝ 1 g z₀ (fun _ ↦ δz) =
      TauCeti.coordinateDeriv [0] g z₀ * δz 0 + TauCeti.coordinateDeriv [1] g z₀ * δz 1 := by
    rw [iteratedFDeriv_one_apply]
    conv_lhs => rw [hbasis]
    simp only [map_add, map_smul, smul_eq_mul]
    have h0' : fderiv ℝ g z₀ (EuclideanSpace.single 0 (1 : ℝ)) =
        TauCeti.coordinateDeriv [0] g z₀ := by
      simp [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    have h1' : fderiv ℝ g z₀ (EuclideanSpace.single 1 (1 : ℝ)) =
        TauCeti.coordinateDeriv [1] g z₀ := by
      simp [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    rw [h0', h1']
    ring
  have h2 : iteratedFDeriv ℝ 2 g z₀ (fun _ ↦ δz) =
      TauCeti.coordinateDeriv [0, 0] g z₀ * (δz 0) ^ 2 +
      2 * (TauCeti.coordinateDeriv [0, 1] g z₀ * (δz 0 * δz 1)) +
      TauCeti.coordinateDeriv [1, 1] g z₀ * (δz 1) ^ 2 := by
    have hof : ∀ a b : Fin 2,
        fderiv ℝ (fderiv ℝ g) z₀ (EuclideanSpace.single a (1 : ℝ))
          (EuclideanSpace.single b (1 : ℝ)) =
          TauCeti.coordinateDeriv [a, b] g z₀ := by
      intro a b
      have htwo := iteratedFDeriv_two_apply (𝕜 := ℝ) g z₀
        ![EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b (1 : ℝ)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at htwo
      rw [← htwo, ← iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_of_contDiffAt hg,
        TauCeti.coordinateDeriv_eq_iteratedFDerivAlong]
      simp [List.ofFn_succ]
    have hsymm : TauCeti.coordinateDeriv [1, 0] g z₀ = TauCeti.coordinateDeriv [0, 1] g z₀ := by
      rw [← hof 1 0, ← hof 0 1]
      exact (hg.isSymmSndFDerivAt (by simp)).eq _ _
    have heval : iteratedFDeriv ℝ 2 g z₀ (fun _ ↦ δz) = fderiv ℝ (fderiv ℝ g) z₀ δz δz := by
      rw [iteratedFDeriv_two_apply]
    rw [heval]
    conv_lhs =>
      rw [hbasis]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hof]
    rw [hsymm]
    ring
  rw [h1, h2]
  norm_num [Nat.factorial]
  ring

private lemma iteratedDeriv_slice_eq {d : ℕ} {g : TauCeti.CoordinateSpace d → ℝ}
    {z₀ δz : TauCeti.CoordinateSpace d} {m : ℕ} {t : ℝ}
    (hg : ContDiffAt ℝ (m : WithTop ℕ∞) g (z₀ + t • δz)) :
    iteratedDeriv m (fun s : ℝ ↦ g (z₀ + s • δz)) t =
      iteratedFDeriv ℝ m g (z₀ + t • δz) (fun _ ↦ δz) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    have hne : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ ∞ := by simp
    have hev_g : ∀ᶠ y in 𝓝 (z₀ + t • δz), ContDiffAt ℝ (m : WithTop ℕ∞) g y :=
      (hg.eventually hne).mono fun _ hy ↦ hy.of_le (by exact_mod_cast Nat.le_succ m)
    have hcont_seg : Continuous (fun s : ℝ ↦ z₀ + s • δz) := by fun_prop
    have hev_t : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ (m : WithTop ℕ∞) g (z₀ + s • δz) :=
      (hcont_seg.continuousAt.tendsto).eventually hev_g
    have hderiv_ev :
        iteratedDeriv m (fun s : ℝ ↦ g (z₀ + s • δz)) =ᶠ[𝓝 t]
          fun s ↦ iteratedFDeriv ℝ m g (z₀ + s • δz) (fun _ ↦ δz) :=
      hev_t.mono fun s hs ↦ ih hs
    rw [iteratedDeriv_succ, hderiv_ev.deriv_eq]
    exact hg.deriv_fderiv_add_smul

/-- Quantitative `(k + 1)`-st order Lagrange remainder bound for `mvTaylorPoly`: if `g` is
`C^(k+1)` at every point of the segment `[z₀, z₀ + δz]` and
`‖iteratedFDeriv ℝ (k + 1) g (z₀ + t • δz)‖ ≤ M` along `t ∈ Icc 0 1`, then
`|g (z₀ + δz) - mvTaylorPoly k g z₀ δz| ≤ M * ‖δz‖ ^ (k + 1) / ((k + 1)!)`. -/
theorem abs_sub_mvTaylorPoly_le {d k : ℕ} {g : TauCeti.CoordinateSpace d → ℝ}
    {z₀ δz : TauCeti.CoordinateSpace d} {M : ℝ}
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g (z₀ + t • δz))
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (k + 1) g (z₀ + t • δz)‖ ≤ M) :
    |g (z₀ + δz) - mvTaylorPoly k g z₀ δz| ≤ M * ‖δz‖ ^ (k + 1) / ((k + 1)! : ℝ) := by
  let ψ : ℝ → ℝ := fun t ↦ g (z₀ + t • δz)
  have hψ : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) ψ t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact (hg t ht).comp t (by fun_prop)
  have hMψ : ∀ t ∈ Set.uIoo (0 : ℝ) 1, |iteratedDeriv (k + 1) ψ t| ≤ M * ‖δz‖ ^ (k + 1) := by
    intro t ht
    rw [Set.uIoo_of_le zero_le_one] at ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    rw [show iteratedDeriv (k + 1) ψ t =
        iteratedFDeriv ℝ (k + 1) g (z₀ + t • δz) (fun _ ↦ δz) from
      iteratedDeriv_slice_eq (hg t ht_icc)]
    calc
      |iteratedFDeriv ℝ (k + 1) g (z₀ + t • δz) (fun _ ↦ δz)|
          = ‖iteratedFDeriv ℝ (k + 1) g (z₀ + t • δz) (fun _ ↦ δz)‖ :=
        (Real.norm_eq_abs _).symm
      _ ≤ ‖iteratedFDeriv ℝ (k + 1) g (z₀ + t • δz)‖ * ∏ _i : Fin (k + 1), ‖δz‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ (k + 1) g (z₀ + t • δz)‖ * ‖δz‖ ^ (k + 1) := by
        simp [Finset.prod_const]
      _ ≤ M * ‖δz‖ ^ (k + 1) := by
        gcongr
        exact hM t ht_icc
  have hpoly : taylorWithinEval ψ k Set.univ 0 1 = mvTaylorPoly k g z₀ δz := by
    have hg0 : ContDiffAt ℝ (k : WithTop ℕ∞) g z₀ := by
      simpa using (hg 0 (Set.left_mem_Icc.mpr zero_le_one)).of_le (by exact_mod_cast k.le_succ)
    rw [mvTaylorPoly_eq_sum_iteratedFDeriv hg0 δz, taylor_within_apply]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hgm : ContDiffAt ℝ (m : WithTop ℕ∞) g (z₀ + (0 : ℝ) • δz) := by
      simpa using hg0.of_le (by exact_mod_cast hmk)
    rw [iteratedDerivWithin_univ, iteratedDeriv_slice_eq hgm]
    simp [smul_eq_mul]
  have hbound := TauCeti.abs_sub_taylorWithinEval_le hψ hMψ
  simpa [ψ, hpoly] using hbound

/-- Convex open-domain version of `abs_sub_mvTaylorPoly_le`. -/
theorem abs_sub_mvTaylorPoly_le_of_contDiffOn {d k : ℕ} {s : Set (TauCeti.CoordinateSpace d)}
    {g : TauCeti.CoordinateSpace d → ℝ} {z₀ δz : TauCeti.CoordinateSpace d} {M : ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) (hz₀ : z₀ ∈ s) (hz₁ : z₀ + δz ∈ s)
    (hg : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g s)
    (hM : ∀ z ∈ s, ‖iteratedFDeriv ℝ (k + 1) g z‖ ≤ M) :
    |g (z₀ + δz) - mvTaylorPoly k g z₀ δz| ≤ M * ‖δz‖ ^ (k + 1) / ((k + 1)! : ℝ) := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, z₀ + t • δz ∈ s := by
    intro t ht
    simpa [sub_eq_add_neg] using hs_conv.add_smul_sub_mem hz₀ hz₁ ht
  exact abs_sub_mvTaylorPoly_le
    (fun t ht ↦ hg.contDiffAt (hs_open.mem_nhds (hseg t ht)))
    (fun t ht ↦ hM _ (hseg t ht))

/-- **Peano remainder characterization**: for a `C^k` scalar map `g` at `z₀`,
`g (z₀ + δz) - mvTaylorPoly k g z₀ δz = o(‖δz‖^k)` as `δz → 0`. -/
theorem isLittleO_sub_mvTaylorPoly {d k : ℕ} {g : TauCeti.CoordinateSpace d → ℝ}
    {z₀ : TauCeti.CoordinateSpace d} (hg : ContDiffAt ℝ k g z₀) :
    (fun δz : TauCeti.CoordinateSpace d ↦ g (z₀ + δz) - mvTaylorPoly k g z₀ δz) =o[𝓝 0]
      fun δz ↦ ‖δz‖ ^ k := by
  cases k with
  | zero =>
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hcont : ContinuousAt (fun δz : TauCeti.CoordinateSpace d ↦ g (z₀ + δz)) 0 := by
      have hadd : ContinuousAt (fun δz : TauCeti.CoordinateSpace d ↦ z₀ + δz) 0 := by fun_prop
      have hg' : ContinuousAt g (z₀ + 0) := by simpa only [add_zero] using hg.continuousAt
      exact hg'.comp hadd
    have hlim : Tendsto (fun δz : TauCeti.CoordinateSpace d ↦ g (z₀ + δz) - g z₀) (𝓝 0) (𝓝 0) := by
      simpa using hcont.tendsto.sub_const (g z₀)
    filter_upwards [Metric.tendsto_nhds.mp hlim c hc] with δz hδz
    simpa [mvTaylorPoly_zero] using hδz.le
  | succ m =>
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hne : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ ∞ := by simp
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp (hg.eventually hne)
    have hcont_fd : ContinuousAt (iteratedFDeriv ℝ (m + 1) g) z₀ :=
      hg.continuousAt_iteratedFDeriv (le_rfl)
    let ε : ℝ := c * ((m + 1)! : ℝ)
    have hε : 0 < ε := mul_pos hc (by positivity)
    obtain ⟨r₂, hr₂, hball₂⟩ :=
      Metric.mem_nhds_iff.mp (Metric.tendsto_nhds.mp hcont_fd.tendsto ε hε)
    let δ : ℝ := min r₁ r₂
    have hδ : 0 < δ := lt_min hr₁ hr₂
    filter_upwards [Metric.ball_mem_nhds (0 : TauCeti.CoordinateSpace d) hδ] with δz hδz
    have hnorm_δz : ‖δz‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hδz
    have hseg₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) g (z₀ + t • δz) := by
      intro t ht
      apply hball₁
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
        (hnorm_δz.trans_le (min_le_left _ _))
    have hseg₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ (m + 1) g (z₀ + t • δz) - iteratedFDeriv ℝ (m + 1) g z₀‖ ≤ ε := by
      intro t ht
      have hmem : z₀ + t • δz ∈ Metric.ball z₀ r₂ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
          (hnorm_δz.trans_le (min_le_right _ _))
      have hlt : dist (iteratedFDeriv ℝ (m + 1) g (z₀ + t • δz))
          (iteratedFDeriv ℝ (m + 1) g z₀) < ε := hball₂ hmem
      rw [dist_eq_norm] at hlt
      exact hlt.le
    have h_taylor := map_add_eq_sum_add_integral_iteratedFDeriv (n := m) (x := z₀) (y := δz)
      (fun t ht ↦ hseg₁ t ht)
    have hpoly_m :
        ∑ j ∈ Finset.range (m + 1), (j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j g z₀ (fun _ ↦ δz) =
          mvTaylorPoly (m + 1) g z₀ δz -
            ((m + 1)! : ℝ)⁻¹ * iteratedFDeriv ℝ (m + 1) g z₀ (fun _ ↦ δz) := by
      conv_rhs => rw [mvTaylorPoly_eq_sum_iteratedFDeriv hg δz, Finset.sum_range_succ]
      simp [smul_eq_mul]
    have hint_pow : ∫ t in (0 : ℝ)..1, (1 - t) ^ m = ((m : ℝ) + 1)⁻¹ := by
      simp [intervalIntegral.integral_comp_sub_left fun t : ℝ ↦ t ^ m]
    have hint_const :
        ((m + 1)! : ℝ)⁻¹ * iteratedFDeriv ℝ (m + 1) g z₀ (fun _ ↦ δz) =
          (m ! : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
            (1 - t) ^ m • iteratedFDeriv ℝ (m + 1) g z₀ (fun _ ↦ δz) := by
      rw [intervalIntegral.integral_smul_const, hint_pow, smul_eq_mul, smul_eq_mul,
        Nat.factorial_succ, Nat.cast_mul, mul_inv]
      push_cast
      ring
    have hcont_fd_seg : ContinuousOn
        (fun t : ℝ ↦ iteratedFDeriv ℝ (m + 1) g (z₀ + t • δz)) (Set.Icc 0 1) := by
      intro t ht
      have hc_at : ContinuousAt (iteratedFDeriv ℝ (m + 1) g) (z₀ + t • δz) :=
        (hseg₁ t ht).continuousAt_iteratedFDeriv (le_rfl)
      have hseg_at : ContinuousAt (fun s : ℝ ↦ z₀ + s • δz) t := by fun_prop
      exact ContinuousWithinAt.comp hc_at.continuousWithinAt hseg_at.continuousWithinAt
        (Set.mapsTo_univ _ _)
    have hint_seg : IntervalIntegrable
        (fun t : ℝ ↦ (1 - t) ^ m • iteratedFDeriv ℝ (m + 1) g (z₀ + t • δz) (fun _ ↦ δz))
        MeasureTheory.volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
      let evalδ := ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin (m + 1) ↦ TauCeti.CoordinateSpace d) ℝ (fun _ ↦ δz)
      exact ((by fun_prop : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ m) (Set.Icc 0 1)).smul
        (evalδ.continuous.comp_continuousOn hcont_fd_seg)).integrableOn_Icc
    have hint_c : IntervalIntegrable
        (fun t : ℝ ↦ (1 - t) ^ m • iteratedFDeriv ℝ (m + 1) g z₀ (fun _ ↦ δz))
        MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦
        (1 - t) ^ m • iteratedFDeriv ℝ (m + 1) g z₀ (fun _ ↦ δz)).intervalIntegrable 0 1
    have hdiff_eq :
        g (z₀ + δz) - mvTaylorPoly (m + 1) g z₀ δz =
          (m ! : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1,
            (1 - t) ^ m * (iteratedFDeriv ℝ (m + 1) g (z₀ + t • δz) (fun _ ↦ δz) -
              iteratedFDeriv ℝ (m + 1) g z₀ (fun _ ↦ δz)) := by
      rw [h_taylor, hpoly_m, hint_const]
      let I₁ := ∫ t in (0 : ℝ)..1,
        (1 - t) ^ m • iteratedFDeriv ℝ (m + 1) g (z₀ + t • δz) (fun _ ↦ δz)
      let I₂ := ∫ t in (0 : ℝ)..1, (1 - t) ^ m • iteratedFDeriv ℝ (m + 1) g z₀ (fun _ ↦ δz)
      have hlin : (mvTaylorPoly (m + 1) g z₀ δz - (m ! : ℝ)⁻¹ • I₂) + (m ! : ℝ)⁻¹ • I₁ -
          mvTaylorPoly (m + 1) g z₀ δz = (m ! : ℝ)⁻¹ * (I₁ - I₂) := by
        simp only [smul_eq_mul]; ring
      change (mvTaylorPoly (m + 1) g z₀ δz - (m ! : ℝ)⁻¹ • I₂) + (m ! : ℝ)⁻¹ • I₁ -
          mvTaylorPoly (m + 1) g z₀ δz = _
      rw [hlin, show I₁ - I₂ = ∫ t in (0 : ℝ)..1,
          ((1 - t) ^ m • iteratedFDeriv ℝ (m + 1) g (z₀ + t • δz) (fun _ ↦ δz) -
           (1 - t) ^ m • iteratedFDeriv ℝ (m + 1) g z₀ (fun _ ↦ δz)) from
        (intervalIntegral.integral_sub hint_seg hint_c).symm]
      congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_; simp only [smul_eq_mul]; ring
    have h_int_bound :
        ‖∫ t in (0 : ℝ)..1,
            (1 - t) ^ m * (iteratedFDeriv ℝ (m + 1) g (z₀ + t • δz) (fun _ ↦ δz) -
              iteratedFDeriv ℝ (m + 1) g z₀ (fun _ ↦ δz))‖ ≤
          ∫ t in (0 : ℝ)..1, (1 - t) ^ m * (ε * ‖δz‖ ^ (m + 1)) := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
        ((by fun_prop : Continuous fun t : ℝ ↦
          (1 - t) ^ m * (ε * ‖δz‖ ^ (m + 1))).intervalIntegrable 0 1)
      filter_upwards with t ht
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have h1t : 0 ≤ (1 - t) ^ m := pow_nonneg (sub_nonneg.mpr ht_icc.2) m
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1t]
      refine mul_le_mul_of_nonneg_left ?_ h1t
      have hsub :
          iteratedFDeriv ℝ (m + 1) g (z₀ + t • δz) (fun _ ↦ δz) -
            iteratedFDeriv ℝ (m + 1) g z₀ (fun _ ↦ δz) =
          (iteratedFDeriv ℝ (m + 1) g (z₀ + t • δz) -
            iteratedFDeriv ℝ (m + 1) g z₀) (fun _ ↦ δz) := rfl
      rw [← Real.norm_eq_abs, hsub]
      calc ‖(iteratedFDeriv ℝ (m + 1) g (z₀ + t • δz) -
              iteratedFDeriv ℝ (m + 1) g z₀) (fun _ ↦ δz)‖
          ≤ ‖iteratedFDeriv ℝ (m + 1) g (z₀ + t • δz) -
              iteratedFDeriv ℝ (m + 1) g z₀‖ * ∏ _i : Fin (m + 1), ‖δz‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ (m + 1) g (z₀ + t • δz) -
              iteratedFDeriv ℝ (m + 1) g z₀‖ * ‖δz‖ ^ (m + 1) := by simp [Finset.prod_const]
        _ ≤ ε * ‖δz‖ ^ (m + 1) := by gcongr; exact hseg₂ t ht_icc
    have h_rhs :
        (m ! : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ m * (ε * ‖δz‖ ^ (m + 1)) =
          c * ‖δz‖ ^ (m + 1) := by
      rw [intervalIntegral.integral_mul_const, hint_pow]
      have hm0 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      simp only [ε, Nat.factorial_succ, Nat.cast_mul]; push_cast; field_simp [hm0, hm1]
    rw [hdiff_eq, norm_mul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    calc (m ! : ℝ)⁻¹ *
          ‖∫ t in (0 : ℝ)..1,
            (1 - t) ^ m * (iteratedFDeriv ℝ (m + 1) g (z₀ + t • δz) (fun _ ↦ δz) -
              iteratedFDeriv ℝ (m + 1) g z₀ (fun _ ↦ δz))‖
        ≤ (m ! : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ m * (ε * ‖δz‖ ^ (m + 1)) := by gcongr
      _ = c * ‖δz‖ ^ (m + 1) := h_rhs

/-- Vector-valued Peano remainder characterization for `mvTaylorPolyVec`. -/
theorem isLittleO_sub_mvTaylorPolyVec {d q k : ℕ}
    {G : TauCeti.CoordinateSpace d → TauCeti.CoordinateSpace q}
    {z₀ : TauCeti.CoordinateSpace d} (hG : ContDiffAt ℝ k G z₀) :
    (fun δz : TauCeti.CoordinateSpace d ↦ G (z₀ + δz) - mvTaylorPolyVec k G z₀ δz) =o[𝓝 0]
      fun δz ↦ ‖δz‖ ^ k := by
  have hcomp : ∀ j : Fin q,
      (fun δz : TauCeti.CoordinateSpace d ↦
        G (z₀ + δz) j - mvTaylorPoly k (fun z ↦ G z j) z₀ δz) =o[𝓝 0]
        fun δz ↦ ‖δz‖ ^ k := fun j ↦
    isLittleO_sub_mvTaylorPoly
      ((EuclideanSpace.proj j : TauCeti.CoordinateSpace q →L[ℝ] ℝ).contDiff.contDiffAt.comp z₀ hG)
  have hsum : (fun δz : TauCeti.CoordinateSpace d ↦
      ∑ j : Fin q, |G (z₀ + δz) j - mvTaylorPoly k (fun z ↦ G z j) z₀ δz|) =o[𝓝 0]
      fun δz ↦ ‖δz‖ ^ k := by
    have h0 := Asymptotics.IsLittleO.sum (s := (Finset.univ : Finset (Fin q)))
      (fun j _ ↦ (hcomp j).norm_left)
    have h0' : (fun δz : TauCeti.CoordinateSpace d ↦
        (∑ j : Fin q, fun x : TauCeti.CoordinateSpace d ↦
          ‖G (z₀ + x) j - mvTaylorPoly k (fun z ↦ G z j) z₀ x‖) δz) =o[𝓝 0]
        fun δz ↦ ‖δz‖ ^ k := h0
    simpa only [Finset.sum_apply, Real.norm_eq_abs] using h0'
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans_isLittleO hsum
  filter_upwards with δz
  rw [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  let r : TauCeti.CoordinateSpace q := G (z₀ + δz) - mvTaylorPolyVec k G z₀ δz
  have hr_eq : r = ∑ j : Fin q, r j • EuclideanSpace.single j (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin q) ℝ).sum_repr r]; simp
  calc ‖r‖ = ‖∑ j : Fin q, r j • EuclideanSpace.single j (1 : ℝ)‖ := by rw [← hr_eq]
    _ ≤ ∑ j : Fin q, ‖r j • EuclideanSpace.single j (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ j : Fin q, |G (z₀ + δz) j - mvTaylorPoly k (fun z ↦ G z j) z₀ δz| := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]; simp [r]

/-- **Vanishing of multivariate polynomials with `o(‖δz‖^k)` decay**: if a polynomial of total
degree `≤ k` satisfies `∑_{|α| ≤ k} c α * δz^α = o(‖δz‖^k)` as `δz → 0`, then `c α = 0` for
every `|α| ≤ k`. -/
theorem eq_zero_of_sum_multiIndexLeSet_isLittleO {d k : ℕ} {c : (Fin d → ℕ) → ℝ}
    (hlo : (fun δz : TauCeti.CoordinateSpace d ↦
      ∑ α ∈ multiIndexLeSet d k, c α * multiIndexMonomial δz α) =o[𝓝 0]
      fun δz ↦ ‖δz‖ ^ k) :
    ∀ α ∈ multiIndexLeSet d k, c α = 0 := by
  let P : TauCeti.CoordinateSpace d → ℝ :=
    fun δz ↦ ∑ β ∈ multiIndexLeSet d k, c β * multiIndexMonomial δz β
  have hdeg : ∀ m : ℕ, ∀ α ∈ multiIndexLeSet d k, multiIndexDeg α = m → c α = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro α hα hαm
      have hmk : m ≤ k := hαm ▸ (mem_multiIndexLeSet.mp hα)
      have hzero_hom : ∀ v : TauCeti.CoordinateSpace d,
          ∑ β ∈ multiIndexExactSet d m, c β * multiIndexMonomial v β = 0 := by
        intro v
        have hpow_O : (fun δz : TauCeti.CoordinateSpace d ↦ ‖δz‖ ^ k) =O[𝓝 0]
            fun δz ↦ ‖δz‖ ^ m := by
          refine Asymptotics.IsBigO.of_bound 1 ?_
          filter_upwards [Metric.ball_mem_nhds (0 : TauCeti.CoordinateSpace d) one_pos] with δz hδz
          have hle1 : ‖δz‖ ≤ 1 := by
            have := Metric.mem_ball.mp hδz; rw [dist_zero_right] at this; exact this.le
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
            Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), one_mul]
          exact pow_le_pow_of_le_one (norm_nonneg _) hle1 hmk
        have hlo_t : (fun t : ℝ ↦ P (t • v)) =o[𝓝[≠] (0 : ℝ)] fun t ↦ ‖t • v‖ ^ m :=
          (hlo.trans_isBigO hpow_O).comp_tendsto
            (((continuous_id.smul continuous_const).continuousAt (x := 0)).tendsto.mono_left
              nhdsWithin_le_nhds |>.trans_eq (by simp))
        have hlim0 : Tendsto (fun t : ℝ ↦ P (t • v) / t ^ m) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
          rw [Metric.tendsto_nhds]; intro ε hε
          let ε' : ℝ := ε / (‖v‖ ^ m + 1)
          have hε' : 0 < ε' := div_pos hε (by positivity)
          rw [Asymptotics.isLittleO_iff] at hlo_t
          filter_upwards [hlo_t hε', self_mem_nhdsWithin] with t ht htnz
          have ht_pos : 0 < |t| ^ m := pow_pos (abs_pos.mpr htnz) m
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
            norm_smul, Real.norm_eq_abs, mul_pow] at ht
          rw [Real.dist_eq, sub_zero, abs_div, abs_pow, div_lt_iff₀ ht_pos]
          calc |P (t • v)| ≤ ε' * (|t| ^ m * ‖v‖ ^ m) := ht
            _ = (ε' * ‖v‖ ^ m) * |t| ^ m := by ring
            _ < ε * |t| ^ m := by
              refine mul_lt_mul_of_pos_right ?_ ht_pos
              rw [show ε' * ‖v‖ ^ m = ε * (‖v‖ ^ m / (‖v‖ ^ m + 1)) by simp [ε']; ring]
              exact mul_lt_of_lt_one_right hε (by rw [div_lt_one (by positivity)]; linarith)
        let Q : ℝ → ℝ := fun t ↦ ∑ β ∈ multiIndexLeSet d k,
          if m ≤ multiIndexDeg β then
            c β * t ^ (multiIndexDeg β - m) * multiIndexMonomial v β
          else 0
        have hev_eq : (fun t : ℝ ↦ P (t • v) / t ^ m) =ᶠ[𝓝[≠] (0 : ℝ)] Q := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          simp only [P, Q, Finset.sum_div]
          refine Finset.sum_congr rfl fun β hβ ↦ ?_
          split_ifs with hbm
          · rw [multiIndexMonomial_smul]
            obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hbm
            have htp : t ^ multiIndexDeg β / t ^ m = t ^ (multiIndexDeg β - m) := by
              rw [hr, pow_add, Nat.add_sub_cancel_left]; field_simp [pow_ne_zero m ht]
            rw [show c β * (t ^ multiIndexDeg β * multiIndexMonomial v β) / t ^ m =
                c β * (t ^ multiIndexDeg β / t ^ m) * multiIndexMonomial v β by ring, htp]
          · rw [ih (multiIndexDeg β) (Nat.lt_of_not_le hbm) β hβ rfl, zero_mul, zero_div]
        have hQ0 : Q 0 = ∑ β ∈ multiIndexExactSet d m, c β * multiIndexMonomial v β := by
          have hsub_set : multiIndexExactSet d m ⊆ multiIndexLeSet d k := fun β hβ ↦
            mem_multiIndexLeSet.mpr ((mem_multiIndexExactSet.mp hβ) ▸ hmk)
          have hsum_filt : ∑ β ∈ multiIndexLeSet d k,
              (if multiIndexDeg β = m then c β * multiIndexMonomial v β else 0) =
              ∑ β ∈ multiIndexExactSet d m, c β * multiIndexMonomial v β := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext β; simp only [Finset.mem_filter, mem_multiIndexExactSet, and_iff_right_iff_imp]
            intro h; exact hsub_set (mem_multiIndexExactSet.mpr h)
          rw [← hsum_filt]; dsimp only [Q]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          by_cases hbm : m ≤ multiIndexDeg β
          · by_cases hbeq : multiIndexDeg β = m
            · simp [hbeq]
            · simp [hbm, hbeq, zero_pow (by omega : multiIndexDeg β - m ≠ 0)]
          · have hne : multiIndexDeg β ≠ m := by omega
            simp [hbm, hne]
        have hcontQ : Continuous Q := by
          have hsum_cont : ∀ s : Finset (Fin d → ℕ), Continuous fun t : ℝ ↦ ∑ β ∈ s,
              if m ≤ multiIndexDeg β then
                c β * t ^ (multiIndexDeg β - m) * multiIndexMonomial v β
              else 0 := by
            intro s; induction s using Finset.induction_on with
            | empty => simp only [Finset.sum_empty]; exact continuous_const
            | insert a s ha ihs =>
              simp only [Finset.sum_insert ha]
              refine Continuous.add ?_ ihs
              by_cases hbm : m ≤ multiIndexDeg a
              · simp only [hbm, ↓reduceIte]; fun_prop
              · simp only [hbm, ↓reduceIte]; exact continuous_const
          exact hsum_cont (multiIndexLeSet d k)
        have hlim_poly : Tendsto (fun t : ℝ ↦ P (t • v) / t ^ m) (𝓝[≠] (0 : ℝ)) (𝓝 (Q 0)) :=
          Tendsto.congr' hev_eq.symm
            ((hcontQ.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
        exact hQ0 ▸ tendsto_nhds_unique hlim_poly hlim0
      have hpart := congrArg (fun f : TauCeti.CoordinateSpace d → ℝ ↦ multiIndexPartial α f 0)
        (funext hzero_hom)
      have hrhs0 : multiIndexPartial α (fun _ : TauCeti.CoordinateSpace d ↦ (0 : ℝ)) 0 = 0 := by
        rw [multiIndexPartial_def]
        change
          TauCeti.coordinateDeriv (multiIndexToWord α) (0 : TauCeti.CoordinateSpace d → ℝ) 0 = 0
        rw [TauCeti.coordinateDeriv_zero, Pi.zero_apply]
      rw [hrhs0] at hpart
      have hcd : ∀ β ∈ multiIndexExactSet d m,
          ContDiffAt ℝ (multiIndexDeg α : WithTop ℕ∞)
            (fun v : TauCeti.CoordinateSpace d ↦ c β * multiIndexMonomial v β) 0 := fun β _ ↦
        (contDiff_const.mul (contDiff_multiIndexMonomial β)).contDiffAt
      rw [multiIndexPartial_finset_sum (multiIndexExactSet d m) α _ 0 hcd] at hpart
      have hpart' : ∑ β ∈ multiIndexExactSet d m,
          c β * multiIndexPartial α (fun v ↦ multiIndexMonomial v β) 0 = 0 := by
        simpa only [multiIndexPartial_const_smul] using hpart
      simp_rw [multiIndexPartial_multiIndexMonomial_zero] at hpart'
      rw [Finset.sum_eq_single α] at hpart'
      · simp only [↓reduceIte, mul_eq_zero] at hpart'
        exact hpart'.resolve_right (Nat.cast_ne_zero.mpr (multiIndexFactorial_ne_zero α))
      · intro β _ hβα; simp [hβα.symm]
      · intro hnot; exact absurd (mem_multiIndexExactSet.mpr hαm) hnot
  intro α hα; exact hdeg (multiIndexDeg α) α hα rfl

/-- **Uniqueness of multivariate Taylor coefficients**: if a `C^k` scalar map `g` at `z₀` admits
a degree-`≤ k` polynomial approximation with `o(‖δz‖^k)` error at `δz = 0`, then its coefficients
equal `mvTaylorCoeff α g z₀`. -/
theorem eq_mvTaylorCoeff_of_isLittleO {d k : ℕ} {g : TauCeti.CoordinateSpace d → ℝ}
    {z₀ : TauCeti.CoordinateSpace d} (hg : ContDiffAt ℝ k g z₀) {c : (Fin d → ℕ) → ℝ}
    (hlo : (fun δz : TauCeti.CoordinateSpace d ↦
      g (z₀ + δz) - ∑ α ∈ multiIndexLeSet d k, c α * multiIndexMonomial δz α) =o[𝓝 0]
      fun δz ↦ ‖δz‖ ^ k) :
    ∀ α ∈ multiIndexLeSet d k, c α = mvTaylorCoeff α g z₀ := by
  have hdiff : (fun δz : TauCeti.CoordinateSpace d ↦
      ∑ α ∈ multiIndexLeSet d k, (mvTaylorCoeff α g z₀ - c α) * multiIndexMonomial δz α) =o[𝓝 0]
      fun δz ↦ ‖δz‖ ^ k := by
    have hsub := hlo.sub (isLittleO_sub_mvTaylorPoly hg)
    have heq : (fun δz : TauCeti.CoordinateSpace d ↦
        (g (z₀ + δz) - ∑ α ∈ multiIndexLeSet d k, c α * multiIndexMonomial δz α) -
          (g (z₀ + δz) - mvTaylorPoly k g z₀ δz)) =
        fun δz ↦ ∑ α ∈ multiIndexLeSet d k,
          (mvTaylorCoeff α g z₀ - c α) * multiIndexMonomial δz α := by
      ext δz
      rw [mvTaylorPoly_eq_sum_multiIndexLeSet]
      have hsub_sum :
          (g (z₀ + δz) - ∑ α ∈ multiIndexLeSet d k, c α * multiIndexMonomial δz α) -
            (g (z₀ + δz) -
              ∑ α ∈ multiIndexLeSet d k, mvTaylorCoeff α g z₀ * multiIndexMonomial δz α) =
          (∑ α ∈ multiIndexLeSet d k, mvTaylorCoeff α g z₀ * multiIndexMonomial δz α) -
            (∑ α ∈ multiIndexLeSet d k, c α * multiIndexMonomial δz α) := by ring
      rw [hsub_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_; ring
    rwa [heq] at hsub
  intro α hα; have h0 := eq_zero_of_sum_multiIndexLeSet_isLittleO hdiff α hα; linarith

/-- **Uniqueness of the multivariate Taylor polynomial**: if `g` is `C^k` at `z₀` and `P` is a
degree-`≤ k` polynomial matching `g (z₀ + δz)` up to `o(‖δz‖^k)`, then `P = mvTaylorPoly k g z₀`. -/
theorem eq_mvTaylorPoly_of_isLittleO {d k : ℕ} {g : TauCeti.CoordinateSpace d → ℝ}
    {z₀ : TauCeti.CoordinateSpace d} (hg : ContDiffAt ℝ k g z₀) {c : (Fin d → ℕ) → ℝ}
    (hlo : (fun δz : TauCeti.CoordinateSpace d ↦
      g (z₀ + δz) - ∑ α ∈ multiIndexLeSet d k, c α * multiIndexMonomial δz α) =o[𝓝 0]
      fun δz ↦ ‖δz‖ ^ k) :
    ∀ δz : TauCeti.CoordinateSpace d,
      (∑ α ∈ multiIndexLeSet d k, c α * multiIndexMonomial δz α) = mvTaylorPoly k g z₀ δz := by
  have hc := eq_mvTaylorCoeff_of_isLittleO hg hlo
  intro δz; rw [mvTaylorPoly_eq_sum_multiIndexLeSet]
  exact Finset.sum_congr rfl fun α hα ↦ by rw [hc α hα]

end MultivariateTaylor

end Papers.arxiv_2504_08769
