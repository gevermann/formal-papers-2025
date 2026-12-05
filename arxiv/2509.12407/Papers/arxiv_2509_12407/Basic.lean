module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Catanzaro, Rajat Subhra Hazra,
   Diego Garlaschelli, "Spectra of random graphs with discrete scale invariance",
   arXiv:2509.12407, https://arxiv.org/abs/2509.12407. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import PaperLib.Probability.RandomMatrix.EvenWalkComparison
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import TauCeti.Probability.Distributions.Pareto.Quantile

import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Multi-Scale Random Graph Model, Coarse-Graining, and Quenched Matrix Decomposition

This module formalizes the foundational objects and exact finite-`n` probabilistic and algebraic
properties of the annealed Multi-Scale Model (MSM) of random graphs with discrete scale invariance
(`arXiv:2509.12407`, `IDRM.tex`, Section "Results: Model definition
and matrix decomposition" and "Realized versus expected matrix", proved under standard Lean
axioms):

1. **MSM connection probability and exact coarse-graining invariance**:
   `msmLinkProb ε x y = 1 - exp (-ε * x * y)` and the exact multiplicative no-edge block identity
   `1 - ∏_{i ∈ I, j ∈ J} (1 - msmLinkProb ε (x i) (x j))`
   `= msmLinkProb ε (∑_{i ∈ I} x i) (∑_{j ∈ J} x j)`.
2. **Expected adjacency matrix `P` and equal-weight vertex symmetry**:
   `msmExpectedMatrix ε x`, symmetry, zero diagonal, entry bounds in `[0, 1)`, equal-weight
   eigenvector symmetry for `μ ≠ -msmLinkProb ε (x i) (x i)`, and a genuine MSM counterexample
   refuting unconditional equal-weight eigenvector equality at the antisymmetric eigenvalue
   `μ = -msmLinkProb ε (x i) (x i)`.
3. **Infinite-mean Pareto(`α`) fitness law, sparse scaling `ε_n`, and quantile weights**:
   probability-measure and diverging-moment properties of `paretoMeasure 1 α` for `0 < α < 1`,
   `msmScale α n = n ^ (-(1 / α))`, and `detParetoWeight α n j = (n / j) ^ (1 / α)` with exact
   `paretoMeasure 1 α` upper-quantile representation and strict decreasing monotonicity in `j`.
4. **Canonical inhomogeneous random graph realization and decomposition `A = P + H`**:
   `msmEdgeProb`, `msmGraphMeasure` (via `SimpleGraph.inhomogeneousRandomMeasure`), `msmAdjMatrix`,
   `msmNoiseMatrix`, mutual independence across unordered vertex pairs `Sym2 (Fin n)`, conditional
   expectation `𝔼[A_{ij}] = P_{ij}`, centeredness `𝔼[H_{ij}] = 0`, entrywise variance
   `𝔼[H_{ij}^2] = P_{ij}(1 - P_{ij})`, and uniform boundedness `|H_{ij}| ≤ 1`.

## Main declarations

- `Papers.arxiv_2509_12407.msmLinkProb`,
  `Papers.arxiv_2509_12407.one_sub_prod_one_sub_msmLinkProb`,
  `Papers.arxiv_2509_12407.one_sub_prod_one_sub_msmExpectedMatrix`.
- `Papers.arxiv_2509_12407.msmExpectedMatrix`,
  `Papers.arxiv_2509_12407.isSymm_msmExpectedMatrix`,
  `Papers.arxiv_2509_12407.msmExpectedMatrix_eigenvector_eq_of_weight_eq`,
  `Papers.arxiv_2509_12407.msmExpectedMatrix_eigenvector_eq_of_nonneg_eigenvalue`,
  `Papers.arxiv_2509_12407.msmExpectedMatrix_eigenvector_ne_counterexample`.
- `Papers.arxiv_2509_12407.paretoMeasure_one_isProbabilityMeasure`,
  `Papers.arxiv_2509_12407.paretoMeasure_one_not_integrable_id`,
  `Papers.arxiv_2509_12407.paretoMeasure_one_not_integrable_rpow`,
  `Papers.arxiv_2509_12407.msmScale`, `Papers.arxiv_2509_12407.detParetoWeight`,
  `Papers.arxiv_2509_12407.detParetoWeight_eq_quantile`,
  `Papers.arxiv_2509_12407.detParetoWeight_strictAnti`.
- `Papers.arxiv_2509_12407.msmEdgeProb`, `Papers.arxiv_2509_12407.msmGraphMeasure`,
  `Papers.arxiv_2509_12407.msmGraphMeasure_real_exists_adj`,
  `Papers.arxiv_2509_12407.msmAdjMatrix`, `Papers.arxiv_2509_12407.msmNoiseMatrix`,
  `Papers.arxiv_2509_12407.msmAdjMatrix_eq_expected_add_noise`,
  `Papers.arxiv_2509_12407.iIndepFun_msmNoiseMatrix_sym2`,
  `Papers.arxiv_2509_12407.integral_msmAdjMatrix_apply`,
  `Papers.arxiv_2509_12407.integral_msmNoiseMatrix_apply`,
  `Papers.arxiv_2509_12407.integral_msmNoiseMatrix_apply_sq`.

## Source correspondence

Corresponds to `IDRM.tex`:
- `\label{def:f_n}` and coarse-graining identity (`lines 159–186`): `msmLinkProb`,
  `one_sub_prod_one_sub_msmLinkProb`, `one_sub_prod_one_sub_msmExpectedMatrix`,
  `msmGraphMeasure_real_exists_adj`, `paretoMeasure_one_isProbabilityMeasure`,
  `paretoMeasure_one_not_integrable_id`, `paretoMeasure_one_not_integrable_rpow`, `msmScale`.
- `\label{eq:A-P-H}`, `\label{eq:eigen-}` (`lines 188–221`):
  `msmExpectedMatrix`, `msmEdgeProb`, `msmGraphMeasure`, `msmAdjMatrix`, `msmNoiseMatrix`,
  `msmAdjMatrix_eq_expected_add_noise`, `integral_msmAdjMatrix_apply`,
  `integral_msmNoiseMatrix_apply`, `integral_msmNoiseMatrix_apply_sq`,
  `iIndepFun_msmNoiseMatrix_sym2`, `msmExpectedMatrix_eigenvector_eq_of_weight_eq`,
  `msmExpectedMatrix_eigenvector_ne_counterexample`.
- Deterministic Pareto quantile weights and `\label{eq_mapping}` (`lines 235–240`):
  `detParetoWeight`, `detParetoWeight_eq_quantile`, `detParetoWeight_strictAnti`,
  `detParetoWeight_two_lt_one`.

## Formalization Notes

1. On line 221 of `IDRM.tex`, the prose states without qualification that if `x_i = x_j` then the
   `i`-th and `j`-th entries of every eigenvector `v_k` of `P` are equal (`v_k^{(i)} = v_k^{(j)}`).
   Because `P_{ii} = 0` while `P_{ij} = f_n(x_i, x_i) > 0` for `i ≠ j`, the antisymmetric vector
   `e_i - e_j` is an exact eigenvector of `P` with negative eigenvalue `μ = -f_n(x_i, x_i)` and
   distinct entries `1 ≠ -1` (`msmExpectedMatrix_eigenvector_ne_counterexample`). Equality holds
   for every eigenvalue `μ ≠ -f_n(x_i, x_i)`, and in particular for all `μ ≥ 0`
   (`msmExpectedMatrix_eigenvector_eq_of_weight_eq`,
   `msmExpectedMatrix_eigenvector_eq_of_nonneg_eigenvalue`).
2. On line 235 of `IDRM.tex`, the ordered fitnesses are written as `x_1 ≤ x_2 ≤ … ≤ x_n`, whereas
   the quantile formula `x_j = (n / j)^{1 / α}` on line 236 (with hub node `j = 1`) is strictly
   decreasing in `j` for `0 < α` (`detParetoWeight_strictAnti`, `detParetoWeight_two_lt_one`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_12407

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Topology

/-! ### 1. Multi-Scale Model Link Probability and Coarse-Graining Invariance -/

/-- The Multi-Scale Model connection probability `f(x, y) = 1 - exp(-ε * x * y)` for coupling
parameter `ε` and vertex fitnesses `x`, `y`. -/
def msmLinkProb (ε x y : ℝ) : ℝ := 1 - Real.exp (-(ε * x * y))

/-- Unapplied definitional equality for `msmLinkProb`. -/
theorem msmLinkProb_def : msmLinkProb = fun ε x y : ℝ ↦ 1 - Real.exp (-(ε * x * y)) := by rfl

/-- Evaluation of `msmLinkProb ε x y`. -/
theorem msmLinkProb_apply (ε x y : ℝ) : msmLinkProb ε x y = 1 - Real.exp (-(ε * x * y)) := by rfl

/-- Symmetry of the MSM link probability in its vertex fitnesses. -/
theorem msmLinkProb_comm (ε x y : ℝ) : msmLinkProb ε x y = msmLinkProb ε y x := by
  simp only [msmLinkProb_apply]; ring_nf

@[simp] theorem msmLinkProb_zero_left (x y : ℝ) : msmLinkProb 0 x y = 0 := by
  simp [msmLinkProb_apply]

@[simp] theorem msmLinkProb_zero_mid (ε y : ℝ) : msmLinkProb ε 0 y = 0 := by
  simp [msmLinkProb_apply]

@[simp] theorem msmLinkProb_zero_right (ε x : ℝ) : msmLinkProb ε x 0 = 0 := by
  simp [msmLinkProb_apply]

@[simp] theorem msmLinkProb_nonneg_iff (ε x y : ℝ) : 0 ≤ msmLinkProb ε x y ↔ 0 ≤ ε * x * y := by
  rw [msmLinkProb_apply, sub_nonneg, Real.exp_le_one_iff, neg_nonpos]

/-- Nonnegativity of `msmLinkProb ε x y` whenever `0 ≤ ε * x * y`. -/
theorem msmLinkProb_nonneg {ε x y : ℝ} (h : 0 ≤ ε * x * y) : 0 ≤ msmLinkProb ε x y :=
  (msmLinkProb_nonneg_iff ε x y).2 h

@[simp] theorem msmLinkProb_pos_iff (ε x y : ℝ) : 0 < msmLinkProb ε x y ↔ 0 < ε * x * y := by
  rw [msmLinkProb_apply, sub_pos, Real.exp_lt_one_iff, neg_lt_zero]

/-- Strict positivity of `msmLinkProb ε x y` whenever `0 < ε * x * y`. -/
theorem msmLinkProb_pos {ε x y : ℝ} (h : 0 < ε * x * y) : 0 < msmLinkProb ε x y :=
  (msmLinkProb_pos_iff ε x y).2 h

/-- Every MSM link probability is strictly bounded above by `1`. -/
theorem msmLinkProb_lt_one (ε x y : ℝ) : msmLinkProb ε x y < 1 := by
  rw [msmLinkProb_apply, sub_lt_self_iff]; exact Real.exp_pos _

/-- Exact coarse-graining invariance (multiplicative no-edge identity): the probability that at
least one microscopic edge connects supernodes `I` and `J` equals `msmLinkProb` evaluated on the
summed supernode fitnesses `∑ i ∈ I, x i` and `∑ j ∈ J, x j`. -/
theorem one_sub_prod_one_sub_msmLinkProb {ι : Type*} (ε : ℝ) (I J : Finset ι) (x : ι → ℝ) :
    1 - ∏ i ∈ I, ∏ j ∈ J, (1 - msmLinkProb ε (x i) (x j)) =
      msmLinkProb ε (∑ i ∈ I, x i) (∑ j ∈ J, x j) := by
  have hterm : ∀ i j, 1 - msmLinkProb ε (x i) (x j) = Real.exp (-(ε * x i * x j)) :=
    fun i j ↦ by rw [msmLinkProb_apply, sub_sub_cancel]
  simp_rw [hterm, ← Real.exp_sum]
  rw [msmLinkProb_apply]
  congr 2
  simp only [Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]

/-! ### 2. Expected Adjacency Matrix and Equal-Weight Vertex Symmetry -/

/-- The expected adjacency matrix `P` of the Multi-Scale Model with coupling `ε` and realized
vertex weights `x : Fin n → ℝ`, with zero diagonal and off-diagonal entries
`msmLinkProb ε (x i) (x j)`. -/
def msmExpectedMatrix {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else msmLinkProb ε (x i) (x j)

/-- Definitional formula for `msmExpectedMatrix`. -/
theorem msmExpectedMatrix_def {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) :
    msmExpectedMatrix ε x = Matrix.of fun i j ↦ if i = j then 0 else msmLinkProb ε (x i) (x j) := by
  rfl

@[simp] theorem msmExpectedMatrix_apply {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    msmExpectedMatrix ε x i j = if i = j then 0 else msmLinkProb ε (x i) (x j) := by rfl

/-- Diagonal entries of `msmExpectedMatrix ε x` vanish. -/
theorem msmExpectedMatrix_diag {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    msmExpectedMatrix ε x i i = 0 := by simp

/-- Off-diagonal entry evaluation of `msmExpectedMatrix ε x`. -/
theorem msmExpectedMatrix_apply_of_ne {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) {i j : Fin n} (h : i ≠ j) :
    msmExpectedMatrix ε x i j = msmLinkProb ε (x i) (x j) := by
  simp [h]

/-- Symmetry of the expected adjacency matrix `msmExpectedMatrix ε x`. -/
theorem isSymm_msmExpectedMatrix {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) :
    (msmExpectedMatrix ε x).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij, msmLinkProb_comm]

/-- Nonnegativity of entries of `msmExpectedMatrix ε x` when `0 ≤ ε` and `∀ k, 0 ≤ x k`. -/
theorem msmExpectedMatrix_nonneg {n : ℕ} {ε : ℝ} {x : Fin n → ℝ}
    (hε : 0 ≤ ε) (hx : ∀ k, 0 ≤ x k) (i j : Fin n) :
    0 ≤ msmExpectedMatrix ε x i j := by
  rw [msmExpectedMatrix_apply]
  split_ifs
  · exact le_rfl
  · exact msmLinkProb_nonneg (mul_nonneg (mul_nonneg hε (hx i)) (hx j))

/-- Every entry of `msmExpectedMatrix ε x` is strictly less than `1`. -/
theorem msmExpectedMatrix_lt_one {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    msmExpectedMatrix ε x i j < 1 := by
  rw [msmExpectedMatrix_apply]
  split_ifs
  · exact zero_lt_one
  · exact msmLinkProb_lt_one _ _ _

/-- Coarse-graining identity on `msmExpectedMatrix`: for disjoint supernodes `I` and `J`,
`1 - ∏_{i ∈ I} ∏_{j ∈ J} (1 - P_{ij}) = msmLinkProb ε (∑_{i ∈ I} x_i) (∑_{j ∈ J} x_j)`. -/
theorem one_sub_prod_one_sub_msmExpectedMatrix {n : ℕ} (ε : ℝ) (x : Fin n → ℝ)
    {I J : Finset (Fin n)} (hIJ : Disjoint I J) :
    1 - ∏ i ∈ I, ∏ j ∈ J, (1 - msmExpectedMatrix ε x i j) =
      msmLinkProb ε (∑ i ∈ I, x i) (∑ j ∈ J, x j) := by
  have hprod : ∏ i ∈ I, ∏ j ∈ J, (1 - msmExpectedMatrix ε x i j) =
      ∏ i ∈ I, ∏ j ∈ J, (1 - msmLinkProb ε (x i) (x j)) := by
    refine Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun j hj ↦ ?_
    exact congrArg (1 - ·)
      (msmExpectedMatrix_apply_of_ne ε x fun h ↦ Finset.disjoint_left.mp hIJ hi (h ▸ hj))
  rw [hprod, one_sub_prod_one_sub_msmLinkProb]

private lemma msmExpectedMatrix_mulVec_apply {n : ℕ} (ε : ℝ) (x v : Fin n → ℝ) (i : Fin n) :
    (msmExpectedMatrix ε x *ᵥ v) i =
      (∑ k : Fin n, msmLinkProb ε (x i) (x k) * v k) - msmLinkProb ε (x i) (x i) * v i := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ k : Fin n, msmExpectedMatrix ε x i k * v k =
      msmLinkProb ε (x i) (x k) * v k -
        if k = i then msmLinkProb ε (x i) (x i) * v i else 0 := fun k ↦ by
    rw [msmExpectedMatrix_apply]
    by_cases h : k = i
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp

/-- Algebraic identity for equal-weight vertices: if `x i = x j` and `v` is a `μ`-eigenvector of
`msmExpectedMatrix ε x`, then `(μ + msmLinkProb ε (x i) (x i)) * (v i - v j) = 0`. -/
theorem msmExpectedMatrix_mulVec_sub_eq_zero {n : ℕ} {ε μ : ℝ} {x v : Fin n → ℝ} {i j : Fin n}
    (hx : x i = x j) (hv : msmExpectedMatrix ε x *ᵥ v = μ • v) :
    (μ + msmLinkProb ε (x i) (x i)) * (v i - v j) = 0 := by
  have hi : (msmExpectedMatrix ε x *ᵥ v) i = μ * v i := by simpa using congr_fun hv i
  have hj : (msmExpectedMatrix ε x *ᵥ v) j = μ * v j := by simpa using congr_fun hv j
  rw [msmExpectedMatrix_mulVec_apply] at hi hj
  rw [← hx] at hj
  linear_combination hj - hi

/-- Equal-weight eigenvector symmetry away from `-msmLinkProb ε (x i) (x i)`: if `x i = x j`, `v`
is a `μ`-eigenvector of `msmExpectedMatrix ε x`, and `μ ≠ -msmLinkProb ε (x i) (x i)`, then
`v i = v j`. -/
theorem msmExpectedMatrix_eigenvector_eq_of_weight_eq {n : ℕ} {ε μ : ℝ} {x v : Fin n → ℝ}
    {i j : Fin n} (hx : x i = x j) (hv : msmExpectedMatrix ε x *ᵥ v = μ • v)
    (hμ : μ ≠ -msmLinkProb ε (x i) (x i)) : v i = v j := by
  have hmul := msmExpectedMatrix_mulVec_sub_eq_zero hx hv
  have hne : μ + msmLinkProb ε (x i) (x i) ≠ 0 := fun h0 ↦ hμ (by linarith)
  exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left hne)

/-- Equal-weight vertices have equal eigenvector entries for every nonnegative eigenvalue `μ ≥ 0`
whenever `0 < ε * x i * x i`. -/
theorem msmExpectedMatrix_eigenvector_eq_of_nonneg_eigenvalue {n : ℕ} {ε μ : ℝ} {x v : Fin n → ℝ}
    {i j : Fin n} (hx : x i = x j) (hv : msmExpectedMatrix ε x *ᵥ v = μ • v)
    (hμ : 0 ≤ μ) (hpos : 0 < ε * x i * x i) : v i = v j :=
  msmExpectedMatrix_eigenvector_eq_of_weight_eq hx hv (by linarith [msmLinkProb_pos hpos])

/-! ### 3. Pareto(α) Fitness Law, Sparse Scaling, and Deterministic Quantile Weights -/

/-- For `0 < α`, the unit-threshold Pareto measure `paretoMeasure 1 α` is a probability measure. -/
theorem paretoMeasure_one_isProbabilityMeasure {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (paretoMeasure 1 α) :=
  isProbabilityMeasure_paretoMeasure zero_lt_one hα

/-- For `0 < α < 1`, `paretoMeasure 1 α` has infinite mean. -/
theorem paretoMeasure_one_not_integrable_id {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ Integrable id (paretoMeasure 1 α) :=
  TauCeti.Probability.not_integrable_id_paretoMeasure zero_lt_one hα0 hα1.le

/-- For `0 < α` and `α ≤ q`, the `q`-th moment of `paretoMeasure 1 α` diverges. -/
theorem paretoMeasure_one_not_integrable_rpow {α q : ℝ} (hα : 0 < α) (hq : α ≤ q) :
    ¬ Integrable (fun x : ℝ ↦ x ^ q) (paretoMeasure 1 α) := by
  rw [TauCeti.Probability.integrable_rpow_paretoMeasure_iff zero_lt_one hα]
  exact not_lt.2 hq

/-- Sparse coupling parameter `ε_n = n ^ (-(1 / α))` of the Multi-Scale Model. -/
def msmScale (α : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 / α))

/-- Definitional formula for `msmScale`. -/
theorem msmScale_def (α : ℝ) (n : ℕ) : msmScale α n = (n : ℝ) ^ (-(1 / α)) := by rfl

/-- Nonnegativity of `msmScale α n` for all `α : ℝ` and `n : ℕ`. -/
theorem msmScale_nonneg (α : ℝ) (n : ℕ) : 0 ≤ msmScale α n := by
  rw [msmScale_def]; exact Real.rpow_nonneg (Nat.cast_nonneg n) _

/-- Strict positivity of `msmScale α n` for `1 ≤ n`. -/
theorem msmScale_pos {α : ℝ} {n : ℕ} (hn : 1 ≤ n) : 0 < msmScale α n := by
  rw [msmScale_def]; exact Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _

/-- For `0 < α`, `msmScale α n → 0⁺` as `n → ∞`. -/
theorem tendsto_msmScale_atTop {α : ℝ} (hα : 0 < α) : Tendsto (msmScale α) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · refine ((_root_.tendsto_rpow_neg_atTop (one_div_pos.2 hα)).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ (msmScale_def α n).symm
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn; exact msmScale_pos hn

/-- Antisymmetric equal-weight eigenvector counterexample on genuine MSM parameters: for any
`0 < α < 1` and `n = 2` with coupling `ε = msmScale α 2 > 0` and equal Pareto-supported weights
`x = fun _ ↦ 2` (`x i ≥ 1`, `x 0 = x 1`), the nonzero vector `v = fun i ↦ if i = 0 then 1 else -1`
satisfies `msmExpectedMatrix ε x *ᵥ v = (-msmLinkProb ε 2 2) • v` while `v 0 ≠ v 1`. -/
theorem msmExpectedMatrix_eigenvector_ne_counterexample {α : ℝ} (_hα0 : 0 < α) (_hα1 : α < 1) :
    let ε := msmScale α 2
    let x : Fin 2 → ℝ := fun _ ↦ 2
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    (∀ k, 1 ≤ x k) ∧ x 0 = x 1 ∧ v ≠ 0 ∧
      msmExpectedMatrix ε x *ᵥ v = (-msmLinkProb ε 2 2) • v ∧ v 0 ≠ v 1 := by
  dsimp only
  refine ⟨fun _ ↦ by norm_num, rfl, ?_, ?_, by norm_num⟩
  · intro hv
    have h0 : (1 : ℝ) = 0 := by simpa using congr_fun hv 0
    norm_num at h0
  · ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, msmExpectedMatrix_apply]

/-- Deterministic Pareto quantile weights `x_j = (n / j) ^ (1 / α)` ordered from the hub node
`j = 1`. -/
def detParetoWeight (α : ℝ) (n j : ℕ) : ℝ := ((n : ℝ) / (j : ℝ)) ^ (1 / α)

/-- Definitional formula for `detParetoWeight`. -/
theorem detParetoWeight_def (α : ℝ) (n j : ℕ) :
    detParetoWeight α n j = ((n : ℝ) / (j : ℝ)) ^ (1 / α) := by rfl

/-- Nonnegativity of `detParetoWeight α n j`. -/
theorem detParetoWeight_nonneg (α : ℝ) (n j : ℕ) : 0 ≤ detParetoWeight α n j := by
  rw [detParetoWeight_def]
  exact Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg j)) _

/-- Strict positivity of `detParetoWeight α n j` for `1 ≤ n` and `1 ≤ j`. -/
theorem detParetoWeight_pos {α : ℝ} {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) :
    0 < detParetoWeight α n j := by
  rw [detParetoWeight_def]
  exact Real.rpow_pos_of_pos (div_pos (Nat.cast_pos.2 hn) (Nat.cast_pos.2 hj)) _

/-- For `0 < α` and `1 ≤ j ≤ n`, `1 ≤ detParetoWeight α n j`. -/
theorem one_le_detParetoWeight {α : ℝ} (hα : 0 < α) {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    1 ≤ detParetoWeight α n j := by
  rw [detParetoWeight_def]
  exact Real.one_le_rpow ((one_le_div (Nat.cast_pos.2 hj)).2 (by exact_mod_cast hjn))
    (one_div_pos.2 hα).le

/-- Exact agreement of `detParetoWeight α n j` with the upper quantile of `paretoMeasure 1 α` at
level `1 - j / n` for `0 < α` and `1 ≤ j < n`. -/
theorem detParetoWeight_eq_quantile {α : ℝ} (hα : 0 < α) {n j : ℕ} (hj : 1 ≤ j) (hjn : j < n) :
    detParetoWeight α n j = (paretoMeasure 1 α).quantile (1 - (j : ℝ) / (n : ℝ)) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 hj
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one (hj.trans hjn.le))
  have hjn_real : (j : ℝ) < (n : ℝ) := by exact_mod_cast hjn
  have hfrac : (j : ℝ) / (n : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hj_pos hn_pos, (div_lt_one hn_pos).2 hjn_real⟩
  have hu : 1 - (j : ℝ) / (n : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.2 hfrac.2, by linarith [hfrac.1]⟩
  rw [TauCeti.Probability.quantile_paretoMeasure zero_lt_one hα hu, one_mul, sub_sub_cancel,
    neg_div, Real.rpow_neg hfrac.1.le, ← Real.inv_rpow hfrac.1.le, inv_div, detParetoWeight_def]

/-- Strict decreasing monotonicity of `j ↦ detParetoWeight α n j` on positive indices `1 ≤ i < j`
when `0 < α` and `1 ≤ n`. -/
theorem detParetoWeight_strictAnti {α : ℝ} (hα : 0 < α) {n i j : ℕ} (hn : 1 ≤ n)
    (hi : 1 ≤ i) (hij : i < j) :
    detParetoWeight α n j < detParetoWeight α n i := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.2 hi
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 (hi.trans hij.le)
  have hdiv : (n : ℝ) / (j : ℝ) < (n : ℝ) / (i : ℝ) :=
    div_lt_div_of_pos_left hn_pos hi_pos (by exact_mod_cast hij)
  rw [detParetoWeight_def, detParetoWeight_def]
  exact Real.rpow_lt_rpow (div_pos hn_pos hj_pos).le hdiv (one_div_pos.2 hα)

/-- Explicit witness refuting increasing index order for `detParetoWeight`: for every `0 < α`,
`detParetoWeight α 2 2 = 1 < 2 ^ (1 / α) = detParetoWeight α 2 1`. -/
theorem detParetoWeight_two_lt_one {α : ℝ} (hα : 0 < α) :
    detParetoWeight α 2 2 < detParetoWeight α 2 1 :=
  detParetoWeight_strictAnti hα (by decide) (by decide) (by decide)

/-! ### 4. Inhomogeneous Random Graph Law and Matrix Decomposition `A = P + H` -/

/-- Edge-probability assignment on unordered vertex pairs `Sym2 (Fin n)` induced by coupling `ε ≥ 0`
and nonnegative vertex fitnesses `x : Fin n → ℝ`. -/
def msmEdgeProb {n : ℕ} (ε : ℝ) (hε : 0 ≤ ε) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    Sym2 (Fin n) → unitInterval :=
  Sym2.lift ⟨fun i j ↦
    if i = j then 0
    else ⟨msmLinkProb ε (x i) (x j),
      msmLinkProb_nonneg (mul_nonneg (mul_nonneg hε (hx i)) (hx j)),
      (msmLinkProb_lt_one ε (x i) (x j)).le⟩,
    fun i j ↦ by
      dsimp only
      by_cases hij : i = j
      · subst hij; simp
      · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hij),
          ite_eq_right_iff.2 (fun h ↦ absurd h.symm hij)]
        exact Subtype.ext (msmLinkProb_comm ε (x i) (x j))⟩

@[simp] theorem coe_msmEdgeProb_mk {n : ℕ} (ε : ℝ) (hε : 0 ≤ ε) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (i j : Fin n) :
    ((msmEdgeProb ε hε x hx s(i, j) : unitInterval) : ℝ) = msmExpectedMatrix ε x i j := by
  simp only [msmEdgeProb, Sym2.lift_mk, msmExpectedMatrix_apply]
  split_ifs <;> rfl

/-- Quenched inhomogeneous random graph law on `SimpleGraph (Fin n)` conditional on nonnegative
vertex weights `x` and coupling `ε ≥ 0`. -/
def msmGraphMeasure {n : ℕ} (ε : ℝ) (hε : 0 ≤ ε) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    Measure (SimpleGraph (Fin n)) :=
  SimpleGraph.inhomogeneousRandomMeasure (Fin n) (msmEdgeProb ε hε x hx)

/-- Definitional formula for `msmGraphMeasure`. -/
theorem msmGraphMeasure_def {n : ℕ} (ε : ℝ) (hε : 0 ≤ ε) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    msmGraphMeasure ε hε x hx =
      SimpleGraph.inhomogeneousRandomMeasure (Fin n) (msmEdgeProb ε hε x hx) := by rfl

/-- `msmGraphMeasure ε hε x hx` is a probability measure on `SimpleGraph (Fin n)`. -/
instance instIsProbabilityMeasureMsmGraphMeasure {n : ℕ} (ε : ℝ) (hε : 0 ≤ ε) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) : IsProbabilityMeasure (msmGraphMeasure ε hε x hx) := by
  rw [msmGraphMeasure_def]
  infer_instance

/-- Graph-measure coarse-graining invariance: for disjoint supernodes `I` and `J`, the quenched
probability under `msmGraphMeasure` that at least one edge connects `I` and `J` equals
`msmLinkProb ε (∑_{i ∈ I} x_i) (∑_{j ∈ J} x_j)`. -/
theorem msmGraphMeasure_real_exists_adj {n : ℕ} (ε : ℝ) (hε : 0 ≤ ε) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) {I J : Finset (Fin n)} (hIJ : Disjoint I J) :
    (msmGraphMeasure ε hε x hx).real {G | ∃ i ∈ I, ∃ j ∈ J, G.Adj i j} =
      msmLinkProb ε (∑ i ∈ I, x i) (∑ j ∈ J, x j) := by
  let B : Finset (Sym2 (Fin n)) := (I ×ˢ J).image fun p ↦ s(p.1, p.2)
  have hB : ∀ e ∈ B, ¬ e.IsDiag := by
    intro e he
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := Finset.mem_image.mp he
    rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
    simp only [Sym2.mk_isDiag_iff]
    exact fun h ↦ Finset.disjoint_left.mp hIJ hi (h ▸ hj)
  have hinj : ∀ p₁ ∈ I ×ˢ J, ∀ p₂ ∈ I ×ˢ J, s(p₁.1, p₁.2) = s(p₂.1, p₂.2) → p₁ = p₂ := by
    intro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (Finset.mem_product.mp hp₂).2
        (Finset.disjoint_left.mp hIJ (Finset.mem_product.mp hp₁).1)
  let S : Set (SimpleGraph (Fin n)) := {G | ∃ i ∈ I, ∃ j ∈ J, G.Adj i j}
  have hcompl : Sᶜ = {G : SimpleGraph (Fin n) |
      (∀ e ∈ (∅ : Finset (Sym2 (Fin n))), e ∈ G.edgeSet) ∧ (∀ e ∈ B, e ∉ G.edgeSet)} := by
    ext G
    simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, Finset.notMem_empty, IsEmpty.forall_iff,
      B, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · intro h
      refine ⟨fun _ ↦ trivial, fun e ⟨i, j, ⟨hi, hj⟩, he⟩ hm ↦ h ⟨i, hi, j, hj, ?_⟩⟩
      simpa [← he] using hm
    · rintro ⟨_, h⟩ ⟨i, hi, j, hj, hadj⟩
      exact h s(i, j) ⟨i, j, ⟨hi, hj⟩, rfl⟩ (by simpa using hadj)
  have hmeasS : MeasurableSet S := MeasurableSet.of_discrete
  have hprob_compl : (msmGraphMeasure ε hε x hx).real Sᶜ =
      ∏ i ∈ I, ∏ j ∈ J, (1 - msmExpectedMatrix ε x i j) := by
    rw [Measure.real_def, hcompl, msmGraphMeasure_def,
      SimpleGraph.inhomogeneousRandomMeasure_cylinder (msmEdgeProb ε hε x hx) (by simp) hB
        (Finset.disjoint_empty_left B),
      Finset.prod_empty, one_mul,
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun e _ ↦
        sub_nonneg.mpr (msmEdgeProb ε hε x hx e).2.2),
      Finset.prod_image hinj, Finset.prod_product]
    exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by
      rw [coe_msmEdgeProb_mk]
  have hprob := probReal_compl_eq_one_sub (μ := msmGraphMeasure ε hε x hx) hmeasS
  have hS : (msmGraphMeasure ε hε x hx).real S = 1 - (msmGraphMeasure ε hε x hx).real Sᶜ := by
    linarith
  change (msmGraphMeasure ε hε x hx).real S = _
  rw [hS, hprob_compl, one_sub_prod_one_sub_msmExpectedMatrix ε x hIJ]

/-- Real `{0, 1}` adjacency matrix `A` of a graph `G : SimpleGraph (Fin n)`. -/
def msmAdjMatrix {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  let _ := Classical.decRel G.Adj
  G.adjMatrix ℝ

/-- Agreement of `msmAdjMatrix G` with `G.adjMatrix ℝ` under any `DecidableRel G.Adj` instance. -/
@[simp] theorem msmAdjMatrix_eq_adjMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    msmAdjMatrix G = G.adjMatrix ℝ := by
  ext i j
  simp only [msmAdjMatrix, SimpleGraph.adjMatrix_apply]
  by_cases h : G.Adj i j <;> simp [h]

/-- Entrywise evaluation of `msmAdjMatrix G` using classical decidability. -/
theorem msmAdjMatrix_apply {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    msmAdjMatrix G i j =
      @ite ℝ (G.Adj i j) (Classical.propDecidable _) 1 0 := by
  simp only [msmAdjMatrix, SimpleGraph.adjMatrix_apply]

/-- Diagonal entries of `msmAdjMatrix G` vanish. -/
@[simp] theorem msmAdjMatrix_diag {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    msmAdjMatrix G i i = 0 := by
  simp [msmAdjMatrix_apply]

/-- Every entry of `msmAdjMatrix G` is `0` or `1`. -/
theorem msmAdjMatrix_eq_zero_or_one {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    msmAdjMatrix G i j = 0 ∨ msmAdjMatrix G i j = 1 := by
  rw [msmAdjMatrix_apply]
  by_cases h : G.Adj i j <;> simp [h]

/-- Symmetry of `msmAdjMatrix G`. -/
theorem isSymm_msmAdjMatrix {n : ℕ} (G : SimpleGraph (Fin n)) : (msmAdjMatrix G).IsSymm := by
  let _ := Classical.decRel G.Adj
  rw [msmAdjMatrix_eq_adjMatrix]
  exact G.isSymm_adjMatrix

/-- Centered noise matrix `H = A - P` of a graph realization `G` relative to `msmExpectedMatrix`. -/
def msmNoiseMatrix {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  msmAdjMatrix G - msmExpectedMatrix ε x

/-- Definitional formula for `msmNoiseMatrix`. -/
theorem msmNoiseMatrix_def {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (G : SimpleGraph (Fin n)) :
    msmNoiseMatrix ε x G = msmAdjMatrix G - msmExpectedMatrix ε x := by rfl

@[simp] theorem msmNoiseMatrix_apply {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (G : SimpleGraph (Fin n))
    (i j : Fin n) :
    msmNoiseMatrix ε x G i j = msmAdjMatrix G i j - msmExpectedMatrix ε x i j := by rfl

/-- Exact matrix decomposition `A = P + H` separating the deterministic structural matrix `P` from
the zero-mean edge-fluctuation matrix `H`. -/
theorem msmAdjMatrix_eq_expected_add_noise {n : ℕ} (ε : ℝ) (x : Fin n → ℝ)
    (G : SimpleGraph (Fin n)) :
    msmAdjMatrix G = msmExpectedMatrix ε x + msmNoiseMatrix ε x G := by
  rw [msmNoiseMatrix_def, add_sub_cancel]

/-- Diagonal entries of `msmNoiseMatrix ε x G` vanish. -/
theorem msmNoiseMatrix_diag {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (G : SimpleGraph (Fin n))
    (i : Fin n) : msmNoiseMatrix ε x G i i = 0 := by
  simp

/-- Symmetry of `msmNoiseMatrix ε x G`. -/
theorem isSymm_msmNoiseMatrix {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (G : SimpleGraph (Fin n)) :
    (msmNoiseMatrix ε x G).IsSymm :=
  (isSymm_msmAdjMatrix G).sub (isSymm_msmExpectedMatrix ε x)

/-- Entrywise measurability of `G ↦ msmNoiseMatrix ε x G i j`. -/
theorem measurable_msmNoiseMatrix_apply {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    Measurable (fun G : SimpleGraph (Fin n) ↦ msmNoiseMatrix ε x G i j) :=
  measurable_of_finite _

/-- Entrywise uniform bound `|H_{ij}| ≤ 1` when `0 ≤ ε` and `∀ k, 0 ≤ x k`. -/
theorem abs_msmNoiseMatrix_apply_le_one {n : ℕ} {ε : ℝ} {x : Fin n → ℝ}
    (hε : 0 ≤ ε) (hx : ∀ k, 0 ≤ x k) (G : SimpleGraph (Fin n)) (i j : Fin n) :
    |msmNoiseMatrix ε x G i j| ≤ 1 := by
  have hp0 := msmExpectedMatrix_nonneg hε hx i j
  have hp1 := (msmExpectedMatrix_lt_one ε x i j).le
  rw [msmNoiseMatrix_apply, abs_le]
  rcases msmAdjMatrix_eq_zero_or_one G i j with h0 | h1
  · rw [h0]; constructor <;> linarith
  · rw [h1]; constructor <;> linarith

private lemma edgeIndicator_integral {n : ℕ} (p : Sym2 (Fin n) → unitInterval) {i j : Fin n}
    (hij : i ≠ j) :
    ∫ G : SimpleGraph (Fin n), msmAdjMatrix G i j
        ∂SimpleGraph.inhomogeneousRandomMeasure (Fin n) p =
      (p s(i, j) : ℝ) := by
  have hnd : ¬ (s(i, j) : Sym2 (Fin n)).IsDiag := by simpa using hij
  let E : Set (SimpleGraph (Fin n)) := {G | s(i, j) ∈ G.edgeSet}
  have hmeasE : MeasurableSet E := MeasurableSet.of_discrete
  have hfn : (fun G : SimpleGraph (Fin n) ↦ msmAdjMatrix G i j) = E.indicator 1 := by
    ext G
    rw [msmAdjMatrix_apply]
    by_cases h : G.Adj i j
    · have hm : G ∈ E := by simpa [E] using h
      simp [h, hm]
    · have hm : G ∉ E := by simpa [E] using h
      simp [h, hm]
  rw [hfn, integral_indicator_one hmeasE,
    SimpleGraph.inhomogeneousRandomMeasure_real_edge_mem p hnd]

/-- Exact quenched expectation `𝔼[A_{ij}] = P_{ij}` under `msmGraphMeasure`. -/
theorem integral_msmAdjMatrix_apply {n : ℕ} (ε : ℝ) (hε : 0 ≤ ε) (x : Fin n → ℝ)
    (hx : ∀ k, 0 ≤ x k) (i j : Fin n) :
    ∫ G, msmAdjMatrix G i j ∂msmGraphMeasure ε hε x hx = msmExpectedMatrix ε x i j := by
  by_cases hij : i = j
  · subst hij
    simp
  · rw [msmGraphMeasure_def, edgeIndicator_integral _ hij, coe_msmEdgeProb_mk]

/-- Exact centeredness `𝔼[H_{ij}] = 0` of every noise-matrix entry under `msmGraphMeasure`. -/
theorem integral_msmNoiseMatrix_apply {n : ℕ} (ε : ℝ) (hε : 0 ≤ ε) (x : Fin n → ℝ)
    (hx : ∀ k, 0 ≤ x k) (i j : Fin n) :
    ∫ G, msmNoiseMatrix ε x G i j ∂msmGraphMeasure ε hε x hx = 0 := by
  have hint1 : Integrable (fun G ↦ msmAdjMatrix G i j) (msmGraphMeasure ε hε x hx) :=
    Integrable.of_finite
  have hint2 : Integrable (fun _ : SimpleGraph (Fin n) ↦ msmExpectedMatrix ε x i j)
      (msmGraphMeasure ε hε x hx) := integrable_const _
  simp only [msmNoiseMatrix_apply]
  rw [integral_sub hint1 hint2, integral_msmAdjMatrix_apply, integral_const]
  simp

/-- Exact entrywise variance `𝔼[H_{ij}^2] = P_{ij} * (1 - P_{ij})` under `msmGraphMeasure`. -/
theorem integral_msmNoiseMatrix_apply_sq {n : ℕ} (ε : ℝ) (hε : 0 ≤ ε) (x : Fin n → ℝ)
    (hx : ∀ k, 0 ≤ x k) (i j : Fin n) :
    ∫ G, (msmNoiseMatrix ε x G i j) ^ 2 ∂msmGraphMeasure ε hε x hx =
      msmExpectedMatrix ε x i j * (1 - msmExpectedMatrix ε x i j) := by
  have hsq : ∀ G : SimpleGraph (Fin n),
      (msmNoiseMatrix ε x G i j) ^ 2 =
        msmAdjMatrix G i j * (1 - 2 * msmExpectedMatrix ε x i j) +
          (msmExpectedMatrix ε x i j) ^ 2 := fun G ↦ by
    rw [msmNoiseMatrix_apply]
    have h01 : (msmAdjMatrix G i j) ^ 2 = msmAdjMatrix G i j := by
      rcases msmAdjMatrix_eq_zero_or_one G i j with h0 | h1
      · simp [h0]
      · simp [h1]
    linear_combination h01
  simp_rw [hsq]
  have hint1 : Integrable (fun G ↦ msmAdjMatrix G i j * (1 - 2 * msmExpectedMatrix ε x i j))
      (msmGraphMeasure ε hε x hx) := Integrable.of_finite
  have hint2 : Integrable (fun _ : SimpleGraph (Fin n) ↦ (msmExpectedMatrix ε x i j) ^ 2)
      (msmGraphMeasure ε hε x hx) := integrable_const _
  rw [integral_add hint1 hint2, integral_mul_const, integral_msmAdjMatrix_apply, integral_const]
  simp only [probReal_univ, one_smul]
  ring

/-- Mutual independence of the unordered-pair edge indicators
`e ↦ decide (e ∈ G.edgeSet)` under `SimpleGraph.inhomogeneousRandomMeasure V p`. -/
theorem iIndepFun_edgeMem_inhomogeneousRandomMeasure {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) :
    ProbabilityTheory.iIndepFun
      (fun (e : Sym2 V) (G : SimpleGraph V) ↦ @decide (e ∈ G.edgeSet) (Classical.propDecidable _))
      (SimpleGraph.inhomogeneousRandomMeasure V p) := by
  let μ := SimpleGraph.inhomogeneousRandomMeasure V p
  let X : Sym2 V → SimpleGraph V → Bool :=
    fun e G ↦ @decide (e ∈ G.edgeSet) (Classical.propDecidable _)
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _hmeas
  change μ (⋂ e ∈ S, X e ⁻¹' sets e) = ∏ e ∈ S, μ (X e ⁻¹' sets e)
  by_cases hempty : ∃ e ∈ S, μ (X e ⁻¹' sets e) = 0
  · obtain ⟨e₀, he₀S, h0⟩ := hempty
    have hle : μ (⋂ e ∈ S, X e ⁻¹' sets e) ≤ μ (X e₀ ⁻¹' sets e₀) :=
      measure_mono (Set.biInter_subset_of_mem he₀S)
    rw [nonpos_iff_eq_zero.1 (hle.trans_eq h0), Finset.prod_eq_zero he₀S h0]
  · push Not at hempty
    have hdiag_true : ∀ e ∈ S, e.IsDiag → false ∈ sets e := fun e heS hdiag ↦ by
      by_contra hf
      have hpre : X e ⁻¹' sets e = ∅ := by
        ext G
        simp only [X, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        have hnot : e ∉ G.edgeSet := fun hm ↦ G.not_isDiag_of_mem_edgeSet hm hdiag
        simpa [hnot] using hf
      exact hempty e heS (by simp [hpre])
    have hnondiag_nonempty : ∀ e ∈ S, ¬ e.IsDiag → true ∈ sets e ∨ false ∈ sets e :=
      fun e heS _ ↦ by
        by_contra htf
        push Not at htf
        have hpre : X e ⁻¹' sets e = ∅ := by
          ext G
          cases hX : X e G <;> simp [Set.mem_preimage, hX, htf.1, htf.2]
        exact hempty e heS (by simp [hpre])
    classical
    let A : Finset (Sym2 V) := S.filter fun e ↦ ¬ e.IsDiag ∧ true ∈ sets e ∧ false ∉ sets e
    let B : Finset (Sym2 V) := S.filter fun e ↦ ¬ e.IsDiag ∧ false ∈ sets e ∧ true ∉ sets e
    have hA : ∀ e ∈ A, ¬ e.IsDiag := fun e he ↦ (Finset.mem_filter.1 he).2.1
    have hB : ∀ e ∈ B, ¬ e.IsDiag := fun e he ↦ (Finset.mem_filter.1 he).2.1
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro e heA heB
      exact (Finset.mem_filter.1 heA).2.2.2 (Finset.mem_filter.1 heB).2.2.1
    have hinter : (⋂ e ∈ S, X e ⁻¹' sets e) =
        {G : SimpleGraph V | (∀ e ∈ A, e ∈ G.edgeSet) ∧ (∀ e ∈ B, e ∉ G.edgeSet)} := by
      ext G
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, A, B, Finset.mem_filter, X]
      constructor
      · intro hG
        refine ⟨fun e ⟨heS, _, _, hnf⟩ ↦ ?_, fun e ⟨heS, _, _, hnt⟩ ↦ ?_⟩
        · by_contra hnot
          exact hnf (by simpa [hnot] using hG e heS)
        · intro hm
          exact hnt (by simpa [hm] using hG e heS)
      · rintro ⟨hGA, hGB⟩ e heS
        by_cases hd : e.IsDiag
        · have hnot : e ∉ G.edgeSet := fun hm ↦ G.not_isDiag_of_mem_edgeSet hm hd
          simpa [hnot] using hdiag_true e heS hd
        · by_cases ht : true ∈ sets e <;> by_cases hf : false ∈ sets e
          · by_cases hm : e ∈ G.edgeSet <;> simp [hm, ht, hf]
          · have hm : e ∈ G.edgeSet := hGA e ⟨heS, hd, ht, hf⟩
            simpa [hm] using ht
          · have hm : e ∉ G.edgeSet := hGB e ⟨heS, hd, hf, ht⟩
            simpa [hm] using hf
          · exact absurd (hnondiag_nonempty e heS hd) (by push Not; exact ⟨ht, hf⟩)
    have hfactor : ∀ e ∈ S,
        μ (X e ⁻¹' sets e) =
          if e ∈ A then ENNReal.ofReal (p e : ℝ)
          else if e ∈ B then ENNReal.ofReal (1 - (p e : ℝ)) else 1 := fun e heS ↦ by
      by_cases hd : e.IsDiag
      · have heA : e ∉ A := fun h ↦ hA e h hd
        have heB : e ∉ B := fun h ↦ hB e h hd
        have huniv : X e ⁻¹' sets e = Set.univ := by
          ext G
          have hnot : e ∉ G.edgeSet := fun hm ↦ G.not_isDiag_of_mem_edgeSet hm hd
          simp [X, hnot, hdiag_true e heS hd]
        simp [heA, heB, huniv, μ]
      · by_cases ht : true ∈ sets e <;> by_cases hf : false ∈ sets e
        · have heA : e ∉ A := by simp [A, hf]
          have heB : e ∉ B := by simp [B, ht]
          have huniv : X e ⁻¹' sets e = Set.univ := by
            ext G; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; cases X e G <;> assumption
          simp [heA, heB, huniv, μ]
        · have heA : e ∈ A := Finset.mem_filter.2 ⟨heS, hd, ht, hf⟩
          have hset : X e ⁻¹' sets e = {G : SimpleGraph V | e ∈ G.edgeSet} := by
            ext G; by_cases hm : e ∈ G.edgeSet <;> simp [X, hm, ht, hf]
          rw [ite_eq_left_iff.2 (fun h ↦ absurd heA h), hset]
          exact SimpleGraph.inhomogeneousRandomMeasure_edge_mem p hd
        · have heA : e ∉ A := by simp [A, ht]
          have heB : e ∈ B := Finset.mem_filter.2 ⟨heS, hd, hf, ht⟩
          have hset : X e ⁻¹' sets e = {G : SimpleGraph V | e ∉ G.edgeSet} := by
            ext G; by_cases hm : e ∈ G.edgeSet <;> simp [X, hm, ht, hf]
          rw [ite_eq_right_iff.2 (fun h ↦ absurd h heA),
            ite_eq_left_iff.2 (fun h ↦ absurd heB h), hset]
          simpa using SimpleGraph.inhomogeneousRandomMeasure_cylinder p (A := ∅) (B := {e})
            (fun _ h ↦ (Finset.notMem_empty _ h).elim)
            (fun _ h ↦ (Finset.mem_singleton.1 h) ▸ hd)
            (Finset.disjoint_empty_left _)
        · exact absurd (hnondiag_nonempty e heS hd) (by push Not; exact ⟨ht, hf⟩)
    rw [hinter]
    change SimpleGraph.inhomogeneousRandomMeasure V p
        {G : SimpleGraph V | (∀ e ∈ A, e ∈ G.edgeSet) ∧ (∀ e ∈ B, e ∉ G.edgeSet)} =
      ∏ e ∈ S, μ (X e ⁻¹' sets e)
    rw [SimpleGraph.inhomogeneousRandomMeasure_cylinder p hA hB hdisj,
      ENNReal.ofReal_mul (Finset.prod_nonneg fun e _ ↦ (p e).2.1),
      ENNReal.ofReal_prod_of_nonneg (fun e _ ↦ (p e).2.1),
      ENNReal.ofReal_prod_of_nonneg (fun e _ ↦ sub_nonneg.2 (p e).2.2),
      Finset.prod_congr rfl hfactor]
    have hsubA : A ⊆ S := Finset.filter_subset _ S
    have hsubB : B ⊆ S \ A := fun e heB ↦
      Finset.mem_sdiff.2 ⟨(Finset.mem_filter.1 heB).1, Finset.disjoint_right.1 hdisj heB⟩
    rw [← Finset.prod_sdiff hsubA, mul_comm _ (∏ x ∈ A, _)]
    congr 1
    · exact (Finset.prod_congr rfl fun e heA ↦ by simp [heA]).symm
    · rw [← Finset.prod_sdiff hsubB, mul_comm _ (∏ x ∈ B, _)]
      have hrest : ∏ x ∈ (S \ A) \ B,
          (if x ∈ A then ENNReal.ofReal (p x : ℝ)
           else if x ∈ B then ENNReal.ofReal (1 - (p x : ℝ)) else 1) = 1 :=
        Finset.prod_eq_one fun e he ↦ by
          have heAB := Finset.mem_sdiff.1 he
          have heA : e ∉ A := (Finset.mem_sdiff.1 heAB.1).2
          simp [heA, heAB.2]
      rw [hrest, mul_one]
      exact (Finset.prod_congr rfl fun e heB ↦ by
        simp [Finset.disjoint_right.1 hdisj heB, heB]).symm

/-- Mutual independence of the unordered-pair entries of `msmNoiseMatrix ε x` under
`msmGraphMeasure ε hε x hx`. -/
theorem iIndepFun_msmNoiseMatrix_sym2 {n : ℕ} (ε : ℝ) (hε : 0 ≤ ε) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) :
    ProbabilityTheory.iIndepFun
      (fun (e : Sym2 (Fin n)) (G : SimpleGraph (Fin n)) ↦
        (isSymm_msmNoiseMatrix ε x G).sym2Lift e)
      (msmGraphMeasure ε hε x hx) := by
  let g : Sym2 (Fin n) → Bool → ℝ := fun e b ↦
    (@ite ℝ e.IsDiag (Classical.propDecidable _) 0 (if b then 1 else 0)) -
      (isSymm_msmExpectedMatrix ε x).sym2Lift e
  have hcomp := (iIndepFun_edgeMem_inhomogeneousRandomMeasure (msmEdgeProb ε hε x hx)).comp g
    (fun e ↦ measurable_of_finite _)
  rw [msmGraphMeasure_def]
  refine hcomp.congr fun e ↦ Eventually.of_forall fun G ↦ ?_
  induction e using Sym2.ind with | _ i j =>
  dsimp only [Function.comp_def, g]
  simp only [Matrix.IsSymm.sym2Lift_mk, msmNoiseMatrix_apply, msmAdjMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hnd : ¬ (s(i, j) : Sym2 (Fin n)).IsDiag := by simpa using hij
    by_cases hadj : G.Adj i j
    · have hmem : s(i, j) ∈ G.edgeSet := by simpa using hadj
      simp [hnd, hadj, hmem]
    · have hmem : s(i, j) ∉ G.edgeSet := by simpa using hadj
      simp [hnd, hadj, hmem]

end Papers.arxiv_2509_12407

end
