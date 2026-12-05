module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natsuki Akaishi, Koki Yamada, Kohei Yatabe,
   "Sparse Regularization by Smooth Non-separable Non-convex Penalty Function Based on
   Ultra-discretization Formula", arXiv:2509.19886, https://arxiv.org/abs/2509.19886v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Natsuki Akaishi, Koki Yamada, and Kohei Yatabe,
"Sparse Regularization by Smooth Non-separable Non-convex Penalty Function
Based on Ultra-discretization Formula",
arXiv:2509.19886 (v1), https://arxiv.org/abs/2509.19886v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2509_19886/README.md.
-/

public import Papers.arxiv_2509_19886.Ulpens

import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Overflow-Safe Gradient Computation, Scale-Invariant Tuning, and Signal-Recovery Benchmark

This module formalizes the numerical implementation, scale-invariant parameter tuning, and
concrete sparse linear inverse problem model of Natsuki Akaishi, Koki Yamada, and Kohei Yatabe,
*Sparse Regularization by Smooth Non-separable Non-convex Penalty Function Based on
Ultra-discretization Formula* (`arXiv:2509.19886v1`,
`main_arXiv.tex`, lines 917–1280):

1. **Overflow-safe gradient computation (`maxAbs`, `algGradUlpens`, `lambdaLowerBound`)**:
   maximum coordinate magnitude, max-shifted exponential sums with non-positive exponent bounds,
   regime-split unnormalized weights (`lam ≤ mu` vs. `mu < lam`), stabilized hyperbolic tangent
   evaluation, exact algebraic equivalence of the stabilized procedure with `adaptiveWeight`,
   `Real.tanh`, and `∇ (ulpens lam mu)`, and the working-precision lower bound on `lam` together
   with its sharpness characterization on vectors with at least one zero coordinate.
2. **Scale-invariant tuning of `mu` (`adaptivePartitionFactor`, `maxSmoothAbs`, `tunedMu`,
   `limitingTunedWeight`)**: partition-factor representation of `adaptiveWeight`, normalization of
   `smoothAbs` by its coordinate maximum `maxSmoothAbs`, range normalization of the unnormalized
   weight factors into `[exp (-1 / nu), 1)`, exact joint `(c • x, c * lam)` scale invariance, and
   small-`lam` convergence to the input-scale-invariant weight profile `limitingTunedWeight`.
3. **Sparse and group-sparse linear inverse problem benchmark (`benchmarkSignal`,
   `benchmarkMatrix`, `benchmarkObs`)**: explicit four-dimensional two-block sparse recovery
   instance verifying coordinate and group norms, strict ordered adaptive weighting across active
   and inactive entries, $C^\infty$ smoothness of the regularized objectives for both `ulpens` and
   `structuredUlpens`, and the closed-form Euclidean gradient expressed via `algGradUlpens`.

## Main declarations

- `Papers.arxiv_2509_19886.maxAbs`, `Papers.arxiv_2509_19886.abs_le_maxAbs`,
  `Papers.arxiv_2509_19886.maxAbs_le_iff`, `Papers.arxiv_2509_19886.exists_eq_maxAbs`,
  `Papers.arxiv_2509_19886.maxAbs_eq_zero_iff`, `Papers.arxiv_2509_19886.maxAbs_smul`: maximum
  coordinate
  magnitude on `EuclideanSpace ℝ (Fin N)`.
- `Papers.arxiv_2509_19886.algShiftedSumExp`,
`Papers.arxiv_2509_19886.algShiftedSumExp_eq_exp_mul`,
  `Papers.arxiv_2509_19886.algPGe`, `Papers.arxiv_2509_19886.algQ`,
  `Papers.arxiv_2509_19886.algQMax`,
  `Papers.arxiv_2509_19886.algPLt`, `Papers.arxiv_2509_19886.algP`,
  `Papers.arxiv_2509_19886.algWeight`,
  `Papers.arxiv_2509_19886.algWeight_eq_adaptiveWeight`, `Papers.arxiv_2509_19886.algTanh`,
  `Papers.arxiv_2509_19886.algTanh_eq_tanh`, `Papers.arxiv_2509_19886.algGradUlpens`,
  `Papers.arxiv_2509_19886.algGradUlpens_eq_gradient_ulpens`: overflow-safe computation of
  adaptive
  weights, hyperbolic tangent factors, and the Euclidean gradient of `ulpens`.
- `Papers.arxiv_2509_19886.lambdaLowerBound`,
  `Papers.arxiv_2509_19886.le_exp_sub_maxAbs_div_of_lambdaLowerBound_le`,
  `Papers.arxiv_2509_19886.le_algShiftedSumExp_of_lambdaLowerBound_le`,
  `Papers.arxiv_2509_19886.exp_sub_maxAbs_div_ge_iff_lambdaLowerBound_le`: working-precision lower
  bound on `lam` and its exactness on sparse inputs.
- `Papers.arxiv_2509_19886.adaptivePartitionFactor`,
  `Papers.arxiv_2509_19886.adaptiveWeight_eq_inv_partitionFactor_mul_exp`,
  `Papers.arxiv_2509_19886.maxSmoothAbs`,
  `Papers.arxiv_2509_19886.maxSmoothAbs_eq_smoothAbs_maxAbs`,
  `Papers.arxiv_2509_19886.tunedMu`,
  `Papers.arxiv_2509_19886.exp_neg_one_div_le_exp_neg_smoothAbs_div_tunedMu`,
  `Papers.arxiv_2509_19886.exp_neg_smoothAbs_div_tunedMu_lt_one`,
  `Papers.arxiv_2509_19886.exp_neg_smoothAbs_div_tunedMu_eq_iff`,
  `Papers.arxiv_2509_19886.adaptiveWeight_tunedMu_smul_pos`,
  `Papers.arxiv_2509_19886.limitingTunedWeight`,
  `Papers.arxiv_2509_19886.limitingTunedWeight_smul_pos`,
  `Papers.arxiv_2509_19886.tendsto_adaptiveWeight_tunedMu`: scale-invariant `mu` tuning and its
  small-`lam` limit.
- `Papers.arxiv_2509_19886.benchmarkSignal`, `Papers.arxiv_2509_19886.benchmarkMatrix`,
  `Papers.arxiv_2509_19886.benchmarkObs`,
  `Papers.arxiv_2509_19886.groupL21Norm_benchmarkSignal`,
  `Papers.arxiv_2509_19886.adaptiveWeight_benchmarkSignal_ordering`,
  `Papers.arxiv_2509_19886.contDiff_regularizedCost_ulpens_benchmark`,
  `Papers.arxiv_2509_19886.gradient_regularizedCost_ulpens_benchmark`,
  `Papers.arxiv_2509_19886.contDiff_regularizedCost_structuredUlpens_benchmark`: four-dimensional
  sparse and block-sparse linear inverse problem benchmark.

## Source correspondence

Read against `main_arXiv.tex` (`arXiv:2509.19886v1`):

- Section IV-C, `\label{alg:diffPena}` (lines 917–1008):
  `Papers.arxiv_2509_19886.maxAbs`, `Papers.arxiv_2509_19886.algShiftedSumExp`,
  `Papers.arxiv_2509_19886.algShiftedSumExp_fst_exp_nonpos`,
  `Papers.arxiv_2509_19886.algShiftedSumExp_snd_exp_nonpos`,
  `Papers.arxiv_2509_19886.algShiftedSumExp_le_two`,
  `Papers.arxiv_2509_19886.algShiftedSumExp_eq_exp_mul`, `Papers.arxiv_2509_19886.algPGe`,
  `Papers.arxiv_2509_19886.algQ`, `Papers.arxiv_2509_19886.algQMax`,
  `Papers.arxiv_2509_19886.algPLt`,
  `Papers.arxiv_2509_19886.algQ_sub_algQMax_nonpos`, `Papers.arxiv_2509_19886.algPLt_mem_Ioc`,
  `Papers.arxiv_2509_19886.algP`, `Papers.arxiv_2509_19886.algWeight`,
  `Papers.arxiv_2509_19886.algWeight_eq_adaptiveWeight`, `Papers.arxiv_2509_19886.algTanh`,
  `Papers.arxiv_2509_19886.algTanh_exp_arg_nonpos`,
  `Papers.arxiv_2509_19886.algTanh_denom_mem_Icc`,
  `Papers.arxiv_2509_19886.algTanh_eq_tanh`, `Papers.arxiv_2509_19886.algGradUlpens`,
  `Papers.arxiv_2509_19886.algGradUlpens_eq_gradient_ulpens`,
  `Papers.arxiv_2509_19886.lambdaLowerBound`,
  `Papers.arxiv_2509_19886.le_exp_sub_maxAbs_div_of_lambdaLowerBound_le`,
  `Papers.arxiv_2509_19886.le_algShiftedSumExp_of_lambdaLowerBound_le`,
  `Papers.arxiv_2509_19886.exp_sub_maxAbs_div_ge_iff_lambdaLowerBound_le`.
- Section IV-D, `\label{eq:forScale}` (lines 1010–1059) and Section V-A3
  (lines 1188–1196): `Papers.arxiv_2509_19886.adaptivePartitionFactor`,
  `Papers.arxiv_2509_19886.adaptivePartitionFactor_pos`,
  `Papers.arxiv_2509_19886.adaptiveWeight_eq_inv_partitionFactor_mul_exp`,
  `Papers.arxiv_2509_19886.maxSmoothAbs`,
  `Papers.arxiv_2509_19886.maxSmoothAbs_eq_smoothAbs_maxAbs`,
  `Papers.arxiv_2509_19886.tunedMu`, `Papers.arxiv_2509_19886.tunedMu_pos`,
  `Papers.arxiv_2509_19886.exp_neg_one_div_le_exp_neg_smoothAbs_div_tunedMu`,
  `Papers.arxiv_2509_19886.exp_neg_smoothAbs_div_tunedMu_lt_one`,
  `Papers.arxiv_2509_19886.exp_neg_smoothAbs_div_tunedMu_eq_iff`,
  `Papers.arxiv_2509_19886.maxSmoothAbs_smul_pos`, `Papers.arxiv_2509_19886.tunedMu_smul_pos`,
  `Papers.arxiv_2509_19886.adaptiveWeight_tunedMu_smul_pos`,
  `Papers.arxiv_2509_19886.limitingTunedWeight`,
  `Papers.arxiv_2509_19886.limitingTunedWeight_smul_pos`,
  `Papers.arxiv_2509_19886.tendsto_adaptiveWeight_tunedMu`.
- Section V-A and Section V-B,
  `\label{ssec:exptGroup}` (lines 1062–1280): `Papers.arxiv_2509_19886.benchmarkSignal`,
  `Papers.arxiv_2509_19886.benchmarkMatrix`, `Papers.arxiv_2509_19886.benchmarkObs`,
  `Papers.arxiv_2509_19886.benchmarkSignal_ne_zero`,
  `Papers.arxiv_2509_19886.minAbs_benchmarkSignal`,
  `Papers.arxiv_2509_19886.maxAbs_benchmarkSignal`,
  `Papers.arxiv_2509_19886.l1Norm_benchmarkSignal`,
  `Papers.arxiv_2509_19886.groupL21Norm_benchmarkSignal`,
  `Papers.arxiv_2509_19886.adaptiveWeight_benchmarkSignal_ordering`,
  `Papers.arxiv_2509_19886.contDiff_regularizedCost_ulpens_benchmark`,
  `Papers.arxiv_2509_19886.gradient_regularizedCost_ulpens_benchmark`,
  `Papers.arxiv_2509_19886.contDiff_regularizedCost_structuredUlpens_benchmark`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_19886

open Filter Matrix InnerProductSpace
open scoped Gradient RealInnerProductSpace Topology

private lemma tendsto_sum_finset {κ α : Type*} {l : Filter α} (s : Finset κ) (g : κ → α → ℝ)
    (b : κ → ℝ) (hg : ∀ n ∈ s, Tendsto (g n) l (𝓝 (b n))) :
    Tendsto (fun a ↦ ∑ n ∈ s, g n a) l (𝓝 (∑ n ∈ s, b n)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert i u hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i u)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-! ### 1. Maximum Coordinate Magnitude -/

section MaxAbs

variable {N : ℕ} [NeZero N]

/-- Maximum coordinate magnitude $x_{\max} = \max(|\mathbf{x}|) = \max_{1 \le n \le N} |x_n|$ of a
vector in `EuclideanSpace ℝ (Fin N)` for `N ≠ 0`. -/
noncomputable def maxAbs (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun n ↦ |x n|

/-- Definitional formula for `maxAbs`. -/
lemma maxAbs_def (x : EuclideanSpace ℝ (Fin N)) :
    maxAbs x = Finset.univ.sup' Finset.univ_nonempty fun n ↦ |x n| := rfl

/-- Every coordinate magnitude `|x n|` is bounded above by `maxAbs x`. -/
theorem abs_le_maxAbs (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) : |x n| ≤ maxAbs x :=
  Finset.le_sup' (fun k : Fin N ↦ |x k|) (Finset.mem_univ n)

/-- `maxAbs x ≤ c` holds if and only if `|x n| ≤ c` for every coordinate `n`. -/
@[simp, grind =]
lemma maxAbs_le_iff {x : EuclideanSpace ℝ (Fin N)} {c : ℝ} :
    maxAbs x ≤ c ↔ ∀ n : Fin N, |x n| ≤ c := by
  simp [maxAbs_def]

/-- `maxAbs x` is nonnegative. -/
theorem maxAbs_nonneg (x : EuclideanSpace ℝ (Fin N)) : 0 ≤ maxAbs x :=
  (abs_nonneg (x 0)).trans (abs_le_maxAbs x 0)

/-- Some coordinate magnitude `|x n|` attains `maxAbs x`. -/
theorem exists_eq_maxAbs (x : EuclideanSpace ℝ (Fin N)) : ∃ n : Fin N, |x n| = maxAbs x := by
  obtain ⟨n, -, hn⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k : Fin N ↦ |x k|)
  exact ⟨n, hn.symm⟩

/-- Evaluating `maxAbs` at the zero vector gives `0`. -/
@[simp, grind =]
lemma maxAbs_zero : maxAbs (0 : EuclideanSpace ℝ (Fin N)) = 0 :=
  le_antisymm (maxAbs_le_iff.mpr fun _ ↦ by simp) (maxAbs_nonneg 0)

/-- `maxAbs` is invariant under negation. -/
@[simp, grind =]
lemma maxAbs_neg (x : EuclideanSpace ℝ (Fin N)) : maxAbs (-x) = maxAbs x := by
  simp [maxAbs_def]

/-- `maxAbs x` vanishes if and only if `x = 0`. -/
@[simp, grind =]
theorem maxAbs_eq_zero_iff {x : EuclideanSpace ℝ (Fin N)} : maxAbs x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext n
    exact abs_nonpos_iff.mp (h ▸ abs_le_maxAbs x n)
  · rintro rfl
    exact maxAbs_zero

/-- `maxAbs x` is strictly positive if and only if `x ≠ 0`. -/
theorem maxAbs_pos_iff {x : EuclideanSpace ℝ (Fin N)} : 0 < maxAbs x ↔ x ≠ 0 := by
  rw [ne_eq, ← maxAbs_eq_zero_iff]
  exact ⟨ne_of_gt, fun h ↦ (maxAbs_nonneg x).lt_of_ne' h⟩

/-- Absolute homogeneity of `maxAbs`: `maxAbs (c • x) = |c| * maxAbs x` for all `c : ℝ`. -/
theorem maxAbs_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    maxAbs (c • x) = |c| * maxAbs x := by
  refine le_antisymm ?_ ?_
  · refine maxAbs_le_iff.mpr fun n ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_maxAbs x n) (abs_nonneg c)
  · obtain ⟨n₀, hn₀⟩ := exists_eq_maxAbs x
    calc
      |c| * maxAbs x = |c| * |x n₀| := by rw [hn₀]
      _ = |(c • x) n₀| := by rw [PiLp.smul_apply, smul_eq_mul, abs_mul]
      _ ≤ maxAbs (c • x) := abs_le_maxAbs (c • x) n₀

end MaxAbs

/-! ### 2. Overflow-Safe Gradient Computation and Working-Precision Lower Bound -/

section OverflowSafeGradient

/-- Max-shifted exponential sum
$\exp\left(\frac{|x_n| - x_{\max}}{\lambda}\right) +
\exp\left(\frac{-|x_n| - x_{\max}}{\lambda}\right)$ whose exponents are non-positive for
$\lambda > 0$. -/
noncomputable def algShiftedSumExp {N : ℕ} [NeZero N] (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) : ℝ :=
  Real.exp ((|x n| - maxAbs x) / lam) + Real.exp ((-|x n| - maxAbs x) / lam)

/-- Definitional formula for `algShiftedSumExp`. -/
lemma algShiftedSumExp_def {N : ℕ} [NeZero N] (lam : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (n : Fin N) :
    algShiftedSumExp lam x n =
      Real.exp ((|x n| - maxAbs x) / lam) + Real.exp ((-|x n| - maxAbs x) / lam) := rfl

/-- For `0 < lam`, the first exponent `(|x n| - maxAbs x) / lam` in `algShiftedSumExp` is
non-positive. -/
theorem algShiftedSumExp_fst_exp_nonpos {N : ℕ} [NeZero N] {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    (|x n| - maxAbs x) / lam ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (abs_le_maxAbs x n)) hlam.le

/-- For `0 < lam`, the second exponent `(-|x n| - maxAbs x) / lam` in `algShiftedSumExp` is
non-positive. -/
theorem algShiftedSumExp_snd_exp_nonpos {N : ℕ} [NeZero N] {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    (-|x n| - maxAbs x) / lam ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by linarith [abs_nonneg (x n), maxAbs_nonneg x]) hlam.le

/-- `algShiftedSumExp lam x n` is strictly positive for all `lam`, `x`, and `n`. -/
theorem algShiftedSumExp_pos {N : ℕ} [NeZero N] (lam : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (n : Fin N) :
    0 < algShiftedSumExp lam x n := by
  rw [algShiftedSumExp_def]
  positivity

/-- For `0 < lam`, `algShiftedSumExp lam x n` is bounded above by `2`. -/
theorem algShiftedSumExp_le_two {N : ℕ} [NeZero N] {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    algShiftedSumExp lam x n ≤ 2 := by
  rw [algShiftedSumExp_def]
  have h1 : Real.exp ((|x n| - maxAbs x) / lam) ≤ 1 :=
    Real.exp_le_one_iff.mpr (algShiftedSumExp_fst_exp_nonpos hlam x n)
  have h2 : Real.exp ((-|x n| - maxAbs x) / lam) ≤ 1 :=
    Real.exp_le_one_iff.mpr (algShiftedSumExp_snd_exp_nonpos hlam x n)
  linarith

/-- Exact factoring identity relating the max-shifted sum `algShiftedSumExp lam x n` to the
unshifted sum `Real.exp (x n / lam) + Real.exp (-x n / lam)`. -/
theorem algShiftedSumExp_eq_exp_mul {N : ℕ} [NeZero N] (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    algShiftedSumExp lam x n =
      Real.exp (-maxAbs x / lam) * (Real.exp (x n / lam) + Real.exp (-x n / lam)) := by
  rw [algShiftedSumExp_def]
  have h1 : (|x n| - maxAbs x) / lam = -maxAbs x / lam + |x n| / lam := by ring
  have h2 : (-|x n| - maxAbs x) / lam = -maxAbs x / lam + -|x n| / lam := by ring
  rw [h1, h2, Real.exp_add, Real.exp_add, ← mul_add]
  congr 1
  rcases abs_choice (x n) with h | h
  · rw [h]
  · rw [h, neg_neg, add_comm]

/-- Unnormalized weight component
$p_n = \left(\exp\left(\frac{|x_n| - x_{\max}}{\lambda}\right) +
\exp\left(\frac{-|x_n| - x_{\max}}{\lambda}\right)\right)^{-\lambda / \mu}$ used in the regime
$\lambda \le \mu$. -/
noncomputable def algPGe {N : ℕ} [NeZero N] (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (n : Fin N) : ℝ :=
  (algShiftedSumExp lam x n) ^ (-lam / mu)

/-- Definitional formula for `algPGe`. -/
lemma algPGe_def {N : ℕ} [NeZero N] (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    algPGe lam mu x n = (algShiftedSumExp lam x n) ^ (-lam / mu) := rfl

/-- `algPGe lam mu x n` is strictly positive. -/
theorem algPGe_pos {N : ℕ} [NeZero N] (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (n : Fin N) :
    0 < algPGe lam mu x n :=
  Real.rpow_pos_of_pos (algShiftedSumExp_pos lam x n) (-lam / mu)

/-- Proportionality of `algPGe lam mu x n` to
`(Real.exp (x n / lam) + Real.exp (-x n / lam)) ^ (-lam / mu)` via an `n`-independent positive
factor. -/
theorem algPGe_eq_rpow_mul {N : ℕ} [NeZero N] (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (n : Fin N) :
    algPGe lam mu x n =
      (Real.exp (-maxAbs x / lam)) ^ (-lam / mu) *
        (Real.exp (x n / lam) + Real.exp (-x n / lam)) ^ (-lam / mu) := by
  rw [algPGe_def, algShiftedSumExp_eq_exp_mul]
  exact Real.mul_rpow (Real.exp_nonneg _) (add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))

/-- Logarithmic exponent
$q_n = -\frac{\lambda}{\mu}\ln\left(\exp\left(\frac{|x_n| - x_{\max}}{\lambda}\right) +
\exp\left(\frac{-|x_n| - x_{\max}}{\lambda}\right)\right)$ used in the regime $\mu < \lambda$. -/
noncomputable def algQ {N : ℕ} [NeZero N] (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (n : Fin N) : ℝ :=
  -(lam / mu) * Real.log (algShiftedSumExp lam x n)

/-- Definitional formula for `algQ`. -/
lemma algQ_def {N : ℕ} [NeZero N] (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    algQ lam mu x n = -(lam / mu) * Real.log (algShiftedSumExp lam x n) := rfl

/-- Coordinate maximum $q_{\max} = \max_{1 \le k \le N} q_k$ of `algQ lam mu x`. -/
noncomputable def algQMax {N : ℕ} [NeZero N] (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ algQ lam mu x k

/-- Definitional formula for `algQMax`. -/
lemma algQMax_def {N : ℕ} [NeZero N] (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    algQMax lam mu x = Finset.univ.sup' Finset.univ_nonempty fun k ↦ algQ lam mu x k := rfl

/-- Every coordinate `algQ lam mu x n` is bounded above by `algQMax lam mu x`. -/
lemma le_algQMax {N : ℕ} [NeZero N] (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    algQ lam mu x n ≤ algQMax lam mu x :=
  Finset.le_sup' (fun k : Fin N ↦ algQ lam mu x k) (Finset.mem_univ n)

/-- Shifted exponential unnormalized weight $p_n = \exp(q_n - q_{\max})$ used in the regime
$\mu < \lambda$. -/
noncomputable def algPLt {N : ℕ} [NeZero N] (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (n : Fin N) : ℝ :=
  Real.exp (algQ lam mu x n - algQMax lam mu x)

/-- Definitional formula for `algPLt`. -/
lemma algPLt_def {N : ℕ} [NeZero N] (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    algPLt lam mu x n = Real.exp (algQ lam mu x n - algQMax lam mu x) := rfl

/-- The exponent `algQ lam mu x n - algQMax lam mu x` of `algPLt` is always non-positive. -/
theorem algQ_sub_algQMax_nonpos {N : ℕ} [NeZero N] (lam mu : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    algQ lam mu x n - algQMax lam mu x ≤ 0 :=
  sub_nonpos.mpr (le_algQMax lam mu x n)

/-- Every `algPLt lam mu x n` lies in the half-open interval `(0, 1]`. -/
theorem algPLt_mem_Ioc {N : ℕ} [NeZero N] (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (n : Fin N) :
    algPLt lam mu x n ∈ Set.Ioc 0 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (algQ_sub_algQMax_nonpos lam mu x n)⟩

/-- Exponentiating `algQ lam mu x n` cancels the logarithm and recovers `algPGe lam mu x n`. -/
theorem exp_algQ_eq_algPGe {N : ℕ} [NeZero N] (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (n : Fin N) :
    Real.exp (algQ lam mu x n) = algPGe lam mu x n := by
  rw [algPGe_def, Real.rpow_def_of_pos (algShiftedSumExp_pos lam x n), algQ_def]
  congr 1
  ring

/-- Proportionality of `algPLt lam mu x n` to
`(Real.exp (x n / lam) + Real.exp (-x n / lam)) ^ (-lam / mu)` via an `n`-independent positive
factor. -/
theorem algPLt_eq_exp_mul {N : ℕ} [NeZero N] (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (n : Fin N) :
    algPLt lam mu x n =
      (Real.exp (-algQMax lam mu x) * (Real.exp (-maxAbs x / lam)) ^ (-lam / mu)) *
        (Real.exp (x n / lam) + Real.exp (-x n / lam)) ^ (-lam / mu) := by
  have hsub : algQ lam mu x n - algQMax lam mu x = -algQMax lam mu x + algQ lam mu x n := by ring
  rw [algPLt_def, hsub, Real.exp_add, exp_algQ_eq_algPGe, algPGe_eq_rpow_mul, mul_assoc]

/-- Regime-split unnormalized weight vector `p`, selecting `algPGe` when `lam ≤ mu` and `algPLt`
when `mu < lam`. -/
noncomputable def algP {N : ℕ} [NeZero N] (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (n : Fin N) : ℝ :=
  if lam ≤ mu then algPGe lam mu x n else algPLt lam mu x n

/-- Definitional formula for `algP`. -/
lemma algP_def {N : ℕ} [NeZero N] (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    algP lam mu x n = if lam ≤ mu then algPGe lam mu x n else algPLt lam mu x n := rfl

/-- Normalized weight $y_n = p_n / \sum_{k=1}^N p_k$ produced by the overflow-safe procedure. -/
noncomputable def algWeight {N : ℕ} [NeZero N] (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (n : Fin N) : ℝ :=
  algP lam mu x n / ∑ k : Fin N, algP lam mu x k

/-- Definitional formula for `algWeight`. -/
lemma algWeight_def {N : ℕ} [NeZero N] (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    algWeight lam mu x n = algP lam mu x n / ∑ k : Fin N, algP lam mu x k := rfl

/-- In both regimes (`lam ≤ mu` and `mu < lam`), the stabilized weight `algWeight lam mu x n`
equals the exact adaptive weight `adaptiveWeight lam mu x n`. -/
theorem algWeight_eq_adaptiveWeight {N : ℕ} [NeZero N] (lam mu : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    algWeight lam mu x n = adaptiveWeight lam mu x n := by
  rw [algWeight_def, adaptiveWeight_eq_div_sum_rpow]
  by_cases h : lam ≤ mu
  · simp only [algP_def, h, ↓reduceIte, algPGe_eq_rpow_mul, ← Finset.mul_sum]
    have hc : (Real.exp (-maxAbs x / lam)) ^ (-lam / mu) ≠ 0 :=
      (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne'
    exact mul_div_mul_left _ _ hc
  · simp only [algP_def, h, ↓reduceIte, algPLt_eq_exp_mul, ← Finset.mul_sum]
    have hc : Real.exp (-algQMax lam mu x) * (Real.exp (-maxAbs x / lam)) ^ (-lam / mu) ≠ 0 :=
      (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (Real.exp_pos _) _)).ne'
    exact mul_div_mul_left _ _ hc

/-- Overflow-safe hyperbolic tangent evaluation
$z = \frac{1 - \exp(-2|t|/\lambda)}{1 + \exp(-2|t|/\lambda)} \mathrm{sign}(t)$ (written using
`Real.sign`). -/
noncomputable def algTanh (lam t : ℝ) : ℝ :=
  ((1 - Real.exp (-2 * |t| / lam)) / (1 + Real.exp (-2 * |t| / lam))) * Real.sign t

/-- Definitional formula for `algTanh`. -/
lemma algTanh_def (lam t : ℝ) :
    algTanh lam t =
      ((1 - Real.exp (-2 * |t| / lam)) / (1 + Real.exp (-2 * |t| / lam))) * Real.sign t := rfl

/-- For `0 < lam`, the exponential argument `-2 * |t| / lam` in `algTanh` is non-positive. -/
theorem algTanh_exp_arg_nonpos {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    -2 * |t| / lam ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by linarith [abs_nonneg t]) hlam.le

/-- For `0 < lam`, the denominator `1 + Real.exp (-2 * |t| / lam)` of `algTanh` lies in
`Set.Icc 1 2`. -/
theorem algTanh_denom_mem_Icc {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    1 + Real.exp (-2 * |t| / lam) ∈ Set.Icc 1 2 := by
  refine ⟨by linarith [Real.exp_pos (-2 * |t| / lam)], ?_⟩
  have hexp : Real.exp (-2 * |t| / lam) ≤ 1 :=
    Real.exp_le_one_iff.mpr (algTanh_exp_arg_nonpos hlam t)
  linarith

/-- Exact identity `algTanh lam t = Real.tanh (t / lam)` for all real `lam` and `t`. -/
theorem algTanh_eq_tanh (lam t : ℝ) : algTanh lam t = Real.tanh (t / lam) := by
  rw [algTanh_def, Real.tanh_eq, ← neg_div]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [Real.sign_of_neg ht, abs_of_neg ht]
    have hexp : Real.exp (-t / lam) * Real.exp (-2 * -t / lam) = Real.exp (t / lam) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hc : Real.exp (-t / lam) ≠ 0 := Real.exp_ne_zero _
    calc
      (1 - Real.exp (-2 * -t / lam)) / (1 + Real.exp (-2 * -t / lam)) * (-1)
        = (Real.exp (-t / lam) * (Real.exp (-2 * -t / lam) - 1)) /
            (Real.exp (-t / lam) * (1 + Real.exp (-2 * -t / lam))) := by
          rw [mul_div_mul_left _ _ hc]
          ring
      _ = (Real.exp (t / lam) - Real.exp (-t / lam)) /
            (Real.exp (t / lam) + Real.exp (-t / lam)) := by
          have hnum : Real.exp (-t / lam) * (Real.exp (-2 * -t / lam) - 1) =
              Real.exp (t / lam) - Real.exp (-t / lam) := by linarith
          have hden : Real.exp (-t / lam) * (1 + Real.exp (-2 * -t / lam)) =
              Real.exp (t / lam) + Real.exp (-t / lam) := by linarith
          rw [hnum, hden]
  · simp
  · rw [Real.sign_of_pos ht, abs_of_pos ht, mul_one]
    have hexp : Real.exp (t / lam) * Real.exp (-2 * t / lam) = Real.exp (-t / lam) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hc : Real.exp (t / lam) ≠ 0 := Real.exp_ne_zero _
    calc
      (1 - Real.exp (-2 * t / lam)) / (1 + Real.exp (-2 * t / lam))
        = (Real.exp (t / lam) * (1 - Real.exp (-2 * t / lam))) /
            (Real.exp (t / lam) * (1 + Real.exp (-2 * t / lam))) :=
          (mul_div_mul_left _ _ hc).symm
      _ = (Real.exp (t / lam) - Real.exp (-t / lam)) /
            (Real.exp (t / lam) + Real.exp (-t / lam)) := by
          have hnum : Real.exp (t / lam) * (1 - Real.exp (-2 * t / lam)) =
              Real.exp (t / lam) - Real.exp (-t / lam) := by linarith
          have hden : Real.exp (t / lam) * (1 + Real.exp (-2 * t / lam)) =
              Real.exp (t / lam) + Real.exp (-t / lam) := by linarith
          rw [hnum, hden]

/-- Stabilized Euclidean gradient vector $\mathbf{g} = N\,\mathbf{y} \odot \mathbf{z}$ on
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def algGradUlpens {N : ℕ} [NeZero N] (lam mu : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (WithLp.equiv 2 (Fin N → ℝ)).symm fun n ↦ (N : ℝ) * algWeight lam mu x n * algTanh lam (x n)

/-- Definitional formula for `algGradUlpens`. -/
lemma algGradUlpens_def {N : ℕ} [NeZero N] (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    algGradUlpens lam mu x =
      (WithLp.equiv 2 (Fin N → ℝ)).symm fun n ↦
        (N : ℝ) * algWeight lam mu x n * algTanh lam (x n) := rfl

/-- Coordinate evaluation of `algGradUlpens`. -/
@[simp, grind =]
lemma algGradUlpens_apply {N : ℕ} [NeZero N] (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (n : Fin N) :
    algGradUlpens lam mu x n = (N : ℝ) * algWeight lam mu x n * algTanh lam (x n) := rfl

/-- For `N ≠ 0`, `0 < lam`, and `0 < mu`, the overflow-safe output `algGradUlpens lam mu x`
coincides identically with the Euclidean gradient `∇ (ulpens lam mu) x`. -/
theorem algGradUlpens_eq_gradient_ulpens {N : ℕ} [NeZero N] {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (x : EuclideanSpace ℝ (Fin N)) :
    algGradUlpens lam mu x = ∇ (ulpens lam mu) x := by
  ext n
  rw [algGradUlpens_apply, gradient_ulpens_apply hlam hmu x n, algWeight_eq_adaptiveWeight,
    algTanh_eq_tanh]

/-- Working-precision lower bound $\frac{\max(|\mathbf{x}|)}{|\ln(c_{\min})|}$ on the smoothing
parameter $\lambda$ associated with a positive underflow threshold $c_{\min} \in (0, 1)$. -/
noncomputable def lambdaLowerBound {N : ℕ} [NeZero N] (cMin : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  maxAbs x / |Real.log cMin|

/-- Definitional formula for `lambdaLowerBound`. -/
lemma lambdaLowerBound_def {N : ℕ} [NeZero N] (cMin : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    lambdaLowerBound cMin x = maxAbs x / |Real.log cMin| := rfl

/-- `lambdaLowerBound cMin x` is always nonnegative. -/
lemma lambdaLowerBound_nonneg {N : ℕ} [NeZero N] (cMin : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ lambdaLowerBound cMin x :=
  div_nonneg (maxAbs_nonneg x) (abs_nonneg _)

/-- Underflow-prevention guarantee: for `cMin ∈ Set.Ioo 0 1`, `0 < lam`, and
`lambdaLowerBound cMin x ≤ lam`, every dominant shifted exponential term
`Real.exp ((|x n| - maxAbs x) / lam)` is at least `cMin`. -/
theorem le_exp_sub_maxAbs_div_of_lambdaLowerBound_le {N : ℕ} [NeZero N] {cMin lam : ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hcMin : cMin ∈ Set.Ioo 0 1) (hlam : 0 < lam)
    (hbound : lambdaLowerBound cMin x ≤ lam) (n : Fin N) :
    cMin ≤ Real.exp ((|x n| - maxAbs x) / lam) := by
  have hlog_neg : Real.log cMin < 0 := Real.log_neg hcMin.1 hcMin.2
  have habs_log : |Real.log cMin| = -Real.log cMin := abs_of_neg hlog_neg
  have habs_pos : 0 < |Real.log cMin| := habs_log ▸ neg_pos.mpr hlog_neg
  rw [lambdaLowerBound_def, div_le_iff₀ habs_pos, habs_log] at hbound
  have hlog_le : Real.log cMin ≤ (|x n| - maxAbs x) / lam := by
    rw [le_div_iff₀ hlam]
    linarith [abs_nonneg (x n)]
  rw [← Real.exp_log hcMin.1]
  exact Real.exp_le_exp.mpr hlog_le

/-- For `cMin ∈ Set.Ioo 0 1`, `0 < lam`, and `lambdaLowerBound cMin x ≤ lam`, the shifted
exponential sum `algShiftedSumExp lam x n` is bounded below by `cMin` at every coordinate `n`. -/
theorem le_algShiftedSumExp_of_lambdaLowerBound_le {N : ℕ} [NeZero N] {cMin lam : ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hcMin : cMin ∈ Set.Ioo 0 1) (hlam : 0 < lam)
    (hbound : lambdaLowerBound cMin x ≤ lam) (n : Fin N) :
    cMin ≤ algShiftedSumExp lam x n := by
  rw [algShiftedSumExp_def]
  linarith [le_exp_sub_maxAbs_div_of_lambdaLowerBound_le hcMin hlam hbound n,
    Real.exp_pos ((-|x n| - maxAbs x) / lam)]

/-- Exactness of `lambdaLowerBound` on vectors having at least one zero coordinate: for
`cMin ∈ Set.Ioo 0 1` and `0 < lam`, if `∃ n, x n = 0`, then
`cMin ≤ Real.exp ((|x n| - maxAbs x) / lam)` holds for all `n` if and only if
`lambdaLowerBound cMin x ≤ lam`. -/
theorem exp_sub_maxAbs_div_ge_iff_lambdaLowerBound_le {N : ℕ} [NeZero N] {cMin lam : ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hcMin : cMin ∈ Set.Ioo 0 1) (hlam : 0 < lam)
    (hsparse : ∃ n : Fin N, x n = 0) :
    (∀ n : Fin N, cMin ≤ Real.exp ((|x n| - maxAbs x) / lam)) ↔ lambdaLowerBound cMin x ≤ lam := by
  constructor
  · intro h
    obtain ⟨n₀, hn₀⟩ := hsparse
    have hn₀_le := h n₀
    rw [hn₀, abs_zero, zero_sub, ← Real.log_le_iff_le_exp hcMin.1, le_div_iff₀ hlam] at hn₀_le
    have hlog_neg : Real.log cMin < 0 := Real.log_neg hcMin.1 hcMin.2
    have habs_log : |Real.log cMin| = -Real.log cMin := abs_of_neg hlog_neg
    have habs_pos : 0 < |Real.log cMin| := habs_log ▸ neg_pos.mpr hlog_neg
    rw [lambdaLowerBound_def, div_le_iff₀ habs_pos, habs_log]
    linarith
  · exact fun hbound n ↦ le_exp_sub_maxAbs_div_of_lambdaLowerBound_le hcMin hlam hbound n

end OverflowSafeGradient

/-! ### 3. Scale-Invariant Tuning of `mu` -/

section ScaleInvariantTuning

/-- Normalization factor
$C^{(\mathbf{x})} = \sum_{n=1}^N \left(e^{x_n / \lambda} +
e^{-x_n / \lambda}\right)^{-\lambda / \mu}$ scaling the unnormalized exponential adaptive
weights. -/
noncomputable def adaptivePartitionFactor {N : ℕ} (lam mu : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ n : Fin N, (Real.exp (x n / lam) + Real.exp (-x n / lam)) ^ (-lam / mu)

/-- Definitional formula for `adaptivePartitionFactor`. -/
lemma adaptivePartitionFactor_def {N : ℕ} (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    adaptivePartitionFactor lam mu x =
      ∑ n : Fin N, (Real.exp (x n / lam) + Real.exp (-x n / lam)) ^ (-lam / mu) := rfl

/-- For `N ≠ 0`, `adaptivePartitionFactor lam mu x` is strictly positive. -/
theorem adaptivePartitionFactor_pos {N : ℕ} [NeZero N] (lam mu : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    0 < adaptivePartitionFactor lam mu x := by
  rw [adaptivePartitionFactor_def]
  exact Finset.sum_pos (fun n _ ↦ Real.rpow_pos_of_pos (by positivity) _) Finset.univ_nonempty

/-- Partition-factor representation of `adaptiveWeight` when `0 < lam`:
$\varphi_n^{(\mathbf{x})} = \frac{1}{C^{(\mathbf{x})}} \exp\left(-h^\lambda_{\mathrm{abs}}(x_n) /
\mu\right)$. -/
theorem adaptiveWeight_eq_inv_partitionFactor_mul_exp {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (mu : ℝ) (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    adaptiveWeight lam mu x n =
      (adaptivePartitionFactor lam mu x)⁻¹ * Real.exp (-smoothAbs lam (x n) / mu) := by
  rw [adaptiveWeight_eq_div_sum_rpow, ← adaptivePartitionFactor_def,
    ← exp_neg_div_smoothAbs hlam (x n), div_eq_inv_mul]

/-- Maximum smoothly approximated absolute value
$\phi = \max(h^\lambda_{\mathrm{abs}}(\mathbf{x})) = \max_{1 \le n \le N}
h^\lambda_{\mathrm{abs}}(x_n)$ for `N ≠ 0`. -/
noncomputable def maxSmoothAbs {N : ℕ} [NeZero N] (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun n ↦ smoothAbs lam (x n)

/-- Definitional formula for `maxSmoothAbs`. -/
lemma maxSmoothAbs_def {N : ℕ} [NeZero N] (lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    maxSmoothAbs lam x = Finset.univ.sup' Finset.univ_nonempty fun n ↦ smoothAbs lam (x n) := rfl

/-- Every coordinate's `smoothAbs` is bounded above by `maxSmoothAbs lam x`. -/
lemma smoothAbs_le_maxSmoothAbs {N : ℕ} [NeZero N] (lam : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (n : Fin N) :
    smoothAbs lam (x n) ≤ maxSmoothAbs lam x :=
  Finset.le_sup' (fun k : Fin N ↦ smoothAbs lam (x k)) (Finset.mem_univ n)

/-- Scale-adaptive parameter $\mu_{\mathrm{tuned}} = \nu \phi = \nu \max(h^\lambda_{\mathrm{abs}}
(\mathbf{x}))$ replacing $\mu$ by a dimensionless parameter $\nu > 0$. -/
noncomputable def tunedMu {N : ℕ} [NeZero N] (lam nu : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  nu * maxSmoothAbs lam x

/-- Definitional formula for `tunedMu`. -/
lemma tunedMu_def {N : ℕ} [NeZero N] (lam nu : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    tunedMu lam nu x = nu * maxSmoothAbs lam x := rfl

/-- For `0 < lam`, `maxSmoothAbs lam x` equals `smoothAbs lam (maxAbs x)`. -/
theorem maxSmoothAbs_eq_smoothAbs_maxAbs {N : ℕ} [NeZero N] {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin N)) :
    maxSmoothAbs lam x = smoothAbs lam (maxAbs x) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun n _ ↦ ?_
    rw [smoothAbs_le_smoothAbs_iff hlam, abs_of_nonneg (maxAbs_nonneg x)]
    exact abs_le_maxAbs x n
  · obtain ⟨n₀, hn₀⟩ := exists_eq_maxAbs x
    calc
      smoothAbs lam (maxAbs x) = smoothAbs lam |x n₀| := by rw [hn₀]
      _ = smoothAbs lam (x n₀) := smoothAbs_abs lam (x n₀)
      _ ≤ maxSmoothAbs lam x := smoothAbs_le_maxSmoothAbs lam x n₀

/-- For `0 < lam`, `maxSmoothAbs lam x` is strictly positive. -/
theorem maxSmoothAbs_pos {N : ℕ} [NeZero N] {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin N)) :
    0 < maxSmoothAbs lam x := by
  rw [maxSmoothAbs_eq_smoothAbs_maxAbs hlam]
  exact smoothAbs_pos hlam (maxAbs x)

/-- For `0 < lam` and `0 < nu`, `tunedMu lam nu x` is strictly positive. -/
theorem tunedMu_pos {N : ℕ} [NeZero N] {lam nu : ℝ} (hlam : 0 < lam) (hnu : 0 < nu)
    (x : EuclideanSpace ℝ (Fin N)) :
    0 < tunedMu lam nu x :=
  mul_pos hnu (maxSmoothAbs_pos hlam x)

/-- Lower range bound under `tunedMu`: for `0 < lam` and `0 < nu`, every unnormalized factor
`Real.exp (-smoothAbs lam (x n) / tunedMu lam nu x)` is bounded below by the input-independent
constant `Real.exp (-1 / nu)`. -/
theorem exp_neg_one_div_le_exp_neg_smoothAbs_div_tunedMu {N : ℕ} [NeZero N] {lam nu : ℝ}
    (hlam : 0 < lam) (hnu : 0 < nu) (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    Real.exp (-1 / nu) ≤ Real.exp (-smoothAbs lam (x n) / tunedMu lam nu x) := by
  have hphi : 0 < maxSmoothAbs lam x := maxSmoothAbs_pos hlam x
  have hmu : 0 < tunedMu lam nu x := tunedMu_pos hlam hnu x
  refine Real.exp_le_exp.mpr ?_
  have hle : smoothAbs lam (x n) / tunedMu lam nu x ≤ 1 / nu := by
    calc
      smoothAbs lam (x n) / tunedMu lam nu x
        ≤ maxSmoothAbs lam x / (nu * maxSmoothAbs lam x) :=
          div_le_div_of_nonneg_right (smoothAbs_le_maxSmoothAbs lam x n) hmu.le
      _ = 1 / nu := by
          rw [mul_comm nu, div_mul_eq_div_div, div_self hphi.ne']
  rw [neg_div, neg_div]
  exact neg_le_neg hle

/-- Strict upper range bound under `tunedMu`: for `0 < lam` and `0 < nu`, every unnormalized
factor `Real.exp (-smoothAbs lam (x n) / tunedMu lam nu x)` is strictly less than `1`. -/
theorem exp_neg_smoothAbs_div_tunedMu_lt_one {N : ℕ} [NeZero N] {lam nu : ℝ}
    (hlam : 0 < lam) (hnu : 0 < nu) (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    Real.exp (-smoothAbs lam (x n) / tunedMu lam nu x) < 1 :=
  Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_neg_of_pos (smoothAbs_pos hlam (x n))) (tunedMu_pos hlam hnu x))

/-- For `0 < lam` and `0 < nu`, `Real.exp (-smoothAbs lam (x n) / tunedMu lam nu x)` attains its
minimum bound `Real.exp (-1 / nu)` if and only if `|x n| = maxAbs x`. -/
theorem exp_neg_smoothAbs_div_tunedMu_eq_iff {N : ℕ} [NeZero N] {lam nu : ℝ}
    (hlam : 0 < lam) (hnu : 0 < nu) (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    Real.exp (-smoothAbs lam (x n) / tunedMu lam nu x) = Real.exp (-1 / nu) ↔
      |x n| = maxAbs x := by
  have hmu : 0 < tunedMu lam nu x := tunedMu_pos hlam hnu x
  rw [Real.exp_injective.eq_iff, div_eq_div_iff hmu.ne' hnu.ne', tunedMu_def]
  have hlin : -smoothAbs lam (x n) * nu = -1 * (nu * maxSmoothAbs lam x) ↔
      smoothAbs lam (x n) = maxSmoothAbs lam x := by
    constructor
    · intro h
      have hmul : nu * smoothAbs lam (x n) = nu * maxSmoothAbs lam x := by linarith
      exact mul_left_cancel₀ hnu.ne' hmul
    · intro h
      rw [h]
      ring
  rw [hlin, maxSmoothAbs_eq_smoothAbs_maxAbs hlam, le_antisymm_iff,
    smoothAbs_le_smoothAbs_iff hlam, smoothAbs_le_smoothAbs_iff hlam,
    abs_of_nonneg (maxAbs_nonneg x), ← le_antisymm_iff]

/-- Joint positive homogeneity of `maxSmoothAbs`: for `0 < c`, scaling both `lam` and `x` by `c`
scales `maxSmoothAbs` by `c`. -/
theorem maxSmoothAbs_smul_pos {N : ℕ} [NeZero N] {c : ℝ} (hc : 0 < c) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    maxSmoothAbs (c * lam) (c • x) = c * maxSmoothAbs lam x := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun n _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, smoothAbs_mul_pos hc]
    exact mul_le_mul_of_nonneg_left (smoothAbs_le_maxSmoothAbs lam x n) hc.le
  · obtain ⟨n₀, -, hn₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k : Fin N ↦ smoothAbs lam (x k))
    calc
      c * maxSmoothAbs lam x = c * smoothAbs lam (x n₀) := by rw [maxSmoothAbs_def, hn₀]
      _ = smoothAbs (c * lam) ((c • x) n₀) := by
          rw [PiLp.smul_apply, smul_eq_mul, smoothAbs_mul_pos hc]
      _ ≤ maxSmoothAbs (c * lam) (c • x) := smoothAbs_le_maxSmoothAbs (c * lam) (c • x) n₀

/-- Joint positive homogeneity of `tunedMu`: for `0 < c`,
`tunedMu (c * lam) nu (c • x) = c * tunedMu lam nu x`. -/
theorem tunedMu_smul_pos {N : ℕ} [NeZero N] {c : ℝ} (hc : 0 < c) (lam nu : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    tunedMu (c * lam) nu (c • x) = c * tunedMu lam nu x := by
  rw [tunedMu_def, tunedMu_def, maxSmoothAbs_smul_pos hc, mul_left_comm]

/-- Joint positive scale invariance of `adaptiveWeight` under simultaneous scaling of `lam`, `mu`,
and `x` by `c > 0`. -/
theorem adaptiveWeight_smul_pos {N : ℕ} {c : ℝ} (hc : 0 < c) (lam mu : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    adaptiveWeight (c * lam) (c * mu) (c • x) n = adaptiveWeight lam mu x n := by
  rw [adaptiveWeight_def, adaptiveWeight_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 (j : Fin N) : (c • x) j / (c * lam) = x j / lam := by
    rw [PiLp.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc.ne']
  have h2 (j : Fin N) : -(c • x) j / (c * lam) = -x j / lam := by
    rw [PiLp.smul_apply, smul_eq_mul, ← mul_neg, mul_div_mul_left _ _ hc.ne']
  rw [h1 n, h2 n, h1 k, h2 k, mul_div_mul_left lam mu hc.ne']

/-- Exact joint `(c • x, c * lam)` scale invariance of `adaptiveWeight` under `tunedMu` for
`0 < c`. -/
theorem adaptiveWeight_tunedMu_smul_pos {N : ℕ} [NeZero N] {c : ℝ} (hc : 0 < c) (lam nu : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    adaptiveWeight (c * lam) (tunedMu (c * lam) nu (c • x)) (c • x) n =
      adaptiveWeight lam (tunedMu lam nu x) x n := by
  rw [tunedMu_smul_pos hc, adaptiveWeight_smul_pos hc]

/-- Asymptotic small-`lam` tuned adaptive weight
$\frac{\exp(-|x_n| / (\nu x_{\max}))}{\sum_{k=1}^N \exp(-|x_k| / (\nu x_{\max}))}$ on
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def limitingTunedWeight {N : ℕ} [NeZero N] (nu : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) : ℝ :=
  Real.exp (-|x n| / (nu * maxAbs x)) / ∑ k : Fin N, Real.exp (-|x k| / (nu * maxAbs x))

/-- Definitional formula for `limitingTunedWeight`. -/
lemma limitingTunedWeight_def {N : ℕ} [NeZero N] (nu : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (n : Fin N) :
    limitingTunedWeight nu x n =
      Real.exp (-|x n| / (nu * maxAbs x)) /
        ∑ k : Fin N, Real.exp (-|x k| / (nu * maxAbs x)) := rfl

/-- Every `limitingTunedWeight nu x n` is strictly positive. -/
theorem limitingTunedWeight_pos {N : ℕ} [NeZero N] (nu : ℝ) (x : EuclideanSpace ℝ (Fin N))
    (n : Fin N) :
    0 < limitingTunedWeight nu x n :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)

/-- The limiting tuned weights sum to `1` across `Fin N`. -/
theorem sum_limitingTunedWeight {N : ℕ} [NeZero N] (nu : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ∑ n : Fin N, limitingTunedWeight nu x n = 1 := by
  simp_rw [limitingTunedWeight_def, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

/-- Exact input-scale invariance of `limitingTunedWeight` in `x` alone: for `0 < c`, scaling `x`
by `c` leaves `limitingTunedWeight nu (c • x) n` unchanged. -/
theorem limitingTunedWeight_smul_pos {N : ℕ} [NeZero N] {c : ℝ} (hc : 0 < c) (nu : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    limitingTunedWeight nu (c • x) n = limitingTunedWeight nu x n := by
  have harg (k : Fin N) :
      -|(c • x) k| / (nu * maxAbs (c • x)) = -|x k| / (nu * maxAbs x) := by
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, maxAbs_smul, abs_of_pos hc]
    calc
      -(c * |x k|) / (nu * (c * maxAbs x))
        = (c * -|x k|) / (c * (nu * maxAbs x)) := by ring
      _ = -|x k| / (nu * maxAbs x) := mul_div_mul_left _ _ hc.ne'
  simp_rw [limitingTunedWeight_def, harg]

/-- As `lam → 0` through positive reals, `maxSmoothAbs lam x` converges to `maxAbs x`. -/
theorem tendsto_maxSmoothAbs {N : ℕ} [NeZero N] (x : EuclideanSpace ℝ (Fin N)) :
    Tendsto (fun lam ↦ maxSmoothAbs lam x) (𝓝[>] 0) (𝓝 (maxAbs x)) := by
  have hlim : Tendsto (fun lam ↦ smoothAbs lam (maxAbs x)) (𝓝[>] 0) (𝓝 (maxAbs x)) := by
    simpa [abs_of_nonneg (maxAbs_nonneg x)] using tendsto_smoothAbs (maxAbs x)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  exact (maxSmoothAbs_eq_smoothAbs_maxAbs hlam x).symm

/-- As `lam → 0` through positive reals, `tunedMu lam nu x` converges to `nu * maxAbs x`. -/
theorem tendsto_tunedMu {N : ℕ} [NeZero N] (nu : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    Tendsto (fun lam ↦ tunedMu lam nu x) (𝓝[>] 0) (𝓝 (nu * maxAbs x)) :=
  tendsto_const_nhds.mul (tendsto_maxSmoothAbs x)

/-- Small-`lam` convergence of the tuned adaptive weights: for `0 < nu` and any nonzero vector
`x ≠ 0`, as `lam → 0` through positive reals (`𝓝[>] 0`),
`adaptiveWeight lam (tunedMu lam nu x) x n` converges to the scale-invariant weight
`limitingTunedWeight nu x n`. -/
theorem tendsto_adaptiveWeight_tunedMu {N : ℕ} [NeZero N] {nu : ℝ} (hnu : 0 < nu)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) (n : Fin N) :
    Tendsto (fun lam ↦ adaptiveWeight lam (tunedMu lam nu x) x n) (𝓝[>] 0)
      (𝓝 (limitingTunedWeight nu x n)) := by
  have hden : nu * maxAbs x ≠ 0 := (mul_pos hnu (maxAbs_pos_iff.mpr hx)).ne'
  have hterm (k : Fin N) :
      Tendsto (fun lam ↦ Real.exp (-smoothAbs lam (x k) / tunedMu lam nu x)) (𝓝[>] 0)
        (𝓝 (Real.exp (-|x k| / (nu * maxAbs x)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp
      (((tendsto_smoothAbs (x k)).neg).div (tendsto_tunedMu nu x) hden)
  have hsum :
      Tendsto (fun lam ↦ ∑ k : Fin N, Real.exp (-smoothAbs lam (x k) / tunedMu lam nu x))
        (𝓝[>] 0) (𝓝 (∑ k : Fin N, Real.exp (-|x k| / (nu * maxAbs x)))) :=
    tendsto_sum_finset Finset.univ _ _ fun k _ ↦ hterm k
  have hsum_ne : (∑ k : Fin N, Real.exp (-|x k| / (nu * maxAbs x))) ≠ 0 :=
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  refine ((hterm n).div hsum hsum_ne).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  exact (adaptiveWeight_eq_exp_smoothAbs_div hlam x n).symm

end ScaleInvariantTuning

/-! ### 4. Four-Dimensional Sparse and Block-Sparse Linear Inverse Problem Benchmark -/

section SignalRecoveryBenchmark

/-- Four-dimensional sparse and block-sparse ground-truth signal
$\mathbf{x}^\star = [2, -1, 0, 0]^{\mathsf{T}} \in \mathbb{R}^4$, whose first two-element block
under `blockPartition4` is active with distinct nonzero magnitudes (`2` and `1`) and whose second
block is identically zero. -/
noncomputable def benchmarkSignal : EuclideanSpace ℝ (Fin 4) :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![2, -1, 0, 0]

/-- Definitional formula for `benchmarkSignal`. -/
lemma benchmarkSignal_def :
    benchmarkSignal = (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![2, -1, 0, 0] := rfl

/-- Coordinate evaluation of `benchmarkSignal`. -/
@[simp, grind =]
lemma benchmarkSignal_apply (n : Fin 4) :
    benchmarkSignal n = (![2, -1, 0, 0] : Fin 4 → ℝ) n := rfl

/-- Underdetermined $3 \times 4$ linear measurement matrix
$\mathbf{A} = \begin{bmatrix} 1 & 0 & 1 & 0 \\ 0 & 1 & 0 & 1 \\ 1 & 1 & 0 & 0 \end{bmatrix}$. -/
def benchmarkMatrix : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 1, 0], ![0, 1, 0, 1], ![1, 1, 0, 0]]

/-- Definitional formula for `benchmarkMatrix`. -/
lemma benchmarkMatrix_def :
    benchmarkMatrix = Matrix.of ![![1, 0, 1, 0], ![0, 1, 0, 1], ![1, 1, 0, 0]] := rfl

/-- Entry evaluation of `benchmarkMatrix`. -/
@[simp, grind =]
lemma benchmarkMatrix_apply (i : Fin 3) (j : Fin 4) :
    benchmarkMatrix i j =
      (![![1, 0, 1, 0], ![0, 1, 0, 1], ![1, 1, 0, 0]] : Fin 3 → Fin 4 → ℝ) i j := rfl

/-- Noiseless observation vector $\mathbf{s} = \mathbf{A}\mathbf{x}^\star \in \mathbb{R}^3$
associated with `benchmarkMatrix` and `benchmarkSignal`. -/
noncomputable def benchmarkObs : EuclideanSpace ℝ (Fin 3) :=
  benchmarkMatrix.toEuclideanLin benchmarkSignal

/-- Definitional formula for `benchmarkObs`. -/
lemma benchmarkObs_def : benchmarkObs = benchmarkMatrix.toEuclideanLin benchmarkSignal := rfl

/-- The ground-truth signal `benchmarkSignal` is nonzero. -/
theorem benchmarkSignal_ne_zero : benchmarkSignal ≠ 0 := by
  intro h
  have h0 : benchmarkSignal 0 = 0 := by rw [h]; rfl
  norm_num [benchmarkSignal_apply] at h0

/-- `minAbs benchmarkSignal` vanishes because the inactive coordinates of `benchmarkSignal` are
zero. -/
theorem minAbs_benchmarkSignal : minAbs benchmarkSignal = 0 :=
  minAbs_eq_zero_iff.mpr ⟨2, by simp⟩

/-- `maxAbs benchmarkSignal` equals `2`. -/
theorem maxAbs_benchmarkSignal : maxAbs benchmarkSignal = 2 := by
  refine le_antisymm (maxAbs_le_iff.mpr fun n ↦ ?_) ?_
  · fin_cases n <;> norm_num [benchmarkSignal_apply]
  · simpa [benchmarkSignal_apply] using abs_le_maxAbs benchmarkSignal 0

/-- The coordinate $\ell_1$ norm of `benchmarkSignal` equals `3`. -/
theorem l1Norm_benchmarkSignal : l1Norm benchmarkSignal = 3 := by
  rw [l1Norm_def, Fin.sum_univ_four]
  norm_num [benchmarkSignal_apply]

/-- The two-block $\ell_{2,1}$ norm `groupL21Norm blockPartition4 benchmarkSignal` equals
`Real.sqrt 5`. -/
theorem groupL21Norm_benchmarkSignal :
    groupL21Norm blockPartition4 benchmarkSignal = Real.sqrt 5 := by
  have hg0 : blockPartition4.groups 0 = ({0, 1} : Finset (Fin 4)) := by
    ext n
    change n ∈ (blockPartition 2 2).groups 0 ↔ n ∈ ({0, 1} : Finset (Fin 4))
    rw [mem_blockPartition_groups]
    fin_cases n <;> decide
  have hg1 : blockPartition4.groups 1 = ({2, 3} : Finset (Fin 4)) := by
    ext n
    change n ∈ (blockPartition 2 2).groups 1 ↔ n ∈ ({2, 3} : Finset (Fin 4))
    rw [mem_blockPartition_groups]
    fin_cases n <;> decide
  have hn0 : ‖restrictGroup benchmarkSignal (blockPartition4.groups 0)‖ = Real.sqrt 5 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_restrictGroup_sq, hg0]
    norm_num [benchmarkSignal_apply]
  have hn1 : ‖restrictGroup benchmarkSignal (blockPartition4.groups 1)‖ = 0 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_restrictGroup_sq, hg1]
    norm_num [benchmarkSignal_apply]
  rw [groupL21Norm_eq_sum, Fin.sum_univ_two, hn0, hn1, add_zero]

/-- On `benchmarkSignal`, for `0 < lam` and `0 < mu`, the adaptive weights strictly increase from
the largest active entry (`n = 0`) to the smaller active entry (`n = 1`) to the zero entries
(`n = 2, 3`), which receive equal maximum weight. -/
theorem adaptiveWeight_benchmarkSignal_ordering {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    adaptiveWeight lam mu benchmarkSignal 0 < adaptiveWeight lam mu benchmarkSignal 1 ∧
      adaptiveWeight lam mu benchmarkSignal 1 < adaptiveWeight lam mu benchmarkSignal 2 ∧
      adaptiveWeight lam mu benchmarkSignal 2 = adaptiveWeight lam mu benchmarkSignal 3 := by
  refine ⟨?_, ?_, adaptiveWeight_eq_of_abs_eq lam mu benchmarkSignal (by simp)⟩
  · exact (adaptiveWeight_lt_adaptiveWeight_iff hlam hmu benchmarkSignal 1 0).mpr (by simp)
  · exact (adaptiveWeight_lt_adaptiveWeight_iff hlam hmu benchmarkSignal 2 1).mpr (by simp)

/-- At `benchmarkSignal`, `leastSquaresFidelity benchmarkMatrix benchmarkObs` vanishes. -/
theorem leastSquaresFidelity_benchmarkSignal :
    leastSquaresFidelity benchmarkMatrix benchmarkObs benchmarkSignal = 0 := by
  rw [leastSquaresFidelity_def, benchmarkObs_def, sub_self, norm_zero]
  norm_num

/-- For `0 < lam` and `0 < mu`, the ULPENS-regularized least-squares objective on the benchmark
linear inverse problem is infinitely differentiable (`C^∞`). -/
theorem contDiff_regularizedCost_ulpens_benchmark {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (gamma : ℝ) :
    ContDiff ℝ ⊤
      (regularizedCost (leastSquaresFidelity benchmarkMatrix benchmarkObs)
        (ulpens lam mu) gamma) := by
  rw [regularizedCost_def]
  exact (contDiff_leastSquaresFidelity benchmarkMatrix benchmarkObs).add
    (contDiff_const.mul (contDiff_ulpens hlam hmu))

/-- For `0 < lam` and `0 < mu`, the Euclidean gradient of the ULPENS-regularized least-squares
objective on the benchmark problem is given by the normal-equation residual plus `gamma` times the
overflow-safe gradient `algGradUlpens lam mu x`. -/
theorem gradient_regularizedCost_ulpens_benchmark {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (gamma : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ∇ (regularizedCost (leastSquaresFidelity benchmarkMatrix benchmarkObs)
        (ulpens lam mu) gamma) x =
      benchmarkMatrixᵀ.toEuclideanLin (benchmarkMatrix.toEuclideanLin x - benchmarkObs) +
        gamma • algGradUlpens lam mu x := by
  rw [gradient_regularizedCost
      (hasGradientAt_leastSquaresFidelity benchmarkMatrix benchmarkObs x).differentiableAt
      (hasGradientAt_ulpens hlam hmu x).differentiableAt,
    gradient_leastSquaresFidelity, ← algGradUlpens_eq_gradient_ulpens hlam hmu x]

/-- For `0 < lam` and `0 < mu`, the structured-sparsity ULPENS-regularized least-squares objective
with `blockPartition4` on the benchmark problem is infinitely differentiable (`C^∞`). -/
theorem contDiff_regularizedCost_structuredUlpens_benchmark {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (gamma : ℝ) :
    ContDiff ℝ ⊤
      (regularizedCost (leastSquaresFidelity benchmarkMatrix benchmarkObs)
        (structuredUlpens lam mu blockPartition4) gamma) := by
  rw [regularizedCost_def]
  exact (contDiff_leastSquaresFidelity benchmarkMatrix benchmarkObs).add
    (contDiff_const.mul (contDiff_structuredUlpens hlam hmu blockPartition4))

end SignalRecoveryBenchmark

end Papers.arxiv_2509_19886
