module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenyang Sun, "Noise Quantification and
   Control in Circuits via Strong Data-Processing Inequalities", arXiv:2507.15108 (v1),
   https://arxiv.org/abs/2507.15108v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Combinatorics.Enumerative.CentralBinomial
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Appendix A: Auxiliary Computations for Noisy Circuits and Majority Gates

This module formalizes Appendix A of Chenyang Sun, *Noise Quantification and Control in Circuits
via Strong Data-Processing Inequalities* (`arXiv:2507.15108v1`), under standard Lean axioms:

- **Limiting distribution of iterated `(a, b)`-noisy channels**:
  diagonalization of the `2 × 2` asymmetric transition matrix, closed-form state distribution of
  `TauCeti.Probability.markovChainLaw`, convergence to `(b / (a + b), a / (a + b))` under the
  repaired condition `0 < a + b < 2`, and three explicit counterexamples exhibiting the statement
  discrepancies.
- **Weighted tail binomial sum**: exact evaluation of
  `∑ k ∈ Finset.Icc (n + 1) (2 * n + 1), C(2n + 1, k) * (2k - 2n - 1)` in both `ℤ` and `ℝ`.
- **Asymptotic slope coefficient**: definition, strict monotonicity,
  explicit two-sided Wallis bounds, and `O(1 / √n)` asymptotic error term for
  `C(n) = 2 ^ (-2n) * (2n + 1) * C(2n, n)`.
- **Upper-tail Chernoff bound for binomial variables**: repaired bound
  requiring `t < N`, specialized integer-threshold bound for majority gates, and an explicit
  counterexample showing failure when `t > N`.

## Main declarations

- `Papers.arxiv_2507_15108.binaryTransitionMatrix`, `_def`, `_apply`, `_mulVec_prob`,
  `binaryTransitionMatrix_diagonalization`: `2 × 2` binary noisy-channel transition matrix and
  its spectral factorization.
- `Papers.arxiv_2507_15108.binaryChannelKernel`, `_def`, `_apply`: canonical Markov kernel on
  `Bool` realizing an `(a, b)`-noisy binary channel.
- `Papers.arxiv_2507_15108.markovChainLaw_binary_step_eq`,
  `Papers.arxiv_2507_15108.markovChainLaw_binary_closed_form`,
  `Papers.arxiv_2507_15108.tendsto_markovChainLaw_binary_limiting_dist`: one-step recursion,
  closed form, and limiting distribution for iterated binary noisy channels.
- `Papers.arxiv_2507_15108.limitingdist_swapped_formula_counterexample`,
  `Papers.arxiv_2507_15108.limitingdist_boundary_oscillation_counterexample`,
  `Papers.arxiv_2507_15108.limitingdist_zero_boundary_counterexample`: counterexample witnesses
  for `\label{lem: limitingdist}`.
- `Papers.arxiv_2507_15108.binomial_weighted_tail_sum_int`,
  `Papers.arxiv_2507_15108.binomial_weighted_tail_sum`: integer and real forms of
  `\label{lem: combosum}`.
- `Papers.arxiv_2507_15108.majoritySlopeCoeff`, `_def`, `_apply`, `_zero`, `_one`,
  `_strictMono`, `one_le_majoritySlopeCoeff`, `majoritySlopeCoeff_bounds`,
  `majoritySlopeCoeff_isBigO`: `\label{lem: asymptotic}`.
- `Papers.arxiv_2507_15108.binomial_chernoff_upper_hasLaw`, `binomial_chernoff_upper`,
  `binomial_chernoff_upper_nat`, `binomial_chernoff_upper_nat_hasLaw`,
  `chernoff_gt_N_counterexample`: repaired `\label{lem: chernoff}` and counterexample for `t > N`.

## Source correspondence

Formalizes Appendix A of `main.tex` (`arXiv:2507.15108v1`):
- `\label{lem: limitingdist}` (L844–L939)
- `\label{lem: combosum}` (L940–L976)
- `\label{lem: asymptotic}` (L978–L998)
- `\label{lem: chernoff}` (L1000–L1036)

## Formalization Notes

- `\label{lem: limitingdist}`: the source swaps the limiting distribution
  `(a / (a + b), b / (a + b))` in place of the true stationary vector
  `(b / (a + b), a / (a + b))`, writes the eigenvector column `(a / b, 1)^T` instead of
  `(b, a)^T` in the diagonalization (failing whenever `a ≠ b` or `b = 0`), and omits the
  hypotheses `0 < a + b` and `a + b < 2` (needed to avoid constancy at `a = b = 0` and period-2
  oscillation at `a = b = 1`).
- `\label{lem: chernoff}`: the source omits the upper bound `t < N`; for `t > N` (e.g. `N = 2`,
  `p = 1/4`, `t = 3`) the probability is `0` while `(N - t)` is negative so the right-hand side
  is strictly negative (`-1 / 324`), and at `t = N` the denominator `N - t` vanishes.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_15108

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix Topology unitInterval NNReal ENNReal

/-! ### Limiting distribution of iterated `(a, b)`-noisy channels -/

/-- The `2 × 2` transition matrix of an `(a, b)`-noisy binary channel, acting on column vectors
`![P(Y = false), P(Y = true)]` with row `0` given by `(1 - a, b)` and row `1` given by
`(a, 1 - b)`. Here `a` is the `false ↦ true` transition probability and `b` is the
`true ↦ false` transition probability. -/
def binaryTransitionMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 - a else b)
    else (if j = 0 then a else 1 - b)

/-- Definitional unfolding of `binaryTransitionMatrix`. -/
theorem binaryTransitionMatrix_def (a b : ℝ) :
    binaryTransitionMatrix a b = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 - a else b)
      else (if j = 0 then a else 1 - b) := by rfl

/-- Entrywise evaluation of `binaryTransitionMatrix`. -/
@[simp]
theorem binaryTransitionMatrix_apply (a b : ℝ) (i j : Fin 2) :
    binaryTransitionMatrix a b i j =
      if i = 0 then (if j = 0 then 1 - a else b)
      else (if j = 0 then a else 1 - b) := by rfl

/-- Action of `binaryTransitionMatrix a b` on an arbitrary vector in `Fin 2 → ℝ`. -/
theorem binaryTransitionMatrix_mulVec (a b : ℝ) (v : Fin 2 → ℝ) :
    binaryTransitionMatrix a b *ᵥ v =
      ![(1 - a) * v 0 + b * v 1, a * v 0 + (1 - b) * v 1] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `binaryTransitionMatrix a b` preserves nonnegativity and unit coordinate sum when
`a, b ∈ [0, 1]`. -/
theorem binaryTransitionMatrix_mulVec_prob {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {v : Fin 2 → ℝ} (hv0 : 0 ≤ v 0) (hv1 : 0 ≤ v 1)
    (hsum : v 0 + v 1 = 1) :
    0 ≤ (binaryTransitionMatrix a b *ᵥ v) 0 ∧
      0 ≤ (binaryTransitionMatrix a b *ᵥ v) 1 ∧
      (binaryTransitionMatrix a b *ᵥ v) 0 + (binaryTransitionMatrix a b *ᵥ v) 1 = 1 := by
  rw [binaryTransitionMatrix_mulVec]
  refine ⟨?_, ?_, ?_⟩
  · dsimp; nlinarith
  · dsimp; nlinarith
  · dsimp; linarith

/-- Right eigenvector `(b, a)^T` of `binaryTransitionMatrix a b` with eigenvalue `1`. -/
theorem binaryTransitionMatrix_mulVec_eigenvector_stationary (a b : ℝ) :
    binaryTransitionMatrix a b *ᵥ ![b, a] = ![b, a] := by
  rw [binaryTransitionMatrix_mulVec]
  ext i
  fin_cases i <;> dsimp <;> ring

/-- Right eigenvector `(-1, 1)^T` of `binaryTransitionMatrix a b` with eigenvalue `1 - a - b`. -/
theorem binaryTransitionMatrix_mulVec_eigenvector_decay (a b : ℝ) :
    binaryTransitionMatrix a b *ᵥ ![-1, 1] = (1 - a - b) • ![-1, 1] := by
  rw [binaryTransitionMatrix_mulVec]
  ext i
  fin_cases i <;> dsimp <;> ring

/-- Spectral factorization of `binaryTransitionMatrix a b` for `a + b ≠ 0` using the corrected
eigenvectors `(b, a)^T` and `(-1, 1)^T` with eigenvalues `1` and `1 - a - b`. -/
theorem binaryTransitionMatrix_diagonalization {a b : ℝ} (hab : a + b ≠ 0) :
    binaryTransitionMatrix a b =
      (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then b else -1) else (if j = 0 then a else 1)) *
      (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else 1 - a - b) *
      (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then 1 / (a + b) else (if j = 0 then -a / (a + b) else b / (a + b))) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two] <;>
    field_simp [hab] <;>
    ring

private theorem binaryEigenBasis_mul_inv {a b : ℝ} (hab : a + b ≠ 0) :
    (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then b else -1) else (if j = 0 then a else 1)) *
      (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then 1 / (a + b) else (if j = 0 then -a / (a + b) else b / (a + b))) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hab] <;>
    ring

private theorem binaryEigenBasisInv_mul {a b : ℝ} (hab : a + b ≠ 0) :
    (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then 1 / (a + b) else (if j = 0 then -a / (a + b) else b / (a + b))) *
      (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then b else -1) else (if j = 0 then a else 1)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hab] <;>
    ring

/-- Explicit matrix power formula for `binaryTransitionMatrix a b` via diagonalization. -/
theorem binaryTransitionMatrix_pow_diagonalization {a b : ℝ} (hab : a + b ≠ 0) (n : ℕ) :
    binaryTransitionMatrix a b ^ n =
      (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then b else -1) else (if j = 0 then a else 1)) *
      (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else (1 - a - b) ^ n) *
      (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then 1 / (a + b) else (if j = 0 then -a / (a + b) else b / (a + b))) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then b else -1) else (if j = 0 then a else 1)
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then 1 / (a + b) else (if j = 0 then -a / (a + b) else b / (a + b))
  let D : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else 1 - a - b
  have hPQ : P * Q = 1 := binaryEigenBasis_mul_inv hab
  have hQP : Q * P = 1 := binaryEigenBasisInv_mul hab
  have hD : binaryTransitionMatrix a b = P * D * Q := binaryTransitionMatrix_diagonalization hab
  have hpow : binaryTransitionMatrix a b ^ n = P * D ^ n * Q := by
    induction n with
    | zero => simp [hPQ]
    | succ n ih =>
      calc
        binaryTransitionMatrix a b ^ (n + 1)
            = binaryTransitionMatrix a b ^ n * binaryTransitionMatrix a b := pow_succ _ n
        _ = (P * D ^ n * Q) * (P * D * Q) := by rw [ih, hD]
        _ = P * D ^ n * (Q * P) * D * Q := by simp only [Matrix.mul_assoc]
        _ = P * (D ^ n * D) * Q := by rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = P * D ^ (n + 1) * Q := by rw [← pow_succ]
  rw [hpow]
  have hDn : D ^ n = Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else (1 - a - b) ^ n := by
    rw [Matrix.diagonal_pow]
    congr 1
    ext i
    fin_cases i <;> simp
  rw [hDn]

/-- Canonical Markov kernel on `Bool` for an `(a, b)`-noisy binary channel: from `false` it flips
to `true` with probability `a`, and from `true` it flips to `false` with probability `b`. -/
def binaryChannelKernel (a b : unitInterval) : Kernel Bool Bool :=
  Kernel.boolKernel Ber(true, false, a) Ber(false, true, b)

/-- Definitional unfolding of `binaryChannelKernel`. -/
theorem binaryChannelKernel_def (a b : unitInterval) :
    binaryChannelKernel a b =
      Kernel.boolKernel Ber(true, false, a) Ber(false, true, b) := by rfl

/-- Evaluation of `binaryChannelKernel a b` on an input state. -/
@[simp]
theorem binaryChannelKernel_apply (a b : unitInterval) (x : Bool) :
    binaryChannelKernel a b x =
      if x then Ber(false, true, b) else Ber(true, false, a) := by
  rw [binaryChannelKernel_def, Kernel.boolKernel_apply]

/-- `binaryChannelKernel a b` is a Markov kernel. -/
instance instIsMarkovKernelBinaryChannelKernel (a b : unitInterval) :
    IsMarkovKernel (binaryChannelKernel a b) := by
  rw [binaryChannelKernel_def]
  infer_instance

/-- Flip probability `false ↦ true` of `binaryChannelKernel a b`. -/
theorem binaryChannelKernel_false_true_toReal (a b : unitInterval) :
    (binaryChannelKernel a b false {true}).toReal = (a : ℝ) := by
  rw [binaryChannelKernel_apply, ← measureReal_def]
  simp [bernoulliMeasure_real_apply_of_mem_of_notMem]

/-- Flip probability `true ↦ false` of `binaryChannelKernel a b`. -/
theorem binaryChannelKernel_true_false_toReal (a b : unitInterval) :
    (binaryChannelKernel a b true {false}).toReal = (b : ℝ) := by
  rw [binaryChannelKernel_apply, ← measureReal_def]
  simp [bernoulliMeasure_real_apply_of_mem_of_notMem]

private lemma bool_prob_add (μ : Measure Bool) [IsProbabilityMeasure μ] :
    μ.real {false} + μ.real {true} = 1 := by
  have hdisj : Disjoint ({false} : Set Bool) {true} :=
    Set.disjoint_singleton.mpr Bool.false_ne_true
  have huniv : ({false} : Set Bool) ∪ {true} = Set.univ := by
    ext x
    cases x <;> simp
  rw [← measureReal_union hdisj (measurableSet_singleton true), huniv, measureReal_def,
    measure_univ, ENNReal.toReal_one]

private lemma kernel_false_false_toReal {κ : Kernel Bool Bool} [IsMarkovKernel κ] {a : ℝ}
    (ha : (κ false {true}).toReal = a) :
    (κ false).real {false} = 1 - a := by
  have h := bool_prob_add (κ false)
  rw [measureReal_def, measureReal_def, ha] at h
  rw [measureReal_def]
  linarith

private lemma kernel_true_true_toReal {κ : Kernel Bool Bool} [IsMarkovKernel κ] {b : ℝ}
    (hb : (κ true {false}).toReal = b) :
    (κ true).real {true} = 1 - b := by
  have h := bool_prob_add (κ true)
  rw [measureReal_def, measureReal_def, hb] at h
  rw [measureReal_def]
  linarith

private lemma markovChainLaw_eval_real (ν : Measure Bool) (κ : Kernel Bool Bool)
    [IsMarkovKernel κ] (n : ℕ) (y : Bool) :
    (markovChainLaw ν κ).real {x | x n = y} =
      ((markovChainLaw ν κ).map (fun x ↦ x n)).real {y} := by
  have hm : Measurable (fun x : ℕ → Bool ↦ x n) := measurable_pi_apply n
  rw [measureReal_def, measureReal_def, Measure.map_apply hm (measurableSet_singleton y)]
  rfl

private lemma markovChainLaw_bool_prob_add (ν : Measure Bool) [IsProbabilityMeasure ν]
    (κ : Kernel Bool Bool) [IsMarkovKernel κ] (n : ℕ) :
    (markovChainLaw ν κ).real {x | x n = false} +
      (markovChainLaw ν κ).real {x | x n = true} = 1 := by
  have hm : Measurable (fun x : ℕ → Bool ↦ x n) := measurable_pi_apply n
  have hmap_prob : IsProbabilityMeasure ((markovChainLaw ν κ).map (fun x ↦ x n)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  rw [markovChainLaw_eval_real ν κ n false, markovChainLaw_eval_real ν κ n true]
  exact bool_prob_add ((markovChainLaw ν κ).map (fun x ↦ x n))

/-- One-step recursion for the `false` state probability of a binary homogeneous Markov chain. -/
theorem markovChainLaw_binary_step_eq (ν : Measure Bool) [IsProbabilityMeasure ν]
    (κ : Kernel Bool Bool) [IsMarkovKernel κ] {a b : ℝ}
    (ha : (κ false {true}).toReal = a) (hb : (κ true {false}).toReal = b) (n : ℕ) :
    (markovChainLaw ν κ).real {x | x (n + 1) = false} =
      (1 - a) * (markovChainLaw ν κ).real {x | x n = false} +
        b * (1 - (markovChainLaw ν κ).real {x | x n = false}) := by
  have hm_n : Measurable (fun x : ℕ → Bool ↦ x n) := measurable_pi_apply n
  let μn : Measure Bool := (markovChainLaw ν κ).map (fun x ↦ x n)
  have hμn_prob : IsProbabilityMeasure μn :=
    (Measure.isProbabilityMeasure_map_iff hm_n.aemeasurable).2 inferInstance
  have hsucc : (markovChainLaw ν κ).real {x | x (n + 1) = false} = (κ ∘ₘ μn).real {false} := by
    rw [markovChainLaw_eval_real ν κ (n + 1) false, markovChainLaw_map_eval_succ]
  have hbind : (κ ∘ₘ μn) {false} = κ false {false} * μn {false} + κ true {false} * μn {true} := by
    rw [Measure.bind_apply (measurableSet_singleton false) κ.aemeasurable, lintegral_fintype,
      Fintype.sum_bool, add_comm]
  rw [hsucc, measureReal_def, hbind, ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _)
    (measure_ne_top _ _)) (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hkff : (κ false {false}).toReal = 1 - a := by
    simpa [measureReal_def] using kernel_false_false_toReal ha
  have hμn_false : (μn {false}).toReal = (markovChainLaw ν κ).real {x | x n = false} := by
    rw [← measureReal_def, ← markovChainLaw_eval_real ν κ n false]
  have hμn_true : (μn {true}).toReal = 1 - (markovChainLaw ν κ).real {x | x n = false} := by
    have h1 := bool_prob_add μn
    rw [measureReal_def, measureReal_def, hμn_false] at h1
    linarith
  rw [hkff, hb, hμn_false, hμn_true]

private lemma markovChainLaw_binary_vec_eq_pow_mulVec (ν : Measure Bool) [IsProbabilityMeasure ν]
    (κ : Kernel Bool Bool) [IsMarkovKernel κ] {a b : ℝ}
    (ha : (κ false {true}).toReal = a) (hb : (κ true {false}).toReal = b) (n : ℕ) :
    ![(markovChainLaw ν κ).real {x | x n = false}, (markovChainLaw ν κ).real {x | x n = true}] =
      binaryTransitionMatrix a b ^ n *ᵥ ![ν.real {false}, ν.real {true}] := by
  induction n with
  | zero =>
    have h0 : (markovChainLaw ν κ).real {x | x 0 = false} = ν.real {false} := by
      rw [markovChainLaw_eval_real ν κ 0 false, markovChainLaw_map_eval_zero]
    have h1 : (markovChainLaw ν κ).real {x | x 0 = true} = ν.real {true} := by
      rw [markovChainLaw_eval_real ν κ 0 true, markovChainLaw_map_eval_zero]
    simp [h0, h1]
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih, binaryTransitionMatrix_mulVec]
    have hstep := markovChainLaw_binary_step_eq ν κ ha hb n
    have hsum_n := markovChainLaw_bool_prob_add ν κ n
    have hsum_succ := markovChainLaw_bool_prob_add ν κ (n + 1)
    have htrue_n : (markovChainLaw ν κ).real {x | x n = true} =
        1 - (markovChainLaw ν κ).real {x | x n = false} := by linarith
    have hfalse_succ : (markovChainLaw ν κ).real {x | x (n + 1) = false} =
        (1 - a) * (markovChainLaw ν κ).real {x | x n = false} +
          b * (markovChainLaw ν κ).real {x | x n = true} := by
      rw [hstep, htrue_n]
    have htrue_succ : (markovChainLaw ν κ).real {x | x (n + 1) = true} =
        a * (markovChainLaw ν κ).real {x | x n = false} +
          (1 - b) * (markovChainLaw ν κ).real {x | x n = true} := by
      linarith
    ext i
    fin_cases i
    · exact hfalse_succ
    · exact htrue_succ

/-- Closed-form time-`n` state distribution of an `(a, b)`-noisy binary Markov chain when
`a + b ≠ 0`, obtained via spectral diagonalization of `binaryTransitionMatrix a b`. -/
theorem markovChainLaw_binary_closed_form (ν : Measure Bool) [IsProbabilityMeasure ν]
    (κ : Kernel Bool Bool) [IsMarkovKernel κ] {a b : ℝ}
    (ha : (κ false {true}).toReal = a) (hb : (κ true {false}).toReal = b)
    (hab : a + b ≠ 0) (n : ℕ) :
    (markovChainLaw ν κ).real {x | x n = false} =
        b / (a + b) + (1 - a - b) ^ n * (ν.real {false} - b / (a + b)) ∧
      (markovChainLaw ν κ).real {x | x n = true} =
        a / (a + b) + (1 - a - b) ^ n * (ν.real {true} - a / (a + b)) := by
  have hvec := markovChainLaw_binary_vec_eq_pow_mulVec ν κ ha hb n
  rw [binaryTransitionMatrix_pow_diagonalization hab n] at hvec
  have hsum : ν.real {false} + ν.real {true} = 1 := bool_prob_add ν
  have h0 := congrFun hvec 0
  have h1 := congrFun hvec 1
  have hne01 : (0 : Fin 2) ≠ 1 := by decide
  have hne10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
    Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
    hne01, hne10] at h0 h1
  constructor
  · rw [h0]
    field_simp [hab]
    linear_combination b * (1 - (1 - a - b) ^ n) * hsum
  · rw [h1]
    field_simp [hab]
    linear_combination a * (1 - (1 - a - b) ^ n) * hsum

/-- **Repaired `\label{lem: limitingdist}`**: for any initial probability measure `ν` and any
`(a, b)`-noisy Markov kernel `κ` with `0 < a + b` and `a + b < 2`, the state probabilities at time
`n` converge to `(b / (a + b), a / (a + b))`. -/
theorem tendsto_markovChainLaw_binary_limiting_dist (ν : Measure Bool) [IsProbabilityMeasure ν]
    (κ : Kernel Bool Bool) [IsMarkovKernel κ] {a b : ℝ}
    (ha : (κ false {true}).toReal = a) (hb : (κ true {false}).toReal = b)
    (hab_pos : 0 < a + b) (hab_lt : a + b < 2) :
    Tendsto (fun n ↦ (markovChainLaw ν κ).real {x | x n = false}) atTop (𝓝 (b / (a + b))) ∧
      Tendsto (fun n ↦ (markovChainLaw ν κ).real {x | x n = true}) atTop (𝓝 (a / (a + b))) := by
  have hab : a + b ≠ 0 := hab_pos.ne'
  have hpow : Tendsto (fun n : ℕ ↦ (1 - a - b) ^ n) atTop (𝓝 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    rw [abs_lt]
    constructor <;> linarith
  have hf : (fun n ↦ (markovChainLaw ν κ).real {x | x n = false}) =
      fun n ↦ b / (a + b) + (1 - a - b) ^ n * (ν.real {false} - b / (a + b)) := by
    ext n
    exact (markovChainLaw_binary_closed_form ν κ ha hb hab n).1
  have ht : (fun n ↦ (markovChainLaw ν κ).real {x | x n = true}) =
      fun n ↦ a / (a + b) + (1 - a - b) ^ n * (ν.real {true} - a / (a + b)) := by
    ext n
    exact (markovChainLaw_binary_closed_form ν κ ha hb hab n).2
  constructor
  · rw [hf]
    simpa using tendsto_const_nhds.add (hpow.mul tendsto_const_nhds)
  · rw [ht]
    simpa using tendsto_const_nhds.add (hpow.mul tendsto_const_nhds)

/-- **Erratum counterexample 1 for `\label{lem: limitingdist}`**: for `a = 1/2`, `b = 1/4`, and
initial law `Measure.dirac false`, the probability of `false` converges to `1/3 = b / (a + b)`,
refuting the source claim `a / (a + b) = 2/3`. -/
theorem limitingdist_swapped_formula_counterexample :
    ∃ (κ : Kernel Bool Bool) (_ : IsMarkovKernel κ),
      (κ false {true}).toReal = (1 / 2 : ℝ) ∧
        (κ true {false}).toReal = (1 / 4 : ℝ) ∧
        Tendsto (fun n ↦ (markovChainLaw (Measure.dirac false) κ).real {x | x n = false})
          atTop (𝓝 (1 / 3 : ℝ)) ∧
        ¬ Tendsto (fun n ↦ (markovChainLaw (Measure.dirac false) κ).real {x | x n = false})
          atTop (𝓝 ((1 / 2 : ℝ) / (1 / 2 + 1 / 4))) := by
  let a : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let b : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let κ := binaryChannelKernel a b
  have ha : (κ false {true}).toReal = (1 / 2 : ℝ) := by simp [κ, a]
  have hb : (κ true {false}).toReal = (1 / 4 : ℝ) := by simp [κ, b]
  have hlim := (tendsto_markovChainLaw_binary_limiting_dist (Measure.dirac false) κ
    ha hb (by norm_num) (by norm_num)).1
  have hval : (1 / 4 : ℝ) / (1 / 2 + 1 / 4) = 1 / 3 := by norm_num
  rw [hval] at hlim
  refine ⟨κ, inferInstance, ha, hb, hlim, ?_⟩
  intro hbad
  have heq : (1 / 3 : ℝ) = (1 / 2 : ℝ) / (1 / 2 + 1 / 4) := tendsto_nhds_unique hlim hbad
  norm_num at heq

/-- **Erratum counterexample 2 for `\label{lem: limitingdist}`**: at the omitted boundary
`a = 1, b = 1` (`a + b = 2`), the deterministic swap channel started at `false` alternates between
`1` at even steps and `0` at odd steps, so no limit exists. -/
theorem limitingdist_boundary_oscillation_counterexample :
    ∃ (κ : Kernel Bool Bool) (_ : IsMarkovKernel κ),
      (κ false {true}).toReal = (1 : ℝ) ∧
        (κ true {false}).toReal = (1 : ℝ) ∧
        (∀ k : ℕ, (markovChainLaw (Measure.dirac false) κ).real {x | x (2 * k) = false} = 1) ∧
        (∀ k : ℕ,
          (markovChainLaw (Measure.dirac false) κ).real {x | x (2 * k + 1) = false} = 0) ∧
        ¬ ∃ L : ℝ,
          Tendsto (fun n ↦ (markovChainLaw (Measure.dirac false) κ).real {x | x n = false})
            atTop (𝓝 L) := by
  let κ := binaryChannelKernel 1 1
  have ha : (κ false {true}).toReal = (1 : ℝ) := by simp [κ]
  have hb : (κ true {false}).toReal = (1 : ℝ) := by simp [κ]
  have hclosed (n : ℕ) : (markovChainLaw (Measure.dirac false) κ).real {x | x n = false} =
      (1 / 2 : ℝ) + (-1 : ℝ) ^ n * (1 / 2 : ℝ) := by
    have h := (markovChainLaw_binary_closed_form (Measure.dirac false) κ ha hb
      (by norm_num) n).1
    have hdirac : (Measure.dirac false).real ({false} : Set Bool) = 1 := by
      simp [measureReal_def]
    rw [hdirac] at h
    convert h using 1
    ring
  have heven (k : ℕ) :
      (markovChainLaw (Measure.dirac false) κ).real {x | x (2 * k) = false} = 1 := by
    rw [hclosed (2 * k), pow_mul]
    norm_num
  have hodd (k : ℕ) :
      (markovChainLaw (Measure.dirac false) κ).real {x | x (2 * k + 1) = false} = 0 := by
    rw [hclosed (2 * k + 1), pow_succ, pow_mul]
    norm_num
  refine ⟨κ, inferInstance, ha, hb, heven, hodd, ?_⟩
  rintro ⟨L, hL⟩
  have htwo : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have htwo1 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have hL_even : Tendsto (fun k : ℕ ↦
      (markovChainLaw (Measure.dirac false) κ).real {x | x (2 * k) = false}) atTop (𝓝 L) :=
    hL.comp htwo
  have hL_odd : Tendsto (fun k : ℕ ↦
      (markovChainLaw (Measure.dirac false) κ).real {x | x (2 * k + 1) = false}) atTop (𝓝 L) :=
    hL.comp htwo1
  have hL1 : L = 1 := tendsto_nhds_unique hL_even (by simp [heven])
  have hL0 : L = 0 := tendsto_nhds_unique hL_odd (by simp [hodd])
  linarith

/-- **Erratum counterexample 3 for `\label{lem: limitingdist}`**: at the omitted degenerate
boundary `a = 0, b = 0` (`a + b = 0`), the chain started at `false` remains at `false` with
probability `1` while the chain started at `true` remains at `false` with probability `0`, so no
initial-law-independent limiting probability `L` exists. -/
theorem limitingdist_zero_boundary_counterexample :
    ∃ (κ : Kernel Bool Bool) (_ : IsMarkovKernel κ),
      (κ false {true}).toReal = (0 : ℝ) ∧
        (κ true {false}).toReal = (0 : ℝ) ∧
        (∀ n : ℕ, (markovChainLaw (Measure.dirac false) κ).real {x | x n = false} = 1) ∧
        (∀ n : ℕ, (markovChainLaw (Measure.dirac true) κ).real {x | x n = false} = 0) ∧
        ¬ ∃ L : ℝ, ∀ (ν : Measure Bool), IsProbabilityMeasure ν →
          Tendsto (fun n ↦ (markovChainLaw ν κ).real {x | x n = false}) atTop (𝓝 L) := by
  let κ := binaryChannelKernel 0 0
  have ha : (κ false {true}).toReal = (0 : ℝ) := by simp [κ]
  have hb : (κ true {false}).toReal = (0 : ℝ) := by simp [κ]
  have hconst_false (n : ℕ) :
      (markovChainLaw (Measure.dirac false) κ).real {x | x n = false} = 1 := by
    induction n with
    | zero =>
      rw [markovChainLaw_eval_real (Measure.dirac false) κ 0 false, markovChainLaw_map_eval_zero]
      simp [measureReal_def]
    | succ n ih =>
      rw [markovChainLaw_binary_step_eq (Measure.dirac false) κ ha hb n, ih]
      norm_num
  have hconst_true (n : ℕ) :
      (markovChainLaw (Measure.dirac true) κ).real {x | x n = false} = 0 := by
    induction n with
    | zero =>
      rw [markovChainLaw_eval_real (Measure.dirac true) κ 0 false, markovChainLaw_map_eval_zero]
      simp [measureReal_def]
    | succ n ih =>
      rw [markovChainLaw_binary_step_eq (Measure.dirac true) κ ha hb n, ih]
      norm_num
  refine ⟨κ, inferInstance, ha, hb, hconst_false, hconst_true, ?_⟩
  rintro ⟨L, hL⟩
  have h1 : (1 : ℝ) = L :=
    tendsto_nhds_unique (by simp [hconst_false]) (hL (Measure.dirac false) inferInstance)
  have h0 : (0 : ℝ) = L :=
    tendsto_nhds_unique (by simp [hconst_true]) (hL (Measure.dirac true) inferInstance)
  linarith

/-! ### Weighted tail binomial sum -/

private lemma sum_Icc_choose_half (n : ℕ) :
    ∑ k ∈ Finset.Icc (n + 1) (2 * n + 1), (2 * n + 1).choose k = 2 ^ (2 * n) := by
  have hbij : ∑ k ∈ Finset.Icc (n + 1) (2 * n + 1), (2 * n + 1).choose k =
      ∑ i ∈ Finset.range (n + 1), (2 * n + 1).choose i := by
    refine Finset.sum_bij (fun k _ ↦ 2 * n + 1 - k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      refine ⟨2 * n + 1 - i, Finset.mem_Icc.2 (by omega), by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact (Nat.choose_symm hk.2).symm
  rw [hbij, Nat.sum_range_choose_halfway, show (4 : ℕ) ^ n = 2 ^ (2 * n) by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]]

private lemma two_mul_sum_Icc_even_choose (n : ℕ) :
    2 * ∑ m ∈ Finset.Icc n (2 * n), (2 * n).choose m = 2 ^ (2 * n) + (2 * n).choose n := by
  have hsymm : ∑ m ∈ Finset.Icc n (2 * n), (2 * n).choose m =
      ∑ i ∈ Finset.range (n + 1), (2 * n).choose i := by
    refine Finset.sum_bij (fun m _ ↦ 2 * n - m) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_range]
      omega
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_Icc] at hm₁ hm₂
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      refine ⟨2 * n - i, Finset.mem_Icc.2 (by omega), by omega⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      exact (Nat.choose_symm hm.2).symm
  have hsplit_Icc : Finset.Icc n (2 * n) = insert n (Finset.Ioc n (2 * n)) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    omega
  have hnot_mem : n ∉ Finset.Ioc n (2 * n) := by simp
  have hdisj : Disjoint (Finset.range (n + 1)) (Finset.Ioc n (2 * n)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [Finset.mem_range] at hm1
    rw [Finset.mem_Ioc] at hm2
    omega
  have hunion : Finset.range (n + 1) ∪ Finset.Ioc n (2 * n) = Finset.range (2 * n + 1) := by
    ext m
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]
    omega
  calc
    2 * ∑ m ∈ Finset.Icc n (2 * n), (2 * n).choose m
        = (∑ m ∈ Finset.range (n + 1), (2 * n).choose m) +
            ∑ m ∈ Finset.Icc n (2 * n), (2 * n).choose m := by
          rw [← hsymm, two_mul]
    _ = (∑ m ∈ Finset.range (n + 1), (2 * n).choose m) +
          ((2 * n).choose n + ∑ m ∈ Finset.Ioc n (2 * n), (2 * n).choose m) := by
          rw [hsplit_Icc, Finset.sum_insert hnot_mem]
    _ = ((∑ m ∈ Finset.range (n + 1), (2 * n).choose m) +
            ∑ m ∈ Finset.Ioc n (2 * n), (2 * n).choose m) + (2 * n).choose n := by ring
    _ = (∑ m ∈ Finset.range (2 * n + 1), (2 * n).choose m) + (2 * n).choose n := by
          rw [← Finset.sum_union hdisj, hunion]
    _ = 2 ^ (2 * n) + (2 * n).choose n := by rw [Nat.sum_range_choose]

private lemma sum_Icc_choose_mul_nat (n : ℕ) :
    ∑ k ∈ Finset.Icc (n + 1) (2 * n + 1), (2 * n + 1).choose k * k =
      (2 * n + 1) * ∑ m ∈ Finset.Icc n (2 * n), (2 * n).choose m := by
  have hterm : ∑ k ∈ Finset.Icc (n + 1) (2 * n + 1), (2 * n + 1).choose k * k =
      ∑ k ∈ Finset.Icc (n + 1) (2 * n + 1), (2 * n + 1) * (2 * n).choose (k - 1) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact (Nat.add_one_mul_choose_eq (2 * n) m).symm
  rw [hterm, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    refine ⟨m + 1, Finset.mem_Icc.2 (by omega), by omega⟩
  · intro _ _
    rfl

/-- **Combinatorial sum, integer form**:
`∑ k ∈ Finset.Icc (n + 1) (2 * n + 1), C(2n + 1, k) * (2k - 2n - 1) = (2n + 1) * C(2n, n)`. -/
theorem binomial_weighted_tail_sum_int (n : ℕ) :
    ∑ k ∈ Finset.Icc (n + 1) (2 * n + 1),
        ((2 * n + 1).choose k : ℤ) * (2 * (k : ℤ) - 2 * n - 1) =
      (2 * n + 1 : ℤ) * ((2 * n).choose n : ℤ) := by
  have hsplit :
      ∑ k ∈ Finset.Icc (n + 1) (2 * n + 1),
          ((2 * n + 1).choose k : ℤ) * (2 * (k : ℤ) - 2 * n - 1) =
        2 * ∑ k ∈ Finset.Icc (n + 1) (2 * n + 1), ((2 * n + 1).choose k * k : ℤ) -
          (2 * n + 1 : ℤ) *
            ∑ k ∈ Finset.Icc (n + 1) (2 * n + 1), ((2 * n + 1).choose k : ℤ) := by
    simp_rw [mul_sub, sub_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
  have h1 : (∑ k ∈ Finset.Icc (n + 1) (2 * n + 1), ((2 * n + 1).choose k : ℤ)) =
      ((2 ^ (2 * n) : ℕ) : ℤ) := by
    exact_mod_cast sum_Icc_choose_half n
  have h2 : (∑ k ∈ Finset.Icc (n + 1) (2 * n + 1), ((2 * n + 1).choose k * k : ℤ)) =
      (2 * n + 1 : ℤ) * ((∑ m ∈ Finset.Icc n (2 * n), (2 * n).choose m : ℕ) : ℤ) := by
    exact_mod_cast sum_Icc_choose_mul_nat n
  have h3 : 2 * ((∑ m ∈ Finset.Icc n (2 * n), (2 * n).choose m : ℕ) : ℤ) =
      ((2 ^ (2 * n) : ℕ) : ℤ) + ((2 * n).choose n : ℤ) := by
    exact_mod_cast two_mul_sum_Icc_even_choose n
  rw [hsplit, h1, h2]
  linear_combination (2 * n + 1 : ℤ) * h3

/-- **Combinatorial sum, real form**. -/
theorem binomial_weighted_tail_sum (n : ℕ) :
    ∑ k ∈ Finset.Icc (n + 1) (2 * n + 1),
        ((2 * n + 1).choose k : ℝ) * (2 * (k : ℝ) - 2 * n - 1) =
      (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) := by
  have hz := congrArg (Int.cast : ℤ → ℝ) (binomial_weighted_tail_sum_int n)
  push_cast at hz
  exact hz

/-! ### Asymptotics of the majority slope coefficient -/

/-- Critical slope coefficient `C(n) = 2 ^ (-2n) * (2n + 1) * C(2n, n)` of the `(2n + 1)`-majority
error function at `p = 1 / 2`. -/
def majoritySlopeCoeff (n : ℕ) : ℝ :=
  (2⁻¹ : ℝ) ^ (2 * n) * (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)

/-- Definitional unfolding of `majoritySlopeCoeff`. -/
theorem majoritySlopeCoeff_def (n : ℕ) :
    majoritySlopeCoeff n = (2⁻¹ : ℝ) ^ (2 * n) * (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) := by
  rfl

/-- Simp-friendly application lemma for `majoritySlopeCoeff`. -/
@[simp]
theorem majoritySlopeCoeff_apply (n : ℕ) :
    majoritySlopeCoeff n = (2⁻¹ : ℝ) ^ (2 * n) * (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) := by
  rfl

/-- Base value `C(0) = 1`. -/
theorem majoritySlopeCoeff_zero : majoritySlopeCoeff 0 = 1 := by
  simp

/-- Value `C(1) = 3 / 2` corresponding to von Neumann's `3`-majority threshold `1 / 6`. -/
theorem majoritySlopeCoeff_one : majoritySlopeCoeff 1 = 3 / 2 := by
  rw [majoritySlopeCoeff_def]
  norm_num [Nat.choose]

private lemma choose_two_mul_succ_nat (n : ℕ) :
    (n + 1) * (2 * (n + 1)).choose (n + 1) = 2 * (2 * n + 1) * (2 * n).choose n := by
  have h1 : (2 * (n + 1)).choose (n + 1) = 2 * (2 * n + 1).choose n := by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.choose_succ_succ,
      Nat.choose_symm_half n]
    omega
  have h2 : (n + 1) * (2 * n + 1).choose n = (2 * n + 1) * (2 * n).choose n := by
    rw [← Nat.choose_symm_half n, mul_comm (n + 1), ← Nat.add_one_mul_choose_eq]
  rw [h1]
  linarith

private lemma majoritySlopeCoeff_pos (n : ℕ) : 0 < majoritySlopeCoeff n := by
  rw [majoritySlopeCoeff_def]
  have hcb : (0 : ℝ) < (2 * n).choose n := Nat.cast_pos.2 (Nat.centralBinom_pos n)
  positivity

/-- Recurrence `C(n + 1) = ((2n + 3) / (2n + 2)) * C(n)`. -/
theorem majoritySlopeCoeff_succ (n : ℕ) :
    majoritySlopeCoeff (n + 1) =
      ((2 * (n : ℝ) + 3) / (2 * (n : ℝ) + 2)) * majoritySlopeCoeff n := by
  have hcb : ((2 * (n + 1)).choose (n + 1) : ℝ) =
      (2 * (2 * (n : ℝ) + 1) / ((n : ℝ) + 1)) * ((2 * n).choose n : ℝ) := by
    have hz : ((n + 1 : ℝ)) * ((2 * (n + 1)).choose (n + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) := by
      exact_mod_cast choose_two_mul_succ_nat n
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1]
    linarith
  rw [majoritySlopeCoeff_def, majoritySlopeCoeff_def, hcb]
  have hpow : (2⁻¹ : ℝ) ^ (2 * (n + 1)) = (2⁻¹ : ℝ) ^ 2 * (2⁻¹ : ℝ) ^ (2 * n) := by
    rw [show 2 * (n + 1) = 2 + 2 * n by omega, pow_add]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2n2 : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
  rw [hpow]
  push_cast
  field_simp [hn1, h2n2]
  ring

/-- `majoritySlopeCoeff` is strictly increasing on `ℕ`. -/
theorem majoritySlopeCoeff_strictMono : StrictMono majoritySlopeCoeff := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [majoritySlopeCoeff_succ]
  refine lt_mul_of_one_lt_left (majoritySlopeCoeff_pos n) ?_
  rw [one_lt_div (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 2)]
  linarith

/-- `majoritySlopeCoeff n ≥ 1` for every `n : ℕ`. -/
theorem one_le_majoritySlopeCoeff (n : ℕ) : 1 ≤ majoritySlopeCoeff n := by
  simpa only [majoritySlopeCoeff_zero] using
    majoritySlopeCoeff_strictMono.monotone (Nat.zero_le n)

/-- **Two-sided finite-`n` bounds for `\label{lem: asymptotic}`**: for every `n ≥ 1`,
`0 < C(n) - (2 / √π) * √n < 1 / √(π * n)`. -/
theorem majoritySlopeCoeff_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 < majoritySlopeCoeff n - 2 / Real.sqrt Real.pi * Real.sqrt n ∧
      majoritySlopeCoeff n - 2 / Real.sqrt Real.pi * Real.sqrt n <
        1 / Real.sqrt (Real.pi * n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpin_pos : 0 < Real.pi * n := mul_pos hpi_pos hn_pos
  have hhalf_pos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  have hpih_pos : 0 < Real.pi * ((n : ℝ) + 1 / 2) := mul_pos hpi_pos hhalf_pos
  have hpow_inv : (2⁻¹ : ℝ) ^ (2 * n) * (4 : ℝ) ^ n = 1 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 n, ← mul_pow]
    norm_num
  have hsqrt_pin : Real.sqrt (Real.pi * n) = Real.sqrt Real.pi * Real.sqrt n :=
    Real.sqrt_mul hpi_pos.le n
  have h_main : 2 / Real.sqrt Real.pi * Real.sqrt n =
      2 * (n : ℝ) / Real.sqrt (Real.pi * n) := by
    rw [hsqrt_pin]
    have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hs_pi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.2 hpi_pos
    have hs_n : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.2 hn_pos
    field_simp [hs_pi, hs_n]
    linarith [hsq]
  have hlower_wallis := Nat.four_pow_div_sqrt_pi_mul_lt_two_mul_choose n
  have hupper_wallis := Nat.two_mul_choose_lt_four_pow_div_sqrt_pi_mul hn
  have hpos_coeff : (0 : ℝ) < (2⁻¹ : ℝ) ^ (2 * n) * (2 * (n : ℝ) + 1) := by positivity
  have hC_lower : (2 * (n : ℝ) + 1) / Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) <
      majoritySlopeCoeff n := by
    rw [majoritySlopeCoeff_def]
    calc
      (2 * (n : ℝ) + 1) / Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2))
          = (2⁻¹ : ℝ) ^ (2 * n) * (2 * (n : ℝ) + 1) *
              ((4 : ℝ) ^ n / Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2))) := by
            rw [mul_div_assoc']
            congr 1
            calc
              2 * (n : ℝ) + 1 = 1 * (2 * (n : ℝ) + 1) := (one_mul _).symm
              _ = (2⁻¹ : ℝ) ^ (2 * n) * (4 : ℝ) ^ n * (2 * (n : ℝ) + 1) := by rw [hpow_inv]
              _ = (2⁻¹ : ℝ) ^ (2 * n) * (2 * (n : ℝ) + 1) * (4 : ℝ) ^ n := by ring
      _ < (2⁻¹ : ℝ) ^ (2 * n) * (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) :=
          mul_lt_mul_of_pos_left hlower_wallis hpos_coeff
  have hC_upper : majoritySlopeCoeff n < (2 * (n : ℝ) + 1) / Real.sqrt (Real.pi * n) := by
    rw [majoritySlopeCoeff_def]
    calc
      (2⁻¹ : ℝ) ^ (2 * n) * (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)
          < (2⁻¹ : ℝ) ^ (2 * n) * (2 * (n : ℝ) + 1) *
              ((4 : ℝ) ^ n / Real.sqrt (Real.pi * n)) :=
            mul_lt_mul_of_pos_left hupper_wallis hpos_coeff
      _ = (2 * (n : ℝ) + 1) / Real.sqrt (Real.pi * n) := by
            rw [mul_div_assoc']
            congr 1
            calc
              (2⁻¹ : ℝ) ^ (2 * n) * (2 * (n : ℝ) + 1) * (4 : ℝ) ^ n
                  = (2⁻¹ : ℝ) ^ (2 * n) * (4 : ℝ) ^ n * (2 * (n : ℝ) + 1) := by ring
              _ = 1 * (2 * (n : ℝ) + 1) := by rw [hpow_inv]
              _ = 2 * (n : ℝ) + 1 := one_mul _
  have hgap_lower : 2 / Real.sqrt Real.pi * Real.sqrt n <
      (2 * (n : ℝ) + 1) / Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) := by
    have hsqrt_pih : Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) =
        Real.sqrt Real.pi * Real.sqrt ((n : ℝ) + 1 / 2) := Real.sqrt_mul hpi_pos.le _
    rw [hsqrt_pih]
    have hs_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 hpi_pos
    have hs_h : 0 < Real.sqrt ((n : ℝ) + 1 / 2) := Real.sqrt_pos.2 hhalf_pos
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hs_pi (mul_pos hs_pi hs_h)]
    have hsq_lt : (2 * Real.sqrt n * Real.sqrt ((n : ℝ) + 1 / 2)) ^ 2 <
        (2 * (n : ℝ) + 1) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hhalf_pos.le]
      nlinarith
    have hprod_lt : 2 * Real.sqrt n * Real.sqrt ((n : ℝ) + 1 / 2) < 2 * (n : ℝ) + 1 :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
    nlinarith
  constructor
  · linarith
  · have hsplit : (2 * (n : ℝ) + 1) / Real.sqrt (Real.pi * n) =
        2 * (n : ℝ) / Real.sqrt (Real.pi * n) + 1 / Real.sqrt (Real.pi * n) := by
      rw [add_div]
    linarith

/-- **Asymptotic formula**:
`C(n) - (2 / √π) * √n = O(1 / √n)` as `n → ∞`. -/
theorem majoritySlopeCoeff_isBigO :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ majoritySlopeCoeff n - 2 / Real.sqrt Real.pi * Real.sqrt n)
      (fun n : ℕ ↦ 1 / Real.sqrt n) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 / Real.sqrt Real.pi, Filter.eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩⟩
  obtain ⟨hpos, hlt⟩ := majoritySlopeCoeff_bounds hn
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hsqrt_pin : Real.sqrt (Real.pi * n) = Real.sqrt Real.pi * Real.sqrt n :=
    Real.sqrt_mul hpi_pos.le n
  have hnonneg_g : 0 ≤ 1 / Real.sqrt n := by positivity
  rw [Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg hnonneg_g]
  calc
    majoritySlopeCoeff n - 2 / Real.sqrt Real.pi * Real.sqrt n
        ≤ 1 / Real.sqrt (Real.pi * n) := hlt.le
    _ = 1 / Real.sqrt Real.pi * (1 / Real.sqrt n) := by
        rw [hsqrt_pin]
        ring

/-! ### Upper-tail Chernoff bound for binomial distributions -/

private lemma binomial_zero_measureReal_ge {N : ℕ} {p : unitInterval} (hp0 : (p : ℝ) = 0)
    {t : ℝ} (ht_pos : 0 < t) :
    (ProbabilityTheory.binomial N p).real {k : ℕ | t ≤ (k : ℝ)} = 0 := by
  have hprob := ProbabilityTheory.binomial_real_zero N p
  rw [hp0, sub_zero, one_pow] at hprob
  have hcompl : (ProbabilityTheory.binomial N p).real ({0}ᶜ : Set ℕ) = 0 := by
    have hdisj : Disjoint ({0} : Set ℕ) ({0}ᶜ) := disjoint_compl_right
    have hu : (ProbabilityTheory.binomial N p).real ({0} ∪ ({0}ᶜ : Set ℕ)) = 1 := by
      rw [Set.union_compl_self]
      simp [measureReal_def]
    rw [measureReal_union hdisj (measurableSet_singleton 0).compl, hprob] at hu
    linarith
  have hsub : {k : ℕ | t ≤ (k : ℝ)} ⊆ ({0}ᶜ : Set ℕ) := by
    intro k hk
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rintro rfl
    simp only [Set.mem_ofPred_eq, Nat.cast_zero] at hk
    linarith
  exact le_antisymm ((measureReal_mono hsub).trans hcompl.le) measureReal_nonneg

/-- **Repaired `\label{lem: chernoff}` (`HasLaw` form)**: for any `X` with law `Bin(N, p)` under
`P`, if `p < 1 / 2` and `N / 2 ≤ t < N`, then
`P.real {ω | t ≤ (X ω : ℝ)} ≤ N ^ N * (p / t) ^ t * ((1 - p) / (N - t)) ^ (N - t)`. -/
theorem binomial_chernoff_upper_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {N : ℕ} {p : unitInterval}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.binomial N p) P)
    (hp : (p : ℝ) < 1 / 2) {t : ℝ} (ht_lo : (N : ℝ) / 2 ≤ t) (ht_lt : t < N) :
    P.real {ω | t ≤ (X ω : ℝ)} ≤
      (N : ℝ) ^ N * ((p : ℝ) / t) ^ t * ((1 - (p : ℝ)) / ((N : ℝ) - t)) ^ ((N : ℝ) - t) := by
  have hP_prob : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hN_nonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN_real : (0 : ℝ) < N := by linarith
  have ht_pos : 0 < t := by linarith
  have hp_nonneg : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  rcases hp_nonneg.eq_or_lt with hp_zero | hp_pos
  · have hmeas : MeasurableSet {k : ℕ | t ≤ (k : ℝ)} := MeasurableSet.of_discrete
    rw [hX.measureReal_eq (p := fun k : ℕ ↦ t ≤ (k : ℝ)) hmeas,
      binomial_zero_measureReal_ge hp_zero.symm ht_pos, ← hp_zero, zero_div,
      Real.zero_rpow ht_pos.ne', mul_zero, zero_mul]
  -- Interior case: `0 < N`, `0 < p < 1 / 2`, `N / 2 ≤ t < N`.
  have h1p_pos : 0 < 1 - (p : ℝ) := by linarith
  have hNt_pos : 0 < (N : ℝ) - t := by linarith
  have hratio_gt_one : 1 < ((1 - (p : ℝ)) * t) / ((p : ℝ) * ((N : ℝ) - t)) := by
    rw [one_lt_div (mul_pos hp_pos hNt_pos)]
    have hlt1 : (p : ℝ) < 1 - (p : ℝ) := by linarith
    have hle2 : (N : ℝ) - t ≤ t := by linarith
    nlinarith
  let lam : ℝ := Real.log (((1 - (p : ℝ)) * t) / ((p : ℝ) * ((N : ℝ) - t)))
  have hlam_pos : 0 < lam := Real.log_pos hratio_gt_one
  have hexp_lam : Real.exp lam = ((1 - (p : ℝ)) * t) / ((p : ℝ) * ((N : ℝ) - t)) :=
    Real.exp_log (lt_trans zero_lt_one hratio_gt_one)
  let Y : Ω → ℝ := fun ω ↦ (X ω : ℝ)
  have hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.binomial N p |>.map Nat.cast) P :=
    (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
      HasLaw (Nat.cast : ℕ → ℝ) (ProbabilityTheory.binomial N p |>.map Nat.cast)
        (ProbabilityTheory.binomial N p)).comp hX
  have hint := ProbabilityTheory.integrable_exp_mul_of_hasLaw_map_cast_binomial hY lam
  have hchernoff := ProbabilityTheory.measure_ge_le_exp_mul_mgf t hlam_pos.le hint
  rw [ProbabilityTheory.mgf_of_hasLaw_map_cast_binomial hY lam] at hchernoff
  have hbase :
      1 - (p : ℝ) + (p : ℝ) * Real.exp lam = (1 - (p : ℝ)) * (N : ℝ) / ((N : ℝ) - t) := by
    rw [hexp_lam]
    field_simp [hp_pos.ne', hNt_pos.ne']
    ring
  have hexp_neg :
      Real.exp (-lam * t) = (((p : ℝ) * ((N : ℝ) - t)) / ((1 - (p : ℝ)) * t)) ^ t := by
    have h1 : Real.exp (-lam * t) = (Real.exp (-lam)) ^ t := by
      rw [Real.rpow_def_of_pos (Real.exp_pos (-lam)), Real.log_exp]
    rw [h1, Real.exp_neg, hexp_lam, inv_div]
  have halg : Real.exp (-lam * t) * (1 - (p : ℝ) + (p : ℝ) * Real.exp lam) ^ N =
      (N : ℝ) ^ N * ((p : ℝ) / t) ^ t * ((1 - (p : ℝ)) / ((N : ℝ) - t)) ^ ((N : ℝ) - t) := by
    rw [hbase, hexp_neg, ← Real.rpow_natCast ((1 - (p : ℝ)) * (N : ℝ) / ((N : ℝ) - t)) N]
    have hsplit1 : (((p : ℝ) * ((N : ℝ) - t)) / ((1 - (p : ℝ)) * t)) ^ t =
        ((p : ℝ) / t) ^ t * (((N : ℝ) - t) / (1 - (p : ℝ))) ^ t := by
      rw [← Real.mul_rpow (div_nonneg hp_pos.le ht_pos.le) (div_nonneg hNt_pos.le h1p_pos.le)]
      congr 1
      field_simp [ht_pos.ne', h1p_pos.ne']
    have hsplit2 : ((1 - (p : ℝ)) * (N : ℝ) / ((N : ℝ) - t)) ^ (N : ℝ) =
        (N : ℝ) ^ (N : ℝ) * ((1 - (p : ℝ)) / ((N : ℝ) - t)) ^ (N : ℝ) := by
      rw [← Real.mul_rpow hN_real.le (div_nonneg h1p_pos.le hNt_pos.le)]
      congr 1
      field_simp [hNt_pos.ne']
    have hsplit3 : ((1 - (p : ℝ)) / ((N : ℝ) - t)) ^ (N : ℝ) =
        ((1 - (p : ℝ)) / ((N : ℝ) - t)) ^ t *
          ((1 - (p : ℝ)) / ((N : ℝ) - t)) ^ ((N : ℝ) - t) := by
      rw [← Real.rpow_add (div_pos h1p_pos hNt_pos)]
      congr 1
      ring
    have hcancel : (((N : ℝ) - t) / (1 - (p : ℝ))) ^ t *
        ((1 - (p : ℝ)) / ((N : ℝ) - t)) ^ t = 1 := by
      rw [← Real.mul_rpow (div_nonneg hNt_pos.le h1p_pos.le) (div_nonneg h1p_pos.le hNt_pos.le)]
      have hmul1 : ((N : ℝ) - t) / (1 - (p : ℝ)) * ((1 - (p : ℝ)) / ((N : ℝ) - t)) = 1 := by
        field_simp [h1p_pos.ne', hNt_pos.ne']
      rw [hmul1, Real.one_rpow]
    rw [hsplit1, hsplit2, hsplit3, Real.rpow_natCast]
    calc
      ((p : ℝ) / t) ^ t * (((N : ℝ) - t) / (1 - (p : ℝ))) ^ t *
          ((N : ℝ) ^ N * (((1 - (p : ℝ)) / ((N : ℝ) - t)) ^ t *
            ((1 - (p : ℝ)) / ((N : ℝ) - t)) ^ ((N : ℝ) - t)))
          = (N : ℝ) ^ N * ((p : ℝ) / t) ^ t *
              ((((N : ℝ) - t) / (1 - (p : ℝ))) ^ t * ((1 - (p : ℝ)) / ((N : ℝ) - t)) ^ t) *
              ((1 - (p : ℝ)) / ((N : ℝ) - t)) ^ ((N : ℝ) - t) := by ring
      _ = (N : ℝ) ^ N * ((p : ℝ) / t) ^ t * ((1 - (p : ℝ)) / ((N : ℝ) - t)) ^ ((N : ℝ) - t) := by
          rw [hcancel, mul_one]
  exact hchernoff.trans_eq halg

/-- **Repaired `\label{lem: chernoff}` (direct `Bin(N, p)` form)**. -/
theorem binomial_chernoff_upper {N : ℕ} {p : unitInterval} (hp : (p : ℝ) < 1 / 2)
    {t : ℝ} (ht_lo : (N : ℝ) / 2 ≤ t) (ht_lt : t < N) :
    (ProbabilityTheory.binomial N p).real {k : ℕ | t ≤ (k : ℝ)} ≤
      (N : ℝ) ^ N * ((p : ℝ) / t) ^ t * ((1 - (p : ℝ)) / ((N : ℝ) - t)) ^ ((N : ℝ) - t) :=
  binomial_chernoff_upper_hasLaw (HasLaw.id (μ := ProbabilityTheory.binomial N p)) hp ht_lo ht_lt

/-- **Repaired `\label{lem: chernoff}` (integer-threshold `HasLaw` form)** with natural powers
`^ k` and `^ (N - k)`. -/
theorem binomial_chernoff_upper_nat_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {N k : ℕ} {p : unitInterval}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.binomial N p) P)
    (hp : (p : ℝ) < 1 / 2) (hk_lo : N ≤ 2 * k) (hk_lt : k < N) :
    P.real {ω | k ≤ X ω} ≤
      (N : ℝ) ^ N * ((p : ℝ) / (k : ℝ)) ^ k *
        ((1 - (p : ℝ)) / ((N : ℝ) - (k : ℝ))) ^ (N - k) := by
  have ht_lo : (N : ℝ) / 2 ≤ (k : ℝ) := by
    have hk2 : (N : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hk_lo
    linarith
  have ht_lt : (k : ℝ) < (N : ℝ) := by exact_mod_cast hk_lt
  have h := binomial_chernoff_upper_hasLaw hX hp ht_lo ht_lt
  have hset : {ω | k ≤ X ω} = {ω | (k : ℝ) ≤ (X ω : ℝ)} := by
    ext ω
    simp [Nat.cast_le]
  have hsub : (N : ℝ) - (k : ℝ) = ((N - k : ℕ) : ℝ) := (Nat.cast_sub hk_lt.le).symm
  rw [hset]
  refine h.trans_eq ?_
  rw [Real.rpow_natCast, hsub, Real.rpow_natCast]

/-- **Repaired `\label{lem: chernoff}` (integer-threshold form)** with natural powers `^ k` and
`^ (N - k)`. -/
theorem binomial_chernoff_upper_nat {N k : ℕ} {p : unitInterval} (hp : (p : ℝ) < 1 / 2)
    (hk_lo : N ≤ 2 * k) (hk_lt : k < N) :
    (ProbabilityTheory.binomial N p).real {m : ℕ | k ≤ m} ≤
      (N : ℝ) ^ N * ((p : ℝ) / (k : ℝ)) ^ k *
        ((1 - (p : ℝ)) / ((N : ℝ) - (k : ℝ))) ^ (N - k) :=
  binomial_chernoff_upper_nat_hasLaw (HasLaw.id (μ := ProbabilityTheory.binomial N p))
    hp hk_lo hk_lt

/-- **Erratum counterexample for `\label{lem: chernoff}`**: when the omitted hypothesis `t < N`
fails (specifically `N = 2`, `p = 1 / 4 < 1 / 2`, `t = 3 ≥ 2 / 2`), the upper-tail probability is
`0` whereas the right-hand side evaluates to `-1 / 324 < 0`. -/
theorem chernoff_gt_N_counterexample :
    ∃ p : unitInterval, (p : ℝ) = 1 / 4 ∧ (p : ℝ) < 1 / 2 ∧ ((2 : ℕ) : ℝ) / 2 ≤ (3 : ℝ) ∧
      (2 : ℝ) ^ 2 * ((p : ℝ) / (3 : ℝ)) ^ (3 : ℝ) *
          ((1 - (p : ℝ)) / ((2 : ℝ) - (3 : ℝ))) ^ ((2 : ℝ) - (3 : ℝ)) <
        (ProbabilityTheory.binomial 2 p).real {k : ℕ | (3 : ℝ) ≤ (k : ℝ)} := by
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  have hp : (p : ℝ) = 1 / 4 := rfl
  have hae : ∀ᵐ k ∂(ProbabilityTheory.binomial 2 p), k ≤ 2 :=
    ProbabilityTheory.ae_le_of_hasLaw_binomial (HasLaw.id (μ := ProbabilityTheory.binomial 2 p))
  have hlhs : (ProbabilityTheory.binomial 2 p).real {k : ℕ | (3 : ℝ) ≤ (k : ℝ)} = 0 := by
    have hnull : (ProbabilityTheory.binomial 2 p) {k : ℕ | (3 : ℝ) ≤ (k : ℝ)} = 0 := by
      rw [ae_iff] at hae
      refine measure_mono_null (fun k hk ↦ ?_) hae
      simp only [Set.mem_ofPred_eq, not_le] at hk ⊢
      have hk3 : (3 : ℕ) ≤ k := by exact_mod_cast hk
      omega
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  have hrhs : (2 : ℝ) ^ 2 * ((p : ℝ) / (3 : ℝ)) ^ (3 : ℝ) *
      ((1 - (p : ℝ)) / ((2 : ℝ) - (3 : ℝ))) ^ ((2 : ℝ) - (3 : ℝ)) = -1 / 324 := by
    rw [hp, show (2 : ℝ) - 3 = (-1 : ℝ) by norm_num, Real.rpow_neg_one,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  refine ⟨p, hp, by norm_num, by norm_num, ?_⟩
  rw [hlhs, hrhs]
  norm_num

end Papers.arxiv_2507_15108

end
