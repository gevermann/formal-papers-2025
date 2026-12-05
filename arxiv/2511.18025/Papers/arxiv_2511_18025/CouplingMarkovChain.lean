module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Luo, Meng Zhang, Jin Xu, Junting
   Chen, Jianwei Huang, "Correlated-Sequence Differential Privacy", arXiv:2511.18025 (v1),
   https://arxiv.org/abs/2511.18025, DOI: https://doi.org/10.1109/ICCCN65249.2025.11133721.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Topology.Sequences

/-!
# Coupling Markov Chain Model and Two-User Binary Case Study

This module formalizes the Coupling Markov Chain (CMC) model used in Section III.B and the
two-user binary CMC case study used in Section VII.A of Luo et al., *Correlated-Sequence
Differential Privacy* (`arXiv:2511.18025v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_18025.CouplingMarkovChain`: $s$ coupled $m$-state sequences governed by
  column-stochastic transition blocks $P^{(jk)} \in \mathbb{R}^{m \times m}$ and row-stochastic
  coupling weights $\lambda \in \mathbb{R}^{s \times s}$.
- `CouplingMarkovChain.blockOperator`: global $(s m) \times (s m)$ transition operator $Q$ with
  blocks $\lambda_{jk} P^{(jk)}$.
- `CouplingMarkovChain.stepVec`, `CouplingMarkovChain.step`: one-step and $n$-step distribution
  evolution $\pi^{(j)}_{n+1} = \sum_k \lambda_{jk} P^{(jk)} \pi^{(k)}_n$, blockwise probability
  preservation (`stepVec_isProbDist`, `step_isProbDist`), blockwise and doubly-stochastic
  $\ell_1$ nonexpansiveness (`blockMaxL1Norm_stepVec_le`, `l1Norm_blockOperator_mulVec_le`),
  spectral radius bound `norm_eigenvalue_le_one`, and stationary block-distribution existence
  `exists_stationary_blockProbDist`.
- `twoUserBinaryTransition`, `twoUserBinaryWeight`, `twoUserBinaryCMC`: the Section VII.A
  two-user binary CMC with symmetric $0.7 / 0.3$ transitions and coupling parameter
  $\lambda \in [0, 1]$, closed-form $n$-step powers `twoUserBinaryCMC_blockOperator_pow`, explicit
  eigenbasis `twoUserBinaryCMC_eigenvectors`, and user-swap symmetry
  `twoUserBinaryCMC_symmetric_coupling`.
-/

public section

namespace Papers.arxiv_2511_18025

open Matrix Finset ProbabilityTheory
open scoped BigOperators Matrix

section GeneralCMC

/-- A Coupling Markov Chain (CMC) on `s` categorical sequences each having `m` states.
Each block `transitionBlock j k` ($P^{(jk)}$) is column-stochastic (nonnegative entries and unit
column sums, matching $\pi^{(j)}_{n+1} = \sum_k \lambda_{jk} P^{(jk)} \pi^{(k)}_n$), and
`couplingWeight` ($\lambda_{jk}$) is row-stochastic (`IsStochasticMatrix`). -/
@[ext]
structure CouplingMarkovChain (s m : ℕ) : Type where
  /-- Cross-sequence transition matrix $P^{(jk)} \in \mathbb{R}^{m \times m}$ from sequence $k$
  to sequence $j$. -/
  transitionBlock : Fin s → Fin s → Matrix (Fin m) (Fin m) ℝ
  /-- Coupling weight matrix $\lambda \in \mathbb{R}^{s \times s}$ with $\lambda_{jk} \ge 0$ and
  $\sum_{k} \lambda_{jk} = 1$. -/
  couplingWeight : Matrix (Fin s) (Fin s) ℝ
  /-- Entrywise nonnegativity of each transition block $P^{(jk)}$. -/
  transitionBlock_nonneg : ∀ j k a b, 0 ≤ transitionBlock j k a b
  /-- Unit column-sum condition $\sum_{a} P^{(jk)}_{a,b} = 1$ for every $j, k, b$. -/
  transitionBlock_colSum : ∀ j k b, ∑ a : Fin m, transitionBlock j k a b = 1
  /-- Row-stochasticity of the coupling weight matrix $\lambda$. -/
  couplingWeight_stochastic : IsStochasticMatrix couplingWeight

variable {s m : ℕ}

/-- Every coupling weight $\lambda_{jk}$ of a CMC is nonnegative. -/
lemma CouplingMarkovChain.couplingWeight_nonneg (C : CouplingMarkovChain s m) (j k : Fin s) :
    0 ≤ C.couplingWeight j k :=
  C.couplingWeight_stochastic.nonneg j k

/-- Every row of the coupling weight matrix $\lambda$ of a CMC sums to $1$. -/
lemma CouplingMarkovChain.couplingWeight_rowSum (C : CouplingMarkovChain s m) (j : Fin s) :
    ∑ k : Fin s, C.couplingWeight j k = 1 :=
  C.couplingWeight_stochastic.row_sum j

/-- The transpose of each transition block $P^{(jk)}$ is row-stochastic in the sense of
`ProbabilityTheory.IsStochasticMatrix`. -/
theorem CouplingMarkovChain.isStochasticMatrix_transitionBlock_transpose
    (C : CouplingMarkovChain s m) (j k : Fin s) :
    IsStochasticMatrix (C.transitionBlock j k)ᵀ := by
  refine ⟨fun b a ↦ C.transitionBlock_nonneg j k a b, fun b ↦ ?_⟩
  simpa using C.transitionBlock_colSum j k b

/-- The stacked block transition operator $Q$ on `Fin s × Fin m`, whose $(j, k)$-block equals
$\lambda_{jk} P^{(jk)}$. -/
def CouplingMarkovChain.blockOperator (C : CouplingMarkovChain s m) :
    Matrix (Fin s × Fin m) (Fin s × Fin m) ℝ :=
  Matrix.of fun p q ↦ C.couplingWeight p.1 q.1 * C.transitionBlock p.1 q.1 p.2 q.2

/-- Definitional equality for `CouplingMarkovChain.blockOperator`. -/
lemma CouplingMarkovChain.blockOperator_def (C : CouplingMarkovChain s m) :
    C.blockOperator =
      Matrix.of fun p q ↦ C.couplingWeight p.1 q.1 * C.transitionBlock p.1 q.1 p.2 q.2 := by
  rfl

/-- Entrywise evaluation of `CouplingMarkovChain.blockOperator`. -/
@[simp, grind =]
lemma CouplingMarkovChain.blockOperator_apply (C : CouplingMarkovChain s m)
    (p q : Fin s × Fin m) :
    C.blockOperator p q = C.couplingWeight p.1 q.1 * C.transitionBlock p.1 q.1 p.2 q.2 := by
  rfl

/-- Every entry of `C.blockOperator` is nonnegative. -/
lemma CouplingMarkovChain.blockOperator_nonneg (C : CouplingMarkovChain s m)
    (p q : Fin s × Fin m) : 0 ≤ C.blockOperator p q :=
  mul_nonneg (C.couplingWeight_nonneg p.1 q.1) (C.transitionBlock_nonneg p.1 q.1 p.2 q.2)

/-- The column sum of `C.blockOperator` at `(k, b)` equals the $k$-th column sum
$\sum_j \lambda_{jk}$ of `C.couplingWeight`. -/
lemma CouplingMarkovChain.blockOperator_colSum (C : CouplingMarkovChain s m) (k : Fin s)
    (b : Fin m) :
    ∑ p : Fin s × Fin m, C.blockOperator p (k, b) = ∑ j : Fin s, C.couplingWeight j k := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    ∑ a : Fin m, C.blockOperator (j, a) (k, b)
        = ∑ a : Fin m, C.couplingWeight j k * C.transitionBlock j k a b := by
          simp [blockOperator_apply]
    _ = C.couplingWeight j k * ∑ a : Fin m, C.transitionBlock j k a b := by
      rw [← Finset.mul_sum]
    _ = C.couplingWeight j k := by rw [C.transitionBlock_colSum j k b, mul_one]

/-- If the coupling weight matrix is also column-stochastic
(`IsStochasticMatrix C.couplingWeightᵀ`, i.e., doubly stochastic), then `C.blockOperatorᵀ` is
row-stochastic (`C.blockOperator` is column-stochastic). -/
theorem CouplingMarkovChain.isStochasticMatrix_blockOperator_transpose
    (C : CouplingMarkovChain s m) (hcol : IsStochasticMatrix C.couplingWeightᵀ) :
    IsStochasticMatrix C.blockOperatorᵀ := by
  refine ⟨fun p q ↦ C.blockOperator_nonneg q p, fun ⟨k, b⟩ ↦ ?_⟩
  simp only [Matrix.transpose_apply]
  rw [C.blockOperator_colSum k b]
  simpa [Matrix.transpose_apply] using hcol.row_sum k

/-- For nonempty state space `0 < m`, `C.blockOperatorᵀ` is row-stochastic if and only if
`C.couplingWeightᵀ` is row-stochastic. -/
theorem CouplingMarkovChain.isStochasticMatrix_blockOperator_transpose_iff
    (C : CouplingMarkovChain s m) (hm : 0 < m) :
    IsStochasticMatrix C.blockOperatorᵀ ↔ IsStochasticMatrix C.couplingWeightᵀ := by
  refine ⟨fun h ↦ ⟨fun k j ↦ C.couplingWeight_nonneg j k, fun k ↦ ?_⟩,
    C.isStochasticMatrix_blockOperator_transpose⟩
  let b₀ : Fin m := ⟨0, hm⟩
  have hrow := h.row_sum (k, b₀)
  simp only [Matrix.transpose_apply] at hrow ⊢
  rwa [C.blockOperator_colSum k b₀] at hrow

/-- Negative witness: row-stochasticity of `couplingWeight` alone does not make
`C.blockOperatorᵀ` row-stochastic when column sums of `couplingWeight` differ from $1$. -/
theorem exists_not_isStochasticMatrix_blockOperator_transpose :
    ∃ C : CouplingMarkovChain 2 1, ¬ IsStochasticMatrix C.blockOperatorᵀ := by
  let C : CouplingMarkovChain 2 1 := {
    transitionBlock := fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)
    couplingWeight := Matrix.of fun _ k : Fin 2 ↦ if k = 0 then (1 : ℝ) else 0
    transitionBlock_nonneg := fun _ _ a b ↦ by
      rw [Fin.eq_zero a, Fin.eq_zero b]; norm_num
    transitionBlock_colSum := fun _ _ b ↦ by
      rw [Fin.eq_zero b]; simp
    couplingWeight_stochastic := ⟨fun _ k ↦ by fin_cases k <;> norm_num, fun j ↦ by
      fin_cases j <;> simp⟩
  }
  refine ⟨C, fun h ↦ ?_⟩
  have h0 := h.row_sum (0, 0)
  simp only [Matrix.transpose_apply] at h0
  rw [C.blockOperator_colSum 0 0] at h0
  simp [C] at h0

/-- One-step CMC distribution update:
$\pi^{(j)}_{n+1}(a) = \sum_{k=1}^s \lambda_{jk} (P^{(jk)} \pi^{(k)}_n)(a)$. -/
def CouplingMarkovChain.stepVec (C : CouplingMarkovChain s m) (π : Fin s → Fin m → ℝ)
    (j : Fin s) (a : Fin m) : ℝ :=
  ∑ k : Fin s, C.couplingWeight j k * (C.transitionBlock j k *ᵥ π k) a

/-- Definitional equality for `CouplingMarkovChain.stepVec`. -/
lemma CouplingMarkovChain.stepVec_def (C : CouplingMarkovChain s m) (π : Fin s → Fin m → ℝ) :
    C.stepVec π =
      fun j a ↦ ∑ k : Fin s, C.couplingWeight j k * (C.transitionBlock j k *ᵥ π k) a := by
  rfl

/-- Coordinatewise evaluation of `CouplingMarkovChain.stepVec`. -/
@[simp, grind =]
lemma CouplingMarkovChain.stepVec_apply (C : CouplingMarkovChain s m) (π : Fin s → Fin m → ℝ)
    (j : Fin s) (a : Fin m) :
    C.stepVec π j a = ∑ k : Fin s, C.couplingWeight j k * (C.transitionBlock j k *ᵥ π k) a := by
  rfl

/-- Multi-step CMC state distribution evolution $\pi_n$ from initial distributions $\pi_0$. -/
def CouplingMarkovChain.step (C : CouplingMarkovChain s m) :
    ℕ → (Fin s → Fin m → ℝ) → (Fin s → Fin m → ℝ)
  | 0, π₀ => π₀
  | n + 1, π₀ => C.stepVec (C.step n π₀)

/-- At step `0`, `CouplingMarkovChain.step` returns the initial distribution family. -/
@[simp, grind =]
lemma CouplingMarkovChain.step_zero (C : CouplingMarkovChain s m) (π₀ : Fin s → Fin m → ℝ) :
    C.step 0 π₀ = π₀ := by
  rfl

/-- Successor-step recurrence for `CouplingMarkovChain.step`. -/
@[simp, grind =]
lemma CouplingMarkovChain.step_succ (C : CouplingMarkovChain s m) (n : ℕ)
    (π₀ : Fin s → Fin m → ℝ) :
    C.step (n + 1) π₀ = C.stepVec (C.step n π₀) := by
  rfl

/-- Stacking the blockwise update `C.stepVec π` agrees with matrix-vector multiplication by the
global block operator `C.blockOperator`. -/
theorem CouplingMarkovChain.stepVec_eq_blockOperator_mulVec (C : CouplingMarkovChain s m)
    (π : Fin s → Fin m → ℝ) :
    Function.uncurry (C.stepVec π) = C.blockOperator *ᵥ Function.uncurry π := by
  ext ⟨j, a⟩
  simp only [Function.uncurry_apply_pair, stepVec_apply, mulVec, dotProduct,
    Fintype.sum_prod_type, blockOperator_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Stacking the $n$-step update `C.step n π₀` equals
`(C.blockOperator ^ n) *ᵥ Function.uncurry π₀`. -/
theorem CouplingMarkovChain.step_eq_blockOperator_pow_mulVec (C : CouplingMarkovChain s m)
    (n : ℕ) (π₀ : Fin s → Fin m → ℝ) :
    Function.uncurry (C.step n π₀) = (C.blockOperator ^ n) *ᵥ Function.uncurry π₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step_succ, stepVec_eq_blockOperator_mulVec, ih, mulVec_mulVec, pow_succ']

/-- Under `C.stepVec`, the coordinate sum of block `j` is the $\lambda$-weighted average of the
input block sums. -/
lemma CouplingMarkovChain.sum_stepVec (C : CouplingMarkovChain s m) (π : Fin s → Fin m → ℝ)
    (j : Fin s) :
    ∑ a : Fin m, C.stepVec π j a = ∑ k : Fin s, C.couplingWeight j k * ∑ b : Fin m, π k b := by
  simp only [stepVec_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  simp only [mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_mul, C.transitionBlock_colSum j k b, one_mul]

/-- One step of a CMC preserves probability distributions on every sequence `j : Fin s`. -/
theorem CouplingMarkovChain.stepVec_isProbDist (C : CouplingMarkovChain s m)
    {π : Fin s → Fin m → ℝ} (hπ : ∀ k, IsProbDist (π k)) (j : Fin s) :
    IsProbDist (C.stepVec π j) := by
  refine isProbDist_iff.mpr ⟨fun a ↦ ?_, ?_⟩
  · refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (C.couplingWeight_nonneg j k) ?_
    simp only [mulVec, dotProduct]
    exact Finset.sum_nonneg fun b _ ↦
      mul_nonneg (C.transitionBlock_nonneg j k a b) ((hπ k).nonneg b)
  · rw [C.sum_stepVec]
    simp only [fun k ↦ (hπ k).sum_eq_one, mul_one]
    exact C.couplingWeight_rowSum j

/-- Every `n`-step iterate of a CMC starting from sequence-wise probability distributions yields a
probability distribution on every sequence `j : Fin s`. -/
theorem CouplingMarkovChain.step_isProbDist (C : CouplingMarkovChain s m)
    {π₀ : Fin s → Fin m → ℝ} (hπ₀ : ∀ k, IsProbDist (π₀ k)) (n : ℕ) (j : Fin s) :
    IsProbDist (C.step n π₀ j) := by
  have hall : ∀ n k, IsProbDist (C.step n π₀ k) := by
    intro n
    induction n with
    | zero => exact hπ₀
    | succ n ih => exact fun k ↦ C.stepVec_isProbDist ih k
  exact hall n j

/-- Blockwise $\ell_1$-norm bound for one CMC step. -/
theorem CouplingMarkovChain.blockL1Norm_stepVec_le (C : CouplingMarkovChain s m)
    (π : Fin s → Fin m → ℝ) (j : Fin s) :
    ∑ a : Fin m, |C.stepVec π j a| ≤
      ∑ k : Fin s, C.couplingWeight j k * ∑ b : Fin m, |π k b| := by
  calc
    ∑ a : Fin m, |C.stepVec π j a|
        ≤ ∑ a : Fin m, ∑ k : Fin s,
            C.couplingWeight j k * ∑ b : Fin m, C.transitionBlock j k a b * |π k b| := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [stepVec_apply]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (C.couplingWeight_nonneg j k)]
          refine mul_le_mul_of_nonneg_left ?_ (C.couplingWeight_nonneg j k)
          simp only [mulVec, dotProduct]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (C.transitionBlock_nonneg j k a b)]
    _ = ∑ k : Fin s, C.couplingWeight j k * ∑ b : Fin m, |π k b| := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.sum_mul, C.transitionBlock_colSum j k b, one_mul]

/-- Unconditional block-max $\ell_1$ nonexpansiveness of every CMC step: if every block of `π`
has $\ell_1$ norm at most `M`, then every block of `C.stepVec π` has $\ell_1$ norm at most `M`. -/
theorem CouplingMarkovChain.blockMaxL1Norm_stepVec_le (C : CouplingMarkovChain s m)
    (π : Fin s → Fin m → ℝ) {M : ℝ} (hM : ∀ k, ∑ b : Fin m, |π k b| ≤ M) (j : Fin s) :
    ∑ a : Fin m, |C.stepVec π j a| ≤ M := by
  calc
    ∑ a : Fin m, |C.stepVec π j a|
        ≤ ∑ k : Fin s, C.couplingWeight j k * ∑ b : Fin m, |π k b| :=
      C.blockL1Norm_stepVec_le π j
    _ ≤ ∑ k : Fin s, C.couplingWeight j k * M := by
      refine Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (hM k) (C.couplingWeight_nonneg j k)
    _ = M := by rw [← Finset.sum_mul, C.couplingWeight_rowSum j, one_mul]

/-- Unconditional $n$-step block-max $\ell_1$ nonexpansiveness for `CouplingMarkovChain.step`. -/
theorem CouplingMarkovChain.blockMaxL1Norm_step_le (C : CouplingMarkovChain s m)
    (π₀ : Fin s → Fin m → ℝ) {M : ℝ} (hM : ∀ k, ∑ b : Fin m, |π₀ k b| ≤ M) (n : ℕ)
    (j : Fin s) :
    ∑ a : Fin m, |C.step n π₀ j a| ≤ M := by
  induction n generalizing j with
  | zero => exact hM j
  | succ n ih => exact C.blockMaxL1Norm_stepVec_le (C.step n π₀) ih j

/-- Weighted global $\ell_1$ bound for `C.blockOperator *ᵥ v` in terms of the column sums of
`C.couplingWeight`. -/
theorem CouplingMarkovChain.l1Norm_blockOperator_mulVec_le_weighted (C : CouplingMarkovChain s m)
    (v : Fin s × Fin m → ℝ) :
    ∑ p : Fin s × Fin m, |(C.blockOperator *ᵥ v) p| ≤
      ∑ k : Fin s, (∑ j : Fin s, C.couplingWeight j k) * ∑ b : Fin m, |v (k, b)| := by
  let π : Fin s → Fin m → ℝ := fun k b ↦ v (k, b)
  have hv : Function.uncurry π = v := by ext ⟨k, b⟩; rfl
  rw [← hv, ← C.stepVec_eq_blockOperator_mulVec, Fintype.sum_prod_type]
  calc
    ∑ j : Fin s, ∑ a : Fin m, |C.stepVec π j a|
        ≤ ∑ j : Fin s, ∑ k : Fin s, C.couplingWeight j k * ∑ b : Fin m, |π k b| :=
      Finset.sum_le_sum fun j _ ↦ C.blockL1Norm_stepVec_le π j
    _ = ∑ k : Fin s, (∑ j : Fin s, C.couplingWeight j k) * ∑ b : Fin m, |π k b| := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_mul]

/-- Global $\ell_1$ nonexpansiveness of `C.blockOperator` when every column sum of
`C.couplingWeight` is at most $1$. -/
theorem CouplingMarkovChain.l1Norm_blockOperator_mulVec_le_of_colSum_le
    (C : CouplingMarkovChain s m) (hcol : ∀ k, ∑ j : Fin s, C.couplingWeight j k ≤ 1)
    (v : Fin s × Fin m → ℝ) :
    ∑ p : Fin s × Fin m, |(C.blockOperator *ᵥ v) p| ≤ ∑ p : Fin s × Fin m, |v p| := by
  refine (C.l1Norm_blockOperator_mulVec_le_weighted v).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hnonneg : 0 ≤ ∑ b : Fin m, |v (k, b)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  simpa using mul_le_mul_of_nonneg_right (hcol k) hnonneg

/-- Global $\ell_1$ nonexpansiveness of `C.blockOperator` when `C.couplingWeightᵀ` is
row-stochastic (`IsStochasticMatrix C.couplingWeightᵀ`). -/
theorem CouplingMarkovChain.l1Norm_blockOperator_mulVec_le (C : CouplingMarkovChain s m)
    (hcol : IsStochasticMatrix C.couplingWeightᵀ) (v : Fin s × Fin m → ℝ) :
    ∑ p : Fin s × Fin m, |(C.blockOperator *ᵥ v) p| ≤ ∑ p : Fin s × Fin m, |v p| :=
  C.l1Norm_blockOperator_mulVec_le_of_colSum_le (fun k ↦ by simpa using (hcol.row_sum k).le) v

/-- Fixed vectors of `C.blockOperator` coincide with stationary measures of
`C.blockOperatorᵀ` in the sense of `ProbabilityTheory.IsStationaryMeasure`. -/
theorem CouplingMarkovChain.stationary_blockOperator_iff (C : CouplingMarkovChain s m)
    (v : Fin s × Fin m → ℝ) :
    C.blockOperator *ᵥ v = v ↔ IsStationaryMeasure C.blockOperatorᵀ v := by
  rw [isStationaryMeasure_iff, Matrix.vecMul_transpose]

/-- Spectral stability bound (Section III.B): every complex eigenvalue $\mu$ of `C.blockOperator`
satisfies $\|\mu\| \le 1$. -/
theorem CouplingMarkovChain.norm_eigenvalue_le_one (C : CouplingMarkovChain s m) {μ : ℂ}
    {v : Fin s × Fin m → ℂ} (hv : v ≠ 0)
    (heig : C.blockOperator.map Complex.ofReal *ᵥ v = μ • v) :
    ‖μ‖ ≤ 1 := by
  have hne_pair : ∃ p : Fin s × Fin m, v p ≠ 0 := by
    by_contra! hzero
    exact hv (funext hzero)
  obtain ⟨⟨k₀, b₀⟩, hk₀b₀⟩ := hne_pair
  have hne_univ : (Finset.univ : Finset (Fin s)).Nonempty := ⟨k₀, Finset.mem_univ k₀⟩
  let blockNorm : Fin s → ℝ := fun k ↦ ∑ b : Fin m, ‖v (k, b)‖
  let M : ℝ := Finset.univ.sup' hne_univ blockNorm
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hne_univ blockNorm
  have hM_pos : 0 < M := by
    have hk₀_le : blockNorm k₀ ≤ M := Finset.le_sup' blockNorm (Finset.mem_univ k₀)
    have hk₀_pos : 0 < blockNorm k₀ :=
      Finset.sum_pos' (fun b _ ↦ norm_nonneg _) ⟨b₀, Finset.mem_univ b₀, norm_pos_iff.mpr hk₀b₀⟩
    exact hk₀_pos.trans_le hk₀_le
  have hle : ‖μ‖ * M ≤ M := by
    calc
      ‖μ‖ * M = ‖μ‖ * ∑ a : Fin m, ‖v (j, a)‖ := by dsimp only [M]; rw [hj]
      _ = ∑ a : Fin m, ‖(μ • v) (j, a)‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp
      _ = ∑ a : Fin m, ‖(C.blockOperator.map Complex.ofReal *ᵥ v) (j, a)‖ := by rw [heig]
      _ ≤ ∑ a : Fin m, ∑ k : Fin s,
            C.couplingWeight j k * ∑ b : Fin m, C.transitionBlock j k a b * ‖v (k, b)‖ := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        simp only [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.map_apply,
          blockOperator_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        have hsum_norm :
            ‖∑ b : Fin m,
                ((C.couplingWeight j k * C.transitionBlock j k a b : ℝ) : ℂ) * v (k, b)‖
              ≤ ∑ b : Fin m,
                  C.couplingWeight j k * (C.transitionBlock j k a b * ‖v (k, b)‖) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
            (mul_nonneg (C.couplingWeight_nonneg j k) (C.transitionBlock_nonneg j k a b)),
            mul_assoc]
        simpa [← Finset.mul_sum] using hsum_norm
      _ = ∑ k : Fin s, C.couplingWeight j k * blockNorm k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← Finset.sum_mul, C.transitionBlock_colSum j k b, one_mul]
      _ ≤ ∑ k : Fin s, C.couplingWeight j k * M := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' blockNorm (Finset.mem_univ k)) (C.couplingWeight_nonneg j k)
      _ = M := by rw [← Finset.sum_mul, C.couplingWeight_rowSum j, one_mul]
  exact le_of_mul_le_mul_right (by simpa using hle) hM_pos

private lemma continuous_finset_sum_real {ι X : Type*} [TopologicalSpace X]
    (t : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ t, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a t)
    have hft : Continuous (fun x ↦ ∑ i ∈ t, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : Continuous (fun x ↦ f a x + ∑ i ∈ t, f i x) := hfa.add hft
    simpa [Finset.sum_insert ha] using hadd

/-- Stationary block-distribution existence (Section III.B): for `0 < m`, every CMC admits a
fixed point `π : Fin s → Fin m → ℝ` of `C.stepVec` such that each `π j` is a probability
distribution (hence `IsStationaryMeasure C.blockOperatorᵀ (Function.uncurry π)`). -/
theorem CouplingMarkovChain.exists_stationary_blockProbDist (C : CouplingMarkovChain s m)
    (hm : 0 < m) :
    ∃ π : Fin s → Fin m → ℝ, (∀ j, IsProbDist (π j)) ∧ C.stepVec π = π := by
  let K : Set (Fin s → Fin m → ℝ) := {π | ∀ j, IsProbDist (π j)}
  have hK_closed : IsClosed K := by
    have hK_eq :
        K = (⋂ j : Fin s, ⋂ a : Fin m, {π : Fin s → Fin m → ℝ | 0 ≤ π j a}) ∩
              (⋂ j : Fin s, {π : Fin s → Fin m → ℝ | ∑ a : Fin m, π j a = 1}) := by
      ext π
      simp [K, isProbDist_iff, forall_and]
    rw [hK_eq]
    refine IsClosed.inter ?_ ?_
    · refine isClosed_iInter fun j ↦ isClosed_iInter fun a ↦ ?_
      exact isClosed_le continuous_const ((continuous_apply a).comp (continuous_apply j))
    · refine isClosed_iInter fun j ↦ ?_
      refine isClosed_eq (continuous_finset_sum_real Finset.univ fun a _ ↦ ?_) continuous_const
      exact (continuous_apply a).comp (continuous_apply j)
  have hK_sub : K ⊆ Set.pi Set.univ fun _ : Fin s ↦ Set.pi Set.univ fun _ : Fin m ↦
      Set.Icc (0 : ℝ) 1 := by
    intro π hπ j _ a _
    exact (hπ j).mem_Icc a
  have hK_compact : IsCompact K := by
    refine IsCompact.of_isClosed_subset ?_ hK_closed hK_sub
    exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  let π₀ : Fin s → Fin m → ℝ := fun _ _ ↦ (m : ℝ)⁻¹
  have hπ₀ : ∀ j, IsProbDist (π₀ j) := fun j ↦ by
    refine isProbDist_iff.mpr ⟨fun _ ↦ by positivity, ?_⟩
    simp only [π₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne')
  let cesaro : ℕ → (Fin s → Fin m → ℝ) :=
    fun N j a ↦ (N + 1 : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), C.step n π₀ j a
  have hcesaro_mem : ∀ N, cesaro N ∈ K := by
    intro N j
    refine isProbDist_iff.mpr ⟨fun a ↦ ?_, ?_⟩
    · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ ?_)
      exact (C.step_isProbDist hπ₀ n j).nonneg a
    · simp only [cesaro, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hsum_step :
          ∑ n ∈ Finset.range (N + 1), ∑ a : Fin m, C.step n π₀ j a = (N + 1 : ℝ) := by
        simp [fun n ↦ (C.step_isProbDist hπ₀ n j).sum_eq_one]
      rw [hsum_step, inv_mul_cancel₀ (by positivity)]
  obtain ⟨π, hπK, φ, hφ, hlim⟩ := hK_compact.tendsto_subseq hcesaro_mem
  have hstep_cont : Continuous C.stepVec := by
    have heq : C.stepVec = fun π j a ↦
        ∑ k : Fin s, C.couplingWeight j k * ∑ b : Fin m, C.transitionBlock j k a b * π k b := by
      ext π j a
      simp [CouplingMarkovChain.stepVec_apply, mulVec, dotProduct]
    rw [heq]
    refine continuous_pi fun j ↦ continuous_pi fun a ↦ ?_
    refine continuous_finset_sum_real Finset.univ fun k _ ↦ ?_
    refine continuous_const.mul (continuous_finset_sum_real Finset.univ fun b _ ↦ ?_)
    exact continuous_const.mul ((continuous_apply b).comp (continuous_apply k))
  have hlim_step : Filter.Tendsto (fun r ↦ C.stepVec (cesaro (φ r))) Filter.atTop
      (nhds (C.stepVec π)) :=
    (hstep_cont.tendsto π).comp hlim
  have hstep_cesaro : ∀ N j a,
      C.stepVec (cesaro N) j a - cesaro N j a =
        (N + 1 : ℝ)⁻¹ * (C.step (N + 1) π₀ j a - π₀ j a) := by
    intro N j a
    have hlin : C.stepVec (cesaro N) j a =
        (N + 1 : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), C.step (n + 1) π₀ j a := by
      simp only [stepVec_apply, mulVec, dotProduct, cesaro]
      calc
        ∑ k : Fin s, C.couplingWeight j k *
            ∑ b : Fin m, C.transitionBlock j k a b *
              ((N + 1 : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), C.step n π₀ k b)
            = ∑ k : Fin s, ∑ n ∈ Finset.range (N + 1),
                (N + 1 : ℝ)⁻¹ * (C.couplingWeight j k *
                  ∑ b : Fin m, C.transitionBlock j k a b * C.step n π₀ k b) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hinner :
                  ∑ b : Fin m, C.transitionBlock j k a b *
                      ((N + 1 : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), C.step n π₀ k b)
                    = ∑ n ∈ Finset.range (N + 1), (N + 1 : ℝ)⁻¹ *
                        ∑ b : Fin m, C.transitionBlock j k a b * C.step n π₀ k b := by
                calc
                  ∑ b : Fin m, C.transitionBlock j k a b *
                      ((N + 1 : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), C.step n π₀ k b)
                      = ∑ b : Fin m, ∑ n ∈ Finset.range (N + 1),
                          (N + 1 : ℝ)⁻¹ * (C.transitionBlock j k a b * C.step n π₀ k b) := by
                        refine Finset.sum_congr rfl fun b _ ↦ ?_
                        rw [Finset.mul_sum, Finset.mul_sum]
                        refine Finset.sum_congr rfl fun n _ ↦ ?_
                        ring
                  _ = ∑ n ∈ Finset.range (N + 1), (N + 1 : ℝ)⁻¹ *
                        ∑ b : Fin m, C.transitionBlock j k a b * C.step n π₀ k b := by
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun n _ ↦ ?_
                      rw [← Finset.mul_sum]
              rw [hinner, Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              ring
        _ = (N + 1 : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1),
              ∑ k : Fin s, C.couplingWeight j k *
                ∑ b : Fin m, C.transitionBlock j k a b * C.step n π₀ k b := by
            rw [Finset.sum_comm]
            simp_rw [← Finset.mul_sum]
        _ = (N + 1 : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), C.step (n + 1) π₀ j a := by
            simp only [step_succ, stepVec_apply, mulVec, dotProduct]
    rw [hlin]
    simp only [cesaro]
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_range_sub (fun n ↦ C.step n π₀ j a)]
    simp
  have hdiff_zero : Filter.Tendsto (fun r ↦ C.stepVec (cesaro (φ r)) - cesaro (φ r))
      Filter.atTop (nhds 0) := by
    rw [tendsto_pi_nhds]
    intro j
    rw [tendsto_pi_nhds]
    intro a
    have hbound : ∀ r,
        |C.stepVec (cesaro (φ r)) j a - cesaro (φ r) j a| ≤ ((φ r : ℝ) + 1)⁻¹ := by
      intro r
      rw [hstep_cesaro, abs_mul, abs_of_nonneg (by positivity)]
      have hsub_le : |C.step (φ r + 1) π₀ j a - π₀ j a| ≤ 1 := by
        have h1 := (C.step_isProbDist hπ₀ (φ r + 1) j).mem_Icc a
        have h2 := (hπ₀ j).mem_Icc a
        rw [abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      simpa [mul_one] using mul_le_mul_of_nonneg_left hsub_le (by positivity)
    have hinv : Filter.Tendsto (fun r ↦ ((φ r : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
      have hnat : Filter.Tendsto (fun r ↦ (φ r : ℝ) + 1) Filter.atTop Filter.atTop := by
        exact Filter.tendsto_atTop_add_const_right Filter.atTop 1
          (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
      exact tendsto_inv_atTop_zero.comp hnat
    have hinv_neg : Filter.Tendsto (fun r ↦ -((φ r : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
      simpa using hinv.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hinv_neg hinv
      (fun r ↦ (abs_le.mp (hbound r)).1) (fun r ↦ (abs_le.mp (hbound r)).2)
  have heq_sub : C.stepVec π - π = 0 :=
    tendsto_nhds_unique (hlim_step.sub hlim) hdiff_zero
  exact ⟨π, hπK, sub_eq_zero.mp heq_sub⟩

end GeneralCMC

section TwoUserBinaryCMC

/-- The $2 \times 2$ transition matrix $P^{(jk)} = \begin{pmatrix} 0.7 & 0.3 \\ 0.3 & 0.7
\end{pmatrix}$ used in the two-user binary case study (Section VII.A). -/
noncomputable def twoUserBinaryTransition : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦ if a = b then (7 / 10 : ℝ) else 3 / 10

/-- Definitional equality for `twoUserBinaryTransition`. -/
lemma twoUserBinaryTransition_def :
    twoUserBinaryTransition = Matrix.of fun a b ↦ if a = b then (7 / 10 : ℝ) else 3 / 10 := by
  rfl

/-- Entrywise evaluation of `twoUserBinaryTransition`. -/
@[simp, grind =]
lemma twoUserBinaryTransition_apply (a b : Fin 2) :
    twoUserBinaryTransition a b = if a = b then (7 / 10 : ℝ) else 3 / 10 := by
  rfl

/-- `twoUserBinaryTransition` is symmetric (`Pᵀ = P`). -/
lemma twoUserBinaryTransition_transpose :
    twoUserBinaryTransitionᵀ = twoUserBinaryTransition := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num

/-- `twoUserBinaryTransition` is row-stochastic. -/
lemma isStochasticMatrix_twoUserBinaryTransition :
    IsStochasticMatrix twoUserBinaryTransition := by
  refine ⟨fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num, fun a ↦ ?_⟩
  fin_cases a <;> norm_num [Fin.sum_univ_two]

/-- `twoUserBinaryTransitionᵀ` is row-stochastic (so `twoUserBinaryTransition` is
column-stochastic). -/
lemma isStochasticMatrix_twoUserBinaryTransition_transpose :
    IsStochasticMatrix twoUserBinaryTransitionᵀ := by
  rw [twoUserBinaryTransition_transpose]
  exact isStochasticMatrix_twoUserBinaryTransition

/-- The $2 \times 2$ coupling weight matrix $\lambda = \begin{pmatrix} \lambda & 1 - \lambda \\
1 - \lambda & \lambda \end{pmatrix}$ for coupling parameter $\lambda \in [0, 1]$ (Section VII.A).
-/
def twoUserBinaryWeight (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun j k ↦ if j = k then lam else 1 - lam

/-- Definitional equality for `twoUserBinaryWeight`. -/
lemma twoUserBinaryWeight_def (lam : ℝ) :
    twoUserBinaryWeight lam = Matrix.of fun j k ↦ if j = k then lam else 1 - lam := by
  rfl

/-- Entrywise evaluation of `twoUserBinaryWeight`. -/
@[simp, grind =]
lemma twoUserBinaryWeight_apply (lam : ℝ) (j k : Fin 2) :
    twoUserBinaryWeight lam j k = if j = k then lam else 1 - lam := by
  rfl

/-- `twoUserBinaryWeight lam` is symmetric. -/
lemma twoUserBinaryWeight_transpose (lam : ℝ) :
    (twoUserBinaryWeight lam)ᵀ = twoUserBinaryWeight lam := by
  ext j k
  fin_cases j <;> fin_cases k <;> simp

/-- For $\lambda \in [0, 1]$, `twoUserBinaryWeight lam` is row-stochastic. -/
lemma isStochasticMatrix_twoUserBinaryWeight {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    IsStochasticMatrix (twoUserBinaryWeight lam) := by
  refine ⟨fun j k ↦ ?_, fun j ↦ ?_⟩
  · fin_cases j <;> fin_cases k <;> simp <;> linarith
  · fin_cases j <;> simp [Fin.sum_univ_two]

/-- The two-user binary Coupling Markov Chain from Section VII.A with common transition block
`twoUserBinaryTransition` and weight `twoUserBinaryWeight lam` for $\lambda \in [0, 1]$. -/
noncomputable def twoUserBinaryCMC (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    CouplingMarkovChain 2 2 where
  transitionBlock := fun _ _ ↦ twoUserBinaryTransition
  couplingWeight := twoUserBinaryWeight lam
  transitionBlock_nonneg := fun _ _ a b ↦
    (isStochasticMatrix_twoUserBinaryTransition).nonneg a b
  transitionBlock_colSum := fun _ _ b ↦ by
    simpa using (isStochasticMatrix_twoUserBinaryTransition_transpose).row_sum b
  couplingWeight_stochastic := isStochasticMatrix_twoUserBinaryWeight h0 h1

/-- Projection lemma for `(twoUserBinaryCMC lam h0 h1).transitionBlock`. -/
@[simp, grind =]
lemma twoUserBinaryCMC_transitionBlock (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (j k : Fin 2) :
    (twoUserBinaryCMC lam h0 h1).transitionBlock j k = twoUserBinaryTransition := by
  rfl

/-- Projection lemma for `(twoUserBinaryCMC lam h0 h1).couplingWeight`. -/
@[simp, grind =]
lemma twoUserBinaryCMC_couplingWeight (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (twoUserBinaryCMC lam h0 h1).couplingWeight = twoUserBinaryWeight lam := by
  rfl

/-- The transpose of `(twoUserBinaryCMC lam h0 h1).blockOperator` is row-stochastic. -/
theorem isStochasticMatrix_twoUserBinaryCMC_blockOperator_transpose (lam : ℝ) (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) :
    IsStochasticMatrix (twoUserBinaryCMC lam h0 h1).blockOperatorᵀ := by
  refine CouplingMarkovChain.isStochasticMatrix_blockOperator_transpose _ ?_
  rw [twoUserBinaryCMC_couplingWeight, twoUserBinaryWeight_transpose]
  exact isStochasticMatrix_twoUserBinaryWeight h0 h1

private noncomputable def symTwoMatrix (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (1 + c) / 2 else (1 - c) / 2

private lemma symTwoMatrix_one : symTwoMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [symTwoMatrix]

private lemma symTwoMatrix_mul (c d : ℝ) :
    symTwoMatrix c * symTwoMatrix d = symTwoMatrix (c * d) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symTwoMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma symTwoMatrix_pow (c : ℝ) (n : ℕ) :
    symTwoMatrix c ^ n = symTwoMatrix (c ^ n) := by
  induction n with
  | zero => simp [symTwoMatrix_one]
  | succ n ih => rw [pow_succ, ih, symTwoMatrix_mul, pow_succ]

/-- Closed-form $n$-th power of `twoUserBinaryTransition` via the spectral factor $0.4 = 2/5$. -/
theorem twoUserBinaryTransition_pow (n : ℕ) (a b : Fin 2) :
    (twoUserBinaryTransition ^ n) a b =
      if a = b then (1 + (2 / 5 : ℝ) ^ n) / 2 else (1 - (2 / 5 : ℝ) ^ n) / 2 := by
  have htr : twoUserBinaryTransition = symTwoMatrix (2 / 5) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [symTwoMatrix]
  rw [htr, symTwoMatrix_pow]
  simp [symTwoMatrix]

/-- Closed-form $n$-th power of `twoUserBinaryWeight lam` via $2\lambda - 1$. -/
theorem twoUserBinaryWeight_pow (lam : ℝ) (n : ℕ) (j k : Fin 2) :
    (twoUserBinaryWeight lam ^ n) j k =
      if j = k then (1 + (2 * lam - 1) ^ n) / 2 else (1 - (2 * lam - 1) ^ n) / 2 := by
  have hw : twoUserBinaryWeight lam = symTwoMatrix (2 * lam - 1) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [symTwoMatrix] <;> ring
  rw [hw, symTwoMatrix_pow]
  simp [symTwoMatrix]

/-- Exact Kronecker factorization for the $n$-th power of
`(twoUserBinaryCMC lam h0 h1).blockOperator`. -/
theorem twoUserBinaryCMC_blockOperator_pow (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (n : ℕ)
    (j k a b : Fin 2) :
    ((twoUserBinaryCMC lam h0 h1).blockOperator ^ n) (j, a) (k, b) =
      (twoUserBinaryWeight lam ^ n) j k * (twoUserBinaryTransition ^ n) a b := by
  induction n generalizing j k a b with
  | zero =>
    fin_cases j <;> fin_cases k <;> fin_cases a <;> fin_cases b <;> norm_num
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type]
    have hterm : ∀ j' a',
        (twoUserBinaryCMC lam h0 h1).blockOperator (j, a) (j', a') *
          ((twoUserBinaryCMC lam h0 h1).blockOperator ^ n) (j', a') (k, b) =
        (twoUserBinaryWeight lam j j' * (twoUserBinaryWeight lam ^ n) j' k) *
          (twoUserBinaryTransition a a' * (twoUserBinaryTransition ^ n) a' b) := by
      intro j' a'
      rw [CouplingMarkovChain.blockOperator_apply, twoUserBinaryCMC_couplingWeight,
        twoUserBinaryCMC_transitionBlock, ih j' k a' b]
      ring
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Matrix.mul_apply, ← pow_succ', ← Matrix.mul_apply, ← pow_succ']

/-- Exact closed-form formula for the $n$-step evolution of `twoUserBinaryCMC` starting from any
family `π₀` whose blocks each sum to $1$. -/
theorem twoUserBinaryCMC_step_eq (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {π₀ : Fin 2 → Fin 2 → ℝ} (hsum : ∀ k, ∑ b : Fin 2, π₀ k b = 1) (n : ℕ) (j a : Fin 2) :
    (twoUserBinaryCMC lam h0 h1).step n π₀ j a =
      1 / 2 + (2 / 5 : ℝ) ^ n * ((π₀ j a + π₀ (1 - j) a - 1) / 2) +
        (2 / 5 * (2 * lam - 1)) ^ n * ((π₀ j a - π₀ (1 - j) a) / 2) := by
  have hstep : (twoUserBinaryCMC lam h0 h1).step n π₀ j a =
      (((twoUserBinaryCMC lam h0 h1).blockOperator ^ n) *ᵥ Function.uncurry π₀) (j, a) := by
    simpa [Function.uncurry_apply_pair] using
      congr_fun ((twoUserBinaryCMC lam h0 h1).step_eq_blockOperator_pow_mulVec n π₀) (j, a)
  rw [hstep, mulVec, dotProduct, Fintype.sum_prod_type]
  have hblock : ∀ k,
      ∑ b : Fin 2, ((twoUserBinaryCMC lam h0 h1).blockOperator ^ n) (j, a) (k, b) * π₀ k b =
        (twoUserBinaryWeight lam ^ n) j k *
          (1 / 2 + (2 / 5 : ℝ) ^ n * (π₀ k a - 1 / 2)) := by
    intro k
    have hsum_k : π₀ k 0 + π₀ k 1 = 1 := by simpa [Fin.sum_univ_two] using hsum k
    rw [Fin.sum_univ_two, twoUserBinaryCMC_blockOperator_pow, twoUserBinaryCMC_blockOperator_pow,
      twoUserBinaryTransition_pow, twoUserBinaryTransition_pow]
    fin_cases a
    · dsimp; norm_num
      have hk1 : π₀ k 1 = 1 - π₀ k 0 := by linarith
      rw [hk1]; ring
    · dsimp; norm_num
      have hk0 : π₀ k 0 = 1 - π₀ k 1 := by linarith
      rw [hk0]; ring
  rw [Fin.sum_univ_two]
  simp only [Function.uncurry_apply_pair]
  rw [hblock 0, hblock 1, twoUserBinaryWeight_pow, twoUserBinaryWeight_pow]
  fin_cases j
  · dsimp; norm_num; rw [mul_pow]; ring
  · dsimp; norm_num; rw [mul_pow]; ring

/-- The four explicit modal basis vectors on `Fin 2 × Fin 2`:
`0`: all-ones `(1, 1, 1, 1)`;
`1`: intra-state contrast `a ↦ ±1`;
`2`: inter-user contrast `j ↦ ±1`;
`3`: mixed contrast `(j, a) ↦ (±1)(±1)`. -/
def twoUserMode (idx : Fin 4) (p : Fin 2 × Fin 2) : ℝ :=
  match idx with
  | 0 => 1
  | 1 => if p.2 = 0 then 1 else -1
  | 2 => if p.1 = 0 then 1 else -1
  | 3 => (if p.1 = 0 then (1 : ℝ) else -1) * (if p.2 = 0 then 1 else -1)

/-- Definitional equality for `twoUserMode`. -/
lemma twoUserMode_def (idx : Fin 4) :
    twoUserMode idx = fun p ↦
      match idx with
      | 0 => 1
      | 1 => if p.2 = 0 then 1 else -1
      | 2 => if p.1 = 0 then 1 else -1
      | 3 => (if p.1 = 0 then (1 : ℝ) else -1) * (if p.2 = 0 then 1 else -1) := by
  rfl

/-- Coordinatewise evaluation of `twoUserMode`. -/
@[simp, grind =]
lemma twoUserMode_apply (idx : Fin 4) (p : Fin 2 × Fin 2) :
    twoUserMode idx p =
      match idx with
      | 0 => 1
      | 1 => if p.2 = 0 then 1 else -1
      | 2 => if p.1 = 0 then 1 else -1
      | 3 => (if p.1 = 0 then (1 : ℝ) else -1) * (if p.2 = 0 then 1 else -1) := by
  rfl

/-- Each of the four modal vectors `twoUserMode idx` is nonzero. -/
lemma twoUserMode_ne_zero (idx : Fin 4) : twoUserMode idx ≠ 0 := by
  intro h
  have h0 := congr_fun h (0, 0)
  fin_cases idx <;> norm_num at h0

/-- The four modal vectors `twoUserMode 0 .. 3` are linearly independent in
`Fin 2 × Fin 2 → ℝ`. -/
theorem linearIndependent_twoUserMode : LinearIndependent ℝ twoUserMode := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h00 := congr_fun hc (0, 0)
  have h01 := congr_fun hc (0, 1)
  have h10 := congr_fun hc (1, 0)
  have h11 := congr_fun hc (1, 1)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four,
    twoUserMode_apply, Fin.isValue, ↓reduceIte, one_ne_zero, mul_one, mul_neg,
    Pi.zero_apply] at h00 h01 h10 h11
  fin_cases i <;> dsimp <;> linarith

/-- Explicit spectral decomposition of `(twoUserBinaryCMC lam h0 h1).blockOperator`: the four
linearly independent vectors `twoUserMode 0 .. 3` are eigenvectors with exact eigenvalues `1`,
`0.4`, `2 * lam - 1`, and `0.4 * (2 * lam - 1)`. -/
theorem twoUserBinaryCMC_eigenvectors (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (twoUserBinaryCMC lam h0 h1).blockOperator *ᵥ twoUserMode 0 = (1 : ℝ) • twoUserMode 0 ∧
      (twoUserBinaryCMC lam h0 h1).blockOperator *ᵥ twoUserMode 1 = (0.4 : ℝ) • twoUserMode 1 ∧
      (twoUserBinaryCMC lam h0 h1).blockOperator *ᵥ twoUserMode 2 =
        (2 * lam - 1) • twoUserMode 2 ∧
      (twoUserBinaryCMC lam h0 h1).blockOperator *ᵥ twoUserMode 3 =
        (0.4 * (2 * lam - 1)) • twoUserMode 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext ⟨j, a⟩
    fin_cases j <;> fin_cases a <;>
    · simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        CouplingMarkovChain.blockOperator_apply, twoUserBinaryCMC_couplingWeight,
        twoUserBinaryCMC_transitionBlock, twoUserBinaryWeight_apply,
        twoUserBinaryTransition_apply, twoUserMode_apply, Pi.smul_apply, smul_eq_mul,
        Fin.isValue]
      norm_num
      ring

/-- The uniform distribution `1 / 2` on both users is a stationary block distribution for
`twoUserBinaryCMC lam h0 h1`. -/
theorem twoUserBinaryCMC_uniform_stationary (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    IsStationaryMeasure (twoUserBinaryCMC lam h0 h1).blockOperatorᵀ (fun _ ↦ (1 / 2 : ℝ)) := by
  rw [← CouplingMarkovChain.stationary_blockOperator_iff]
  have hconst : (fun _ : Fin 2 × Fin 2 ↦ (1 / 2 : ℝ)) = (1 / 2 : ℝ) • twoUserMode 0 := by
    ext p; simp
  rw [hconst, mulVec_smul, (twoUserBinaryCMC_eigenvectors lam h0 h1).1, one_smul]

/-- The $4 \times 4$ permutation matrix on `Fin 2 × Fin 2` swapping the two users while preserving
each user's binary state. -/
def twoUserSwapMatrix : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun p q ↦ if p.1 ≠ q.1 ∧ p.2 = q.2 then 1 else 0

/-- Definitional equality for `twoUserSwapMatrix`. -/
lemma twoUserSwapMatrix_def :
    twoUserSwapMatrix = Matrix.of fun p q ↦ if p.1 ≠ q.1 ∧ p.2 = q.2 then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `twoUserSwapMatrix`. -/
@[simp, grind =]
lemma twoUserSwapMatrix_apply (p q : Fin 2 × Fin 2) :
    twoUserSwapMatrix p q = if p.1 ≠ q.1 ∧ p.2 = q.2 then 1 else 0 := by
  rfl

/-- Swapping the two users twice is the identity matrix. -/
lemma twoUserSwapMatrix_sq : twoUserSwapMatrix * twoUserSwapMatrix = 1 := by
  ext ⟨j, a⟩ ⟨k, b⟩
  fin_cases j <;> fin_cases a <;> fin_cases k <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Symmetry of the two-user binary coupling under $\lambda \leftrightarrow 1 - \lambda$
(Section VII.A, line 921): replacing $\lambda$ by $1 - \lambda$ composes `blockOperator` with
the user-swap involution `twoUserSwapMatrix` (so `twoUserSwapMatrix` commutes with
`blockOperator`, conjugation leaves `blockOperator` invariant, even time steps coincide, one-step
user updates swap indices `0 ↔ 1`, and the eigenvalue moduli agree). -/
theorem twoUserBinaryCMC_symmetric_coupling (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    let h1' : 0 ≤ 1 - lam := sub_nonneg.mpr h1
    let h0' : 1 - lam ≤ 1 := sub_le_self 1 h0
    (twoUserBinaryCMC (1 - lam) h1' h0').blockOperator =
        twoUserSwapMatrix * (twoUserBinaryCMC lam h0 h1).blockOperator ∧
      (twoUserBinaryCMC (1 - lam) h1' h0').blockOperator =
        (twoUserBinaryCMC lam h0 h1).blockOperator * twoUserSwapMatrix ∧
      twoUserSwapMatrix * (twoUserBinaryCMC lam h0 h1).blockOperator * twoUserSwapMatrix =
        (twoUserBinaryCMC lam h0 h1).blockOperator ∧
      (∀ n : ℕ, (twoUserBinaryCMC (1 - lam) h1' h0').blockOperator ^ (2 * n) =
        (twoUserBinaryCMC lam h0 h1).blockOperator ^ (2 * n)) ∧
      (∀ (π : Fin 2 → Fin 2 → ℝ) (j : Fin 2),
        (twoUserBinaryCMC (1 - lam) h1' h0').stepVec π j =
          (twoUserBinaryCMC lam h0 h1).stepVec π (1 - j)) ∧
      |2 * (1 - lam) - 1| = |2 * lam - 1| := by
  intro h1' h0'
  have hL : (twoUserBinaryCMC (1 - lam) h1' h0').blockOperator =
      twoUserSwapMatrix * (twoUserBinaryCMC lam h0 h1).blockOperator := by
    ext ⟨j, a⟩ ⟨k, b⟩
    fin_cases j <;> fin_cases a <;> fin_cases k <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hR : (twoUserBinaryCMC (1 - lam) h1' h0').blockOperator =
      (twoUserBinaryCMC lam h0 h1).blockOperator * twoUserSwapMatrix := by
    ext ⟨j, a⟩ ⟨k, b⟩
    fin_cases j <;> fin_cases a <;> fin_cases k <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hcomm :
      twoUserSwapMatrix * (twoUserBinaryCMC lam h0 h1).blockOperator =
        (twoUserBinaryCMC lam h0 h1).blockOperator * twoUserSwapMatrix :=
    hL.symm.trans hR
  have hConj :
      twoUserSwapMatrix * (twoUserBinaryCMC lam h0 h1).blockOperator * twoUserSwapMatrix =
        (twoUserBinaryCMC lam h0 h1).blockOperator := by
    rw [← hL, hR, Matrix.mul_assoc, twoUserSwapMatrix_sq, Matrix.mul_one]
  have hEven : ∀ n : ℕ, (twoUserBinaryCMC (1 - lam) h1' h0').blockOperator ^ (2 * n) =
      (twoUserBinaryCMC lam h0 h1).blockOperator ^ (2 * n) := by
    intro n
    have hsq : (twoUserBinaryCMC (1 - lam) h1' h0').blockOperator ^ 2 =
        (twoUserBinaryCMC lam h0 h1).blockOperator ^ 2 := by
      calc
        (twoUserBinaryCMC (1 - lam) h1' h0').blockOperator ^ 2
            = (twoUserSwapMatrix * (twoUserBinaryCMC lam h0 h1).blockOperator) *
                (twoUserSwapMatrix * (twoUserBinaryCMC lam h0 h1).blockOperator) := by
              rw [pow_two, hL]
        _ = twoUserSwapMatrix *
              ((twoUserBinaryCMC lam h0 h1).blockOperator * twoUserSwapMatrix) *
              (twoUserBinaryCMC lam h0 h1).blockOperator := by
              simp only [Matrix.mul_assoc]
        _ = (twoUserSwapMatrix * twoUserSwapMatrix) *
              ((twoUserBinaryCMC lam h0 h1).blockOperator *
                (twoUserBinaryCMC lam h0 h1).blockOperator) := by
              rw [← hcomm]
              simp only [Matrix.mul_assoc]
        _ = (twoUserBinaryCMC lam h0 h1).blockOperator ^ 2 := by
              rw [twoUserSwapMatrix_sq, Matrix.one_mul, pow_two]
    rw [pow_mul, pow_mul, hsq]
  have hStep : ∀ (π : Fin 2 → Fin 2 → ℝ) (j : Fin 2),
      (twoUserBinaryCMC (1 - lam) h1' h0').stepVec π j =
        (twoUserBinaryCMC lam h0 h1).stepVec π (1 - j) := by
    intro π j
    ext a
    fin_cases j <;>
    · simp only [CouplingMarkovChain.stepVec_apply, twoUserBinaryCMC_couplingWeight,
        twoUserBinaryCMC_transitionBlock, twoUserBinaryWeight_apply, Fin.sum_univ_two]
      norm_num
  have hAbs : |2 * (1 - lam) - 1| = |2 * lam - 1| := by
    rw [show 2 * (1 - lam) - 1 = -(2 * lam - 1) by ring, abs_neg]
  exact ⟨hL, hR, hConj, hEven, hStep, hAbs⟩

end TwoUserBinaryCMC

end Papers.arxiv_2511_18025
