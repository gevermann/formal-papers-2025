module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristan Temme, Pawel Wocjan, "Quantized
   Markov Chain Couplings that Prepare Qsamples", arXiv:2504.02651 (v1),
   https://arxiv.org/abs/2504.02651, DOI: https://doi.org/10.22331/q-2025-12-18-1951. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Classical Markov Chain Couplings, Coalescence Times, and Mixing Time Bounds

This module formalizes the classical Markov chain coupling framework on a finite state space
$\Omega$ from Section 2 and Lemma 17 of Kristan Temme and Pawel Wocjan, *Quantized Markov Chain
Couplings that Prepare Qsamples* (`arXiv:2504.02651v1`):
column-stochastic matrices `IsColStochastic`, stationary distributions `IsColStationary`, positive
distributions `IsPositiveProbDist`, minimum weight `minStationary` ($\pi_*$), total variation
distances `colTvDist` ($d(m)$, defined via `Matrix.maxTvDist`) and `colBarDist` ($\bar{d}(m)$),
mixing times `colMixingTimeEps` ($t_{\mathrm{mix}}(\varepsilon)$, defined via `Matrix.mixingTime`)
and `colMixingTime` ($t_{\mathrm{mix}}$), Markov chain couplings `IsMarkovCoupling`, coalescence
tails `coalescenceTail`, `maxCoalescenceTail`, and `coalescenceTailGe`, coupling time
`couplingTime` ($t_{\mathrm{couple}}$), expected coalescence times `expectedCoalescenceTime` and
`expectedCoalescenceTimeENNReal`, independent couplings `independentCoupling`, random mapping
representations `IsRandomMappingRep`, and grand couplings `grandCoupling`.

## Main declarations

- `Papers.«arxiv-2504.02651».IsColStochastic`, `Papers.«arxiv-2504.02651».IsColStationary`,
  `Papers.«arxiv-2504.02651».IsPositiveProbDist`, `Papers.«arxiv-2504.02651».minStationary`,
  `Papers.«arxiv-2504.02651».colTvDist`, `Papers.«arxiv-2504.02651».colBarDist`,
  `Papers.«arxiv-2504.02651».colBarDist_mul_le`, `Papers.«arxiv-2504.02651».colMixingTimeEps`,
  `Papers.«arxiv-2504.02651».colMixingTime`,
  `Papers.«arxiv-2504.02651».colMixingTimeEps_le_ceil_logb_mul_colMixingTime`,
  `Papers.«arxiv-2504.02651».colMixingTimeEps_le_ceil_logb_mul_colMixingTime_of_isPrimitive`
- `Papers.«arxiv-2504.02651».IsMarkovCoupling`, `Papers.«arxiv-2504.02651».coalescenceTail`,
  `Papers.«arxiv-2504.02651».maxCoalescenceTail`, `Papers.«arxiv-2504.02651».coalescenceTailGe`,
  `Papers.«arxiv-2504.02651».maxCoalescenceTail_mul_le`,
  `Papers.«arxiv-2504.02651».coalescenceTailGe_mul_le`, `Papers.«arxiv-2504.02651».couplingTime`,
  `Papers.«arxiv-2504.02651».expectedCoalescenceTime`,
  `Papers.«arxiv-2504.02651».expectedCoalescenceTimeENNReal`,
  `Papers.«arxiv-2504.02651».maxExpectedCoalescenceTime`,
  `Papers.«arxiv-2504.02651».maxExpectedCoalescenceTimeENNReal`,
  `Papers.«arxiv-2504.02651».colTvDist_le_maxCoalescenceTail`,
  `Papers.«arxiv-2504.02651».colMixingTime_le_couplingTime`,
  `Papers.«arxiv-2504.02651».colMixingTime_le_four_mul_maxExpectedCoalescenceTime_ennreal`,
  `Papers.«arxiv-2504.02651».colMixingTime_le_four_mul_maxExpectedCoalescenceTime`
- `Papers.«arxiv-2504.02651».independentCoupling`,
  `Papers.«arxiv-2504.02651».isMarkovCoupling_independentCoupling`,
  `Papers.«arxiv-2504.02651».IsRandomMappingRep`, `Papers.«arxiv-2504.02651».grandCoupling`,
  `Papers.«arxiv-2504.02651».grandCoupling_eq_sum_single`,
  `Papers.«arxiv-2504.02651».isMarkovCoupling_grandCoupling`

## Source correspondence

- `quantum_journal_version.tex`:
  - Section 1 (lines 78–123): `IsColStochastic`, `IsColStationary`, `minStationary`.
  - Section 2 (`\label{sec:Markov_chain_couplings}`, Equations 4–21, Theorem 2, Remark 3,
    Definitions 4–5, lines 158–339): `colTvDist`, `colBarDist`, `colMixingTimeEps`,
    `colMixingTime`, `IsMarkovCoupling`, `coalescenceTail`, `maxCoalescenceTail`, `couplingTime`,
    `expectedCoalescenceTime`, `maxExpectedCoalescenceTime`, `independentCoupling`,
    `IsRandomMappingRep`, `grandCoupling`.
  - Section 4, Lemma 17 (`\label{lem:exp_contraction}`, lines 914–984):
    `maxCoalescenceTail_mul_le`, `coalescenceTailGe_mul_le`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_02651

open Matrix Finset ProbabilityTheory
open scoped BigOperators Matrix NNReal ENNReal

variable {Ω : Type*}

/-! ### 1. Column-stochastic transition matrices and stationary distributions -/

/-- A square real matrix $P \in \mathbb{R}^{\Omega \times \Omega}$ is column-stochastic if all
entries are nonnegative and every column sums to $1$. -/
def IsColStochastic [Fintype Ω] (P : Matrix Ω Ω ℝ) : Prop :=
  (∀ x' x, 0 ≤ P x' x) ∧ ∀ x, ∑ x', P x' x = 1
/-- Definitional unfolding of `IsColStochastic`. -/
lemma isColStochastic_def [Fintype Ω] (P : Matrix Ω Ω ℝ) :
    IsColStochastic P = ((∀ x' x, 0 ≤ P x' x) ∧ ∀ x, ∑ x', P x' x = 1) := rfl
/-- Characterization of `IsColStochastic` by entrywise nonnegativity and unit column sums. -/
@[simp, grind =]
lemma isColStochastic_iff [Fintype Ω] {P : Matrix Ω Ω ℝ} :
    IsColStochastic P ↔ (∀ x' x, 0 ≤ P x' x) ∧ ∀ x, ∑ x', P x' x = 1 := Iff.rfl
/-- Every entry of a column-stochastic matrix is nonnegative. -/
lemma IsColStochastic.nonneg [Fintype Ω] {P : Matrix Ω Ω ℝ} (hP : IsColStochastic P) (x' x : Ω) :
    0 ≤ P x' x := hP.1 x' x
/-- Every column of a column-stochastic matrix sums to $1$. -/
lemma IsColStochastic.col_sum [Fintype Ω] {P : Matrix Ω Ω ℝ} (hP : IsColStochastic P) (x : Ω) :
    ∑ x', P x' x = 1 := hP.2 x
/-- Every column of a column-stochastic matrix is a probability distribution on $\Omega$. -/
lemma IsColStochastic.isProbDist_col [Fintype Ω] {P : Matrix Ω Ω ℝ} (hP : IsColStochastic P)
    (x : Ω) : IsProbDist (fun x' ↦ P x' x) := ⟨fun x' ↦ hP.nonneg x' x, hP.col_sum x⟩
/-- A matrix $P$ is column-stochastic iff its transpose $P^{\mathsf{T}}$ is row-stochastic. -/
lemma isColStochastic_iff_isStochasticMatrix_transpose [Fintype Ω] (P : Matrix Ω Ω ℝ) :
    IsColStochastic P ↔ IsStochasticMatrix Pᵀ :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x x' ↦ h1 x' x, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun x' x ↦ h1 x x', h2⟩⟩
/-- The transpose of a column-stochastic matrix is row-stochastic. -/
lemma IsColStochastic.isStochasticMatrix_transpose [Fintype Ω] {P : Matrix Ω Ω ℝ}
    (hP : IsColStochastic P) : IsStochasticMatrix Pᵀ :=
  (isColStochastic_iff_isStochasticMatrix_transpose P).mp hP
/-- The identity matrix on a finite state space is column-stochastic. -/
lemma isColStochastic_one [Fintype Ω] [DecidableEq Ω] : IsColStochastic (1 : Matrix Ω Ω ℝ) := by
  rw [isColStochastic_iff_isStochasticMatrix_transpose, transpose_one]; exact isStochasticMatrix_one
/-- Column-stochastic matrices are closed under matrix multiplication. -/
lemma IsColStochastic.mul [Fintype Ω] {P Q : Matrix Ω Ω ℝ} (hP : IsColStochastic P)
    (hQ : IsColStochastic Q) : IsColStochastic (P * Q) := by
  refine ⟨fun x' x ↦ ?_, fun x ↦ ?_⟩
  · rw [Matrix.mul_apply]; exact sum_nonneg fun z _ ↦ mul_nonneg (hP.nonneg x' z) (hQ.nonneg z x)
  · simp_rw [Matrix.mul_apply]; rw [sum_comm]; simp_rw [← sum_mul, hP.col_sum, one_mul, hQ.col_sum]
/-- Every natural power of a column-stochastic matrix is column-stochastic. -/
lemma IsColStochastic.pow [Fintype Ω] [DecidableEq Ω] {P : Matrix Ω Ω ℝ} (hP : IsColStochastic P)
    (m : ℕ) : IsColStochastic (P ^ m) := by
  induction m with
  | zero => simpa only [pow_zero] using isColStochastic_one
  | succ k ih => rw [pow_succ]; exact ih.mul hP
/-- Multiplying a probability distribution vector by a column-stochastic matrix preserves it. -/
lemma IsColStochastic.isProbDist_mulVec [Fintype Ω] {P : Matrix Ω Ω ℝ} (hP : IsColStochastic P)
    {q : Ω → ℝ} (hq : IsProbDist q) : IsProbDist (P *ᵥ q) := by
  refine ⟨fun x' ↦ ?_, ?_⟩
  · rw [mulVec, dotProduct]; exact sum_nonneg fun x _ ↦ mul_nonneg (hP.nonneg x' x) (hq.nonneg x)
  · simp_rw [mulVec, dotProduct]; rw [sum_comm]
    simp_rw [← sum_mul, hP.col_sum, one_mul, hq.sum_eq_one]

/-- A vector $\pi : \Omega \to \mathbb{R}$ is stationary for $P$ if $P \pi = \pi$. -/
def IsColStationary [Fintype Ω] (P : Matrix Ω Ω ℝ) (π : Ω → ℝ) : Prop := P *ᵥ π = π
/-- Definitional unfolding of `IsColStationary`. -/
lemma isColStationary_def [Fintype Ω] (P : Matrix Ω Ω ℝ) (π : Ω → ℝ) :
    IsColStationary P π = (P *ᵥ π = π) := rfl
/-- Characterization of `IsColStationary` by the fixed-point equation $P \pi = \pi$. -/
@[simp, grind =]
lemma isColStationary_iff [Fintype Ω] {P : Matrix Ω Ω ℝ} {π : Ω → ℝ} :
    IsColStationary P π ↔ P *ᵥ π = π := Iff.rfl
/-- Coordinatewise stationarity equation $\sum_{x \in \Omega} P_{x', x} \pi_x = \pi_{x'}$. -/
lemma IsColStationary.apply [Fintype Ω] {P : Matrix Ω Ω ℝ} {π : Ω → ℝ}
    (h : IsColStationary P π) (x' : Ω) : ∑ x, P x' x * π x = π x' := congrFun h x'
/-- If $\pi$ is column-stationary for $P$, then $\pi$ is column-stationary for $P^m$. -/
lemma IsColStationary.pow [Fintype Ω] [DecidableEq Ω] {P : Matrix Ω Ω ℝ} {π : Ω → ℝ}
    (h : IsColStationary P π) (m : ℕ) : IsColStationary (P ^ m) π := by
  induction m with
  | zero => simp [IsColStationary]
  | succ k ih => rw [IsColStationary, pow_succ', ← mulVec_mulVec, ih, h]
/-- A vector $\pi$ is column-stationary for $P$ iff it is row-stationary for $P^{\mathsf{T}}$. -/
lemma isColStationary_iff_isStationaryMeasure_transpose [Fintype Ω] {P : Matrix Ω Ω ℝ}
    {π : Ω → ℝ} : IsColStationary P π ↔ IsStationaryMeasure Pᵀ π := by
  rw [isColStationary_iff, ProbabilityTheory.isStationaryMeasure_iff, vecMul_transpose]

/-- A probability distribution $\pi : \Omega \to \mathbb{R}$ with $\pi_x > 0$ for all $x$. -/
def IsPositiveProbDist [Fintype Ω] (π : Ω → ℝ) : Prop := IsProbDist π ∧ ∀ x, 0 < π x
/-- Definitional unfolding of `IsPositiveProbDist`. -/
lemma isPositiveProbDist_def [Fintype Ω] (π : Ω → ℝ) :
    IsPositiveProbDist π = (IsProbDist π ∧ ∀ x, 0 < π x) := rfl
/-- Strict positivity of each coordinate of `IsPositiveProbDist`. -/
lemma IsPositiveProbDist.pos [Fintype Ω] {π : Ω → ℝ} (hπ : IsPositiveProbDist π) (x : Ω) :
    0 < π x := hπ.2 x
/-- Nonnegativity of each coordinate of `IsPositiveProbDist`. -/
lemma IsPositiveProbDist.nonneg [Fintype Ω] {π : Ω → ℝ} (hπ : IsPositiveProbDist π) (x : Ω) :
    0 ≤ π x := hπ.1.nonneg x
/-- Nonvanishing of each coordinate of `IsPositiveProbDist`. -/
lemma IsPositiveProbDist.ne_zero [Fintype Ω] {π : Ω → ℝ} (hπ : IsPositiveProbDist π) (x : Ω) :
    π x ≠ 0 := (hπ.pos x).ne'
/-- Unit total sum of a strictly positive probability distribution. -/
lemma IsPositiveProbDist.sum_eq_one [Fintype Ω] {π : Ω → ℝ} (hπ : IsPositiveProbDist π) :
    ∑ x, π x = 1 := hπ.1.sum_eq_one

/-- The minimum entry $\pi_* = \min_{x \in \Omega} \pi_x$ of $\pi : \Omega \to \mathbb{R}$. -/
def minStationary [Fintype Ω] [Nonempty Ω] (π : Ω → ℝ) : ℝ := univ.inf' univ_nonempty π
/-- Definitional unfolding of `minStationary`. -/
lemma minStationary_def [Fintype Ω] [Nonempty Ω] (π : Ω → ℝ) :
    minStationary π = univ.inf' univ_nonempty π := rfl
/-- The minimum entry $\pi_*$ bounds every coordinate $\pi_x$ from below. -/
lemma minStationary_le [Fintype Ω] [Nonempty Ω] (π : Ω → ℝ) (x : Ω) :
    minStationary π ≤ π x := inf'_le π (mem_univ x)
/-- For a strictly positive probability distribution $\pi$, $\pi_* > 0$. -/
lemma minStationary_pos [Fintype Ω] [Nonempty Ω] {π : Ω → ℝ} (hπ : IsPositiveProbDist π) :
    0 < minStationary π := (lt_inf'_iff _).mpr fun x _ ↦ hπ.pos x
/-- For any probability distribution $\pi$, $\pi_* \le 1$. -/
lemma minStationary_le_one [Fintype Ω] [Nonempty Ω] {π : Ω → ℝ} (hπ : IsProbDist π) :
    minStationary π ≤ 1 := by
  obtain ⟨x⟩ := ‹Nonempty Ω›; exact (minStationary_le π x).trans (hπ.le_one x)

/-! ### 2. Total variation distance $d(m)$ and mixing time $t_{\mathrm{mix}}(\varepsilon)$ -/

/-- Worst-case total variation distance
$d(m) = \max_{x \in \Omega} \frac{1}{2} \sum_{x' \in \Omega} |[P^m]_{x', x} - \pi_{x'}|$,
defined via `Matrix.maxTvDist` on the row-stochastic transpose $P^{\mathsf{T}}$. -/
noncomputable def colTvDist [Fintype Ω] [DecidableEq Ω] (P : Matrix Ω Ω ℝ)
    (π : Ω → ℝ) (m : ℕ) : ℝ := Pᵀ.maxTvDist π m
/-- Equivalence `colTvDist P π m = Pᵀ.maxTvDist π m`. -/
lemma colTvDist_eq_maxTvDist [Fintype Ω] [DecidableEq Ω] (P : Matrix Ω Ω ℝ)
    (π : Ω → ℝ) (m : ℕ) : colTvDist P π m = Pᵀ.maxTvDist π m := rfl
/-- Explicit formula for `colTvDist`. -/
lemma colTvDist_def [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (P : Matrix Ω Ω ℝ) (π : Ω → ℝ)
    (m : ℕ) : colTvDist P π m =
      univ.sup' univ_nonempty (fun x ↦ (1 / 2 : ℝ) * ∑ x', |(P ^ m) x' x - π x'|) := by
  rw [colTvDist, Matrix.maxTvDist_eq_sup']
  refine congrArg (univ.sup' univ_nonempty) (funext fun x ↦ ?_)
  rw [tvDistVec_apply, ← Matrix.transpose_pow]
  rfl
/-- Every initial state's total variation distance after $m$ steps is at most `colTvDist P π m`. -/
lemma le_colTvDist [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (P : Matrix Ω Ω ℝ) (π : Ω → ℝ)
    (m : ℕ) (x : Ω) : (1 / 2 : ℝ) * ∑ x', |(P ^ m) x' x - π x'| ≤ colTvDist P π m := by
  rw [colTvDist_def]
  exact le_sup' (fun x ↦ (1 / 2 : ℝ) * ∑ x', |(P ^ m) x' x - π x'|) (mem_univ x)
/-- The total variation distance `colTvDist P π m` is nonnegative. -/
lemma colTvDist_nonneg [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (P : Matrix Ω Ω ℝ) (π : Ω → ℝ)
    (m : ℕ) : 0 ≤ colTvDist P π m := by
  obtain ⟨x⟩ := ‹Nonempty Ω›
  exact (mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ abs_nonneg _)).trans (le_colTvDist P π m x)
/-- For a column-stochastic matrix $P$ and probability distribution $\pi$, `colTvDist P π m ≤ 1`. -/
lemma colTvDist_le_one [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {P : Matrix Ω Ω ℝ} {π : Ω → ℝ}
    (hP : IsColStochastic P) (hπ : IsProbDist π) (m : ℕ) : colTvDist P π m ≤ 1 := by
  rw [colTvDist_def, sup'_le_iff]; intro x _
  have hcol : IsProbDist (fun x' ↦ (P ^ m) x' x) := (hP.pow m).isProbDist_col x
  have hsum : ∑ x', |(P ^ m) x' x - π x'| ≤ ∑ x', ((P ^ m) x' x + π x') :=
    sum_le_sum fun x' _ ↦ (abs_sub _ _).trans_eq
      (by rw [abs_of_nonneg (hcol.nonneg x'), abs_of_nonneg (hπ.nonneg x')])
  rw [sum_add_distrib, hcol.sum_eq_one, hπ.sum_eq_one] at hsum; linarith
/-- For a column-stochastic matrix $P$ with stationary $\pi$, $d(k + m) \le d(m)$. -/
lemma colTvDist_add_le [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {P : Matrix Ω Ω ℝ} {π : Ω → ℝ}
    (hP : IsColStochastic P) (hπ : IsColStationary P π) (k m : ℕ) :
    colTvDist P π (k + m) ≤ colTvDist P π m := by
  rw [colTvDist_def, sup'_le_iff]; intro x _
  have hPk : IsColStochastic (P ^ k) := hP.pow k
  have hπk : IsColStationary (P ^ k) π := hπ.pow k
  have hdiff (x' : Ω) : (P ^ (k + m)) x' x - π x' = ∑ z, (P ^ k) x' z * ((P ^ m) z x - π z) := by
    rw [pow_add, Matrix.mul_apply, ← hπk.apply x', ← sum_sub_distrib]
    exact sum_congr rfl fun z _ ↦ by ring
  have hbound : ∑ x', |(P ^ (k + m)) x' x - π x'| ≤ ∑ z, |(P ^ m) z x - π z| := by
    calc
      ∑ x', |(P ^ (k + m)) x' x - π x'|
          = ∑ x', |∑ z, (P ^ k) x' z * ((P ^ m) z x - π z)| :=
            sum_congr rfl fun x' _ ↦ by rw [hdiff x']
      _ ≤ ∑ x', ∑ z, |(P ^ k) x' z * ((P ^ m) z x - π z)| :=
            sum_le_sum fun x' _ ↦ abs_sum_le_sum_abs _ _
      _ = ∑ x', ∑ z, (P ^ k) x' z * |(P ^ m) z x - π z| :=
            sum_congr rfl fun x' _ ↦ sum_congr rfl fun z _ ↦ by
              rw [abs_mul, abs_of_nonneg (hPk.nonneg x' z)]
      _ = ∑ z, (∑ x', (P ^ k) x' z) * |(P ^ m) z x - π z| := by
            rw [sum_comm]; exact sum_congr rfl fun z _ ↦ (sum_mul _ _ _).symm
      _ = ∑ z, |(P ^ m) z x - π z| := sum_congr rfl fun z _ ↦ by rw [hPk.col_sum z, one_mul]
  exact (mul_le_mul_of_nonneg_left hbound (by norm_num)).trans (le_colTvDist P π m x)
/-- For a column-stochastic matrix $P$ with stationary $\pi$, $m \mapsto d(m)$ is antitone. -/
lemma colTvDist_antitone [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {P : Matrix Ω Ω ℝ} {π : Ω → ℝ}
    (hP : IsColStochastic P) (hπ : IsColStationary P π) : Antitone (colTvDist P π) := by
  intro m n hmn; rw [← Nat.sub_add_cancel hmn]; exact colTvDist_add_le hP hπ (n - m) m

/-- Worst-case pairwise column total variation distance
$\bar{d}(m) = \max_{x, y \in \Omega} \frac{1}{2} \sum_{x' \in \Omega}
  |[P^m]_{x', x} - [P^m]_{x', y}|$. -/
noncomputable def colBarDist [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (P : Matrix Ω Ω ℝ)
    (m : ℕ) : ℝ :=
  univ.sup' univ_nonempty (fun p : Ω × Ω ↦ (1 / 2 : ℝ) * ∑ x', |(P ^ m) x' p.1 - (P ^ m) x' p.2|)
/-- Definitional unfolding of `colBarDist`. -/
lemma colBarDist_def [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (P : Matrix Ω Ω ℝ) (m : ℕ) :
    colBarDist P m = univ.sup' univ_nonempty
      (fun p : Ω × Ω ↦ (1 / 2 : ℝ) * ∑ x', |(P ^ m) x' p.1 - (P ^ m) x' p.2|) := rfl
/-- Every pair $(x, y)$ has $m$-step column total variation distance at most `colBarDist P m`. -/
lemma le_colBarDist [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (P : Matrix Ω Ω ℝ) (m : ℕ)
    (x y : Ω) : (1 / 2 : ℝ) * ∑ x', |(P ^ m) x' x - (P ^ m) x' y| ≤ colBarDist P m :=
  le_sup' (fun p : Ω × Ω ↦ (1 / 2 : ℝ) * ∑ x', |(P ^ m) x' p.1 - (P ^ m) x' p.2|) (mem_univ (x, y))
/-- The pairwise total variation distance `colBarDist P m` is nonnegative. -/
lemma colBarDist_nonneg [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (P : Matrix Ω Ω ℝ) (m : ℕ) :
    0 ≤ colBarDist P m := by
  obtain ⟨x⟩ := ‹Nonempty Ω›
  exact (by simp : (0 : ℝ) ≤ (1 / 2 : ℝ) * ∑ x', |(P ^ m) x' x - (P ^ m) x' x|).trans
    (le_colBarDist P m x x)
/-- If $\pi$ is a stationary probability distribution for $P$, then $d(m) \le \bar{d}(m)$. -/
lemma colTvDist_le_colBarDist [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {P : Matrix Ω Ω ℝ}
    {π : Ω → ℝ} (hπ_stat : IsColStationary P π) (hπ_prob : IsProbDist π) (m : ℕ) :
    colTvDist P π m ≤ colBarDist P m := by
  rw [colTvDist_def, sup'_le_iff]; intro x _
  have hπm : IsColStationary (P ^ m) π := hπ_stat.pow m
  have hdiff (x' : Ω) : (P ^ m) x' x - π x' = ∑ y, π y * ((P ^ m) x' x - (P ^ m) x' y) := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hπ_prob.sum_eq_one, one_mul]; rw [← hπm.apply x']
    exact congrArg ((P ^ m) x' x - ·) (sum_congr rfl fun y _ ↦ mul_comm _ _)
  calc
    (1 / 2 : ℝ) * ∑ x', |(P ^ m) x' x - π x'|
        = (1 / 2 : ℝ) * ∑ x', |∑ y, π y * ((P ^ m) x' x - (P ^ m) x' y)| :=
          congrArg ((1 / 2 : ℝ) * ·) (sum_congr rfl fun x' _ ↦ by rw [hdiff x'])
    _ ≤ (1 / 2 : ℝ) * ∑ x', ∑ y, |π y * ((P ^ m) x' x - (P ^ m) x' y)| :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun x' _ ↦ abs_sum_le_sum_abs _ _) (by norm_num)
    _ = (1 / 2 : ℝ) * ∑ x', ∑ y, π y * |(P ^ m) x' x - (P ^ m) x' y| :=
          congrArg ((1 / 2 : ℝ) * ·) (sum_congr rfl fun x' _ ↦ sum_congr rfl fun y _ ↦ by
            rw [abs_mul, abs_of_nonneg (hπ_prob.nonneg y)])
    _ = ∑ y, π y * ((1 / 2 : ℝ) * ∑ x', |(P ^ m) x' x - (P ^ m) x' y|) := by
          rw [sum_comm, mul_sum]; refine sum_congr rfl fun y _ ↦ ?_
          rw [← mul_sum, ← mul_assoc, mul_comm (1 / 2 : ℝ) (π y), mul_assoc]
    _ ≤ ∑ y, π y * colBarDist P m :=
          sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left (le_colBarDist P m x y) (hπ_prob.nonneg y)
    _ = colBarDist P m := by rw [← sum_mul, hπ_prob.sum_eq_one, one_mul]
/-- For every matrix $P$, vector $\pi$, and step count $m$, $\bar{d}(m) \le 2 d(m)$. -/
lemma colBarDist_le_two_mul_colTvDist [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (P : Matrix Ω Ω ℝ) (π : Ω → ℝ) (m : ℕ) : colBarDist P m ≤ 2 * colTvDist P π m := by
  rw [colBarDist, sup'_le_iff]; rintro ⟨x, y⟩ _
  have htri : ∑ x', |(P ^ m) x' x - (P ^ m) x' y| ≤
      (∑ x', |(P ^ m) x' x - π x'|) + ∑ x', |(P ^ m) x' y - π x'| := by
    rw [← sum_add_distrib]; refine sum_le_sum fun x' _ ↦ ?_
    calc
      |(P ^ m) x' x - (P ^ m) x' y|
          = |((P ^ m) x' x - π x') - ((P ^ m) x' y - π x')| := by ring_nf
      _ ≤ |(P ^ m) x' x - π x'| + |(P ^ m) x' y - π x'| := abs_sub _ _
  linarith [le_colTvDist P π m x, le_colTvDist P π m y]
/-- Submultiplicativity $\bar{d}(k + m) \le \bar{d}(k)\bar{d}(m)$ under addition of steps. -/
lemma colBarDist_add_le [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {P : Matrix Ω Ω ℝ}
    (hP : IsColStochastic P) (k m : ℕ) :
    colBarDist P (k + m) ≤ colBarDist P k * colBarDist P m := by
  rw [colBarDist, sup'_le_iff]; rintro ⟨x, y⟩ _
  let u : Ω → ℝ := fun z ↦ (P ^ m) z x
  let v : Ω → ℝ := fun z ↦ (P ^ m) z y
  let d : Ω → ℝ := fun z ↦ u z - v z
  let dPos : Ω → ℝ := fun z ↦ max (d z) 0
  let dNeg : Ω → ℝ := fun z ↦ max (-d z) 0
  have hu : ∑ z, u z = 1 := (hP.pow m).col_sum x
  have hv : ∑ z, v z = 1 := (hP.pow m).col_sum y
  have hd_sum : ∑ z, d z = 0 := by simp only [d, sum_sub_distrib, hu, hv, sub_self]
  have hdPos_nonneg (z : Ω) : 0 ≤ dPos z := le_max_right _ _
  have hdNeg_nonneg (z : Ω) : 0 ≤ dNeg z := le_max_right _ _
  have hd_sub (z : Ω) : dPos z - dNeg z = d z := max_zero_sub_eq_self (d z)
  have hd_add (z : Ω) : dPos z + dNeg z = |d z| := by
    simp only [dPos, dNeg, abs_eq_max_neg]; rcases le_total 0 (d z) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), max_eq_left (by linarith), add_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), max_eq_right (by linarith), zero_add]
  let s : ℝ := (1 / 2 : ℝ) * ∑ z, |d z|
  have hs_nonneg : 0 ≤ s := mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hs_le : s ≤ colBarDist P m := le_colBarDist P m x y
  have hsum_diff : ∑ z, dPos z - ∑ z, dNeg z = 0 := by
    rw [← sum_sub_distrib]; simp_rw [hd_sub]; exact hd_sum
  have hsum_pos : ∑ z, dPos z = s := by
    have h2 : ∑ z, dPos z + ∑ z, dNeg z = ∑ z, |d z| := by rw [← sum_add_distrib]; simp_rw [hd_add]
    dsimp [s]; linarith
  have hsum_neg : ∑ z, dNeg z = s := by linarith
  have hId (x' : Ω) : s * ((P ^ (k + m)) x' x - (P ^ (k + m)) x' y) =
      ∑ z₁, ∑ z₂, dPos z₁ * dNeg z₂ * ((P ^ k) x' z₁ - (P ^ k) x' z₂) := by
    have hmul : (P ^ (k + m)) x' x - (P ^ (k + m)) x' y =
        ∑ z, (P ^ k) x' z * (dPos z - dNeg z) := by
      rw [pow_add, Matrix.mul_apply, Matrix.mul_apply, ← sum_sub_distrib]
      refine sum_congr rfl fun z _ ↦ ?_; rw [hd_sub z]; dsimp [d, u, v]; ring
    rw [hmul]; simp_rw [mul_sub, sum_sub_distrib, mul_sub]
    have hL : s * ∑ z₁, (P ^ k) x' z₁ * dPos z₁ =
        ∑ z₁, ∑ z₂, dPos z₁ * dNeg z₂ * (P ^ k) x' z₁ := by
      rw [← hsum_neg, sum_mul]; simp_rw [mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun z₁ _ ↦ sum_congr rfl fun z₂ _ ↦ by ring
    have hR : s * ∑ z₂, (P ^ k) x' z₂ * dNeg z₂ =
        ∑ z₁, ∑ z₂, dPos z₁ * dNeg z₂ * (P ^ k) x' z₂ := by
      rw [← hsum_pos, sum_mul]; simp_rw [mul_sum]
      exact sum_congr rfl fun z₁ _ ↦ sum_congr rfl fun z₂ _ ↦ by ring
    rw [hL, hR]
  have hMain : s * ((1 / 2 : ℝ) * ∑ x', |(P ^ (k + m)) x' x - (P ^ (k + m)) x' y|) ≤
      s * (colBarDist P k * s) := by
    calc
      s * ((1 / 2 : ℝ) * ∑ x', |(P ^ (k + m)) x' x - (P ^ (k + m)) x' y|)
          = (1 / 2 : ℝ) * ∑ x', |s * ((P ^ (k + m)) x' x - (P ^ (k + m)) x' y)| := by
            rw [← mul_assoc, mul_comm s (1 / 2 : ℝ), mul_assoc, mul_sum]
            refine congrArg ((1 / 2 : ℝ) * ·) (sum_congr rfl fun x' _ ↦ ?_)
            rw [abs_mul, abs_of_nonneg hs_nonneg]
      _ = (1 / 2 : ℝ) * ∑ x',
            |∑ z₁, ∑ z₂, dPos z₁ * dNeg z₂ * ((P ^ k) x' z₁ - (P ^ k) x' z₂)| :=
            congrArg ((1 / 2 : ℝ) * ·) (sum_congr rfl fun x' _ ↦ by rw [hId x'])
      _ ≤ (1 / 2 : ℝ) * ∑ x', ∑ z₁, ∑ z₂,
            dPos z₁ * dNeg z₂ * |(P ^ k) x' z₁ - (P ^ k) x' z₂| := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun x' _ ↦ ?_) (by norm_num)
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z₁ _ ↦ ?_)
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z₂ _ ↦ ?_)
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hdPos_nonneg z₁) (hdNeg_nonneg z₂))]
      _ = ∑ z₁, ∑ z₂, dPos z₁ * dNeg z₂ *
            ((1 / 2 : ℝ) * ∑ x', |(P ^ k) x' z₁ - (P ^ k) x' z₂|) := by
            rw [sum_comm]; simp_rw [mul_sum]; refine sum_congr rfl fun z₁ _ ↦ ?_
            rw [sum_comm]; exact sum_congr rfl fun z₂ _ ↦ sum_congr rfl fun x' _ ↦ by ring
      _ ≤ ∑ z₁, ∑ z₂, dPos z₁ * dNeg z₂ * colBarDist P k :=
            sum_le_sum fun z₁ _ ↦ sum_le_sum fun z₂ _ ↦
              mul_le_mul_of_nonneg_left (le_colBarDist P k z₁ z₂)
                (mul_nonneg (hdPos_nonneg z₁) (hdNeg_nonneg z₂))
      _ = (∑ z₁, dPos z₁) * (∑ z₂, dNeg z₂) * colBarDist P k := by
            rw [sum_mul]; simp_rw [mul_sum, sum_mul]
      _ = s * (colBarDist P k * s) := by rw [hsum_pos, hsum_neg]; ring
  rcases eq_or_lt_of_le hs_nonneg with hs0 | hs_pos
  · have hd0 (z : Ω) : d z = 0 := by
      have hsum0 : ∑ z, |d z| = 0 := by dsimp [s] at hs0; linarith
      exact abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum0 z
        (mem_univ z))
    have hkm0 (x' : Ω) : (P ^ (k + m)) x' x - (P ^ (k + m)) x' y = 0 := by
      rw [pow_add, Matrix.mul_apply, Matrix.mul_apply, ← sum_sub_distrib]
      refine sum_eq_zero fun z _ ↦ ?_
      rw [← mul_sub]; change (P ^ k) x' z * d z = 0; rw [hd0 z, mul_zero]
    simp_rw [hkm0, abs_zero, sum_const_zero, mul_zero]
    exact mul_nonneg (colBarDist_nonneg P k) (colBarDist_nonneg P m)
  · exact (le_of_mul_le_mul_left hMain hs_pos).trans
      (mul_le_mul_of_nonneg_left hs_le (colBarDist_nonneg P k))
/-- Submultiplicativity of $\bar{d}$ across $\ell$ blocks: $\bar{d}(\ell m) \le \bar{d}(m)^\ell$. -/
theorem colBarDist_mul_le [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {P : Matrix Ω Ω ℝ}
    (hP : IsColStochastic P) (ℓ m : ℕ) : colBarDist P (ℓ * m) ≤ (colBarDist P m) ^ ℓ := by
  induction ℓ with
  | zero =>
    rw [zero_mul, pow_zero, colBarDist, sup'_le_iff]; rintro ⟨x, y⟩ _
    simp only [pow_zero, Matrix.one_apply]
    have hle : ∑ x' : Ω, |(if x' = x then (1 : ℝ) else 0) - (if x' = y then 1 else 0)| ≤
        ∑ x' : Ω, ((if x' = x then (1 : ℝ) else 0) + (if x' = y then 1 else 0)) := by
      refine sum_le_sum fun x' _ ↦ (abs_sub _ _).trans_eq ?_; split_ifs <;> norm_num
    rw [sum_add_distrib, sum_ite_eq' univ x, sum_ite_eq' univ y] at hle
    simp only [mem_univ, ↓reduceIte] at hle; linarith
  | succ k ih =>
    rw [Nat.succ_mul, add_comm, pow_succ']
    exact (colBarDist_add_le hP m (k * m)).trans
      (mul_le_mul_of_nonneg_left ih (colBarDist_nonneg P m))

/-- The $\varepsilon$-mixing time $t_{\mathrm{mix}}(\varepsilon)$ of $(P, \pi)$,
defined via the canonical `Matrix.mixingTime` of the row-stochastic transpose $P^{\mathsf{T}}$. -/
noncomputable def colMixingTimeEps [Fintype Ω] [DecidableEq Ω] (P : Matrix Ω Ω ℝ)
    (π : Ω → ℝ) (ε : ℝ) : ℕ := Pᵀ.mixingTime π ε
/-- Equivalence `colMixingTimeEps P π ε = Pᵀ.mixingTime π ε`. -/
lemma colMixingTimeEps_eq_mixingTime [Fintype Ω] [DecidableEq Ω]
    (P : Matrix Ω Ω ℝ) (π : Ω → ℝ) (ε : ℝ) :
    colMixingTimeEps P π ε = Pᵀ.mixingTime π ε := rfl
/-- Definitional unfolding of `colMixingTimeEps`. -/
lemma colMixingTimeEps_def [Fintype Ω] [DecidableEq Ω] (P : Matrix Ω Ω ℝ)
    (π : Ω → ℝ) (ε : ℝ) :
    colMixingTimeEps P π ε = sInf {m : ℕ | colTvDist P π m ≤ ε} := rfl
/-- If $d(m) \le \varepsilon$, then $t_{\mathrm{mix}}(\varepsilon) \le m$. -/
lemma colMixingTimeEps_le [Fintype Ω] [DecidableEq Ω] {P : Matrix Ω Ω ℝ} {π : Ω → ℝ}
    {ε : ℝ} {m : ℕ} (hm : colTvDist P π m ≤ ε) : colMixingTimeEps P π ε ≤ m := by
  rw [colMixingTimeEps_def]; exact Nat.sInf_le hm
/-- Distance bound $d(t_{\mathrm{mix}}(\varepsilon)) \le \varepsilon$ when achievable. -/
lemma colTvDist_colMixingTimeEps_le [Fintype Ω] [DecidableEq Ω] {P : Matrix Ω Ω ℝ}
    {π : Ω → ℝ} {ε : ℝ} (h : ∃ m, colTvDist P π m ≤ ε) :
    colTvDist P π (colMixingTimeEps P π ε) ≤ ε := by
  rw [colMixingTimeEps_def]; exact Nat.sInf_mem (s := {m : ℕ | colTvDist P π m ≤ ε}) h
/-- The standard mixing time $t_{\mathrm{mix}} = t_{\mathrm{mix}}(1/4)$. -/
noncomputable def colMixingTime [Fintype Ω] [DecidableEq Ω] (P : Matrix Ω Ω ℝ)
    (π : Ω → ℝ) : ℕ := colMixingTimeEps P π (1 / 4 : ℝ)
/-- If $d(m) \le 1/4$, then $t_{\mathrm{mix}} \le m$. -/
lemma colMixingTime_le [Fintype Ω] [DecidableEq Ω] {P : Matrix Ω Ω ℝ} {π : Ω → ℝ}
    {m : ℕ} (hm : colTvDist P π m ≤ (1 / 4 : ℝ)) : colMixingTime P π ≤ m := colMixingTimeEps_le hm
/-- If there exists $m$ with $d(m) \le 1/4$, then $d(t_{\mathrm{mix}}) \le 1/4$. -/
lemma colTvDist_colMixingTime_le [Fintype Ω] [DecidableEq Ω] {P : Matrix Ω Ω ℝ}
    {π : Ω → ℝ} (h : ∃ m, colTvDist P π m ≤ (1 / 4 : ℝ)) :
    colTvDist P π (colMixingTime P π) ≤ (1 / 4 : ℝ) := colTvDist_colMixingTimeEps_le h
/-- Power bound $(1 / 2)^{\lceil \log_2(\varepsilon^{-1}) \rceil} \le \varepsilon$. -/
lemma half_pow_ceil_logb_inv_le {ε : ℝ} (hε : 0 < ε) :
    (1 / 2 : ℝ) ^ Nat.ceil (Real.logb 2 ε⁻¹) ≤ ε := by
  set ℓ : ℕ := Nat.ceil (Real.logb 2 ε⁻¹)
  have hpow : (1 / 2 : ℝ) ^ ℓ = ((2 : ℝ) ^ (ℓ : ℝ))⁻¹ := by rw [Real.rpow_natCast, one_div, inv_pow]
  rw [hpow, inv_le_comm₀ (Real.rpow_pos_of_pos (by norm_num) _) hε]
  calc
    ε⁻¹ = (2 : ℝ) ^ (Real.logb 2 ε⁻¹) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hε)).symm
    _ ≤ (2 : ℝ) ^ (ℓ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
/-- Amplification bound for the $\varepsilon$-mixing time $t_{\mathrm{mix}}(\varepsilon)$. -/
theorem colMixingTimeEps_le_ceil_logb_mul_colMixingTime [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} {π : Ω → ℝ} {ε : ℝ} (hP : IsColStochastic P)
    (hπ : IsColStationary P π) (hπ_prob : IsProbDist π) (hε : 0 < ε)
    (h_mix : ∃ m, colTvDist P π m ≤ (1 / 4 : ℝ)) :
    colMixingTimeEps P π ε ≤ Nat.ceil (Real.logb 2 ε⁻¹) * colMixingTime P π := by
  set t : ℕ := colMixingTime P π; set ℓ : ℕ := Nat.ceil (Real.logb 2 ε⁻¹)
  refine colMixingTimeEps_le ?_
  have hdt : colTvDist P π t ≤ (1 / 4 : ℝ) := colTvDist_colMixingTime_le h_mix
  have hbart : colBarDist P t ≤ (1 / 2 : ℝ) := by linarith [colBarDist_le_two_mul_colTvDist P π t]
  calc
    colTvDist P π (ℓ * t) ≤ colBarDist P (ℓ * t) := colTvDist_le_colBarDist hπ hπ_prob (ℓ * t)
    _ ≤ (colBarDist P t) ^ ℓ := colBarDist_mul_le hP ℓ t
    _ ≤ (1 / 2 : ℝ) ^ ℓ := pow_le_pow_left₀ (colBarDist_nonneg P t) hbart ℓ
    _ ≤ ε := half_pow_ceil_logb_inv_le hε

/-- Ergodic (irreducible and aperiodic, `Pᵀ.IsPrimitive`) version of mixing-time amplification,
discharging mixing existence automatically via
`Matrix.IsPrimitive.exists_forall_tvDistVec_vecMul_pow_le`. -/
theorem colMixingTimeEps_le_ceil_logb_mul_colMixingTime_of_isPrimitive [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] {P : Matrix Ω Ω ℝ} {π : Ω → ℝ} {ε : ℝ} (hP : IsColStochastic P)
    (hPrim : Pᵀ.IsPrimitive) (hπ : IsColStationary P π) (hπ_prob : IsProbDist π) (hε : 0 < ε) :
    colMixingTimeEps P π ε ≤ Nat.ceil (Real.logb 2 ε⁻¹) * colMixingTime P π := by
  obtain ⟨m, hm⟩ := hPrim.exists_forall_tvDistVec_vecMul_pow_le hP.isStochasticMatrix_transpose
    (isColStationary_iff_isStationaryMeasure_transpose.mp hπ) hπ_prob
    (by norm_num : (0 : ℝ) < 1 / 4)
  refine colMixingTimeEps_le_ceil_logb_mul_colMixingTime hP hπ hπ_prob hε ⟨m, ?_⟩
  rw [colTvDist_eq_maxTvDist]
  exact Matrix.maxTvDist_le_of_forall (by norm_num) hm

/-! ### 3. Markov chain couplings -/

/-- A matrix $C \in \mathbb{R}^{(\Omega \times \Omega) \times (\Omega \times \Omega)}$ is a
Markov chain coupling of $P \in \mathbb{R}^{\Omega \times \Omega}$ if $C$ has nonnegative entries,
marginals matching $P$, absorbing diagonal transitions matching $P$, and swap symmetry. -/
structure IsMarkovCoupling [Fintype Ω] (P : Matrix Ω Ω ℝ)
    (C : Matrix (Ω × Ω) (Ω × Ω) ℝ) : Prop where
  nonneg : ∀ p' p : Ω × Ω, 0 ≤ C p' p
  marginal_fst : ∀ x' x y : Ω, ∑ y' : Ω, C (x', y') (x, y) = P x' x
  marginal_snd : ∀ y' x y : Ω, ∑ x' : Ω, C (x', y') (x, y) = P y' y
  diag_eq : ∀ x' x : Ω, C (x', x') (x, x) = P x' x
  diag_offDiag_eq_zero : ∀ x' y' x : Ω, x' ≠ y' → C (x', y') (x, x) = 0
  symm : ∀ x' y' x y : Ω, C (x', y') (x, y) = C (y', x') (y, x)
/-- Any Markov chain coupling $C$ of a column-stochastic matrix $P$ is column-stochastic. -/
lemma IsMarkovCoupling.isColStochastic [Fintype Ω] {P : Matrix Ω Ω ℝ}
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} (hC : IsMarkovCoupling P C) (hP : IsColStochastic P) :
    IsColStochastic C :=
  ⟨hC.nonneg, fun ⟨x, y⟩ ↦ by rw [Fintype.sum_prod_type]; simp_rw [hC.marginal_fst, hP.col_sum]⟩
/-- The identity matrix on $\Omega \times \Omega$ couples the identity matrix on $\Omega$. -/
lemma isMarkovCoupling_one [Fintype Ω] [DecidableEq Ω] :
    IsMarkovCoupling (1 : Matrix Ω Ω ℝ) (1 : Matrix (Ω × Ω) (Ω × Ω) ℝ) where
  nonneg p' p := by rw [Matrix.one_apply]; split_ifs <;> norm_num
  marginal_fst x' x y := by
    simp only [Matrix.one_apply, Prod.mk.injEq]; rcases eq_or_ne x' x with rfl | hne
    · simp
    · simp [hne]
  marginal_snd y' x y := by
    simp only [Matrix.one_apply, Prod.mk.injEq]; rcases eq_or_ne y' y with rfl | hne
    · simp
    · simp [hne]
  diag_eq x' x := by simp [Matrix.one_apply]
  diag_offDiag_eq_zero x' y' x hne := by
    rw [Matrix.one_apply]; split_ifs with h
    · exact absurd ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm) hne
    · rfl
  symm x' y' x y := by simp [Matrix.one_apply, and_comm]
/-- Markov chain couplings are closed under matrix multiplication. -/
lemma IsMarkovCoupling.mul [Fintype Ω] {P₁ P₂ : Matrix Ω Ω ℝ}
    {C₁ C₂ : Matrix (Ω × Ω) (Ω × Ω) ℝ} (h₁ : IsMarkovCoupling P₁ C₁)
    (h₂ : IsMarkovCoupling P₂ C₂) : IsMarkovCoupling (P₁ * P₂) (C₁ * C₂) where
  nonneg p' p := by
    rw [Matrix.mul_apply]; exact sum_nonneg fun q _ ↦ mul_nonneg (h₁.nonneg p' q) (h₂.nonneg q p)
  marginal_fst x' x y := by
    simp_rw [Matrix.mul_apply]; rw [sum_comm]; simp_rw [← sum_mul, h₁.marginal_fst]
    rw [Fintype.sum_prod_type]; simp_rw [← mul_sum, h₂.marginal_fst]
  marginal_snd y' x y := by
    simp_rw [Matrix.mul_apply]; rw [sum_comm]; simp_rw [← sum_mul, h₁.marginal_snd]
    rw [Fintype.sum_prod_type_right]; simp_rw [← mul_sum, h₂.marginal_snd]
  diag_eq x' x := by
    classical rw [Matrix.mul_apply, Fintype.sum_prod_type]
    calc
      ∑ u, ∑ v, C₁ (x', x') (u, v) * C₂ (u, v) (x, x)
          = ∑ u, C₁ (x', x') (u, u) * C₂ (u, u) (x, x) := by
            refine sum_congr rfl fun u _ ↦ sum_eq_single u (fun v _ hvu ↦ ?_)
              (fun hu ↦ absurd (mem_univ u) hu)
            rw [h₂.diag_offDiag_eq_zero u v x hvu.symm, mul_zero]
      _ = (P₁ * P₂) x' x := by simp_rw [h₁.diag_eq, h₂.diag_eq, Matrix.mul_apply]
  diag_offDiag_eq_zero x' y' x hne := by
    classical rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine sum_eq_zero fun u _ ↦ sum_eq_zero fun v _ ↦ ?_
    rcases eq_or_ne u v with rfl | huv
    · rw [h₁.diag_offDiag_eq_zero x' y' u hne, zero_mul]
    · rw [h₂.diag_offDiag_eq_zero u v x huv, mul_zero]
  symm x' y' x y := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type_right]
    exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ by rw [h₁.symm x' y' u v, h₂.symm u v x y]
/-- If $C$ couples $P$, then $C^m$ couples $P^m$ for all $m \in \mathbb{N}$. -/
lemma IsMarkovCoupling.pow [Fintype Ω] [DecidableEq Ω] {P : Matrix Ω Ω ℝ}
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} (hC : IsMarkovCoupling P C) (m : ℕ) :
    IsMarkovCoupling (P ^ m) (C ^ m) := by
  induction m with
  | zero => simpa only [pow_zero] using isMarkovCoupling_one
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul hC

/-! ### 4. Coalescence tail probabilities, exponential contraction, and mixing time bounds -/

/-- Coalescence tail probability $\Pr_{x, y}(\tau_{\mathrm{coal}} > m)$. -/
def coalescenceTail [Fintype Ω] [DecidableEq Ω] (C : Matrix (Ω × Ω) (Ω × Ω) ℝ) (x y : Ω)
    (m : ℕ) : ℝ := ∑ p' ∈ univ.filter (fun p' : Ω × Ω ↦ p'.1 ≠ p'.2), (C ^ m) p' (x, y)
/-- Definitional unfolding of `coalescenceTail`. -/
lemma coalescenceTail_def [Fintype Ω] [DecidableEq Ω] (C : Matrix (Ω × Ω) (Ω × Ω) ℝ) (x y : Ω)
    (m : ℕ) : coalescenceTail C x y m =
      ∑ p' ∈ univ.filter (fun p' : Ω × Ω ↦ p'.1 ≠ p'.2), (C ^ m) p' (x, y) := rfl
/-- Column sum decomposition into off-diagonal coalescence tail and diagonal sum. -/
lemma coalescenceTail_add_sum_diag [Fintype Ω] [DecidableEq Ω] (C : Matrix (Ω × Ω) (Ω × Ω) ℝ)
    (x y : Ω) (m : ℕ) :
    coalescenceTail C x y m + ∑ x', (C ^ m) (x', x') (x, y) = ∑ p', (C ^ m) p' (x, y) := by
  have hsplit := sum_filter_add_sum_filter_not (s := (univ : Finset (Ω × Ω)))
    (p := fun p' : Ω × Ω ↦ p'.1 ≠ p'.2) (f := fun p' ↦ (C ^ m) p' (x, y))
  have hdiag : ∑ p' ∈ univ.filter (fun p' : Ω × Ω ↦ ¬ p'.1 ≠ p'.2), (C ^ m) p' (x, y) =
      ∑ x' : Ω, (C ^ m) (x', x') (x, y) := by
    simp only [not_ne_iff, sum_filter, Fintype.sum_prod_type]; exact sum_congr rfl fun _ _ ↦ by simp
  rw [coalescenceTail, ← hdiag, hsplit]
/-- Identity $\Pr_{x,y}(\tau_{\mathrm{coal}} > m) = 1 - \sum_{x'} [C^m]_{(x', x'), (x, y)}$. -/
lemma coalescenceTail_eq_one_sub_sum_diag [Fintype Ω] [DecidableEq Ω] {P : Matrix Ω Ω ℝ}
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} (hC : IsMarkovCoupling P C) (hP : IsColStochastic P)
    (x y : Ω) (m : ℕ) : coalescenceTail C x y m = 1 - ∑ x' : Ω, (C ^ m) (x', x') (x, y) := by
  have h := coalescenceTail_add_sum_diag C x y m
  rw [((hC.pow m).isColStochastic (hP.pow m)).col_sum (x, y)] at h; linarith
/-- Starting on the diagonal $(x, x)$, the coalescence tail probability is zero. -/
lemma coalescenceTail_self_eq_zero [Fintype Ω] [DecidableEq Ω] {P : Matrix Ω Ω ℝ}
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} (hC : IsMarkovCoupling P C) (x : Ω) (m : ℕ) :
    coalescenceTail C x x m = 0 := by
  rw [coalescenceTail]
  exact sum_eq_zero fun ⟨x', y'⟩ hp' ↦ (hC.pow m).diag_offDiag_eq_zero x' y' x (mem_filter.mp hp').2
/-- At step $m = 0$, the coalescence tail probability is $1$ if $x \ne y$ and $0$ if $x = y$. -/
@[simp, grind =]
lemma coalescenceTail_zero [Fintype Ω] [DecidableEq Ω] (C : Matrix (Ω × Ω) (Ω × Ω) ℝ)
    (x y : Ω) : coalescenceTail C x y 0 = if x ≠ y then 1 else 0 := by
  rw [coalescenceTail, pow_zero]; simp only [Matrix.one_apply]
  rw [sum_ite_eq' (univ.filter (fun p' : Ω × Ω ↦ p'.1 ≠ p'.2)) (x, y)]; simp [mem_filter]
/-- The coalescence tail probability is nonnegative for every Markov chain coupling $C$. -/
lemma coalescenceTail_nonneg [Fintype Ω] [DecidableEq Ω] {P : Matrix Ω Ω ℝ}
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} (hC : IsMarkovCoupling P C) (x y : Ω) (m : ℕ) :
    0 ≤ coalescenceTail C x y m := sum_nonneg fun p' _ ↦ (hC.pow m).nonneg p' (x, y)
/-- The coalescence tail probability is at most $1$ for any coupling $C$ of $P$. -/
lemma coalescenceTail_le_one [Fintype Ω] [DecidableEq Ω] {P : Matrix Ω Ω ℝ}
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} (hC : IsMarkovCoupling P C) (hP : IsColStochastic P)
    (x y : Ω) (m : ℕ) : coalescenceTail C x y m ≤ 1 := by
  rw [coalescenceTail_eq_one_sub_sum_diag hC hP x y m]
  linarith [sum_nonneg fun x' (_ : x' ∈ univ) ↦ (hC.pow m).nonneg (x', x') (x, y)]
/-- The coalescence tail probability is symmetric in the initial pair $(x, y)$. -/
lemma coalescenceTail_symm [Fintype Ω] [DecidableEq Ω] {P : Matrix Ω Ω ℝ}
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} (hC : IsMarkovCoupling P C) (x y : Ω) (m : ℕ) :
    coalescenceTail C x y m = coalescenceTail C y x m := by
  rw [coalescenceTail, coalescenceTail]
  refine sum_equiv (Equiv.prodComm Ω Ω) (fun p' ↦ by simp [mem_filter, ne_comm])
    (fun ⟨x', y'⟩ _ ↦ (hC.pow m).symm x' y' x y)
/-- Chapman–Kolmogorov decomposition of `coalescenceTail` across $k + m$ steps. -/
lemma coalescenceTail_add_eq [Fintype Ω] [DecidableEq Ω] {P : Matrix Ω Ω ℝ}
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} (hC : IsMarkovCoupling P C) (x y : Ω) (k m : ℕ) :
    coalescenceTail C x y (k + m) =
      ∑ p ∈ univ.filter (fun p : Ω × Ω ↦ p.1 ≠ p.2),
        coalescenceTail C p.1 p.2 k * (C ^ m) p (x, y) := by
  rw [coalescenceTail, pow_add]; simp_rw [Matrix.mul_apply]; rw [sum_comm]; simp_rw [← sum_mul]
  rw [← sum_filter_add_sum_filter_not (s := univ) (p := fun p : Ω × Ω ↦ p.1 ≠ p.2)]
  have hzero : ∑ p ∈ univ.filter (fun p : Ω × Ω ↦ ¬ p.1 ≠ p.2),
      coalescenceTail C p.1 p.2 k * (C ^ m) p (x, y) = 0 := by
    refine sum_eq_zero fun ⟨u, v⟩ hp ↦ ?_
    have huv : u = v := not_ne_iff.mp (mem_filter.mp hp).2
    subst huv; rw [coalescenceTail_self_eq_zero hC u k, zero_mul]
  change ∑ p' ∈ filter (fun p' : Ω × Ω ↦ p'.1 ≠ p'.2) univ,
      coalescenceTail C p'.1 p'.2 k * (C ^ m) p' (x, y) +
    ∑ p' ∈ filter (fun p' : Ω × Ω ↦ ¬ p'.1 ≠ p'.2) univ,
      coalescenceTail C p'.1 p'.2 k * (C ^ m) p' (x, y) = _
  rw [hzero, add_zero]
/-- Monotonicity of $m \mapsto \Pr_{x,y}(\tau_{\mathrm{coal}} > m)$. -/
lemma coalescenceTail_antitone [Fintype Ω] [DecidableEq Ω] {P : Matrix Ω Ω ℝ}
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} (hC : IsMarkovCoupling P C) (hP : IsColStochastic P)
    (x y : Ω) : Antitone (coalescenceTail C x y) := by
  intro m n hmn; rw [← Nat.sub_add_cancel hmn, coalescenceTail_add_eq hC x y (n - m) m]
  calc
    ∑ p ∈ univ.filter (fun p : Ω × Ω ↦ p.1 ≠ p.2),
        coalescenceTail C p.1 p.2 (n - m) * (C ^ m) p (x, y)
        ≤ ∑ p ∈ univ.filter (fun p : Ω × Ω ↦ p.1 ≠ p.2), 1 * (C ^ m) p (x, y) :=
          sum_le_sum fun p _ ↦
            mul_le_mul_of_nonneg_right (coalescenceTail_le_one hC hP p.1 p.2 (n - m))
              ((hC.pow m).nonneg p (x, y))
    _ = coalescenceTail C x y m := by simp_rw [one_mul, coalescenceTail]

/-- Worst-case coalescence tail probability $\Pr_{\max}(\tau_{\mathrm{coal}} > m)$. -/
noncomputable def maxCoalescenceTail [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (C : Matrix (Ω × Ω) (Ω × Ω) ℝ) (m : ℕ) : ℝ :=
  univ.sup' univ_nonempty (fun p : Ω × Ω ↦ coalescenceTail C p.1 p.2 m)
/-- Definitional unfolding of `maxCoalescenceTail`. -/
lemma maxCoalescenceTail_def [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (C : Matrix (Ω × Ω) (Ω × Ω) ℝ) (m : ℕ) : maxCoalescenceTail C m =
      univ.sup' univ_nonempty (fun p : Ω × Ω ↦ coalescenceTail C p.1 p.2 m) := rfl
/-- Every pair $(x, y)$ has coalescence tail probability at most `maxCoalescenceTail C m`. -/
lemma coalescenceTail_le_maxCoalescenceTail [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (C : Matrix (Ω × Ω) (Ω × Ω) ℝ) (x y : Ω) (m : ℕ) :
    coalescenceTail C x y m ≤ maxCoalescenceTail C m :=
  le_sup' (fun p : Ω × Ω ↦ coalescenceTail C p.1 p.2 m) (mem_univ (x, y))
/-- The worst-case coalescence tail probability is nonnegative for every coupling $C$. -/
lemma maxCoalescenceTail_nonneg [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {P : Matrix Ω Ω ℝ}
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} (hC : IsMarkovCoupling P C) (m : ℕ) :
    0 ≤ maxCoalescenceTail C m := by
  obtain ⟨x⟩ := ‹Nonempty Ω›
  exact (coalescenceTail_nonneg hC x x m).trans (coalescenceTail_le_maxCoalescenceTail C x x m)
/-- The worst-case coalescence tail probability is at most $1$ for any coupling $C$ of $P$. -/
lemma maxCoalescenceTail_le_one [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {P : Matrix Ω Ω ℝ}
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} (hC : IsMarkovCoupling P C) (hP : IsColStochastic P)
    (m : ℕ) : maxCoalescenceTail C m ≤ 1 :=
  sup'_le _ _ fun p _ ↦ coalescenceTail_le_one hC hP p.1 p.2 m
/-- Monotonicity of $m \mapsto \Pr_{\max}(\tau_{\mathrm{coal}} > m)$. -/
lemma maxCoalescenceTail_antitone [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {P : Matrix Ω Ω ℝ}
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} (hC : IsMarkovCoupling P C) (hP : IsColStochastic P) :
    Antitone (maxCoalescenceTail C) := by
  intro m n hmn; rw [maxCoalescenceTail, sup'_le_iff]; intro p _
  exact (coalescenceTail_antitone hC hP p.1 p.2 hmn).trans
    (coalescenceTail_le_maxCoalescenceTail C p.1 p.2 m)
/-- Submultiplicativity of `maxCoalescenceTail` under addition of step counts. -/
lemma maxCoalescenceTail_add_le [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {P : Matrix Ω Ω ℝ}
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} (hC : IsMarkovCoupling P C) (k m : ℕ) :
    maxCoalescenceTail C (k + m) ≤ maxCoalescenceTail C k * maxCoalescenceTail C m := by
  rw [maxCoalescenceTail, sup'_le_iff]; rintro ⟨x, y⟩ _; rw [coalescenceTail_add_eq hC x y k m]
  calc
    ∑ p ∈ univ.filter (fun p : Ω × Ω ↦ p.1 ≠ p.2),
        coalescenceTail C p.1 p.2 k * (C ^ m) p (x, y)
        ≤ ∑ p ∈ univ.filter (fun p : Ω × Ω ↦ p.1 ≠ p.2),
            maxCoalescenceTail C k * (C ^ m) p (x, y) :=
          sum_le_sum fun p _ ↦
            mul_le_mul_of_nonneg_right (coalescenceTail_le_maxCoalescenceTail C p.1 p.2 k)
              ((hC.pow m).nonneg p (x, y))
    _ = maxCoalescenceTail C k * coalescenceTail C x y m := by rw [← mul_sum, coalescenceTail]
    _ ≤ maxCoalescenceTail C k * maxCoalescenceTail C m :=
          mul_le_mul_of_nonneg_left (coalescenceTail_le_maxCoalescenceTail C x y m)
            (maxCoalescenceTail_nonneg hC k)
/-- Exponential contraction of `maxCoalescenceTail` across $\ell$ blocks of length $m$. -/
theorem maxCoalescenceTail_mul_le [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {P : Matrix Ω Ω ℝ}
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} (hC : IsMarkovCoupling P C) (ℓ m : ℕ) :
    maxCoalescenceTail C (ℓ * m) ≤ (maxCoalescenceTail C m) ^ ℓ := by
  induction ℓ with
  | zero =>
    rw [zero_mul, pow_zero, maxCoalescenceTail, sup'_le_iff]; rintro ⟨x, y⟩ _
    rw [coalescenceTail_zero]; split_ifs <;> norm_num
  | succ k ih =>
    rw [Nat.succ_mul, add_comm, pow_succ']
    exact (maxCoalescenceTail_add_le hC m (k * m)).trans
      (mul_le_mul_of_nonneg_left ih (maxCoalescenceTail_nonneg hC m))

/-- Non-strict worst-case coalescence tail probability $\Pr_{\max}(\tau_{\mathrm{coal}} \ge m)$. -/
noncomputable def coalescenceTailGe [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (C : Matrix (Ω × Ω) (Ω × Ω) ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 1 else maxCoalescenceTail C (m - 1)
/-- Exponential contraction of `coalescenceTailGe` across $\ell$ blocks of length $m$. -/
theorem coalescenceTailGe_mul_le [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {P : Matrix Ω Ω ℝ}
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} (hC : IsMarkovCoupling P C) (hP : IsColStochastic P)
    (ℓ m : ℕ) : coalescenceTailGe C (ℓ * m) ≤ (coalescenceTailGe C m) ^ ℓ := by
  rcases ℓ with _ | k
  · simp [coalescenceTailGe]
  · rcases m with _ | n
    · simp [coalescenceTailGe]
    · have hkn : (k + 1) * (n + 1) ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero k) (Nat.succ_ne_zero n)
      have hn : n + 1 ≠ 0 := Nat.succ_ne_zero n
      simp only [coalescenceTailGe, hkn, hn, ↓reduceIte, Nat.add_sub_cancel]
      have hle : (k + 1) * n ≤ (k + 1) * (n + 1) - 1 := by rw [Nat.mul_succ]; omega
      exact (maxCoalescenceTail_antitone hC hP hle).trans (maxCoalescenceTail_mul_le hC (k + 1) n)

/-- Pointwise coupling bound on the $m$-step column total variation distance. -/
lemma half_sum_abs_sub_le_coalescenceTail [Fintype Ω] [DecidableEq Ω] {P : Matrix Ω Ω ℝ}
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} (hC : IsMarkovCoupling P C) (x y : Ω) (m : ℕ) :
    (1 / 2 : ℝ) * ∑ x', |(P ^ m) x' x - (P ^ m) x' y| ≤ coalescenceTail C x y m := by
  have hCm : IsMarkovCoupling (P ^ m) (C ^ m) := hC.pow m
  have hsum : ∑ x', |(P ^ m) x' x - (P ^ m) x' y| ≤ 2 * coalescenceTail C x y m := by
    calc
      ∑ x', |(P ^ m) x' x - (P ^ m) x' y|
          = ∑ x', |(∑ y', (C ^ m) (x', y') (x, y)) - ∑ y', (C ^ m) (y', x') (x, y)| :=
            sum_congr rfl fun x' _ ↦ by rw [hCm.marginal_fst x' x y, hCm.marginal_snd x' x y]
      _ = ∑ x', |∑ y', ((C ^ m) (x', y') (x, y) - (C ^ m) (y', x') (x, y))| :=
            sum_congr rfl fun x' _ ↦ by rw [← sum_sub_distrib]
      _ ≤ ∑ x', ∑ y', |(C ^ m) (x', y') (x, y) - (C ^ m) (y', x') (x, y)| :=
            sum_le_sum fun x' _ ↦ abs_sum_le_sum_abs _ _
      _ ≤ ∑ x', ∑ y',
            if x' ≠ y' then (C ^ m) (x', y') (x, y) + (C ^ m) (y', x') (x, y) else 0 := by
            refine sum_le_sum fun x' _ ↦ sum_le_sum fun y' _ ↦ ?_; split_ifs with hne
            · exact (abs_sub _ _).trans_eq (by
                rw [abs_of_nonneg (hCm.nonneg (x', y') (x, y)),
                  abs_of_nonneg (hCm.nonneg (y', x') (x, y))])
            · push Not at hne; subst hne; simp
      _ = 2 * coalescenceTail C x y m := by
            simp_rw [ite_add_zero, sum_add_distrib]
            have h1 : ∑ x', ∑ y', (if x' ≠ y' then (C ^ m) (x', y') (x, y) else 0) =
                coalescenceTail C x y m := by
              rw [coalescenceTail, sum_filter, Fintype.sum_prod_type]
            have h2 : ∑ x', ∑ y', (if x' ≠ y' then (C ^ m) (y', x') (x, y) else 0) =
                coalescenceTail C x y m := by rw [sum_comm]; simp_rw [ne_comm (a := _)]; exact h1
            rw [h1, h2, two_mul]
  linarith
/-- Pairwise total variation bound $\bar{d}(m) \le \Pr_{\max}(\tau_{\mathrm{coal}} > m)$. -/
lemma colBarDist_le_maxCoalescenceTail [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {P : Matrix Ω Ω ℝ}
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} (hC : IsMarkovCoupling P C) (m : ℕ) :
    colBarDist P m ≤ maxCoalescenceTail C m := by
  rw [colBarDist, sup'_le_iff]; rintro ⟨x, y⟩ _
  exact (half_sum_abs_sub_le_coalescenceTail hC x y m).trans
    (coalescenceTail_le_maxCoalescenceTail C x y m)
/-- Total variation coupling bound $d(m) \le \Pr_{\max}(\tau_{\mathrm{coal}} > m)$. -/
theorem colTvDist_le_maxCoalescenceTail [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} {π : Ω → ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ}
    (hC : IsMarkovCoupling P C) (hπ : IsColStationary P π) (hπ_prob : IsProbDist π) (m : ℕ) :
    colTvDist P π m ≤ maxCoalescenceTail C m :=
  (colTvDist_le_colBarDist hπ hπ_prob m).trans (colBarDist_le_maxCoalescenceTail hC m)

/-- The coupling time $t_{\mathrm{couple}}$ of a Markov chain coupling $C$. -/
noncomputable def couplingTime [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (C : Matrix (Ω × Ω) (Ω × Ω) ℝ) : ℕ := sInf {m : ℕ | maxCoalescenceTail C m ≤ (1 / 4 : ℝ)}
/-- If $\Pr_{\max}(\tau_{\mathrm{coal}} > m) \le 1/4$, then $t_{\mathrm{couple}} \le m$. -/
lemma couplingTime_le [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {C : Matrix (Ω × Ω) (Ω × Ω) ℝ}
    {m : ℕ} (hm : maxCoalescenceTail C m ≤ (1 / 4 : ℝ)) : couplingTime C ≤ m := Nat.sInf_le hm
/-- Coalescence tail bound at $t_{\mathrm{couple}}$ when $1/4$ is achievable. -/
lemma maxCoalescenceTail_couplingTime_le [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} (h : ∃ m, maxCoalescenceTail C m ≤ (1 / 4 : ℝ)) :
    maxCoalescenceTail C (couplingTime C) ≤ (1 / 4 : ℝ) :=
  Nat.sInf_mem (s := {m : ℕ | maxCoalescenceTail C m ≤ (1 / 4 : ℝ)}) h
/-- Mixing time is bounded by coupling time: $t_{\mathrm{mix}} \le t_{\mathrm{couple}}$. -/
theorem colMixingTime_le_couplingTime [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} {π : Ω → ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ}
    (hC : IsMarkovCoupling P C) (hπ : IsColStationary P π) (hπ_prob : IsProbDist π)
    (h_coal : ∃ m, maxCoalescenceTail C m ≤ (1 / 4 : ℝ)) :
    colMixingTime P π ≤ couplingTime C :=
  colMixingTime_le ((colTvDist_le_maxCoalescenceTail hC hπ hπ_prob (couplingTime C)).trans
    (maxCoalescenceTail_couplingTime_le h_coal))

/-- Expected coalescence time $\mathbb{E}_{x, y}(\tau_{\mathrm{coal}})$. -/
noncomputable def expectedCoalescenceTime [Fintype Ω] [DecidableEq Ω]
    (C : Matrix (Ω × Ω) (Ω × Ω) ℝ) (x y : Ω) : ℝ := ∑' m : ℕ, coalescenceTail C x y m
/-- The expected coalescence time is nonnegative for every Markov chain coupling $C$. -/
lemma expectedCoalescenceTime_nonneg [Fintype Ω] [DecidableEq Ω] {P : Matrix Ω Ω ℝ}
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} (hC : IsMarkovCoupling P C) (x y : Ω) :
    0 ≤ expectedCoalescenceTime C x y := tsum_nonneg fun m ↦ coalescenceTail_nonneg hC x y m
/-- Worst-case expected coalescence time $\max_{x, y} \mathbb{E}_{x, y}(\tau_{\mathrm{coal}})$. -/
noncomputable def maxExpectedCoalescenceTime [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (C : Matrix (Ω × Ω) (Ω × Ω) ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun p : Ω × Ω ↦ expectedCoalescenceTime C p.1 p.2)
/-- Every pair $(x, y)$ has expected coalescence time at most `maxExpectedCoalescenceTime C`. -/
lemma expectedCoalescenceTime_le_maxExpectedCoalescenceTime [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] (C : Matrix (Ω × Ω) (Ω × Ω) ℝ) (x y : Ω) :
    expectedCoalescenceTime C x y ≤ maxExpectedCoalescenceTime C :=
  le_sup' (fun p : Ω × Ω ↦ expectedCoalescenceTime C p.1 p.2) (mem_univ (x, y))
/-- The worst-case expected coalescence time is nonnegative for every coupling $C$. -/
lemma maxExpectedCoalescenceTime_nonneg [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {P : Matrix Ω Ω ℝ}
    {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} (hC : IsMarkovCoupling P C) :
    0 ≤ maxExpectedCoalescenceTime C := by
  obtain ⟨x⟩ := ‹Nonempty Ω›
  exact (expectedCoalescenceTime_nonneg hC x x).trans
    (expectedCoalescenceTime_le_maxExpectedCoalescenceTime C x x)
/-- Tail Markov inequality for the expected coalescence time `expectedCoalescenceTime`. -/
lemma mul_coalescenceTail_le_expectedCoalescenceTime [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} (hC : IsMarkovCoupling P C)
    (hP : IsColStochastic P) (x y : Ω) (h_sum : Summable (coalescenceTail C x y)) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * coalescenceTail C x y m ≤ expectedCoalescenceTime C x y := by
  calc
    ((m + 1 : ℕ) : ℝ) * coalescenceTail C x y m
        = ∑ _k ∈ range (m + 1), coalescenceTail C x y m := by simp [nsmul_eq_mul]
    _ ≤ ∑ k ∈ range (m + 1), coalescenceTail C x y k :=
          sum_le_sum fun k hk ↦ coalescenceTail_antitone hC hP x y (by grind)
    _ ≤ expectedCoalescenceTime C x y :=
          h_sum.sum_le_tsum (range (m + 1)) fun k _ ↦ coalescenceTail_nonneg hC x y k
/-- Worst-case tail Markov inequality for `maxCoalescenceTail`. -/
lemma mul_maxCoalescenceTail_le_maxExpectedCoalescenceTime [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] {P : Matrix Ω Ω ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ}
    (hC : IsMarkovCoupling P C) (hP : IsColStochastic P)
    (h_sum : ∀ x y, Summable (coalescenceTail C x y)) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * maxCoalescenceTail C m ≤ maxExpectedCoalescenceTime C := by
  have hmpos : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [← le_div_iff₀' hmpos, maxCoalescenceTail, sup'_le_iff]; rintro ⟨x, y⟩ _
  rw [le_div_iff₀' hmpos]
  exact (mul_coalescenceTail_le_expectedCoalescenceTime hC hP x y (h_sum x y) m).trans
    (expectedCoalescenceTime_le_maxExpectedCoalescenceTime C x y)
/-- Coalescence tail bound at $m = \lfloor 4 \max \mathbb{E}(\tau_{\mathrm{coal}}) \rfloor$. -/
lemma maxCoalescenceTail_floor_four_mul_le_quarter [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} (hC : IsMarkovCoupling P C)
    (hP : IsColStochastic P) (h_sum : ∀ x y, Summable (coalescenceTail C x y)) :
    maxCoalescenceTail C (Nat.floor (4 * maxExpectedCoalescenceTime C)) ≤ (1 / 4 : ℝ) := by
  set E : ℝ := maxExpectedCoalescenceTime C; set m : ℕ := Nat.floor (4 * E)
  have hm_lt : 4 * E < ((m + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one (4 * E)
  have hmul := mul_maxCoalescenceTail_le_maxExpectedCoalescenceTime hC hP h_sum m
  have hmpos : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
  nlinarith
/-- Coupling time bound $t_{\mathrm{couple}} \le 4 \max \mathbb{E}(\tau_{\mathrm{coal}})$. -/
theorem couplingTime_le_four_mul_maxExpectedCoalescenceTime [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] {P : Matrix Ω Ω ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ}
    (hC : IsMarkovCoupling P C) (hP : IsColStochastic P)
    (h_sum : ∀ x y, Summable (coalescenceTail C x y)) :
    (couplingTime C : ℝ) ≤ 4 * maxExpectedCoalescenceTime C :=
  (Nat.cast_le.mpr (couplingTime_le
    (maxCoalescenceTail_floor_four_mul_le_quarter hC hP h_sum))).trans
    (Nat.floor_le (mul_nonneg (by norm_num) (maxExpectedCoalescenceTime_nonneg hC)))
/-- Mixing time bound $t_{\mathrm{mix}} \le 4 \max \mathbb{E}(\tau_{\mathrm{coal}})$. -/
theorem colMixingTime_le_four_mul_maxExpectedCoalescenceTime [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] {P : Matrix Ω Ω ℝ} {π : Ω → ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ}
    (hC : IsMarkovCoupling P C) (hP : IsColStochastic P) (hπ : IsColStationary P π)
    (hπ_prob : IsProbDist π) (h_sum : ∀ x y, Summable (coalescenceTail C x y)) :
    (colMixingTime P π : ℝ) ≤ 4 * maxExpectedCoalescenceTime C :=
  (Nat.cast_le.mpr (colMixingTime_le_couplingTime hC hπ hπ_prob
    ⟨_, maxCoalescenceTail_floor_four_mul_le_quarter hC hP h_sum⟩)).trans
    (couplingTime_le_four_mul_maxExpectedCoalescenceTime hC hP h_sum)

/-- Extended-nonnegative-real expected coalescence time
$\mathbb{E}_{x, y}(\tau_{\mathrm{coal}}) \in [0, \infty]$. -/
noncomputable def expectedCoalescenceTimeENNReal [Fintype Ω] [DecidableEq Ω]
    (C : Matrix (Ω × Ω) (Ω × Ω) ℝ) (x y : Ω) : ℝ≥0∞ :=
  ∑' m : ℕ, ENNReal.ofReal (coalescenceTail C x y m)

/-- Definitional unfolding of `expectedCoalescenceTimeENNReal`. -/
lemma expectedCoalescenceTimeENNReal_def [Fintype Ω] [DecidableEq Ω]
    (C : Matrix (Ω × Ω) (Ω × Ω) ℝ) (x y : Ω) :
    expectedCoalescenceTimeENNReal C x y =
      ∑' m : ℕ, ENNReal.ofReal (coalescenceTail C x y m) := rfl

/-- When the coalescence tail series is summable, `expectedCoalescenceTimeENNReal` equals
`ENNReal.ofReal (expectedCoalescenceTime C x y)`. -/
lemma expectedCoalescenceTimeENNReal_eq_ofReal [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} (hC : IsMarkovCoupling P C)
    (x y : Ω) (h_sum : Summable (coalescenceTail C x y)) :
    expectedCoalescenceTimeENNReal C x y = ENNReal.ofReal (expectedCoalescenceTime C x y) := by
  rw [expectedCoalescenceTimeENNReal, expectedCoalescenceTime,
    ENNReal.ofReal_tsum_of_nonneg (fun m ↦ coalescenceTail_nonneg hC x y m) h_sum]

/-- When the coalescence tail series is not summable, `expectedCoalescenceTimeENNReal` is `⊤`. -/
lemma expectedCoalescenceTimeENNReal_eq_top_of_not_summable [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ} (hC : IsMarkovCoupling P C)
    {x y : Ω} (h_nsum : ¬ Summable (coalescenceTail C x y)) :
    expectedCoalescenceTimeENNReal C x y = ⊤ := by
  let g : ℕ → ℝ≥0 := fun m ↦ ⟨coalescenceTail C x y m, coalescenceTail_nonneg hC x y m⟩
  have hg : (fun m ↦ ENNReal.ofReal (coalescenceTail C x y m)) = fun m ↦ (g m : ℝ≥0∞) := by
    ext m; exact ENNReal.ofReal_eq_coe_nnreal (coalescenceTail_nonneg hC x y m)
  rw [expectedCoalescenceTimeENNReal, hg]
  by_contra hne
  exact h_nsum ((NNReal.summable_coe).mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne))

/-- Worst-case extended-real expected coalescence time
$\max_{x, y} \mathbb{E}_{x, y}(\tau_{\mathrm{coal}}) \in [0, \infty]$. -/
noncomputable def maxExpectedCoalescenceTimeENNReal [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (C : Matrix (Ω × Ω) (Ω × Ω) ℝ) : ℝ≥0∞ :=
  univ.sup' univ_nonempty (fun p : Ω × Ω ↦ expectedCoalescenceTimeENNReal C p.1 p.2)

/-- Every pair $(x, y)$ has extended-real expected coalescence time at most
`maxExpectedCoalescenceTimeENNReal C`. -/
lemma expectedCoalescenceTimeENNReal_le_max [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (C : Matrix (Ω × Ω) (Ω × Ω) ℝ) (x y : Ω) :
    expectedCoalescenceTimeENNReal C x y ≤ maxExpectedCoalescenceTimeENNReal C :=
  le_sup' (fun p : Ω × Ω ↦ expectedCoalescenceTimeENNReal C p.1 p.2) (mem_univ (x, y))

/-- Unconditional Theorem 2(2) mixing-time bound in `[0, ∞]`:
`t_mix ≤ 4 * max_{x,y} E_{x,y}(τ_coal)` without any finite-expectation `Summable` hypothesis. -/
theorem colMixingTime_le_four_mul_maxExpectedCoalescenceTime_ennreal [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] {P : Matrix Ω Ω ℝ} {π : Ω → ℝ} {C : Matrix (Ω × Ω) (Ω × Ω) ℝ}
    (hC : IsMarkovCoupling P C) (hP : IsColStochastic P) (hπ : IsColStationary P π)
    (hπ_prob : IsProbDist π) :
    (colMixingTime P π : ℝ≥0∞) ≤ 4 * maxExpectedCoalescenceTimeENNReal C := by
  by_cases h_sum : ∀ x y : Ω, Summable (coalescenceTail C x y)
  · have h_real := colMixingTime_le_four_mul_maxExpectedCoalescenceTime hC hP hπ hπ_prob h_sum
    have h_max : ENNReal.ofReal (maxExpectedCoalescenceTime C) =
        maxExpectedCoalescenceTimeENNReal C := by
      rw [maxExpectedCoalescenceTime, maxExpectedCoalescenceTimeENNReal]
      obtain ⟨p₀, hp₀, hsup⟩ := exists_mem_eq_sup' univ_nonempty
        (fun p : Ω × Ω ↦ expectedCoalescenceTime C p.1 p.2)
      apply le_antisymm
      · rw [hsup, ← expectedCoalescenceTimeENNReal_eq_ofReal hC p₀.1 p₀.2 (h_sum p₀.1 p₀.2)]
        exact expectedCoalescenceTimeENNReal_le_max C p₀.1 p₀.2
      · rw [sup'_le_iff]
        rintro ⟨x, y⟩ _
        rw [expectedCoalescenceTimeENNReal_eq_ofReal hC x y (h_sum x y)]
        exact ENNReal.ofReal_le_ofReal (expectedCoalescenceTime_le_maxExpectedCoalescenceTime C x y)
    have h_ofReal := ENNReal.ofReal_le_ofReal h_real
    rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by norm_num),
      show ENNReal.ofReal 4 = 4 by norm_num, h_max] at h_ofReal
    exact h_ofReal
  · push Not at h_sum
    obtain ⟨x, y, h_nsum⟩ := h_sum
    have htop : maxExpectedCoalescenceTimeENNReal C = ⊤ :=
      eq_top_iff.mpr
        ((expectedCoalescenceTimeENNReal_eq_top_of_not_summable hC h_nsum).symm.le.trans
          (expectedCoalescenceTimeENNReal_le_max C x y))
    rw [htop, ENNReal.mul_top (by norm_num)]
    exact le_top

/-! ### 5. Independent and grand couplings -/

/-- Independent coupling $C_{\mathrm{ind}}$ of a transition matrix $P$. -/
def independentCoupling [DecidableEq Ω] (P : Matrix Ω Ω ℝ) : Matrix (Ω × Ω) (Ω × Ω) ℝ :=
  Matrix.of fun (x', y') (x, y) ↦ if x ≠ y then P x' x * P y' y else if x' = y' then P x' x else 0
/-- Definitional unfolding of `independentCoupling`. -/
lemma independentCoupling_def [DecidableEq Ω] (P : Matrix Ω Ω ℝ) :
    independentCoupling P = Matrix.of fun (x', y') (x, y) ↦
      if x ≠ y then P x' x * P y' y else if x' = y' then P x' x else 0 := rfl
/-- Entrywise evaluation of `independentCoupling`. -/
@[simp, grind =]
lemma independentCoupling_apply [DecidableEq Ω] (P : Matrix Ω Ω ℝ) (x' y' x y : Ω) :
    independentCoupling P (x', y') (x, y) =
      if x ≠ y then P x' x * P y' y else if x' = y' then P x' x else 0 := rfl
/-- For every column-stochastic matrix $P$, `independentCoupling P` is a Markov chain coupling. -/
theorem isMarkovCoupling_independentCoupling [Fintype Ω] [DecidableEq Ω] {P : Matrix Ω Ω ℝ}
    (hP : IsColStochastic P) : IsMarkovCoupling P (independentCoupling P) where
  nonneg := fun ⟨x', y'⟩ ⟨x, y⟩ ↦ by
    rw [independentCoupling_apply]; split_ifs
    · exact mul_nonneg (hP.nonneg x' x) (hP.nonneg y' y)
    · exact hP.nonneg x' x
    · exact le_rfl
  marginal_fst x' x y := by
    simp only [independentCoupling_apply]; rcases ne_or_eq x y with hxy | rfl
    · simp only [hxy, ne_eq, not_false_eq_true, ↓reduceIte, ← mul_sum, hP.col_sum y, mul_one]
    · simp
  marginal_snd y' x y := by
    simp only [independentCoupling_apply]; rcases ne_or_eq x y with hxy | rfl
    · simp only [hxy, ne_eq, not_false_eq_true, ↓reduceIte, ← sum_mul, hP.col_sum x, one_mul]
    · simp
  diag_eq x' x := by simp
  diag_offDiag_eq_zero x' y' x hne := by simp [hne]
  symm x' y' x y := by
    simp only [independentCoupling_apply]; split_ifs <;> grind

/-- A random mapping representation $(f, \mathrm{prob})$ of $P$. -/
def IsRandomMappingRep {R : Type*} [Fintype R] [DecidableEq Ω] (P : Matrix Ω Ω ℝ)
    (f : Ω → R → Ω) (prob : R → ℝ) : Prop :=
  IsProbDist prob ∧ ∀ x' x : Ω, ∑ r ∈ univ.filter (fun r ↦ f x r = x'), prob r = P x' x
/-- Definitional unfolding of `IsRandomMappingRep`. -/
lemma isRandomMappingRep_def {R : Type*} [Fintype R] [DecidableEq Ω] (P : Matrix Ω Ω ℝ)
    (f : Ω → R → Ω) (prob : R → ℝ) : IsRandomMappingRep P f prob =
      (IsProbDist prob ∧ ∀ x' x : Ω, ∑ r ∈ univ.filter (fun r ↦ f x r = x'), prob r = P x' x) := rfl
/-- Characterization of `IsRandomMappingRep`. -/
@[simp, grind =]
lemma isRandomMappingRep_iff {R : Type*} [Fintype R] [DecidableEq Ω] {P : Matrix Ω Ω ℝ}
    {f : Ω → R → Ω} {prob : R → ℝ} : IsRandomMappingRep P f prob ↔
      IsProbDist prob ∧ ∀ x' x : Ω, ∑ r ∈ univ.filter (fun r ↦ f x r = x'), prob r = P x' x :=
  Iff.rfl
/-- Single-entry matrix expansion of a transition matrix with a random mapping representation. -/
theorem IsRandomMappingRep.eq_sum_single [Fintype Ω] {R : Type*} [Fintype R] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {f : Ω → R → Ω} {prob : R → ℝ} (hf : IsRandomMappingRep P f prob) :
    P = ∑ r : R, ∑ x : Ω, prob r • Matrix.single (f x r) x (1 : ℝ) := by
  ext x' x; rw [← hf.2 x' x, sum_filter]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_eq_single x (fun z _ hzx ↦ by simp [hzx]) (fun hx ↦ absurd (mem_univ x) hx)]
  simp [eq_comm]
/-- Any matrix admitting a random mapping representation is column-stochastic. -/
lemma IsRandomMappingRep.isColStochastic [Fintype Ω] {R : Type*} [Fintype R] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {f : Ω → R → Ω} {prob : R → ℝ}
    (hf : IsRandomMappingRep P f prob) : IsColStochastic P := by
  refine ⟨fun x' x ↦ ?_, fun x ↦ ?_⟩
  · rw [← hf.2 x' x]; exact sum_nonneg fun r _ ↦ hf.1.nonneg r
  · simp_rw [← hf.2 _ x, sum_filter]; rw [sum_comm]; simp [hf.1.sum_eq_one]
/-- Alias for `IsRandomMappingRep.isColStochastic`. -/
lemma isColStochastic_of_isRandomMappingRep [Fintype Ω] {R : Type*} [Fintype R] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {f : Ω → R → Ω} {prob : R → ℝ}
    (hf : IsRandomMappingRep P f prob) : IsColStochastic P := hf.isColStochastic

/-- Grand coupling transition matrix $C_{\mathrm{grand}}$ associated to $(f, \mathrm{prob})$. -/
def grandCoupling {R : Type*} [Fintype R] [DecidableEq Ω] (f : Ω → R → Ω) (prob : R → ℝ) :
    Matrix (Ω × Ω) (Ω × Ω) ℝ :=
  Matrix.of fun (x', y') (x, y) ↦ ∑ r ∈ univ.filter (fun r ↦ f x r = x' ∧ f y r = y'), prob r
/-- Definitional unfolding of `grandCoupling`. -/
lemma grandCoupling_def {R : Type*} [Fintype R] [DecidableEq Ω] (f : Ω → R → Ω) (prob : R → ℝ) :
    grandCoupling f prob = Matrix.of fun (x', y') (x, y) ↦
      ∑ r ∈ univ.filter (fun r ↦ f x r = x' ∧ f y r = y'), prob r := rfl
/-- Entrywise evaluation of `grandCoupling`. -/
@[simp, grind =]
lemma grandCoupling_apply {R : Type*} [Fintype R] [DecidableEq Ω] (f : Ω → R → Ω) (prob : R → ℝ)
    (x' y' x y : Ω) : grandCoupling f prob (x', y') (x, y) =
      ∑ r ∈ univ.filter (fun r ↦ f x r = x' ∧ f y r = y'), prob r := rfl
/-- Single-entry matrix expansion of `grandCoupling`. -/
theorem grandCoupling_eq_sum_single [Fintype Ω] {R : Type*} [Fintype R] [DecidableEq Ω]
    (f : Ω → R → Ω) (prob : R → ℝ) : grandCoupling f prob =
      ∑ r : R, ∑ p : Ω × Ω, prob r • Matrix.single (f p.1 r, f p.2 r) p (1 : ℝ) := by
  ext ⟨x', y'⟩ ⟨x, y⟩; rw [grandCoupling_apply, sum_filter]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_eq_single (x, y) (fun q _ hq ↦ by simp [hq]) (fun hxy ↦ absurd (mem_univ (x, y)) hxy)]
  simp [Prod.ext_iff, eq_comm]
/-- For any random mapping representation of $P$, `grandCoupling f prob` couples $P$. -/
theorem isMarkovCoupling_grandCoupling [Fintype Ω] {R : Type*} [Fintype R] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {f : Ω → R → Ω} {prob : R → ℝ}
    (hf : IsRandomMappingRep P f prob) : IsMarkovCoupling P (grandCoupling f prob) where
  nonneg := fun ⟨x', y'⟩ ⟨x, y⟩ ↦ sum_nonneg fun r _ ↦ hf.1.nonneg r
  marginal_fst x' x y := by
    simp_rw [grandCoupling_apply, sum_filter, ite_and]; rw [sum_comm]
    calc
      ∑ r : R, ∑ y' : Ω, (if f x r = x' then if f y r = y' then prob r else 0 else 0)
          = ∑ r : R, if f x r = x' then prob r else 0 :=
            sum_congr rfl fun r _ ↦ by split_ifs <;> simp
      _ = P x' x := by rw [← sum_filter, hf.2]
  marginal_snd y' x y := by
    simp_rw [grandCoupling_apply, sum_filter, ite_and]; rw [sum_comm]
    calc
      ∑ r : R, ∑ x' : Ω, (if f x r = x' then if f y r = y' then prob r else 0 else 0)
          = ∑ r : R, if f y r = y' then prob r else 0 := by
            refine sum_congr rfl fun r _ ↦ ?_
            rw [sum_ite_eq univ (f x r) (fun _ ↦ if f y r = y' then prob r else 0)]; simp
      _ = P y' y := by rw [← sum_filter, hf.2]
  diag_eq x' x := by
    rw [grandCoupling_apply, ← hf.2 x' x]; refine sum_congr ?_ fun _ _ ↦ rfl; ext r; simp
  diag_offDiag_eq_zero x' y' x hne := by
    rw [grandCoupling_apply]; refine sum_eq_zero fun r hr ↦ ?_
    rcases (mem_filter.mp hr).2 with ⟨h1, h2⟩; exact absurd (h1.symm.trans h2) hne
  symm x' y' x y := by
    rw [grandCoupling_apply, grandCoupling_apply]; refine sum_congr ?_ fun _ _ ↦ rfl
    ext r; simp [and_comm]

/-! ### 6. Stationary reset Markov chain and non-vacuity witnesses -/

/-- Rank-one column-stochastic reset transition matrix $P_{x', x} = \pi_{x'}$. -/
def resetMatrix (π : Ω → ℝ) : Matrix Ω Ω ℝ := Matrix.of fun x' _ ↦ π x'
/-- Entrywise evaluation of `resetMatrix`. -/
@[simp, grind =]
lemma resetMatrix_apply (π : Ω → ℝ) (x' x : Ω) : resetMatrix π x' x = π x' := rfl
/-- For any probability distribution $\pi$, `resetMatrix π` is column-stochastic. -/
lemma isColStochastic_resetMatrix [Fintype Ω] {π : Ω → ℝ} (hπ : IsProbDist π) :
    IsColStochastic (resetMatrix π) := ⟨fun x' _ ↦ hπ.nonneg x', fun _ ↦ hπ.sum_eq_one⟩
/-- For any probability distribution $\pi$, $\pi$ is stationary for `resetMatrix π`. -/
lemma isColStationary_resetMatrix [Fintype Ω] {π : Ω → ℝ} (hπ : IsProbDist π) :
    IsColStationary (resetMatrix π) π := by
  ext x'; simp [mulVec, dotProduct, ← mul_sum, hπ.sum_eq_one]
/-- Projection $f(x, r) = r$ with distribution $\pi$ represents `resetMatrix π`. -/
lemma isRandomMappingRep_resetMatrix [Fintype Ω] [DecidableEq Ω] {π : Ω → ℝ}
    (hπ : IsProbDist π) : IsRandomMappingRep (resetMatrix π) (fun _ r ↦ r) π := by
  refine ⟨hπ, fun x' x ↦ ?_⟩; rw [sum_filter, sum_ite_eq' univ x']; simp
/-- The grand coupling of `resetMatrix π` coalesces in one step. -/
lemma coalescenceTail_grandCoupling_resetMatrix_succ [Fintype Ω] [DecidableEq Ω] {π : Ω → ℝ}
    (hπ : IsProbDist π) (x y : Ω) (m : ℕ) :
    coalescenceTail (grandCoupling (fun _ : Ω ↦ id) π) x y (m + 1) = 0 := by
  have hC : IsMarkovCoupling (resetMatrix π) (grandCoupling (fun _ : Ω ↦ id) π) :=
    isMarkovCoupling_grandCoupling (isRandomMappingRep_resetMatrix hπ)
  have h1 : coalescenceTail (grandCoupling (fun _ : Ω ↦ id) π) x y 1 = 0 := by
    rw [coalescenceTail, pow_one]; refine sum_eq_zero fun ⟨x', y'⟩ hp' ↦ sum_eq_zero fun r hr ↦ ?_
    rcases (mem_filter.mp hr).2 with ⟨rfl, rfl⟩; exact absurd rfl (mem_filter.mp hp').2
  have hle := coalescenceTail_antitone hC (isColStochastic_resetMatrix hπ) x y (Nat.le_add_left 1 m)
  rw [h1] at hle; exact le_antisymm hle (coalescenceTail_nonneg hC x y (m + 1))
/-- The coalescence tail series of the grand coupling of `resetMatrix π` is summable. -/
lemma summable_coalescenceTail_grandCoupling_resetMatrix [Fintype Ω] [DecidableEq Ω] {π : Ω → ℝ}
    (hπ : IsProbDist π) (x y : Ω) :
    Summable (coalescenceTail (grandCoupling (fun _ : Ω ↦ id) π) x y) := by
  refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
  rcases m with _ | k
  · exact absurd (mem_singleton_self 0) hm
  · exact coalescenceTail_grandCoupling_resetMatrix_succ hπ x y k
/-- The uniform distribution $\pi(x) = 1/2$ on $\mathrm{Fin}\,2$ is strictly positive. -/
lemma isPositiveProbDist_uniformFinTwo : IsPositiveProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
  ⟨⟨fun _ ↦ by norm_num, by simp⟩, fun _ ↦ by norm_num⟩

end Papers.arxiv_2504_02651
