module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rinaldo B. Schinazi, "An elementary proof of
existence and uniqueness of stationary distributions for irreducible Markov chains",
arXiv:2506.13662 (v1), https://arxiv.org/abs/2506.13662. Original paper copyright (c) 2025
Rinaldo B. Schinazi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Probability.MarkovChain.GroupActionMixing
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Mathlib.Analysis.Normed.Field.ProperSpace

/-!
# Cesàro Existence and Strict Positivity of Stationary Distributions (`arXiv:2506.13662v1`)

This module formalizes Section 3, Step 3 and Step 4 of Rinaldo B. Schinazi, *An elementary proof of
existence and uniqueness of stationary distributions for irreducible Markov chains*
(`arXiv:2506.13662v1`, `main_13.tex`).

Starting from the canonical uniform row distribution `ProbabilityTheory.uniformDist` on a nonempty
finite state space $\iota$, we study the Cesàro averages
$$v_k = \frac{1}{k} \sum_{j=0}^{k-1} u P^j$$
for a row-stochastic matrix $P$, prove their probability-distribution and sup-norm bounds together
with the telescoping shift estimate $\|v_k P - v_k\| \le 2 / k$, extract a convergent subsequence by
the Bolzano–Weierstrass theorem on the closed unit ball of $\iota \to \mathbb{R}$ whose limit $\pi$
is a stationary probability distribution ($\pi P = \pi$), and prove in Step 4 that irreducibility of
$P$ forces every coordinate of any stationary probability distribution $\pi$ to be strictly
positive.

## Main declarations

- **Cesàro row-vector sequence and power stochasticity**: `Papers.«arxiv-2506.13662».cesaroRowDist`,
  `Papers.«arxiv-2506.13662».cesaroRowDist_def`, `Papers.«arxiv-2506.13662».cesaroRowDist_apply`,
  `Papers.«arxiv-2506.13662».nonneg_pow_and_sum_row_pow_eq_one`,
  `Papers.«arxiv-2506.13662».isProbDist_uniformDist_vecMul_pow`,
  `Papers.«arxiv-2506.13662».uniformDist_vecMul_pow_pos_of_isIrreducible`,
  `Papers.«arxiv-2506.13662».cesaroRowDist_nonneg`,
  `Papers.«arxiv-2506.13662».sum_cesaroRowDist_eq_one`,
  `Papers.«arxiv-2506.13662».isProbDist_cesaroRowDist`,
  `Papers.«arxiv-2506.13662».cesaroRowDist_pos_of_isIrreducible`.
- **Sup-norm identification and telescoping shift bounds**:
  `Papers.«arxiv-2506.13662».pi_norm_eq_sup'_abs`,
  `Papers.«arxiv-2506.13662».norm_cesaroRowDist_le_one`,
  `Papers.«arxiv-2506.13662».cesaroRowDist_vecMul_sub_apply`,
  `Papers.«arxiv-2506.13662».abs_cesaroRowDist_vecMul_sub_apply_le`,
  `Papers.«arxiv-2506.13662».norm_cesaroRowDist_vecMul_sub_le`,
  `Papers.«arxiv-2506.13662».tendsto_cesaroRowDist_vecMul_sub_zero`.
- **Bolzano–Weierstrass subsequence limit and stationary existence**:
  `Papers.«arxiv-2506.13662».exists_subseq_tendsto_cesaroRowDist`,
  `Papers.«arxiv-2506.13662».exists_probDist_vecMul_eq`,
  `Papers.«arxiv-2506.13662».exists_isProbDist_isStationaryMeasure`.
- **Strict positivity of stationary distributions**:
  `Papers.«arxiv-2506.13662».vecMul_pow_eq_self_of_vecMul_eq_self`,
  `Papers.«arxiv-2506.13662».pos_of_probDist_vecMul_eq_of_isIrreducible`,
  `Papers.«arxiv-2506.13662».pos_of_isProbDist_isStationaryMeasure_of_isIrreducible`.

## Source correspondence

Corresponds to `main_13.tex` (`arXiv:2506.13662v1`), Section 3:

- **Section 3, Step 3** (lines 115–128):
  - Uniform row vector $u$ (line 117): canonical `ProbabilityTheory.uniformDist`
    (`ProbabilityTheory.uniformDist_def`, `ProbabilityTheory.uniformDist_apply`,
    `ProbabilityTheory.isProbDist_uniformDist`).
  - Cesàro averages $v_k$ and row-stochasticity of $P^j$, $u P^j$, and $v_k$ (lines 118–119):
    `cesaroRowDist`, `cesaroRowDist_def`, `cesaroRowDist_apply`,
    `nonneg_pow_and_sum_row_pow_eq_one`, `isProbDist_uniformDist_vecMul_pow`,
    `uniformDist_vecMul_pow_pos_of_isIrreducible`, `cesaroRowDist_nonneg`,
    `sum_cesaroRowDist_eq_one`, `isProbDist_cesaroRowDist`,
    `cesaroRowDist_pos_of_isIrreducible`.
  - Sup-norm bound $\|v_k\| = \max_i |v_k(i)| \le 1$ and telescoping shift bound
    $\|v_k P - v_k\| \le 2 / k \to 0$ (lines 120, 122–125): `pi_norm_eq_sup'_abs`,
    `norm_cesaroRowDist_le_one`, `cesaroRowDist_vecMul_sub_apply`,
    `abs_cesaroRowDist_vecMul_sub_apply_le`, `norm_cesaroRowDist_vecMul_sub_le`,
    `tendsto_cesaroRowDist_vecMul_sub_zero`.
  - Bolzano–Weierstrass subsequence extraction and stationary probability distribution existence
    (lines 121, 125–127): `exists_subseq_tendsto_cesaroRowDist`,
    `exists_probDist_vecMul_eq`, `exists_isProbDist_isStationaryMeasure`.
- **Section 3, Step 4** (lines 132–142):
  - Power invariance $\pi P^k = \pi$ (line 134): `vecMul_pow_eq_self_of_vecMul_eq_self`.
  - Strict positivity $\pi(i) > 0$ for every stationary probability distribution of an irreducible
    matrix $P$ (lines 132, 136–142): `pos_of_probDist_vecMul_eq_of_isIrreducible`,
    `pos_of_isProbDist_isStationaryMeasure_of_isIrreducible`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2506_13662

open Matrix ProbabilityTheory
open scoped BigOperators

/-! ### Cesàro row-vector sequence and power stochasticity -/

section CesaroRowDist

private lemma uniformDist_nonneg {ι : Type*} [Fintype ι] (i : ι) :
    0 ≤ uniformDist ι i := by
  rw [uniformDist_apply]
  positivity

private lemma uniformDist_pos {ι : Type*} [Fintype ι] [Nonempty ι] (i : ι) :
    0 < uniformDist ι i := by
  rw [uniformDist_apply]
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

/-- The Cesàro row-vector sequence $v_k = k^{-1} \sum_{j=0}^{k-1} u P^j$ associated to a square real
matrix $P$ on a finite index type $\iota$, starting from $u = \mathrm{uniformDist}\,\iota$
(`ProbabilityTheory.uniformDist`) and evaluating to $0$ at $k = 0$. -/
@[expose] noncomputable def cesaroRowDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (k : ℕ) : ι → ℝ :=
  (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, (uniformDist ι ᵥ* (P ^ j))

/-- Unfolding formula for `cesaroRowDist`. -/
lemma cesaroRowDist_def {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (k : ℕ) :
    cesaroRowDist P k = (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, (uniformDist ι ᵥ* (P ^ j)) :=
  rfl

/-- Pointwise evaluation of `cesaroRowDist` at an index $i \in \iota$. -/
@[simp, grind =]
lemma cesaroRowDist_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (k : ℕ) (i : ι) :
    cesaroRowDist P k i =
      (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, (uniformDist ι ᵥ* (P ^ j)) i := by
  simp [cesaroRowDist_def, Finset.sum_apply]

/-- Every natural power $P^j$ of a row-stochastic matrix $P$ has nonnegative entries and unit row
sums. -/
theorem nonneg_pow_and_sum_row_pow_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (j : ℕ) :
    (∀ a b, 0 ≤ (P ^ j) a b) ∧ (∀ a, ∑ b, (P ^ j) a b = 1) :=
  mem_rowStochastic_iff_sum.mp (pow_mem hP j)

private lemma sum_vecMul_eq_sum_of_mem_rowStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M ∈ rowStochastic ℝ ι) (w : ι → ℝ) :
    ∑ b, (w ᵥ* M) b = ∑ a, w a := by
  simp only [vecMul, dotProduct]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, sum_row_of_mem_rowStochastic hM]

/-- On a nonempty finite index type $\iota$, multiplying `ProbabilityTheory.uniformDist` on the
right by $P^j$ for a row-stochastic matrix $P$ yields a probability distribution. -/
theorem isProbDist_uniformDist_vecMul_pow {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (j : ℕ) :
    IsProbDist (uniformDist ι ᵥ* (P ^ j)) := by
  have hPj : P ^ j ∈ rowStochastic ℝ ι := pow_mem hP j
  refine isProbDist_iff.mpr
    ⟨nonneg_vecMul_of_mem_rowStochastic hPj (isProbDist_uniformDist ι).nonneg, ?_⟩
  rw [sum_vecMul_eq_sum_of_mem_rowStochastic hPj, (isProbDist_uniformDist ι).sum_eq_one]

private lemma exists_col_pos_of_mem_rowStochastic_of_isIrreducible {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible)
    (i : ι) : ∃ a, 0 < P a i := by
  rcases subsingleton_or_nontrivial ι with hsub | hnontriv
  · refine ⟨i, ?_⟩
    have hsum : ∑ b, P i b = 1 := sum_row_of_mem_rowStochastic hP i
    have heq : ∑ b, P i b = P i i :=
      Finset.sum_eq_single i (fun b _ hb ↦ (hb (Subsingleton.elim b i)).elim)
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)
    linarith
  · obtain ⟨a, ha⟩ := hirr.transpose.exists_pos i
    exact ⟨a, by simpa [transpose_apply] using ha⟩

private lemma exists_pow_col_pos_of_mem_rowStochastic_of_isIrreducible {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible)
    (j : ℕ) (i : ι) : ∃ a, 0 < (P ^ j) a i := by
  induction j generalizing i with
  | zero =>
    exact ⟨i, by simp⟩
  | succ m ih =>
    obtain ⟨b, hb⟩ := ih i
    obtain ⟨a, ha⟩ := exists_col_pos_of_mem_rowStochastic_of_isIrreducible hP hirr b
    refine ⟨a, ?_⟩
    rw [pow_succ', Matrix.mul_apply]
    have hPm_nonneg := (nonneg_pow_and_sum_row_pow_eq_one hP m).1
    have hle : P a b * (P ^ m) b i ≤ ∑ l, P a l * (P ^ m) l i :=
      Finset.single_le_sum
        (fun l _ ↦ mul_nonneg (nonneg_of_mem_rowStochastic hP (i := a) (j := l)) (hPm_nonneg l i))
        (Finset.mem_univ b)
    exact lt_of_lt_of_le (mul_pos ha hb) hle

/-- On a nonempty finite index type $\iota$, every coordinate of $u P^j$ is strictly positive
whenever $P$ is an irreducible row-stochastic matrix. -/
theorem uniformDist_vecMul_pow_pos_of_isIrreducible {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible)
    (j : ℕ) (i : ι) :
    0 < (uniformDist ι ᵥ* (P ^ j)) i := by
  obtain ⟨a, ha⟩ := exists_pow_col_pos_of_mem_rowStochastic_of_isIrreducible hP hirr j i
  have hPj_nonneg := (nonneg_pow_and_sum_row_pow_eq_one hP j).1
  simp only [vecMul, dotProduct]
  have hle : uniformDist ι a * (P ^ j) a i ≤ ∑ l, uniformDist ι l * (P ^ j) l i :=
    Finset.single_le_sum
      (fun l _ ↦ mul_nonneg ((isProbDist_uniformDist ι).nonneg l) (hPj_nonneg l i))
      (Finset.mem_univ a)
  exact lt_of_lt_of_le (mul_pos (uniformDist_pos a) ha) hle

/-- Every coordinate of `cesaroRowDist P k` is nonnegative when $P$ is row-stochastic. -/
lemma cesaroRowDist_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (k : ℕ) (i : ι) :
    0 ≤ cesaroRowDist P k i := by
  rw [cesaroRowDist_apply]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)) (Finset.sum_nonneg fun j _ ↦ ?_)
  exact nonneg_vecMul_of_mem_rowStochastic (pow_mem hP j) uniformDist_nonneg i

/-- On a nonempty finite index type $\iota$, the coordinates of `cesaroRowDist P k` sum to $1$ for
every row-stochastic matrix $P$ and every $k \ge 1$. -/
lemma sum_cesaroRowDist_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i, cesaroRowDist P k i = 1 := by
  simp only [cesaroRowDist_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum : ∀ j ∈ Finset.range k, ∑ i, (uniformDist ι ᵥ* (P ^ j)) i = 1 :=
    fun j _ ↦ (isProbDist_uniformDist_vecMul_pow hP j).sum_eq_one
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ hk_ne]

/-- On a nonempty finite index type $\iota$, `cesaroRowDist P k` is a probability distribution for
every row-stochastic matrix $P$ and every $k \ge 1$. -/
theorem isProbDist_cesaroRowDist {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) {k : ℕ} (hk : 1 ≤ k) :
    IsProbDist (cesaroRowDist P k) :=
  isProbDist_iff.mpr ⟨cesaroRowDist_nonneg hP k, sum_cesaroRowDist_eq_one hP hk⟩

/-- On a nonempty finite index type $\iota$, every coordinate of `cesaroRowDist P k` is strictly
positive whenever $P$ is an irreducible row-stochastic matrix and $k \ge 1$. -/
theorem cesaroRowDist_pos_of_isIrreducible {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) (hirr : P.IsIrreducible)
    {k : ℕ} (hk : 1 ≤ k) (i : ι) :
    0 < cesaroRowDist P k i := by
  rw [cesaroRowDist_apply]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hne : (Finset.range k).Nonempty :=
    Finset.nonempty_range_iff.mpr (Nat.one_le_iff_ne_zero.mp hk)
  exact mul_pos (inv_pos.mpr hk_pos)
    (Finset.sum_pos (fun j _ ↦ uniformDist_vecMul_pow_pos_of_isIrreducible hP hirr j i) hne)

end CesaroRowDist

/-! ### Sup-norm identification and telescoping shift bounds -/

section ShiftBounds

/-- On a nonempty finite index type $\iota$, the sup-norm of $w : \iota \to \mathbb{R}$ equals the
maximum of $|w(i)|$ over all $i \in \iota$. -/
theorem pi_norm_eq_sup'_abs {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → ℝ) :
    ‖w‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |w i|) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h0 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |w i|) :=
      le_trans (abs_nonneg (w i₀))
        (Finset.le_sup' (f := fun i ↦ |w i|) (Finset.mem_univ i₀))
    refine (pi_norm_le_iff_of_nonneg h0).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    exact Finset.le_sup' (f := fun j ↦ |w j|) (Finset.mem_univ i)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm w i

/-- On a nonempty finite index type $\iota$, the sup-norm of `cesaroRowDist P k` is at most $1$ for
every row-stochastic matrix $P$ and every $k \ge 1$. -/
theorem norm_cesaroRowDist_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) {k : ℕ} (hk : 1 ≤ k) :
    ‖cesaroRowDist P k‖ ≤ 1 := by
  rw [pi_norm_eq_sup'_abs, Finset.sup'_le_iff]
  intro i _
  have hprob := isProbDist_cesaroRowDist hP hk
  rw [abs_of_nonneg (hprob.nonneg i)]
  exact hprob.le_one i

/-- Telescoping coordinate identity for `cesaroRowDist`: for any square real matrix $P$, natural
number $k$, and index $i$, $(v_k P)(i) - v_k(i) = k^{-1} ((u P^k)(i) - u(i))$. -/
theorem cesaroRowDist_vecMul_sub_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (k : ℕ) (i : ι) :
    (cesaroRowDist P k ᵥ* P) i - cesaroRowDist P k i =
      (k : ℝ)⁻¹ * ((uniformDist ι ᵥ* (P ^ k)) i - uniformDist ι i) := by
  have hvec : cesaroRowDist P k ᵥ* P =
      (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, (uniformDist ι ᵥ* (P ^ (j + 1))) := by
    rw [cesaroRowDist_def, smul_vecMul, sum_vecMul]
    refine congrArg ((k : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [vecMul_vecMul, ← pow_succ]
  rw [hvec, cesaroRowDist_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ← mul_sub,
    ← Finset.sum_sub_distrib]
  have htel := Finset.sum_range_sub (fun j ↦ (uniformDist ι ᵥ* (P ^ j)) i) k
  rw [htel, pow_zero, vecMul_one]

/-- Coordinatewise shift bound for `cesaroRowDist`: for any row-stochastic matrix $P$ on a
nonempty finite index type $\iota$ and any $k \ge 1$, $|(v_k P)(i) - v_k(i)| \le 2 / k$. -/
theorem abs_cesaroRowDist_vecMul_sub_apply_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) {k : ℕ} (hk : 1 ≤ k) (i : ι) :
    |(cesaroRowDist P k ᵥ* P) i - cesaroRowDist P k i| ≤ 2 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hPk := isProbDist_uniformDist_vecMul_pow hP k
  have hu : IsProbDist (uniformDist ι) := isProbDist_uniformDist ι
  have hdiff_le : |(uniformDist ι ᵥ* (P ^ k)) i - uniformDist ι i| ≤ 2 := by
    calc
      |(uniformDist ι ᵥ* (P ^ k)) i - uniformDist ι i|
          ≤ |(uniformDist ι ᵥ* (P ^ k)) i| + |uniformDist ι i| := abs_sub _ _
      _ = (uniformDist ι ᵥ* (P ^ k)) i + uniformDist ι i := by
          rw [abs_of_nonneg (hPk.nonneg i), abs_of_nonneg (hu.nonneg i)]
      _ ≤ 1 + 1 := add_le_add (hPk.le_one i) (hu.le_one i)
      _ = 2 := by norm_num
  rw [cesaroRowDist_vecMul_sub_apply, abs_mul, abs_of_pos (inv_pos.mpr hk_pos), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hdiff_le (inv_pos.mpr hk_pos).le

/-- Sup-norm shift bound for `cesaroRowDist`: for any row-stochastic matrix $P$ on a nonempty
finite index type $\iota$ and any $k \ge 1$, $\|v_k P - v_k\| \le 2 / k$. -/
theorem norm_cesaroRowDist_vecMul_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) {k : ℕ} (hk : 1 ≤ k) :
    ‖cesaroRowDist P k ᵥ* P - cesaroRowDist P k‖ ≤ 2 / (k : ℝ) := by
  rw [pi_norm_eq_sup'_abs, Finset.sup'_le_iff]
  intro i _
  exact abs_cesaroRowDist_vecMul_sub_apply_le hP hk i

/-- For any row-stochastic matrix $P$ on a nonempty finite index type $\iota$, the Cesàro shift
differences $v_k P - v_k$ converge to $0$ as $k \to \infty$. -/
theorem tendsto_cesaroRowDist_vecMul_sub_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) :
    Filter.Tendsto (fun k : ℕ ↦ cesaroRowDist P k ᵥ* P - cesaroRowDist P k)
      Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.eventually_atTop.mpr ⟨1, fun _ hk ↦ norm_cesaroRowDist_vecMul_sub_le hP hk⟩) ?_
  simpa [div_eq_mul_inv] using
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

end ShiftBounds

/-! ### Bolzano–Weierstrass subsequence limit and stationary existence -/

section StationaryExistence

private lemma continuous_vecMul_right {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) :
    Continuous (fun v : ι → ℝ ↦ v ᵥ* P) := by
  refine continuous_pi fun i ↦ ?_
  simp only [vecMul, dotProduct]
  exact continuous_finsetSum _ fun a _ ↦ (continuous_apply a).mul continuous_const

/-- By the Bolzano–Weierstrass theorem on the closed unit ball of $\iota \to \mathbb{R}$, for any
row-stochastic matrix $P$ on a nonempty finite index type $\iota$, the Cesàro sequence
`cesaroRowDist P` admits a strictly increasing subsequence of positive indices converging to a
stationary probability distribution $\pi$ satisfying $\pi P = \pi$. -/
theorem exists_subseq_tendsto_cesaroRowDist {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) :
    ∃ (π : ι → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ j, 1 ≤ φ j) ∧
      Filter.Tendsto (fun j ↦ cesaroRowDist P (φ j)) Filter.atTop (nhds π) ∧
      IsProbDist π ∧
      π ᵥ* P = π := by
  have hmem : ∀ k : ℕ, cesaroRowDist P (k + 1) ∈ Metric.closedBall (0 : ι → ℝ) 1 := fun k ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      norm_cesaroRowDist_le_one hP (Nat.le_add_left 1 k)
  obtain ⟨π, _, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_closedBall (0 : ι → ℝ) 1).tendsto_subseq hmem
  let φ : ℕ → ℕ := fun j ↦ ψ j + 1
  have hφ_mono : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hψ_mono hab) 1
  have hφ_ge : ∀ j, 1 ≤ φ j := fun j ↦ Nat.le_add_left 1 (ψ j)
  have hlim : Filter.Tendsto (fun j ↦ cesaroRowDist P (φ j)) Filter.atTop (nhds π) := hψ_lim
  have hsub_zero : Filter.Tendsto
      (fun j ↦ cesaroRowDist P (φ j) ᵥ* P - cesaroRowDist P (φ j)) Filter.atTop (nhds 0) :=
    (tendsto_cesaroRowDist_vecMul_sub_zero hP).comp hφ_mono.tendsto_atTop
  have hvec_to_pi : Filter.Tendsto (fun j ↦ cesaroRowDist P (φ j) ᵥ* P) Filter.atTop (nhds π) := by
    simpa [sub_add_cancel] using hsub_zero.add hlim
  have hvec_to_piP :
      Filter.Tendsto (fun j ↦ cesaroRowDist P (φ j) ᵥ* P) Filter.atTop (nhds (π ᵥ* P)) :=
    (continuous_vecMul_right P).continuousAt.tendsto.comp hlim
  have hstat : π ᵥ* P = π := tendsto_nhds_unique hvec_to_piP hvec_to_pi
  have hnonneg : ∀ i, 0 ≤ π i := fun i ↦
    ge_of_tendsto' ((continuous_apply i).continuousAt.tendsto.comp hlim)
      (fun j ↦ cesaroRowDist_nonneg hP (φ j) i)
  have hsum_lim :
      Filter.Tendsto (fun j ↦ ∑ i, cesaroRowDist P (φ j) i) Filter.atTop (nhds (∑ i, π i)) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).continuousAt.tendsto.comp hlim
  have hsum_const :
      Filter.Tendsto (fun j ↦ ∑ i, cesaroRowDist P (φ j) i) Filter.atTop (nhds 1) := by
    have heq : (fun j ↦ ∑ i, cesaroRowDist P (φ j) i) = fun _ ↦ (1 : ℝ) :=
      funext fun j ↦ sum_cesaroRowDist_eq_one hP (hφ_ge j)
    rw [heq]
    exact tendsto_const_nhds
  have hprob : IsProbDist π :=
    isProbDist_iff.mpr ⟨hnonneg, tendsto_nhds_unique hsum_lim hsum_const⟩
  exact ⟨π, φ, hφ_mono, hφ_ge, hlim, hprob, hstat⟩

/-- Every row-stochastic matrix $P$ on a nonempty finite index type $\iota$ admits a stationary
probability distribution $\pi : \iota \to \mathbb{R}$ with nonnegative coordinates summing to $1$
such that $\pi P = \pi$. -/
theorem exists_probDist_vecMul_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι) :
    ∃ π : ι → ℝ, (∀ i, 0 ≤ π i) ∧ (∑ i, π i = 1) ∧ π ᵥ* P = π := by
  obtain ⟨π, _, _, _, _, hprob, hstat⟩ := exists_subseq_tendsto_cesaroRowDist hP
  exact ⟨π, hprob.nonneg, hprob.sum_eq_one, hstat⟩

/-- Every row-stochastic matrix $P$ (in the sense of `ProbabilityTheory.IsStochasticMatrix`) on a
nonempty finite index type $\iota$ admits a stationary probability distribution
$\pi : \iota \to \mathbb{R}$ satisfying `ProbabilityTheory.IsProbDist π` and
`ProbabilityTheory.IsStationaryMeasure P π`. -/
theorem exists_isProbDist_isStationaryMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : IsStochasticMatrix P) :
    ∃ π : ι → ℝ, IsProbDist π ∧ IsStationaryMeasure P π := by
  classical
  obtain ⟨π, _, _, _, _, hprob, hstat⟩ :=
    exists_subseq_tendsto_cesaroRowDist ((isStochasticMatrix_iff_mem_rowStochastic P).mp hP)
  exact ⟨π, hprob, (isStationaryMeasure_iff P π).mpr hstat⟩

end StationaryExistence

/-! ### Strict positivity of stationary distributions -/

section StrictPositivity

/-- If a row vector $\pi$ satisfies $\pi P = \pi$, then $\pi P^k = \pi$ for every natural number
$k$. -/
theorem vecMul_pow_eq_self_of_vecMul_eq_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} {π : ι → ℝ} (hstat : π ᵥ* P = π) (k : ℕ) :
    π ᵥ* (P ^ k) = π := by
  induction k with
  | zero => simp
  | succ m ih => rw [pow_succ, ← vecMul_vecMul, ih, hstat]

/-- Every coordinate of a stationary probability distribution $\pi$ ($\pi(i) \ge 0$,
$\sum_i \pi(i) = 1$, and $\pi P = \pi$) of an irreducible real matrix $P$ on a finite index type
$\iota$ is strictly positive. -/
theorem pos_of_probDist_vecMul_eq_of_isIrreducible {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℝ} (hirr : P.IsIrreducible) {π : ι → ℝ}
    (hnonneg : ∀ i, 0 ≤ π i) (hsum : ∑ i, π i = 1) (hstat : π ᵥ* P = π) (i : ι) :
    0 < π i := by
  classical
  by_contra! hle
  have hπi : π i = 0 := le_antisymm hle (hnonneg i)
  have hzero : ∀ j : ι, π j = 0 := by
    intro j
    obtain ⟨k, _, hPk_pos⟩ := (isIrreducible_iff_exists_pow_pos hirr.nonneg).mp hirr j i
    have hstat_k : (π ᵥ* (P ^ k)) i = π i :=
      congrFun (vecMul_pow_eq_self_of_vecMul_eq_self hstat k) i
    simp only [vecMul, dotProduct] at hstat_k
    have hterm_le : π j * (P ^ k) j i ≤ π i := by
      rw [← hstat_k]
      exact Finset.single_le_sum
        (fun l _ ↦ mul_nonneg (hnonneg l) (pow_apply_nonneg hirr.nonneg k l i))
        (Finset.mem_univ j)
    have hmul_zero : π j * (P ^ k) j i = 0 :=
      le_antisymm (hterm_le.trans_eq hπi) (mul_nonneg (hnonneg j) hPk_pos.le)
    exact (mul_eq_zero.mp hmul_zero).resolve_right hPk_pos.ne'
  have hsum_zero : ∑ j, π j = 0 := Finset.sum_eq_zero fun j _ ↦ hzero j
  linarith

/-- Every coordinate of a stationary probability distribution $\pi$ (`IsProbDist π` and
`IsStationaryMeasure P π`) of an irreducible real matrix $P$ on a finite index type $\iota$ is
strictly positive. -/
theorem pos_of_isProbDist_isStationaryMeasure_of_isIrreducible {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℝ} (hirr : P.IsIrreducible) {π : ι → ℝ} (hprob : IsProbDist π)
    (hstat : IsStationaryMeasure P π) (i : ι) :
    0 < π i :=
  pos_of_probDist_vecMul_eq_of_isIrreducible hirr hprob.nonneg hprob.sum_eq_one
    ((isStationaryMeasure_iff P π).mp hstat) i

end StrictPositivity

end Papers.arxiv_2506_13662
