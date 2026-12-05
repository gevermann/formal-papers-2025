module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikram Das, Atanu Manna, "An improved
   Copson inequality", arXiv:2508.00388, https://arxiv.org/abs/2508.00388. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.WeightedHardy
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Basic Definitions and Foundational Inequalities for Improved Copson Inequalities

This module defines the weight sequences, Copson partial sums, and foundational summation and
calculus lemmas used throughout the formalization of Bikram Das and Atanu Manna,
*An improved Copson inequality* (`arXiv:2508.00388`).

## Main declarations

* `Papers.arxiv_2508_00388.extendedHardyWeight`: alias of the canonical
  `SequenceSpace.hardyPotentialWeight` weight $w_n(\lambda, \mu)$.
* `Papers.arxiv_2508_00388.copsonPartialSum`: cumulative weight sum $Q_n = \sum_{k=1}^n q_k$.
* `Papers.arxiv_2508_00388.powerHardyWeight`: improved weight $w_n(\alpha)$ for $q_n = 1$.
* `Papers.arxiv_2508_00388.copsonWeight`: improved Copson weight $w_n(q, Q)$.
* `Papers.arxiv_2508_00388.linearCopsonWeight`: improved weight $w_n(n, S)$ for $q_n = n$.
* `Papers.arxiv_2508_00388.cubicCopsonWeight`: improved weight $\hat{w}_n(n^3, S)$ for
  $q_n = n^3$.
* `Papers.arxiv_2508_00388.extended_improved_hardy`: extended improved discrete Hardy
  inequality with weights $(\lambda_n, \mu_n)$, instantiated from
  `SequenceSpace.discrete_weighted_hardy_le_finsupp`.
* `Papers.arxiv_2508_00388.copson_extended_hardy_le`: lower bound of the weighted Copson
  difference sum by the improved Copson weight sum.
* `Papers.arxiv_2508_00388.tsum_weight_lt_of_forall_lt`: strict series inequality for
  compactly supported nontrivial sequences under pointwise strict weight domination.
* `Papers.arxiv_2508_00388.pos_of_deriv3_pos`: strict positivity on $(a, b]$ from positive
  third derivative and non-negative boundary values at $a$.

## Source correspondence

* Equation `\ref{GIMHI}` (Section 1): `extendedHardyWeight`, `extended_improved_hardy`.
* Equation `\ref{GUPI01}` (Section 2): `powerHardyWeight`, `powerHardyWeight_eq_copsonWeight`.
* Section 3.1 (`\ref{COPGENIMP}`): `copsonPartialSum`, `copsonWeight`,
  `copson_extended_hardy_le`.
* Section 3.2.1 (`\ref{COP-ninq}`): `linearCopsonWeight`, `linearCopsonWeight_eq_copsonWeight`.
* Section 3.2.2 (`\ref{COP-n3inqimp}`): `cubicCopsonWeight`, `cubicCopsonWeight_eq_copsonWeight`.

## Formalization Notes

None in this foundational module.
-/

public section

namespace Papers.arxiv_2508_00388

open Finset Real

/-- General two-sequence weight $w_n(\lambda, \mu)$ from Section 1 (`\ref{GIMHI}`), with the
boundary convention $\mu_0 = 0$ at $n = 1$, defined via the canonical
`SequenceSpace.hardyPotentialWeight`. -/
noncomputable abbrev extendedHardyWeight (lam mu : ℕ → ℝ) (n : ℕ) : ℝ :=
  SequenceSpace.hardyPotentialWeight lam mu n

lemma extendedHardyWeight_one (lam mu : ℕ → ℝ) :
    extendedHardyWeight lam mu 1 = (lam 1)⁻¹ + (lam 2)⁻¹ - mu 2 / (lam 2 * mu 1) := by
  simp [extendedHardyWeight, SequenceSpace.hardyPotentialWeight_one, one_div]

lemma extendedHardyWeight_of_two_le (lam mu : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    extendedHardyWeight lam mu n =
      (lam n)⁻¹ + (lam (n + 1))⁻¹ - mu (n - 1) / (lam n * mu n) -
        mu (n + 1) / (lam (n + 1) * mu n) := by
  rw [extendedHardyWeight, SequenceSpace.hardyPotentialWeight_apply_of_two_le lam mu hn]
  simp [one_div]

/-- Cumulative partial sum $Q_n = \sum_{k=1}^n q_k$ of a weight sequence $q$, with $Q_0 = 0$. -/
def copsonPartialSum (q : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, q k

lemma copsonPartialSum_def (q : ℕ → ℝ) (n : ℕ) :
    copsonPartialSum q n = ∑ k ∈ Finset.Icc 1 n, q k := by rfl

@[simp]
lemma copsonPartialSum_zero (q : ℕ → ℝ) : copsonPartialSum q 0 = 0 := by
  simp [copsonPartialSum]

@[simp]
lemma copsonPartialSum_one (q : ℕ → ℝ) : copsonPartialSum q 1 = q 1 := by
  simp [copsonPartialSum]

lemma copsonPartialSum_succ (q : ℕ → ℝ) (n : ℕ) :
    copsonPartialSum q (n + 1) = copsonPartialSum q n + q (n + 1) := by
  simp only [copsonPartialSum]
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm]

lemma copsonPartialSum_pos {q : ℕ → ℝ} (hq : ∀ k ≥ 1, 0 < q k) {n : ℕ} (hn : 1 ≤ n) :
    0 < copsonPartialSum q n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [copsonPartialSum_succ]
    rcases eq_or_lt_of_le hn with h1 | hm
    · cases h1
      simpa using hq 1 le_rfl
    · have hm' : 1 ≤ m := by omega
      linarith [ih hm', hq (m + 1) (by omega)]

lemma copsonPartialSum_sub_self (q : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    copsonPartialSum q n - q n = copsonPartialSum q (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [copsonPartialSum_succ]
  simp

lemma self_le_copsonPartialSum {q : ℕ → ℝ} (hq : ∀ k ≥ 1, 0 < q k) {n : ℕ} (hn : 1 ≤ n) :
    q n ≤ copsonPartialSum q n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [copsonPartialSum_succ]
  rcases m with _ | m
  · simp
  · have hpos : 0 < copsonPartialSum q (m + 1) := copsonPartialSum_pos hq (by omega)
    linarith

lemma self_lt_copsonPartialSum {q : ℕ → ℝ} (hq : ∀ k ≥ 1, 0 < q k) {n : ℕ} (hn : 2 ≤ n) :
    q n < copsonPartialSum q n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [copsonPartialSum_succ]
  have hm : 1 ≤ m := by omega
  linarith [copsonPartialSum_pos hq hm]

lemma copsonPartialSum_const_one (n : ℕ) :
    copsonPartialSum (fun _ : ℕ ↦ (1 : ℝ)) n = (n : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [copsonPartialSum_succ, ih]
    push_cast
    ring

lemma copsonPartialSum_linear (n : ℕ) :
    copsonPartialSum (fun k ↦ (k : ℝ)) n = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [copsonPartialSum_succ, ih]
    push_cast
    ring

lemma copsonPartialSum_cubic (n : ℕ) :
    copsonPartialSum (fun k ↦ (k : ℝ) ^ 3) n = ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [copsonPartialSum_succ, ih]
    push_cast
    ring

/-- Improved weight sequence $w_n(\alpha)$ for the discrete Hardy inequality with power weights
$n^\alpha$ (`\ref{GUPI01}` in Section 2). -/
noncomputable def powerHardyWeight (α : ℝ) (n : ℕ) : ℝ :=
  if n = 1 then
    1 + (2 : ℝ) ^ α - (2 : ℝ) ^ ((1 + α) / 2)
  else
    (n : ℝ) ^ α * (1 + (1 + 1 / (n : ℝ)) ^ α -
      (1 - 1 / (n : ℝ)) ^ ((1 - α) / 2) - (1 + 1 / (n : ℝ)) ^ ((1 + α) / 2))

lemma powerHardyWeight_one (α : ℝ) :
    powerHardyWeight α 1 = 1 + (2 : ℝ) ^ α - (2 : ℝ) ^ ((1 + α) / 2) := by
  simp [powerHardyWeight]

lemma powerHardyWeight_of_two_le (α : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    powerHardyWeight α n =
      (n : ℝ) ^ α * (1 + (1 + 1 / (n : ℝ)) ^ α -
        (1 - 1 / (n : ℝ)) ^ ((1 - α) / 2) - (1 + 1 / (n : ℝ)) ^ ((1 + α) / 2)) := by
  have hn' : n ≠ 1 := by omega
  simp [powerHardyWeight, hn']

/-- Improved general Copson weight sequence $w_n(q, Q)$ from Section 3.1 (`\ref{COPGENIMP}`). -/
noncomputable def copsonWeight (q : ℕ → ℝ) (α : ℝ) (n : ℕ) : ℝ :=
  let Q := copsonPartialSum q n
  (Q ^ α / q n) * (1 + (q n / q (n + 1)) * (1 + q (n + 1) / Q) ^ α -
    (1 - q n / Q) ^ ((1 - α) / 2) -
    (q n / q (n + 1)) * (1 + q (n + 1) / Q) ^ ((1 + α) / 2))

lemma copsonWeight_def (q : ℕ → ℝ) (α : ℝ) (n : ℕ) :
    copsonWeight q α n =
      (copsonPartialSum q n ^ α / q n) *
        (1 + (q n / q (n + 1)) * (1 + q (n + 1) / copsonPartialSum q n) ^ α -
          (1 - q n / copsonPartialSum q n) ^ ((1 - α) / 2) -
          (q n / q (n + 1)) * (1 + q (n + 1) / copsonPartialSum q n) ^ ((1 + α) / 2)) := by
  rfl

/-- Improved Copson weight sequence $w_n(n, S)$ for $q_n = n$ from Section 3.2.1
(`\ref{COP-ninq}`). -/
noncomputable def linearCopsonWeight (α : ℝ) (n : ℕ) : ℝ :=
  let S : ℝ := (n : ℝ) * ((n : ℝ) + 1) / 2
  (S ^ α / (n : ℝ)) * (1 + ((n : ℝ) / ((n : ℝ) + 1)) * (((n : ℝ) + 2) / (n : ℝ)) ^ α -
    (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ ((1 - α) / 2) -
    ((n : ℝ) / ((n : ℝ) + 1)) * (((n : ℝ) + 2) / (n : ℝ)) ^ ((1 + α) / 2))

lemma linearCopsonWeight_def (α : ℝ) (n : ℕ) :
    linearCopsonWeight α n =
      (((n : ℝ) * ((n : ℝ) + 1) / 2) ^ α / (n : ℝ)) *
        (1 + ((n : ℝ) / ((n : ℝ) + 1)) * (((n : ℝ) + 2) / (n : ℝ)) ^ α -
          (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ ((1 - α) / 2) -
          ((n : ℝ) / ((n : ℝ) + 1)) * (((n : ℝ) + 2) / (n : ℝ)) ^ ((1 + α) / 2)) := by
  rfl

/-- Improved Copson weight sequence $\hat{w}_n(n^3, S)$ for $q_n = n^3$ from Section 3.2.2
(`\ref{COP-n3inqimp}`). -/
noncomputable def cubicCopsonWeight (α : ℝ) (n : ℕ) : ℝ :=
  let S : ℝ := ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ 2
  (S ^ α / (n : ℝ) ^ 3) *
    (1 + ((n : ℝ) / ((n : ℝ) + 1)) ^ 3 * (((n : ℝ) + 2) / (n : ℝ)) ^ (2 * α) -
      (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ (1 - α) -
      ((n : ℝ) / ((n : ℝ) + 1)) ^ 3 * (((n : ℝ) + 2) / (n : ℝ)) ^ (1 + α))

lemma cubicCopsonWeight_def (α : ℝ) (n : ℕ) :
    cubicCopsonWeight α n =
      ((((n : ℝ) * ((n : ℝ) + 1) / 2) ^ 2) ^ α / (n : ℝ) ^ 3) *
        (1 + ((n : ℝ) / ((n : ℝ) + 1)) ^ 3 * (((n : ℝ) + 2) / (n : ℝ)) ^ (2 * α) -
          (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ (1 - α) -
          ((n : ℝ) / ((n : ℝ) + 1)) ^ 3 * (((n : ℝ) + 2) / (n : ℝ)) ^ (1 + α)) := by
  rfl

/-- Bridge expressing `copsonWeight q α n` as `extendedHardyWeight` for
$\lambda_n = q_n / Q_n^\alpha$ and $\mu_n = Q_n^{(1-\alpha)/2}$ when $\alpha < 1$. -/
lemma copsonWeight_eq_extendedHardyWeight {q : ℕ → ℝ} (hq : ∀ k ≥ 1, 0 < q k) {α : ℝ}
    (hα : α < 1) {n : ℕ} (hn : 1 ≤ n) :
    copsonWeight q α n =
      extendedHardyWeight (fun k ↦ q k / copsonPartialSum q k ^ α)
        (fun k ↦ copsonPartialSum q k ^ ((1 - α) / 2)) n := by
  have hQn_pos : 0 < copsonPartialSum q n := copsonPartialSum_pos hq hn
  have hQn1_pos : 0 < copsonPartialSum q (n + 1) := copsonPartialSum_pos hq (by omega)
  have hqn_pos : 0 < q n := hq n hn
  have hqn1_pos : 0 < q (n + 1) := hq (n + 1) (by omega)
  have hQn1_eq : copsonPartialSum q (n + 1) = copsonPartialSum q n + q (n + 1) :=
    copsonPartialSum_succ q n
  have h1 : 1 + q (n + 1) / copsonPartialSum q n =
      copsonPartialSum q (n + 1) / copsonPartialSum q n := by
    rw [hQn1_eq]
    field_simp [hQn_pos.ne']
  have hpow1 : (1 + q (n + 1) / copsonPartialSum q n) ^ α =
      copsonPartialSum q (n + 1) ^ α / copsonPartialSum q n ^ α := by
    rw [h1, div_rpow hQn1_pos.le hQn_pos.le]
  have hpow2 : (1 + q (n + 1) / copsonPartialSum q n) ^ ((1 + α) / 2) =
      copsonPartialSum q (n + 1) ^ ((1 + α) / 2) / copsonPartialSum q n ^ ((1 + α) / 2) := by
    rw [h1, div_rpow hQn1_pos.le hQn_pos.le]
  have hQn_pow_ne : copsonPartialSum q n ^ α ≠ 0 := (rpow_pos_of_pos hQn_pos α).ne'
  have hQn_half_ne : copsonPartialSum q n ^ ((1 - α) / 2) ≠ 0 := (rpow_pos_of_pos hQn_pos _).ne'
  have hsplit : copsonPartialSum q (n + 1) ^ ((1 + α) / 2) =
      copsonPartialSum q (n + 1) ^ ((1 - α) / 2) * copsonPartialSum q (n + 1) ^ α := by
    rw [← rpow_add hQn1_pos]
    congr 1
    ring
  have hsplit0 : copsonPartialSum q n ^ ((1 + α) / 2) =
      copsonPartialSum q n ^ ((1 - α) / 2) * copsonPartialSum q n ^ α := by
    rw [← rpow_add hQn_pos]
    congr 1
    ring
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [extendedHardyWeight_one, copsonWeight_def]
    simp only [inv_div]
    rw [hpow1, hpow2, hsplit, hsplit0]
    have hsub0 : 1 - q 1 / copsonPartialSum q 1 = 0 := by
      rw [copsonPartialSum_one, div_self hqn_pos.ne', sub_self]
    have hexp_ne : (1 - α) / 2 ≠ 0 := by linarith
    rw [hsub0, zero_rpow hexp_ne]
    field_simp [hqn_pos.ne', hqn1_pos.ne', hQn_pow_ne, hQn_half_ne]
    ring
  · have hQnm1_pos : 0 < copsonPartialSum q (n - 1) := copsonPartialSum_pos hq (by omega)
    have hsub : 1 - q n / copsonPartialSum q n =
        copsonPartialSum q (n - 1) / copsonPartialSum q n := by
      have hsub_eq : copsonPartialSum q n - q n = copsonPartialSum q (n - 1) :=
        copsonPartialSum_sub_self q hn
      rw [← hsub_eq]
      field_simp [hQn_pos.ne']
    have hpow3 : (1 - q n / copsonPartialSum q n) ^ ((1 - α) / 2) =
        copsonPartialSum q (n - 1) ^ ((1 - α) / 2) / copsonPartialSum q n ^ ((1 - α) / 2) := by
      rw [hsub, div_rpow hQnm1_pos.le hQn_pos.le]
    rw [extendedHardyWeight_of_two_le _ _ hn2, copsonWeight_def]
    simp only [inv_div]
    rw [hpow1, hpow2, hpow3, hsplit, hsplit0]
    field_simp [hqn_pos.ne', hqn1_pos.ne', hQn_pow_ne, hQn_half_ne]

/-- Specialization identity: `powerHardyWeight α n = copsonWeight (fun _ ↦ 1) α n`. -/
lemma powerHardyWeight_eq_copsonWeight {α : ℝ} (hα : α < 1) {n : ℕ} (hn : 1 ≤ n) :
    powerHardyWeight α n = copsonWeight (fun _ : ℕ ↦ (1 : ℝ)) α n := by
  rw [copsonWeight_def, copsonPartialSum_const_one]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [powerHardyWeight_one]
    have hexp_ne : (1 - α) / 2 ≠ 0 := by linarith
    simp only [Nat.cast_one, one_rpow, div_one, sub_self, zero_rpow hexp_ne, one_mul, sub_zero]
    norm_num
  · rw [powerHardyWeight_of_two_le _ hn2]
    simp only [div_one, one_div, one_mul]

/-- Specialization identity: `linearCopsonWeight α n = copsonWeight (fun k ↦ (k : ℝ)) α n`. -/
lemma linearCopsonWeight_eq_copsonWeight (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    linearCopsonWeight α n = copsonWeight (fun k ↦ (k : ℝ)) α n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  rw [linearCopsonWeight_def, copsonWeight_def, copsonPartialSum_linear]
  push_cast
  have h1 : 1 + ((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 1) / 2) = ((n : ℝ) + 2) / (n : ℝ) := by
    field_simp [hn_pos.ne', hn1_pos.ne']
  have h2 : 1 - (n : ℝ) / ((n : ℝ) * ((n : ℝ) + 1) / 2) = ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
    field_simp [hn_pos.ne', hn1_pos.ne']
    ring
  rw [h1, h2]

/-- Specialization identity: `cubicCopsonWeight α n = copsonWeight (fun k ↦ (k : ℝ) ^ 3) α n`. -/
lemma cubicCopsonWeight_eq_copsonWeight (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    cubicCopsonWeight α n = copsonWeight (fun k ↦ (k : ℝ) ^ 3) α n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  rw [cubicCopsonWeight_def, copsonWeight_def, copsonPartialSum_cubic]
  push_cast
  have h1 : 1 + ((n : ℝ) + 1) ^ 3 / (((n : ℝ) * ((n : ℝ) + 1) / 2) ^ 2) =
      (((n : ℝ) + 2) / (n : ℝ)) ^ 2 := by
    field_simp [hn_pos.ne', hn1_pos.ne']
    ring
  have h2 : 1 - (n : ℝ) ^ 3 / (((n : ℝ) * ((n : ℝ) + 1) / 2) ^ 2) =
      (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ 2 := by
    field_simp [hn_pos.ne', hn1_pos.ne']
    ring
  have hnonneg1 : 0 ≤ ((n : ℝ) + 2) / (n : ℝ) := by positivity
  have hnonneg2 : 0 ≤ ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    positivity
  rw [h1, h2, ← rpow_natCast (((n : ℝ) + 2) / (n : ℝ)) 2, ← rpow_mul hnonneg1,
    ← rpow_mul hnonneg1, ← rpow_natCast (((n : ℝ) - 1) / ((n : ℝ) + 1)) 2, ← rpow_mul hnonneg2]
  norm_num
  have he2 : (2 : ℝ) * ((1 + α) / 2) = 1 + α := by ring
  have he3 : (2 : ℝ) * ((1 - α) / 2) = 1 - α := by ring
  rw [he2, he3, div_pow]
  exact Or.inl rfl

private lemma finite_support_bound {A : ℕ → ℂ} (hA : HasCompactSupport A) :
    ∃ N : ℕ, ∀ n : ℕ, N < n → A n = 0 := by
  have hcomp : IsCompact (Function.support A) := by
    simpa [HasCompactSupport, tsupport] using hA
  have hfin : (Function.support A).Finite := hcomp.finite_of_discrete
  refine ⟨hfin.toFinset.sup id, fun n hn ↦ ?_⟩
  by_contra hne
  have hmem : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr hne
  have hle : n ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
  omega

/-- Extended improved discrete Hardy inequality (`\ref{GIMHI}` in Section 1): for every
finitely supported sequence $A : \mathbb{N} \to \mathbb{C}$ with $A_0 = 0$ and strictly
positive sequences $\lambda, \mu$,
$$\sum_{n=1}^{\infty} w_n(\lambda, \mu) |A_n|^2 \leq
  \sum_{n=1}^{\infty} \frac{|A_n - A_{n-1}|^2}{\lambda_n}.$$ -/
theorem extended_improved_hardy {A : ℕ → ℂ} (hA : HasCompactSupport A) (hA0 : A 0 = 0)
    {lam mu : ℕ → ℝ} (hlam : ∀ n ≥ 1, 0 < lam n) (hmu : ∀ n ≥ 1, 0 < mu n) :
    ∑' n : ℕ, extendedHardyWeight lam mu (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
      ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ 2 / lam (n + 1) := by
  have hfin : (Function.support A).Finite := by
    have hcomp : IsCompact (Function.support A) := by
      simpa [HasCompactSupport, tsupport] using hA
    exact hcomp.finite_of_discrete
  let f : ℕ →₀ ℂ := Finsupp.ofSupportFinite A hfin
  have hf0 : f 0 = 0 := by simpa [f] using hA0
  simpa [f, extendedHardyWeight] using
    SequenceSpace.discrete_weighted_hardy_le_finsupp hlam hmu hf0

/-- Specialization of `extended_improved_hardy` to the general Copson weights
$\lambda_n = q_n / Q_n^\alpha$ and $\mu_n = Q_n^{(1-\alpha)/2}$ for $\alpha < 1$. -/
theorem copson_extended_hardy_le {A : ℕ → ℂ} (hA : HasCompactSupport A) (hA0 : A 0 = 0)
    {q : ℕ → ℝ} (hq : ∀ k ≥ 1, 0 < q k) {α : ℝ} (hα : α < 1) :
    ∑' n : ℕ, copsonWeight q α (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
      ∑' n : ℕ, copsonPartialSum q (n + 1) ^ α * ‖A (n + 1) - A n‖ ^ 2 / q (n + 1) := by
  have h := extended_improved_hardy hA hA0
    (lam := fun k ↦ q k / copsonPartialSum q k ^ α)
    (mu := fun k ↦ copsonPartialSum q k ^ ((1 - α) / 2))
    (fun k hk ↦ div_pos (hq k hk) (rpow_pos_of_pos (copsonPartialSum_pos hq hk) α))
    (fun k hk ↦ rpow_pos_of_pos (copsonPartialSum_pos hq hk) _)
  have hlhs :
      (fun n : ℕ ↦ copsonWeight q α (n + 1) * ‖A (n + 1)‖ ^ 2) =
        fun n : ℕ ↦ extendedHardyWeight (fun k ↦ q k / copsonPartialSum q k ^ α)
          (fun k ↦ copsonPartialSum q k ^ ((1 - α) / 2)) (n + 1) * ‖A (n + 1)‖ ^ 2 := by
    ext n
    rw [copsonWeight_eq_extendedHardyWeight hq hα (by omega)]
  have hrhs :
      (fun n : ℕ ↦
          ‖A (n + 1) - A n‖ ^ 2 / (q (n + 1) / copsonPartialSum q (n + 1) ^ α)) =
        fun n : ℕ ↦ copsonPartialSum q (n + 1) ^ α * ‖A (n + 1) - A n‖ ^ 2 / q (n + 1) := by
    ext n
    rw [div_div_eq_mul_div]
    ring
  rw [hlhs, ← hrhs]
  exact h

/-- Strict series inequality for finitely supported nontrivial sequences with $A_0 = 0$
whenever $c_n < w_n$ for all $n \geq 1$. -/
theorem tsum_weight_lt_of_forall_lt {A : ℕ → ℂ} (hA : HasCompactSupport A) (hA0 : A 0 = 0)
    (hAne : A ≠ 0) {c w : ℕ → ℝ} (hcw : ∀ n ≥ 1, c n < w n) :
    ∑' n : ℕ, c (n + 1) * ‖A (n + 1)‖ ^ 2 < ∑' n : ℕ, w (n + 1) * ‖A (n + 1)‖ ^ 2 := by
  obtain ⟨N, hN⟩ := finite_support_bound hA
  have h_ex : ∃ k ∈ Finset.range (N + 1), A (k + 1) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hAne
    ext n
    rcases n with _ | m
    · exact hA0
    · by_cases hm : m < N + 1
      · exact hall m (Finset.mem_range.mpr hm)
      · exact hN (m + 1) (by omega)
  have hsum_c :
      ∑' n : ℕ, c (n + 1) * ‖A (n + 1)‖ ^ 2 =
        ∑ n ∈ Finset.range (N + 1), c (n + 1) * ‖A (n + 1)‖ ^ 2 := by
    refine tsum_eq_sum fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    simp [hN (n + 1) (by omega)]
  have hsum_w :
      ∑' n : ℕ, w (n + 1) * ‖A (n + 1)‖ ^ 2 =
        ∑ n ∈ Finset.range (N + 1), w (n + 1) * ‖A (n + 1)‖ ^ 2 := by
    refine tsum_eq_sum fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    simp [hN (n + 1) (by omega)]
  rw [hsum_c, hsum_w]
  refine Finset.sum_lt_sum (fun n _ ↦ ?_) ?_
  · exact mul_le_mul_of_nonneg_right (hcw (n + 1) (by omega)).le (sq_nonneg _)
  · obtain ⟨k, hk_mem, hk_ne⟩ := h_ex
    refine ⟨k, hk_mem, mul_lt_mul_of_pos_right (hcw (k + 1) (by omega)) ?_⟩
    exact sq_pos_of_pos (norm_pos_iff.mpr hk_ne)

/-- Strict monotonicity on `[a, b]` from a strictly positive derivative on `(a, b)`. -/
lemma strictMonoOn_Icc_of_hasDerivAt_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Ioo a b, 0 < f' x) :
    StrictMonoOn f (Set.Icc a b) := by
  intro x hx y hy hxy
  have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
  have hsub_oo : Set.Ioo x y ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo hx.1 hy.2
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxy
    (fun z hz ↦ (hf z (hsub hz)).continuousAt.continuousWithinAt)
    (fun z hz ↦ hf z (hsub (Set.Ioo_subset_Icc_self hz)))
  have hpos : 0 < f' c := hf' c (hsub_oo hc)
  rw [hslope, div_pos_iff_of_pos_right (sub_pos.mpr hxy), sub_pos] at hpos
  exact hpos

/-- Strict positivity on `(a, b]` for a three-times differentiable function with non-negative
derivatives up to order two at `a` and strictly positive third derivative on `(a, b)`. -/
lemma pos_of_deriv3_pos {f f' f'' f''' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ Set.Icc a b, HasDerivAt f'' (f''' x) x)
    (hfa : 0 ≤ f a) (hf'a : 0 ≤ f' a) (hf''a : 0 ≤ f'' a)
    (hf''' : ∀ x ∈ Set.Ioo a b, 0 < f''' x) :
    ∀ x ∈ Set.Ioc a b, 0 < f x := by
  have hmono2 : StrictMonoOn f'' (Set.Icc a b) :=
    strictMonoOn_Icc_of_hasDerivAt_pos hf'' hf'''
  have hpos2 : ∀ x ∈ Set.Ioo a b, 0 < f'' x := fun x hx ↦
    lt_of_le_of_lt hf''a (hmono2 (Set.left_mem_Icc.mpr hab.le) (Set.Ioo_subset_Icc_self hx) hx.1)
  have hmono1 : StrictMonoOn f' (Set.Icc a b) :=
    strictMonoOn_Icc_of_hasDerivAt_pos hf' hpos2
  have hpos1 : ∀ x ∈ Set.Ioo a b, 0 < f' x := fun x hx ↦
    lt_of_le_of_lt hf'a (hmono1 (Set.left_mem_Icc.mpr hab.le) (Set.Ioo_subset_Icc_self hx) hx.1)
  have hmono0 : StrictMonoOn f (Set.Icc a b) :=
    strictMonoOn_Icc_of_hasDerivAt_pos hf hpos1
  intro x hx
  exact lt_of_le_of_lt hfa (hmono0 (Set.left_mem_Icc.mpr hab.le) (Set.Ioc_subset_Icc_self hx) hx.1)

end Papers.arxiv_2508_00388
