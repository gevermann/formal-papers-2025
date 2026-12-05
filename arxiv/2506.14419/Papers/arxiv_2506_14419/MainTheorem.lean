module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization and documentation) from: Cheng Yeaw Ku, Leyou Xu,
   "Proof of a conjecture on eigenvalues of transposition graph", arXiv:2506.14419v1
   (https://arxiv.org/abs/2506.14419). Copyright (c) 2025 Cheng Yeaw Ku, Leyou Xu. Licensed under
   CC BY 4.0 (CC-BY-4.0, https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: mathematical statements and proofs translated and formalized in Lean
   4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14419.Defs
public import Papers.arxiv_2506_14419.OddCase
public import Papers.arxiv_2506_14419.EvenCase
public import Papers.arxiv_2506_14419.SmallEigenvalues

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

/-!
# Main Eigenvalue Interval Theorems for the Transposition Graph

Unconditional formalization of Theorems 1.1–1.4, Conjecture 1.1, Theorem 3.3, and Lemma 4.1 of
Ku and Xu (`arXiv:2506.14419v1`) under standard Lean axioms:

1. **Prior linear and quadratic segments**: `theorem_EK` (`\label{EK}`, $[-n, n]$ for $n \ge 31$)
   and `theorem_Kra` (`\label{Kra}`, $[-y, -x] \cup [x, y]$ for $n \ge 48$).
2. **Quadratic segment around zero**: `exists_partition_x`, `theorem_x` (`\label{x}`, $n \ge 27$),
   and the small-$n$ extension `exists_partition_xx`, `theorem_xx` (`\label{xx}`, $n \ge 15$)
   covering $\bigl[-\binom{\lfloor (n - 15) / 3 \rfloor}{2},
   \binom{\lfloor (n - 15) / 3 \rfloor}{2}\bigr]$ with first-row and first-column bounds
   $\le \lfloor (n - 1) / 2 \rfloor$.
3. **Row-dropping / row-prepending identity and resolution of Kravchuk's conjecture**: `lemma_l`,
   `lemma_l_prepend` (`\label{l}`), the gap-bridging interval theorem `section4_middle_segment` on
   $\bigl[\binom{\lfloor (n - 15) / 3 \rfloor}{2}, \binom{\lfloor n / 3 \rfloor}{2}\bigr]$ for
   $n \ge 76$, the main theorem `theorem_c` (`\label{c}`) and its direct `SimpleGraph` form
   `mem_spectrumMultiset_transpositionGraph_conjecture`, and `conjecture_kravchuk` (Conjecture 1.1).

## Main declarations

- `Papers.«arxiv-2506.14419».theorem_EK`
- `Papers.«arxiv-2506.14419».theorem_Kra`
- `Papers.«arxiv-2506.14419».exists_partition_x`, `Papers.«arxiv-2506.14419».theorem_x`
- `Papers.«arxiv-2506.14419».exists_partition_xx`, `Papers.«arxiv-2506.14419».theorem_xx`
- `Papers.«arxiv-2506.14419».lemma_l`, `Papers.«arxiv-2506.14419».lemma_l_prepend`
- `Papers.«arxiv-2506.14419».section4_middle_segment`
- `Papers.«arxiv-2506.14419».theorem_c`,
  `Papers.«arxiv-2506.14419».mem_spectrumMultiset_transpositionGraph_conjecture`,
  `Papers.«arxiv-2506.14419».conjecture_kravchuk`

## Source correspondence

Corresponds to `transposition_eigenvalue_V3.tex`
(`arXiv:2506.14419v1`, Sections 1, 3, and 4):
- Theorem `\label{EK}` (lines 110–112): `theorem_EK`.
- Theorem `\label{Kra}` (lines 116–118): `theorem_Kra`.
- Conjecture 1.1 (lines 122–126): `conjecture_kravchuk`.
- Theorem `\label{c}` (lines 130–134, 762–777): `theorem_c`,
  `mem_spectrumMultiset_transpositionGraph_conjecture`.
- Theorem `\label{x}` (lines 137–139, 196–207): `exists_partition_x`, `theorem_x`.
- Theorem `\label{xx}` (lines 744–746): `exists_partition_xx`, `theorem_xx`.
- Lemma `\label{l}` (lines 754–759): `lemma_l`, `lemma_l_prepend`.
-/

@[expose] public section

namespace Papers.arxiv_2506_14419

/-! ### 1. Theorems 1.1 and 1.2 (Linear and Upper Quadratic Segments) -/

/-- **Theorem `\label{EK}`** (Kravchuk): for $n \ge 31$, every integer in $[-n, n]$ is an
eigenvalue of $\mathrm{Cay}(S_n, T_n)$. -/
theorem theorem_EK {n : ℕ} (hn : 31 ≤ n) {k : ℤ} (hk1 : -(n : ℤ) ≤ k) (hk2 : k ≤ (n : ℤ)) :
    isEigenvalue n k :=
  SimpleGraph.mem_spectrumMultiset_transpositionGraph_of_abs_le (by omega) hk1 hk2

/-- **Theorem `\label{Kra}`** (Kravchuk): for $n \ge 48$, every integer in $[-y, -x]$ and $[x, y]$
is an eigenvalue of $\mathrm{Cay}(S_n, T_n)$, where
$x = \binom{\lceil n / 3 \rceil + 1}{2} - 2(\lfloor 2n / 3 \rfloor - 1)$ and
$y = \binom{\lfloor (2n + 1) / 3 \rfloor}{2}$. -/
theorem theorem_Kra {n : ℕ} (hn : 48 ≤ n) {k : ℤ}
    (hk :
      (-(((2 * n + 1) / 3).choose 2 : ℤ) ≤ k ∧
          k ≤ -((((n + 2) / 3 + 1).choose 2 : ℤ) - 2 * (((2 * n) / 3 : ℤ) - 1))) ∨
        ((((n + 2) / 3 + 1).choose 2 : ℤ) - 2 * (((2 * n) / 3 : ℤ) - 1) ≤ k ∧
          k ≤ (((2 * n + 1) / 3).choose 2 : ℤ))) :
    isEigenvalue n k :=
  SimpleGraph.mem_spectrumMultiset_transpositionGraph_kravchuk hn hk

/-! ### 2. Theorems 1.4 (`\label{x}`) and 3.3 (`\label{xx}`) -/

private theorem two_mul_choose_two_main (m : ℕ) :
    2 * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  have hmul : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hz := congrArg (Nat.cast : ℕ → ℤ) hmul
    push_cast [Nat.cast_sub hm1] at hz
    exact hz

private theorem exists_choose_two_band :
    ∀ {m : ℕ} {k : ℤ}, 2 ≤ k → k ≤ (m.choose 2 : ℤ) →
      ∃ a : ℕ, 3 ≤ a ∧ a ≤ m ∧ ((a - 1).choose 2 : ℤ) + 1 ≤ k ∧ k ≤ (a.choose 2 : ℤ)
  | 0, _, hk1, hk2 => by simp at hk2; omega
  | 1, _, hk1, hk2 => by simp at hk2; omega
  | 2, _, hk1, hk2 => by
    have h2 : ((2 : ℕ).choose 2 : ℤ) = 1 := by decide
    rw [h2] at hk2; omega
  | m + 3, k, hk1, hk2 => by
    by_cases hprev : k ≤ ((m + 2).choose 2 : ℤ)
    · obtain ⟨a, ha1, ha2, hka1, hka2⟩ := exists_choose_two_band hk1 hprev
      exact ⟨a, ha1, le_trans ha2 (by omega), hka1, hka2⟩
    · have hgt : ((m + 2).choose 2 : ℤ) + 1 ≤ k := by omega
      exact ⟨m + 3, by omega, le_refl _, by simpa using hgt, hk2⟩

private theorem exists_partition_conjugate_bounded {n M : ℕ} {k : ℤ}
    (h : ∃ lam : n.Partition,
      lam.totalContent = k ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ M ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ M) :
    ∃ lam : n.Partition,
      lam.totalContent = -k ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ M ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ M := by
  obtain ⟨lam, htot, hrow, hcol⟩ := h
  refine ⟨lam.conjugate, ?_, ?_, ?_⟩
  · rw [Nat.Partition.totalContent_conjugate, htot]
  · rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose]
    exact hcol
  · rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.colLen_transpose]
    exact hrow

/-- Bounded-partition witness for **Theorem `\label{x}`**: for $n \ge 27$ and every integer
$k \in \bigl[-\binom{\lfloor (n - 15) / 3 \rfloor}{2},
\binom{\lfloor (n - 15) / 3 \rfloor}{2}\bigr]$, there exists $\lambda \vdash n$ with
$\rho_\lambda = k$ whose first row and first column both have length at most
$\lfloor (n - 1) / 2 \rfloor$. -/
theorem exists_partition_x {n : ℕ} (hn : 27 ≤ n) {k : ℤ}
    (hk1 : -(((n - 15) / 3).choose 2 : ℤ) ≤ k) (hk2 : k ≤ (((n - 15) / 3).choose 2 : ℤ)) :
    ∃ lam : n.Partition,
      lam.totalContent = k ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  suffices hnonneg : ∀ c : ℤ, 0 ≤ c → c ≤ (((n - 15) / 3).choose 2 : ℤ) →
      ∃ lam : n.Partition,
        lam.totalContent = c ∧
          (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
          (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 by
    rcases le_total 0 k with hk0 | hk0
    · exact hnonneg k hk0 hk2
    · have hneg := exists_partition_conjugate_bounded (hnonneg (-k) (by omega) (by omega))
      simpa using hneg
  intro c hc0 hc_hi
  rcases (show c = 0 ∨ c = 1 ∨ 2 ≤ c by omega) with rfl | rfl | hc2
  · exact exists_partition_zero (by omega)
  · exact exists_partition_one_bounded (by omega)
  · obtain ⟨a, ha1, ha2, hca1, hca2⟩ := exists_choose_two_band hc2 hc_hi
    rcases Nat.mod_two_eq_zero_or_one (n - a) with heven | hodd
    · exact exists_partition_x2 hn ha1 ha2 heven hca1 hca2
    · exact exists_partition_x1 (by omega) ha1 ha2 hodd hca1 hca2

/-- **Theorem `\label{x}`**: for $n \ge 27$, every integer in
$\bigl[-\binom{\lfloor (n - 15) / 3 \rfloor}{2}, \binom{\lfloor (n - 15) / 3 \rfloor}{2}\bigr]$
is an eigenvalue of $\mathrm{Cay}(S_n, T_n)$. -/
theorem theorem_x {n : ℕ} (hn : 27 ≤ n) {k : ℤ}
    (hk1 : -(((n - 15) / 3).choose 2 : ℤ) ≤ k) (hk2 : k ≤ (((n - 15) / 3).choose 2 : ℤ)) :
    isEigenvalue n k := by
  obtain ⟨lam, hlam, _, _⟩ := exists_partition_x hn hk1 hk2
  exact isEigenvalue_of_partition_eq lam hlam

/-- Bounded-partition witness for **Theorem `\label{xx}`**: for $n \ge 15$ and every integer
$k \in \bigl[-\binom{\lfloor (n - 15) / 3 \rfloor}{2},
\binom{\lfloor (n - 15) / 3 \rfloor}{2}\bigr]$, there exists $\lambda \vdash n$ with
$\rho_\lambda = k$ and first-row and first-column lengths at most $\lfloor (n - 1) / 2 \rfloor$. -/
theorem exists_partition_xx {n : ℕ} (hn : 15 ≤ n) {k : ℤ}
    (hk1 : -(((n - 15) / 3).choose 2 : ℤ) ≤ k) (hk2 : k ≤ (((n - 15) / 3).choose 2 : ℤ)) :
    ∃ lam : n.Partition,
      lam.totalContent = k ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  rcases le_or_gt 27 n with hn27 | hn26
  · exact exists_partition_x hn27 hk1 hk2
  · have htop : (((n - 15) / 3).choose 2 : ℤ) ≤ 3 := by
      have hq : (n - 15) / 3 ≤ 3 := by omega
      rcases (show (n - 15) / 3 = 0 ∨ (n - 15) / 3 = 1 ∨
          (n - 15) / 3 = 2 ∨ (n - 15) / 3 = 3 by omega) with h | h | h | h <;>
        · rw [h]; decide
    rcases (show k = -3 ∨ k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa using exists_partition_conjugate_bounded (exists_partition_three_of_ge_fifteen hn)
    · simpa using exists_partition_conjugate_bounded (exists_partition_two_of_ge_fifteen hn)
    · simpa using exists_partition_conjugate_bounded (exists_partition_one_bounded hn)
    · exact exists_partition_zero hn
    · exact exists_partition_one_bounded hn
    · exact exists_partition_two_of_ge_fifteen hn
    · exact exists_partition_three_of_ge_fifteen hn

/-- **Theorem `\label{xx}`**: for $n \ge 15$, every integer in
$\bigl[-\binom{\lfloor (n - 15) / 3 \rfloor}{2}, \binom{\lfloor (n - 15) / 3 \rfloor}{2}\bigr]$
is an eigenvalue of $\mathrm{Cay}(S_n, T_n)$. -/
theorem theorem_xx {n : ℕ} (hn : 15 ≤ n) {k : ℤ}
    (hk1 : -(((n - 15) / 3).choose 2 : ℤ) ≤ k) (hk2 : k ≤ (((n - 15) / 3).choose 2 : ℤ)) :
    isEigenvalue n k := by
  obtain ⟨lam, hlam, _, _⟩ := exists_partition_xx hn hk1 hk2
  exact isEigenvalue_of_partition_eq lam hlam

/-! ### 3. Section 4: Row-Shifting Lemma (`\label{l}`) and Main Conjecture Theorem (`\label{c}`) -/

/-- **Lemma `\label{l}`** (Kravchuk): for every partition $\lambda = (\lambda_1, \dots, \lambda_k)
\vdash n$ ($n \ge 1$), setting $\lambda_1 = Y(\lambda).\mathrm{rowLen}\ 0$, the tail partition
$\lambda' = (\lambda_2, \dots, \lambda_k) \vdash n - \lambda_1$ satisfies
$\rho_\lambda = \rho_{\lambda'} + \binom{\lambda_1}{2} - (n - \lambda_1)$. -/
theorem lemma_l {n : ℕ} (hn : 1 ≤ n) (lam : n.Partition) :
    let l₁ := (YoungDiagram.ofPartition lam).rowLen 0
    1 ≤ l₁ ∧ l₁ ≤ n ∧
      ∃ lam' : (n - l₁).Partition,
        (YoungDiagram.ofPartition lam').rowLens = (YoungDiagram.ofPartition lam).rowLens.tail ∧
          lam.totalContent = lam'.totalContent + (l₁.choose 2 : ℤ) - ((n - l₁ : ℕ) : ℤ) :=
  Nat.Partition.exists_tail_row_totalContent hn lam

/-- Prepending form of **Lemma `\label{l}`**: if $\lambda' \vdash m$ has first row at most
$\lambda_1$ with $\lambda_1 \ge 1$ and $\lambda_1 + m = n$, then there exists $\lambda \vdash n$
with $\rho_\lambda = \rho_{\lambda'} + \binom{\lambda_1}{2} - m$. -/
theorem lemma_l_prepend {n m l₁ : ℕ} (hl₁ : 1 ≤ l₁) (hadd : l₁ + m = n) (lam' : m.Partition)
    (hrow : (YoungDiagram.ofPartition lam').rowLen 0 ≤ l₁) :
    ∃ lam : n.Partition,
      lam.totalContent = lam'.totalContent + (l₁.choose 2 : ℤ) - (m : ℤ) := by
  subst hadd
  obtain ⟨lam, _, htot⟩ := Nat.Partition.exists_prepend_row_totalContent hl₁ lam' hrow
  exact ⟨lam, htot⟩

private theorem section4_lower_shift_le {n : ℕ} (hn : 76 ≤ n) :
    -((((n - n / 3 - 15) / 3).choose 2 : ℤ)) + ((n / 3).choose 2 : ℤ) -
      ((n - n / 3 : ℕ) : ℤ) ≤ (((n - 15) / 3).choose 2 : ℤ) := by
  rcases (show n = 76 ∨ n = 77 ∨ n = 78 ∨ n = 79 ∨ n = 80 ∨ 81 ≤ n by omega) with
    rfl | rfl | rfl | rfl | rfl | hn81
  · decide
  · decide
  · decide
  · decide
  · decide
  · suffices h2 :
        2 * (-((((n - n / 3 - 15) / 3).choose 2 : ℤ)) + ((n / 3).choose 2 : ℤ) -
          ((n - n / 3 : ℕ) : ℤ)) ≤ 2 * (((n - 15) / 3).choose 2 : ℤ) by linarith
    have hc1 := two_mul_choose_two_main ((n - n / 3 - 15) / 3)
    have hc2 := two_mul_choose_two_main (n / 3)
    have hc3 := two_mul_choose_two_main ((n - 15) / 3)
    set q : ℤ := (n : ℤ) / 9
    have hq : 9 ≤ q := by omega
    have hsq : 0 ≤ (q - 9) * (q - 9) := mul_self_nonneg (q - 9)
    ring_nf at hsq
    rcases (show n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨
        n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 by omega) with
      h0 | h1 | h2m | h3 | h4 | h5 | h6 | h7 | h8
    · have e1 : (((n - n / 3 - 15) / 3 : ℕ) : ℤ) = 2 * q - 5 := by omega
      have e2 : ((n / 3 : ℕ) : ℤ) = 3 * q := by omega
      have e3 : ((n - n / 3 : ℕ) : ℤ) = 6 * q := by omega
      have e4 : (((n - 15) / 3 : ℕ) : ℤ) = 3 * q - 5 := by omega
      rw [e1] at hc1; rw [e2] at hc2; rw [e4] at hc3; rw [e3]
      ring_nf at hc1 hc2 hc3; linarith
    · have e1 : (((n - n / 3 - 15) / 3 : ℕ) : ℤ) = 2 * q - 5 := by omega
      have e2 : ((n / 3 : ℕ) : ℤ) = 3 * q := by omega
      have e3 : ((n - n / 3 : ℕ) : ℤ) = 6 * q + 1 := by omega
      have e4 : (((n - 15) / 3 : ℕ) : ℤ) = 3 * q - 5 := by omega
      rw [e1] at hc1; rw [e2] at hc2; rw [e4] at hc3; rw [e3]
      ring_nf at hc1 hc2 hc3; linarith
    · have e1 : (((n - n / 3 - 15) / 3 : ℕ) : ℤ) = 2 * q - 5 := by omega
      have e2 : ((n / 3 : ℕ) : ℤ) = 3 * q := by omega
      have e3 : ((n - n / 3 : ℕ) : ℤ) = 6 * q + 2 := by omega
      have e4 : (((n - 15) / 3 : ℕ) : ℤ) = 3 * q - 5 := by omega
      rw [e1] at hc1; rw [e2] at hc2; rw [e4] at hc3; rw [e3]
      ring_nf at hc1 hc2 hc3; linarith
    · have e1 : (((n - n / 3 - 15) / 3 : ℕ) : ℤ) = 2 * q - 5 := by omega
      have e2 : ((n / 3 : ℕ) : ℤ) = 3 * q + 1 := by omega
      have e3 : ((n - n / 3 : ℕ) : ℤ) = 6 * q + 2 := by omega
      have e4 : (((n - 15) / 3 : ℕ) : ℤ) = 3 * q - 4 := by omega
      rw [e1] at hc1; rw [e2] at hc2; rw [e4] at hc3; rw [e3]
      ring_nf at hc1 hc2 hc3; linarith
    · have e1 : (((n - n / 3 - 15) / 3 : ℕ) : ℤ) = 2 * q - 4 := by omega
      have e2 : ((n / 3 : ℕ) : ℤ) = 3 * q + 1 := by omega
      have e3 : ((n - n / 3 : ℕ) : ℤ) = 6 * q + 3 := by omega
      have e4 : (((n - 15) / 3 : ℕ) : ℤ) = 3 * q - 4 := by omega
      rw [e1] at hc1; rw [e2] at hc2; rw [e4] at hc3; rw [e3]
      ring_nf at hc1 hc2 hc3; linarith
    · have e1 : (((n - n / 3 - 15) / 3 : ℕ) : ℤ) = 2 * q - 4 := by omega
      have e2 : ((n / 3 : ℕ) : ℤ) = 3 * q + 1 := by omega
      have e3 : ((n - n / 3 : ℕ) : ℤ) = 6 * q + 4 := by omega
      have e4 : (((n - 15) / 3 : ℕ) : ℤ) = 3 * q - 4 := by omega
      rw [e1] at hc1; rw [e2] at hc2; rw [e4] at hc3; rw [e3]
      ring_nf at hc1 hc2 hc3; linarith
    · have e1 : (((n - n / 3 - 15) / 3 : ℕ) : ℤ) = 2 * q - 4 := by omega
      have e2 : ((n / 3 : ℕ) : ℤ) = 3 * q + 2 := by omega
      have e3 : ((n - n / 3 : ℕ) : ℤ) = 6 * q + 4 := by omega
      have e4 : (((n - 15) / 3 : ℕ) : ℤ) = 3 * q - 3 := by omega
      rw [e1] at hc1; rw [e2] at hc2; rw [e4] at hc3; rw [e3]
      ring_nf at hc1 hc2 hc3; linarith
    · have e1 : (((n - n / 3 - 15) / 3 : ℕ) : ℤ) = 2 * q - 4 := by omega
      have e2 : ((n / 3 : ℕ) : ℤ) = 3 * q + 2 := by omega
      have e3 : ((n - n / 3 : ℕ) : ℤ) = 6 * q + 5 := by omega
      have e4 : (((n - 15) / 3 : ℕ) : ℤ) = 3 * q - 3 := by omega
      rw [e1] at hc1; rw [e2] at hc2; rw [e4] at hc3; rw [e3]
      ring_nf at hc1 hc2 hc3; linarith
    · have e1 : (((n - n / 3 - 15) / 3 : ℕ) : ℤ) = 2 * q - 3 := by omega
      have e2 : ((n / 3 : ℕ) : ℤ) = 3 * q + 2 := by omega
      have e3 : ((n - n / 3 : ℕ) : ℤ) = 6 * q + 6 := by omega
      have e4 : (((n - 15) / 3 : ℕ) : ℤ) = 3 * q - 3 := by omega
      rw [e1] at hc1; rw [e2] at hc2; rw [e4] at hc3; rw [e3]
      ring_nf at hc1 hc2 hc3; linarith

private theorem section4_upper_shift_ge {n : ℕ} (hn : 76 ≤ n) :
    ((n / 3).choose 2 : ℤ) ≤
      (((n - n / 3 - 15) / 3).choose 2 : ℤ) + ((n / 3).choose 2 : ℤ) -
        ((n - n / 3 : ℕ) : ℤ) := by
  rcases (show n = 76 ∨ n = 77 ∨ n = 78 ∨ n = 79 ∨ n = 80 ∨ 81 ≤ n by omega) with
    rfl | rfl | rfl | rfl | rfl | hn81
  · decide
  · decide
  · decide
  · decide
  · decide
  · suffices h2 :
        2 * ((n - n / 3 : ℕ) : ℤ) ≤ 2 * (((n - n / 3 - 15) / 3).choose 2 : ℤ) by linarith
    have hc1 := two_mul_choose_two_main ((n - n / 3 - 15) / 3)
    set q : ℤ := (n : ℤ) / 9
    have hq : 9 ≤ q := by omega
    have hsq : 0 ≤ (q - 9) * (q - 9) := mul_self_nonneg (q - 9)
    ring_nf at hsq
    rcases (show n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨
        n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 by omega) with
      h0 | h1 | h2m | h3 | h4 | h5 | h6 | h7 | h8
    · have e1 : (((n - n / 3 - 15) / 3 : ℕ) : ℤ) = 2 * q - 5 := by omega
      have e3 : ((n - n / 3 : ℕ) : ℤ) = 6 * q := by omega
      rw [e1] at hc1; rw [e3]; ring_nf at hc1; linarith
    · have e1 : (((n - n / 3 - 15) / 3 : ℕ) : ℤ) = 2 * q - 5 := by omega
      have e3 : ((n - n / 3 : ℕ) : ℤ) = 6 * q + 1 := by omega
      rw [e1] at hc1; rw [e3]; ring_nf at hc1; linarith
    · have e1 : (((n - n / 3 - 15) / 3 : ℕ) : ℤ) = 2 * q - 5 := by omega
      have e3 : ((n - n / 3 : ℕ) : ℤ) = 6 * q + 2 := by omega
      rw [e1] at hc1; rw [e3]; ring_nf at hc1; linarith
    · have e1 : (((n - n / 3 - 15) / 3 : ℕ) : ℤ) = 2 * q - 5 := by omega
      have e3 : ((n - n / 3 : ℕ) : ℤ) = 6 * q + 2 := by omega
      rw [e1] at hc1; rw [e3]; ring_nf at hc1; linarith
    · have e1 : (((n - n / 3 - 15) / 3 : ℕ) : ℤ) = 2 * q - 4 := by omega
      have e3 : ((n - n / 3 : ℕ) : ℤ) = 6 * q + 3 := by omega
      rw [e1] at hc1; rw [e3]; ring_nf at hc1; linarith
    · have e1 : (((n - n / 3 - 15) / 3 : ℕ) : ℤ) = 2 * q - 4 := by omega
      have e3 : ((n - n / 3 : ℕ) : ℤ) = 6 * q + 4 := by omega
      rw [e1] at hc1; rw [e3]; ring_nf at hc1; linarith
    · have e1 : (((n - n / 3 - 15) / 3 : ℕ) : ℤ) = 2 * q - 4 := by omega
      have e3 : ((n - n / 3 : ℕ) : ℤ) = 6 * q + 4 := by omega
      rw [e1] at hc1; rw [e3]; ring_nf at hc1; linarith
    · have e1 : (((n - n / 3 - 15) / 3 : ℕ) : ℤ) = 2 * q - 4 := by omega
      have e3 : ((n - n / 3 : ℕ) : ℤ) = 6 * q + 5 := by omega
      rw [e1] at hc1; rw [e3]; ring_nf at hc1; linarith
    · have e1 : (((n - n / 3 - 15) / 3 : ℕ) : ℤ) = 2 * q - 3 := by omega
      have e3 : ((n - n / 3 : ℕ) : ℤ) = 6 * q + 6 := by omega
      rw [e1] at hc1; rw [e3]; ring_nf at hc1; linarith

/-- **Section 4 gap-bridging interval theorem** (lines 763–776): for $n \ge 76$, every integer in
$\bigl[\binom{\lfloor (n - 15) / 3 \rfloor}{2}, \binom{\lfloor n / 3 \rfloor}{2}\bigr]$ is an
eigenvalue of $\mathrm{Cay}(S_n, T_n)$ obtained by prepending $\lambda_1 = \lfloor n / 3 \rfloor$
to a bounded partition of $n' = n - \lambda_1$. -/
theorem section4_middle_segment {n : ℕ} (hn : 76 ≤ n) {k : ℤ}
    (hk1 : (((n - 15) / 3).choose 2 : ℤ) ≤ k) (hk2 : k ≤ ((n / 3).choose 2 : ℤ)) :
    isEigenvalue n k := by
  set l₁ := n / 3
  set n' := n - l₁
  have hlo := section4_lower_shift_le hn
  have hhi := section4_upper_shift_ge hn
  set r : ℤ := k - ((l₁.choose 2 : ℤ) - (n' : ℤ))
  have hr1 : -(((n' - 15) / 3).choose 2 : ℤ) ≤ r := by linarith
  have hr2 : r ≤ (((n' - 15) / 3).choose 2 : ℤ) := by linarith
  obtain ⟨lam', htot', hrow', _⟩ := exists_partition_x (n := n') (by omega) hr1 hr2
  have hrow_l₁ : (YoungDiagram.ofPartition lam').rowLen 0 ≤ l₁ := le_trans hrow' (by omega)
  obtain ⟨lam, htot⟩ := lemma_l_prepend (n := n) (by omega) (by omega) lam' hrow_l₁
  refine isEigenvalue_of_partition_eq lam ?_
  linarith

/-- **Theorem `\label{c}` (Main Theorem)**: for $n \ge 76$, all integers in the interval
$\bigl[-\binom{\lfloor (2n + 1) / 3 \rfloor}{2}, \binom{\lfloor (2n + 1) / 3 \rfloor}{2}\bigr]$
are eigenvalues of $\mathrm{Cay}(S_n, T_n)$. -/
theorem theorem_c {n : ℕ} (hn : 76 ≤ n) {k : ℤ}
    (hk1 : -(((2 * n + 1) / 3).choose 2 : ℤ) ≤ k)
    (hk2 : k ≤ (((2 * n + 1) / 3).choose 2 : ℤ)) :
    isEigenvalue n k := by
  refine isEigenvalue_of_nonneg_of_forall_nonneg n (((2 * n + 1) / 3).choose 2 : ℤ) ?_ hk1 hk2
  intro c hc0 hc_hi
  by_cases h1 : c ≤ (((n - 15) / 3).choose 2 : ℤ)
  · exact theorem_x (by omega) (by linarith) h1
  · by_cases h2 : c ≤ ((n / 3).choose 2 : ℤ)
    · exact section4_middle_segment hn (by omega) h2
    · exact SimpleGraph.mem_spectrumMultiset_transpositionGraph_upper_band (by omega)
        (Or.inr ⟨by omega, hc_hi⟩)

/-- Direct canonical-carrier statement of **Theorem `\label{c}`** on
`(SimpleGraph.transpositionGraph n).spectrumMultiset` (`SimpleGraph (Equiv.Perm (Fin n))`). -/
theorem mem_spectrumMultiset_transpositionGraph_conjecture {n : ℕ} (hn : 76 ≤ n) {k : ℤ}
    (hk1 : -(((2 * n + 1) / 3).choose 2 : ℤ) ≤ k)
    (hk2 : k ≤ (((2 * n + 1) / 3).choose 2 : ℤ)) :
    (k : ℝ) ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset :=
  theorem_c hn hk1 hk2

/-- **Conjecture 1.1** (Kravchuk's conjecture on the eigenvalues of the transposition graph,
resolved unconditionally with threshold $n_0 = 76$): there exists $n_0 \in \mathbb{N}$ such that
for all $n \ge n_0$, every integer in
$\bigl[-\binom{\lfloor (2n + 1) / 3 \rfloor}{2}, \binom{\lfloor (2n + 1) / 3 \rfloor}{2}\bigr]$
belongs to `(SimpleGraph.transpositionGraph n).spectrumMultiset`. -/
theorem conjecture_kravchuk :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ k : ℤ,
        -(((2 * n + 1) / 3).choose 2 : ℤ) ≤ k →
        k ≤ (((2 * n + 1) / 3).choose 2 : ℤ) →
        (k : ℝ) ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset :=
  ⟨76, fun _ hn _ hk1 hk2 ↦ mem_spectrumMultiset_transpositionGraph_conjecture hn hk1 hk2⟩

end Papers.arxiv_2506_14419
