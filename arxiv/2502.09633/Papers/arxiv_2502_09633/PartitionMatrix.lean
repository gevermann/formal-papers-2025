module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas L. Curtright, "Bernoulli
   Partitions", arXiv:2502.09633, https://arxiv.org/abs/2502.09633. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09633.SincIdentity
public import Mathlib.Data.Matrix.Basic

import PaperLib.NumberTheory.BernoulliPolynomial.EvenBounds
import PaperLib.NumberTheory.BernoulliPolynomial.SunDuality

/-!
# Triangular Matrix Formulation and Exact Inverse $\mathbf{B} = \mathbf{M}^{-1}\mathbf{1}$

This module formalizes the triangular matrix formulation and explicit inverse in
Thomas L. Curtright's preprint *Bernoulli Partitions* (`arXiv:2502.09633`, lines 287–345):

* the lower-triangular rational matrix $\mathbf{M}_{m,n} = 2(-1)^{m+1} \binom{2n-1}{m}
  \binom{2m+1}{2n}$ (`partitionMatrixEntry`), its finite principal blocks `partitionMatrixFin N`,
  and the infinite/finite matrix equations $\mathbf{1} = \mathbf{M} \cdot \mathbf{B}$;
* the explicit inverse matrix $\mathbf{M}^{-1}$ (`partitionMatrixInvEntry`,
  `partitionMatrixInvFin N`), two-sided matrix inverse proofs $\mathbf{M}_N \mathbf{M}_N^{-1} = I =
  \mathbf{M}_N^{-1} \mathbf{M}_N$, and $\mathbf{B} = \mathbf{M}^{-1} \cdot \mathbf{1}$;
* unsigned Bernoulli partitions $b_m(n) = |\mathbf{M}_{m,n}^{-1}|$ (see
  `Papers.arxiv_2502_09633.ConcretePartitions` for the explicit $6 \times 6$ matrices and first
  ten partitions, and `Papers.arxiv_2502_09633.RecurrencePolynomials` for Equations `(5)`–`(7)`).

## Main declarations

* `Papers.arxiv_2502_09633.partitionMatrixEntry`,
  `Papers.arxiv_2502_09633.partitionMatrixFin`,
  `Papers.arxiv_2502_09633.partitionMatrixInvEntry`,
  `Papers.arxiv_2502_09633.partitionMatrixInvFin`,
  `Papers.arxiv_2502_09633.bernoulliPartition`: matrix entries $\mathbf{M}_{m,n}$, finite
  blocks $\mathbf{M}_N$, inverse entries $\mathbf{M}_{m,n}^{-1}$, inverse blocks
  $\mathbf{M}_N^{-1}$, and unsigned Bernoulli partitions $b_m(n)$.
* `Papers.arxiv_2502_09633.partitionMatrix_mul_bernoulli_eq_one`,
  `Papers.arxiv_2502_09633.partitionMatrixFin_mulVec_bernoulli`: infinite and finite matrix
  equations $\mathbf{1} = \mathbf{M} \cdot \mathbf{B}$.
* `Papers.arxiv_2502_09633.partitionMatrix_mul_inv_eq_ite`,
  `Papers.arxiv_2502_09633.partitionMatrixFin_mul_inv`,
  `Papers.arxiv_2502_09633.partitionMatrixFin_inv_mul`,
  `Papers.arxiv_2502_09633.inv_partitionMatrixFin_eq`,
  `Papers.arxiv_2502_09633.partitionMatrixInv_mul_one_eq_bernoulli`,
  `Papers.arxiv_2502_09633.partitionMatrixInv_mul_one_eq_bernoulli_ge_two`: exact matrix inverse
  and solution $\mathbf{B} = \mathbf{M}^{-1} \cdot \mathbf{1}$.

## Source correspondence

* `main.tex` (`arXiv:2502.09633`, lines 287–345):
  - Infinite matrix $\mathbf{M}$ and $\mathbf{1} = \mathbf{M} \cdot \mathbf{B}$ (lines 287–292):
    `partitionMatrixEntry`, `partitionMatrixFin`, `partitionMatrix_mul_bernoulli_eq_one`,
    `partitionMatrixFin_mulVec_bernoulli`.
  - Exact inverse $\mathbf{M}^{-1}$ and $\mathbf{B} = \mathbf{M}^{-1} \cdot \mathbf{1}$ (lines
    292–296, 339–345): `partitionMatrixInvEntry`, `partitionMatrixInvFin`,
    `partitionMatrix_mul_inv_eq_ite`, `partitionMatrixFin_mul_inv`, `partitionMatrixFin_inv_mul`,
    `partitionMatrixInv_mul_one_eq_bernoulli`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_09633

open Finset Matrix Polynomial
open scoped Nat BigOperators

/-! ### Matrix definitions, triangular support, and infinite linear system 1 = M · B -/

/-- Entry $\mathbf{M}_{m, n}$ (1-indexed for $m, n \ge 1$, zero if $m = 0$ or $n = 0$) of the
lower-triangular matrix
$$\mathbf{M}_{m, n} = 2(-1)^{m+1} \binom{2n - 1}{m} \binom{2m + 1}{2n}.$$ -/
def partitionMatrixEntry (m n : ℕ) : ℚ :=
  if m = 0 ∨ n = 0 then 0
  else 2 * (-1 : ℚ) ^ (m + 1) * ((2 * n - 1).choose m : ℚ) * ((2 * m + 1).choose (2 * n) : ℚ)

/-- Definitional expansion of `partitionMatrixEntry`. -/
theorem partitionMatrixEntry_def (m n : ℕ) :
    partitionMatrixEntry m n =
      if m = 0 ∨ n = 0 then 0
      else 2 * (-1 : ℚ) ^ (m + 1) * ((2 * n - 1).choose m : ℚ) *
        ((2 * m + 1).choose (2 * n) : ℚ) := rfl

/-- Leading $N \times N$ principal block of $\mathbf{M}$ (indexed by `Fin N` via $i \mapsto i + 1$,
$j \mapsto j + 1$). -/
def partitionMatrixFin (N : ℕ) : Matrix (Fin N) (Fin N) ℚ :=
  Matrix.of fun i j ↦ partitionMatrixEntry (i.1 + 1) (j.1 + 1)

/-- Entry evaluation lemma for `partitionMatrixFin`. -/
@[simp]
theorem partitionMatrixFin_apply (N : ℕ) (i j : Fin N) :
    partitionMatrixFin N i j = partitionMatrixEntry (i.1 + 1) (j.1 + 1) := rfl

/-- Explicit entry $\mathbf{M}_{m, n}^{-1}$ (1-indexed for $m, n \ge 1$) of the inverse
lower-triangular matrix: $0$ if $m = 0$, $n = 0$, or $m < n$; $\frac{1}{6} \delta_{m, 1}$ if
$n = 1$; and for $2 \le n \le m$,
$$\mathbf{M}_{m, n}^{-1} = -\frac{(n - 2)!}{4(4n^2 - 1)(2n - 3)!}
\sum_{k=0}^{\lfloor n/2 \rfloor - 1} \frac{(2n - 3 - 2k)^{\underline{n-1}}}{(2k + 1)!}
\frac{(2m)!}{(2m - 2k - 2)!} B_{2m - 2k - 2}.$$ -/
def partitionMatrixInvEntry (m n : ℕ) : ℚ :=
  if m = 0 ∨ n = 0 ∨ m < n then 0
  else if n = 1 then if m = 1 then 1 / 6 else 0
  else
    -((n - 2)! : ℚ) / (4 * (4 * (n : ℚ) ^ 2 - 1) * ((2 * n - 3)! : ℚ)) *
      ∑ k ∈ Finset.range (n / 2),
        (((2 * n - 3 - 2 * k).descFactorial (n - 1) : ℕ) : ℚ) / (((2 * k + 1)! : ℕ) : ℚ) *
          (((2 * m)! : ℕ) : ℚ) / (((2 * m - 2 * k - 2)! : ℕ) : ℚ) *
            _root_.bernoulli (2 * m - 2 * k - 2)

/-- Definitional expansion of `partitionMatrixInvEntry`. -/
theorem partitionMatrixInvEntry_def (m n : ℕ) :
    partitionMatrixInvEntry m n =
      if m = 0 ∨ n = 0 ∨ m < n then 0
      else if n = 1 then if m = 1 then 1 / 6 else 0
      else
        -((n - 2)! : ℚ) / (4 * (4 * (n : ℚ) ^ 2 - 1) * ((2 * n - 3)! : ℚ)) *
          ∑ k ∈ Finset.range (n / 2),
            (((2 * n - 3 - 2 * k).descFactorial (n - 1) : ℕ) : ℚ) / (((2 * k + 1)! : ℕ) : ℚ) *
              (((2 * m)! : ℕ) : ℚ) / (((2 * m - 2 * k - 2)! : ℕ) : ℚ) *
                _root_.bernoulli (2 * m - 2 * k - 2) := rfl

/-- Leading $N \times N$ principal block of $\mathbf{M}^{-1}$ (indexed by `Fin N` via
$i \mapsto i + 1$, $j \mapsto j + 1$). -/
def partitionMatrixInvFin (N : ℕ) : Matrix (Fin N) (Fin N) ℚ :=
  Matrix.of fun i j ↦ partitionMatrixInvEntry (i.1 + 1) (j.1 + 1)

/-- Entry evaluation lemma for `partitionMatrixInvFin`. -/
@[simp]
theorem partitionMatrixInvFin_apply (N : ℕ) (i j : Fin N) :
    partitionMatrixInvFin N i j = partitionMatrixInvEntry (i.1 + 1) (j.1 + 1) := rfl

/-- Unsigned Bernoulli partition entry $b_m(n) = |\mathbf{M}_{m, n}^{-1}| \in \mathbb{Q}$. -/
def bernoulliPartition (m n : ℕ) : ℚ := |partitionMatrixInvEntry m n|

/-- Definitional expansion of `bernoulliPartition`. -/
theorem bernoulliPartition_def (m n : ℕ) :
    bernoulliPartition m n = |partitionMatrixInvEntry m n| := rfl

/-- Nonnegativity of every unsigned Bernoulli partition entry $b_m(n) \ge 0$. -/
theorem bernoulliPartition_nonneg (m n : ℕ) : 0 ≤ bernoulliPartition m n :=
  abs_nonneg _

/-- Lower triangularity of $\mathbf{M}$: $\mathbf{M}_{m, n} = 0$ whenever $m < n$. -/
theorem partitionMatrixEntry_eq_zero_of_lt {m n : ℕ} (hmn : m < n) :
    partitionMatrixEntry m n = 0 := by
  rw [partitionMatrixEntry_def]
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega : 2 * m + 1 < 2 * n)]
    simp

/-- Inner band vanishing of $\mathbf{M}$: $\mathbf{M}_{m, n} = 0$ whenever $1 \le m$ and
$2n \le m$. -/
theorem partitionMatrixEntry_eq_zero_of_two_mul_le {m n : ℕ} (hm : 1 ≤ m) (h2n : 2 * n ≤ m) :
    partitionMatrixEntry m n = 0 := by
  rw [partitionMatrixEntry_def]
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega : 2 * n - 1 < m)]
    simp

/-- Vanishing of the first column of $\mathbf{M}$ below the top-left entry: $\mathbf{M}_{m, 1} =
0$ for all $m \ge 2$. -/
theorem partitionMatrixEntry_col_one_eq_zero {m : ℕ} (hm : 2 ≤ m) :
    partitionMatrixEntry m 1 = 0 :=
  partitionMatrixEntry_eq_zero_of_two_mul_le (by omega) (by omega)

/-- Top-left entry $\mathbf{M}_{1, 1} = 6$. -/
theorem partitionMatrixEntry_one_one : partitionMatrixEntry 1 1 = 6 := by
  rw [partitionMatrixEntry_def]
  norm_num

/-- Lower triangularity of $\mathbf{M}^{-1}$: $\mathbf{M}_{m, n}^{-1} = 0$ whenever $m < n$. -/
theorem partitionMatrixInvEntry_eq_zero_of_lt {m n : ℕ} (hmn : m < n) :
    partitionMatrixInvEntry m n = 0 := by
  rw [partitionMatrixInvEntry_def, ite_eq_left (by omega)]

/-- Vanishing of the first column of $\mathbf{M}^{-1}$ below the top-left entry:
$\mathbf{M}_{m, 1}^{-1} = 0$ for all $m \ge 2$. -/
theorem partitionMatrixInvEntry_col_one_eq_zero {m : ℕ} (hm : 2 ≤ m) :
    partitionMatrixInvEntry m 1 = 0 := by
  simp only [partitionMatrixInvEntry_def]
  split_ifs <;> first | rfl | omega

/-- Top-left inverse entry $\mathbf{M}_{1, 1}^{-1} = 1 / 6$. -/
theorem partitionMatrixInvEntry_one_one : partitionMatrixInvEntry 1 1 = 1 / 6 := by
  rw [partitionMatrixInvEntry_def]
  norm_num

/-- Vanishing of $b_m(n)$ above the diagonal ($m < n$). -/
theorem bernoulliPartition_eq_zero_of_lt {m n : ℕ} (hmn : m < n) :
    bernoulliPartition m n = 0 := by
  rw [bernoulliPartition_def, partitionMatrixInvEntry_eq_zero_of_lt hmn, abs_zero]

/-- Vanishing of the first column of $b_m(1)$ for all $m \ge 2$. -/
theorem bernoulliPartition_col_one_eq_zero {m : ℕ} (hm : 2 ≤ m) :
    bernoulliPartition m 1 = 0 := by
  rw [bernoulliPartition_def, partitionMatrixInvEntry_col_one_eq_zero hm, abs_zero]

private lemma partitionMatrixEntry_mul_bernoulli_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hlt : m < 2 * n) (h2n : 2 * n ≤ 2 * m) :
    partitionMatrixEntry m n * _root_.bernoulli (2 * n) =
      (-1 : ℚ) ^ (m + 1) * (4 * (m : ℚ) + 2) *
        (((2 * m)! : ℚ) / ((m ! : ℚ) * (((2 * n - m - 1)! : ℚ) * ((2 * m + 1 - 2 * n)! : ℚ)))) *
        dividedBernoulli (2 * n) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * n - 1)
  rw [show (2 * n - 1) - m = 2 * n - m - 1 by omega] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * n ≤ 2 * m + 1)
  have h1q : (((2 * n - 1).choose m : ℕ) : ℚ) * ((m ! : ℚ) * ((2 * n - m - 1)! : ℚ)) =
      ((2 * n - 1)! : ℚ) := by
    exact_mod_cast (mul_assoc ((2 * n - 1).choose m) (m !) (2 * n - m - 1)!).symm.trans h1
  have h2q : (((2 * m + 1).choose (2 * n) : ℕ) : ℚ) *
      (((2 * n)! : ℚ) * ((2 * m + 1 - 2 * n)! : ℚ)) = ((2 * m + 1)! : ℚ) := by
    exact_mod_cast (mul_assoc ((2 * m + 1).choose (2 * n)) ((2 * n)!)
      (2 * m + 1 - 2 * n)!).symm.trans h2
  have h2n_eq : ((2 * n)! : ℚ) = (2 * (n : ℚ)) * ((2 * n - 1)! : ℚ) := by
    have hnat : (2 * n)! = (2 * n) * (2 * n - 1)! := by
      have hsucc : (2 * n - 1 + 1)! = (2 * n - 1 + 1) * (2 * n - 1)! := Nat.factorial_succ _
      rwa [show 2 * n - 1 + 1 = 2 * n by omega] at hsucc
    exact_mod_cast hnat
  have h2m_eq : ((2 * m + 1)! : ℚ) = (2 * (m : ℚ) + 1) * ((2 * m)! : ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hm_ne : (m ! : ℚ) ≠ 0 := by positivity
  have h2n_ne : ((2 * n - 1)! : ℚ) ≠ 0 := by positivity
  have hn_ne : (2 * (n : ℚ)) ≠ 0 := by positivity
  have hsub1_ne : ((2 * n - m - 1)! : ℚ) ≠ 0 := by positivity
  have hsub2_ne : ((2 * m + 1 - 2 * n)! : ℚ) ≠ 0 := by positivity
  have hc1 : (((2 * n - 1).choose m : ℕ) : ℚ) =
      ((2 * n - 1)! : ℚ) / ((m ! : ℚ) * ((2 * n - m - 1)! : ℚ)) := by
    rw [eq_div_iff (mul_ne_zero hm_ne hsub1_ne)]
    exact h1q
  have hc2 : (((2 * m + 1).choose (2 * n) : ℕ) : ℚ) =
      ((2 * m + 1)! : ℚ) / (((2 * n)! : ℚ) * ((2 * m + 1 - 2 * n)! : ℚ)) := by
    rw [eq_div_iff (mul_ne_zero (by positivity : ((2 * n)! : ℚ) ≠ 0) hsub2_ne)]
    exact h2q
  rw [partitionMatrixEntry_def]
  split_ifs with h0
  · exfalso; omega
  · rw [dividedBernoulli_def, hc1, hc2, h2n_eq, h2m_eq]
    push_cast
    field_simp [hm_ne, h2n_ne, hn_ne, hsub1_ne, hsub2_ne]
    ring

/-- **Infinite matrix equation $\mathbf{1} = \mathbf{M} \cdot \mathbf{B}$**: for every row
$m \ge 1$,
$$\sum_{n = 1}^m \mathbf{M}_{m, n} B_{2n} = 1.$$ -/
theorem partitionMatrix_mul_bernoulli_eq_one {m : ℕ} (hm : 1 ≤ m) :
    ∑ n ∈ Finset.Icc 1 m, partitionMatrixEntry m n * _root_.bernoulli (2 * n) = 1 := by
  have hid := finite_bernoulli_trinomial_identity hm
  let g : ℕ → ℚ := fun r ↦
    (-1 : ℚ) ^ (m + 1) * (4 * (m : ℚ) + 2) *
      (((2 * m)! : ℚ) / ((m ! : ℚ) * (((r - m - 1)! : ℚ) * ((2 * m + 1 - r)! : ℚ)))) *
      dividedBernoulli r
  have hg_odd : ∀ r ∈ Finset.Icc (m + 1) (2 * m + 1), r % 2 = 1 → g r = 0 := by
    intro r hr hmod
    have hr_ge : m + 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hb0 : _root_.bernoulli r = 0 :=
      _root_.bernoulli_eq_zero_of_odd (Nat.odd_iff.mpr hmod) (by omega)
    simp [g, dividedBernoulli_def, hb0]
  have hshift :
      (-1 : ℚ) ^ (m + 1) * (4 * (m : ℚ) + 2) *
          ∑ k ∈ Finset.range (m + 1),
            (((2 * m)! : ℚ) / ((m ! : ℚ) * (k ! : ℚ) * ((m - k)! : ℚ))) *
              dividedBernoulli (m + k + 1) =
        ∑ r ∈ Finset.Icc (m + 1) (2 * m + 1), g r := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ m + k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro _ _ _ _ h
      omega
    · intro r hr
      rcases Finset.mem_Icc.mp hr with ⟨_, _⟩
      exact ⟨r - m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [g]
      rw [show m + k + 1 - m - 1 = k by omega, show 2 * m + 1 - (m + k + 1) = m - k by omega]
      ring
  have hsplit :
      ∑ r ∈ Finset.Icc (m + 1) (2 * m + 1), g r =
        ∑ n ∈ (Finset.Icc 1 m).filter (fun n ↦ ¬ (2 * n ≤ m)),
          partitionMatrixEntry m n * _root_.bernoulli (2 * n) := by
    have hfilter :
        ∑ r ∈ Finset.Icc (m + 1) (2 * m + 1), g r =
          ∑ r ∈ (Finset.Icc (m + 1) (2 * m + 1)).filter (fun r ↦ r % 2 = 0), g r := by
      symm
      refine Finset.sum_filter_of_ne fun r hr hne ↦ ?_
      rcases Nat.mod_two_eq_zero_or_one r with hmod | hmod
      · exact hmod
      · exact absurd (hg_odd r hr hmod) hne
    rw [hfilter]
    refine Finset.sum_bij (fun r _ ↦ r / 2) ?_ ?_ ?_ ?_
    · intro r hr
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1 with ⟨_, _⟩
      have hmod : r % 2 = 0 := (Finset.mem_filter.mp hr).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      have hm1 : r₁ % 2 = 0 := (Finset.mem_filter.mp hr₁).2
      have hm2 : r₂ % 2 = 0 := (Finset.mem_filter.mp hr₂).2
      omega
    · intro n hn
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1 with ⟨_, _⟩
      have hnot : ¬ (2 * n ≤ m) := (Finset.mem_filter.mp hn).2
      refine ⟨2 * n,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · intro r hr
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1 with ⟨_, _⟩
      have hmod : r % 2 = 0 := (Finset.mem_filter.mp hr).2
      have hr_eq : 2 * (r / 2) = r := by omega
      have heq := partitionMatrixEntry_mul_bernoulli_eq hm (by omega : 1 ≤ r / 2)
        (by omega : m < 2 * (r / 2)) (by omega : 2 * (r / 2) ≤ 2 * m)
      simpa only [g, hr_eq] using heq.symm
  have hclean :
      (∑ n ∈ (Finset.Icc 1 m).filter (fun n ↦ ¬ (2 * n ≤ m)),
          partitionMatrixEntry m n * _root_.bernoulli (2 * n)) =
        ∑ n ∈ Finset.Icc 1 m, partitionMatrixEntry m n * _root_.bernoulli (2 * n) := by
    refine Finset.sum_filter_of_ne fun n _ hne ↦ ?_
    by_contra hle
    exact hne (by rw [partitionMatrixEntry_eq_zero_of_two_mul_le hm hle, zero_mul])
  rw [← hclean, ← hsplit, ← hshift]
  exact hid

/-- Finite $N \times N$ truncation of $\mathbf{1} = \mathbf{M} \cdot \mathbf{B}$: for every
$N \in \mathbb{N}$ and row $i \in \mathrm{Fin}\,N$,
$$\sum_{j : \mathrm{Fin}\,N} (\mathbf{M}_N)_{i, j} B_{2(j + 1)} = 1.$$ -/
theorem partitionMatrixFin_mulVec_bernoulli (N : ℕ) (i : Fin N) :
    ∑ j : Fin N, partitionMatrixFin N i j * _root_.bernoulli (2 * (j.1 + 1)) = 1 := by
  have hm : 1 ≤ i.1 + 1 := by omega
  rw [← partitionMatrix_mul_bernoulli_eq_one hm]
  refine Finset.sum_bij_ne_zero (fun j _ _ ↦ j.1 + 1) ?_ ?_ ?_ ?_
  · intro j _ hne
    by_cases hle : j.1 + 1 ≤ i.1 + 1
    · exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
    · exfalso
      have h0 : partitionMatrixEntry (i.1 + 1) (j.1 + 1) = 0 :=
        partitionMatrixEntry_eq_zero_of_lt (by omega)
      simp only [partitionMatrixFin_apply, h0, zero_mul, ne_eq, not_true_eq_false] at hne
  · intro j₁ _ _ j₂ _ _ h
    exact Fin.ext (by omega)
  · intro n hn hne
    have hn' := Finset.mem_Icc.mp hn
    have hnN : n - 1 < N := by omega
    have hne' : partitionMatrixFin N i ⟨n - 1, hnN⟩ * _root_.bernoulli (2 * (n - 1 + 1)) ≠ 0 := by
      simpa [show n - 1 + 1 = n by omega] using hne
    exact ⟨⟨n - 1, hnN⟩, Finset.mem_univ _, hne', by dsimp; omega⟩
  · intro j _ _
    simp [partitionMatrixFin_apply]

/-! ### Exact two-sided matrix inverse M · M⁻¹ = I = M⁻¹ · M and B = M⁻¹ · 1 -/

private lemma bernoulliUmbralEval_comp_neg_one_sub_X (f : ℚ[X]) :
    Polynomial.bernoulliUmbralEval (f.comp (-1 - X)) = Polynomial.bernoulliUmbralEval f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.add_comp, map_add, hp, hq]
  | monomial n c =>
    have hcomp : ((Polynomial.monomial n c).comp (-1 - X) : ℚ[X]) =
        Polynomial.C (c * (-1 : ℚ) ^ n) * (X + Polynomial.C (1 : ℚ)) ^ n := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.X_pow_comp]
      have hbase : (-1 - X : ℚ[X]) = Polynomial.C (-1 : ℚ) * (X + Polynomial.C (1 : ℚ)) := by
        simp only [map_neg, map_one]
        ring
      rw [hbase, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
    rw [hcomp, ← Polynomial.smul_eq_C_mul, LinearMap.map_smul,
      Polynomial.bernoulliUmbralEval_X_add_C_pow, smul_eq_mul]
    simp only [Polynomial.bernoulliUmbralEval_monomial, Polynomial.coe_aeval_eq_eval, eq_ratCast,
      Rat.cast_id]
    have hev : (-1 : ℚ) ^ n * (Polynomial.bernoulli n).eval 1 = _root_.bernoulli n := by
      rw [Polynomial.bernoulli_eval_one]
      rcases eq_or_ne n 1 with rfl | hn1
      · norm_num
      · rw [_root_.bernoulli'_eq_bernoulli]
        rcases Nat.even_or_odd n with hev_n | hodd_n
        · simp [hev_n.neg_one_pow]
        · rcases eq_or_ne n 0 with rfl | hn0
          · simp
          · simp [_root_.bernoulli_eq_zero_of_odd hodd_n (by omega)]
    rw [mul_assoc, hev]

private lemma sum_choose_mul_choose_mul_bernoulli_eq_zero {A B M : ℕ} (hAB : A + B = 2 * M)
    (hB : B % 2 = 1) :
    ∑ s ∈ Finset.range (B + 1),
        (B.choose s : ℚ) * ((A + s).choose M : ℚ) * _root_.bernoulli s = 0 := by
  let P : ℚ[X] := ∑ s ∈ Finset.range (B + 1),
    Polynomial.C ((B.choose s : ℚ) * ((A + s).choose M : ℚ)) * Polynomial.X ^ s
  have hP_eval :
      Polynomial.bernoulliUmbralEval P =
        ∑ s ∈ Finset.range (B + 1),
          (B.choose s : ℚ) * ((A + s).choose M : ℚ) * _root_.bernoulli s := by
    dsimp only [P]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul, LinearMap.map_smul,
      Polynomial.bernoulliUmbralEval_X_pow, smul_eq_mul]
    rfl
  have hpoint : ∀ z : ℚ, P.eval (-1 - z) = -P.eval z := by
    intro z
    let S : ℚ[X] := (1 + Polynomial.X) ^ A * (1 + Polynomial.C (-1 - z) * (1 + Polynomial.X)) ^ B
    have hS1 : S.coeff M = P.eval (-1 - z) := by
      have hpow : (1 + Polynomial.C (-1 - z) * (1 + Polynomial.X) : ℚ[X]) ^ B =
          ∑ s ∈ Finset.range (B + 1),
            Polynomial.C ((B.choose s : ℚ) * (-1 - z) ^ s) * (1 + Polynomial.X) ^ s := by
        rw [add_comm 1 _, add_pow]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [one_pow, mul_one, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
          mul_right_comm _ ((1 + Polynomial.X) ^ s), ← Polynomial.C_mul,
          mul_comm ((-1 - z) ^ s)]
      have hS_exp : S = ∑ s ∈ Finset.range (B + 1),
          Polynomial.C ((B.choose s : ℚ) * (-1 - z) ^ s) * (1 + Polynomial.X) ^ (A + s) := by
        dsimp only [S]
        rw [hpow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [pow_add]
        ring
      dsimp only [P]
      rw [hS_exp]
      simp_rw [← Polynomial.lcoeff_apply, ← Polynomial.coe_evalRingHom, map_sum,
        Polynomial.lcoeff_apply, Polynomial.coe_evalRingHom]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_one_add_X_pow]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    have hS2 : S.coeff M = -P.eval z := by
      have hlin : 1 + Polynomial.C (-1 - z) * (1 + Polynomial.X) =
          (-Polynomial.X : ℚ[X]) + Polynomial.C (-z) * (1 + Polynomial.X) := by
        simp only [map_sub, map_neg, map_one]
        ring
      have hpow : (1 + Polynomial.C (-1 - z) * (1 + Polynomial.X) : ℚ[X]) ^ B =
          ∑ s ∈ Finset.range (B + 1),
            Polynomial.C ((B.choose s : ℚ) * (-1 : ℚ) ^ B * z ^ (B - s)) *
              Polynomial.X ^ s * (1 + Polynomial.X) ^ (B - s) := by
        rw [hlin, add_pow (-Polynomial.X : ℚ[X]) (Polynomial.C (-z) * (1 + Polynomial.X)) B]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsB : s ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have hneg_pow : (-Polynomial.X : ℚ[X]) ^ s =
            Polynomial.C ((-1 : ℚ) ^ s) * Polynomial.X ^ s := by
          rw [neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow]
        have hsign : (-1 : ℚ) ^ s * (-z) ^ (B - s) = (-1 : ℚ) ^ B * z ^ (B - s) := by
          have h1 : (-1 : ℚ) ^ B = (-1 : ℚ) ^ s * (-1 : ℚ) ^ (B - s) := by
            rw [← pow_add, Nat.add_sub_cancel' hsB]
          rw [neg_eq_neg_one_mul z, mul_pow, ← mul_assoc, ← h1]
        rw [hneg_pow, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
          show (Polynomial.C ((-1 : ℚ) ^ s) * Polynomial.X ^ s) *
              (Polynomial.C ((-z) ^ (B - s)) * (1 + Polynomial.X) ^ (B - s)) *
              Polynomial.C (B.choose s : ℚ) =
            (Polynomial.C ((-1 : ℚ) ^ s) * Polynomial.C ((-z) ^ (B - s)) *
              Polynomial.C (B.choose s : ℚ)) *
              Polynomial.X ^ s * (1 + Polynomial.X) ^ (B - s) by ring]
        simp only [← Polynomial.C_mul, show (-1 : ℚ) ^ s * (-z) ^ (B - s) * (B.choose s : ℚ) =
          (B.choose s : ℚ) * (-1 : ℚ) ^ B * z ^ (B - s) by rw [hsign]; ring]
      have hS_exp : S = ∑ s ∈ Finset.range (B + 1),
          Polynomial.C ((B.choose s : ℚ) * (-1 : ℚ) ^ B * z ^ (B - s)) *
            Polynomial.X ^ s * (1 + Polynomial.X) ^ (A + (B - s)) := by
        dsimp only [S]
        rw [hpow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [pow_add]
        ring
      dsimp only [P]
      rw [hS_exp]
      simp_rw [← Polynomial.lcoeff_apply, ← Polynomial.coe_evalRingHom, map_sum,
        Polynomial.lcoeff_apply, Polynomial.coe_evalRingHom]
      rw [← Finset.sum_neg_distrib]
      have hreflect :
          (∑ s ∈ Finset.range (B + 1),
              (Polynomial.C ((B.choose s : ℚ) * (-1 : ℚ) ^ B * z ^ (B - s)) *
                Polynomial.X ^ s * (1 + Polynomial.X) ^ (A + (B - s))).coeff M) =
            ∑ s ∈ Finset.range (B + 1),
              (Polynomial.C ((B.choose (B - s) : ℚ) * (-1 : ℚ) ^ B * z ^ s) *
                Polynomial.X ^ (B - s) * (1 + Polynomial.X) ^ (A + s)).coeff M := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsB : s ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [show B + 1 - 1 - s = B - s by omega, Nat.sub_sub_self hsB]
      rw [hreflect]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsB : s ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hoddB : (-1 : ℚ) ^ B = -1 := (Nat.odd_iff.mpr hB).neg_one_pow
      rw [Nat.choose_symm hsB, mul_assoc, Polynomial.coeff_C_mul]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      by_cases hBsM : B - s ≤ M
      · have hcoeff :
            ((Polynomial.X : ℚ[X]) ^ (B - s) * (1 + Polynomial.X) ^ (A + s)).coeff M =
              (((1 + Polynomial.X : ℚ[X]) ^ (A + s)).coeff (M - (B - s))) := by
          rw [Polynomial.coeff_mul, Finset.sum_eq_single (B - s, M - (B - s))
            (fun ij hij hne ↦ by
              by_cases h1 : ij.1 = B - s
              · exfalso; apply hne
                have hij' : ij.1 + ij.2 = M := Finset.mem_antidiagonal.mp hij
                ext <;> [exact h1; omega]
              · rw [Polynomial.coeff_X_pow, ite_eq_right h1, zero_mul])
            (fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot),
            Polynomial.coeff_X_pow, ite_eq_left rfl, one_mul]
        have hsym : (A + s).choose (M - (B - s)) = (A + s).choose M := by
          rw [← Nat.choose_symm (by omega : M ≤ A + s), show (A + s) - M = M - (B - s) by omega]
        rw [hcoeff, Polynomial.coeff_one_add_X_pow, hsym, hoddB]
        ring
      · have hlt : M < B - s := by omega
        have hcoeff :
            ((Polynomial.X : ℚ[X]) ^ (B - s) * (1 + Polynomial.X) ^ (A + s)).coeff M = 0 := by
          rw [Polynomial.coeff_mul]
          refine Finset.sum_eq_zero fun ij hij ↦ ?_
          have hle : ij.1 ≤ M := (Finset.mem_antidiagonal.mp hij) ▸ Nat.le_add_right _ _
          rw [Polynomial.coeff_X_pow, ite_eq_right (by omega), zero_mul]
        rw [hcoeff, mul_zero, Nat.choose_eq_zero_of_lt (by omega : A + s < M)]
        simp
    exact hS1.symm.trans hS2
  have hP_sym : P.comp (-1 - Polynomial.X) = -P := by
    refine Polynomial.funext fun z ↦ ?_
    rw [Polynomial.eval_comp, Polynomial.eval_neg]
    have hev : (-1 - Polynomial.X : ℚ[X]).eval z = -1 - z := by simp
    rw [hev]
    exact hpoint z
  have himp := congr_arg Polynomial.bernoulliUmbralEval hP_sym
  rw [bernoulliUmbralEval_comp_neg_one_sub_X, map_neg] at himp
  have hzero : Polynomial.bernoulliUmbralEval P = 0 := by linarith
  rw [← hP_eval]
  exact hzero

private lemma partitionMatrixEntry_mul_inner_sum_eq {m k : ℕ} (hk : 2 * k + 2 ≤ m) :
    ∑ j ∈ Finset.Icc (k + 1) m,
        partitionMatrixEntry m j *
          ((((2 * j)! : ℚ) / (((2 * j - 2 * k - 2)! : ℕ) : ℚ)) *
            _root_.bernoulli (2 * j - 2 * k - 2)) =
      (-1 : ℚ) ^ (m + 1) * (((2 * m + 1)! : ℚ) / (((2 * m - 2 * k - 2)! : ℕ) : ℚ)) *
        (((2 * k + 2).choose m : ℕ) : ℚ) := by
  have hm : 1 ≤ m := by omega
  let A : ℕ := 2 * k + 1
  let B : ℕ := 2 * m - 2 * k - 1
  have hAB : A + B = 2 * m := by omega
  have hB : B % 2 = 1 := by omega
  have hvan := sum_choose_mul_choose_mul_bernoulli_eq_zero hAB hB
  let f : ℕ → ℚ := fun s ↦
    (B.choose s : ℚ) * ((A + s).choose m : ℚ) * _root_.bernoulli s
  have hsplit01 :
      (∑ s ∈ Finset.range (B + 1), f s) = f 0 + f 1 + ∑ s ∈ Finset.Icc 2 B, f s := by
    have h0 : Finset.range (B + 1) = insert 0 (Finset.Icc 1 B) := by
      ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h1 : Finset.Icc 1 B = insert 1 (Finset.Icc 2 B) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h0, Finset.sum_insert (by simp), h1, Finset.sum_insert (by simp), add_assoc]
  have hf0 : f 0 = 0 := by
    have hch0 : A.choose m = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [f, hch0]
  have hf1 : f 1 = -(1 / 2 : ℚ) * (B : ℚ) * (((2 * k + 2).choose m : ℕ) : ℚ) := by
    simp only [f, Nat.choose_one_right, _root_.bernoulli_one]
    have hA1 : A + 1 = 2 * k + 2 := by omega
    rw [hA1]
    ring
  have hf_odd : ∀ s ∈ Finset.Icc 2 B, s % 2 = 1 → f s = 0 := by
    intro s hs hmod
    have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
    have hb0 : _root_.bernoulli s = 0 :=
      _root_.bernoulli_eq_zero_of_odd (Nat.odd_iff.mpr hmod) (by omega)
    simp [f, hb0]
  have hfilter :
      (∑ s ∈ Finset.Icc 2 B, f s) =
        ∑ s ∈ (Finset.Icc 2 B).filter (fun s ↦ s % 2 = 0), f s := by
    symm
    refine Finset.sum_filter_of_ne fun s hs hne ↦ ?_
    rcases Nat.mod_two_eq_zero_or_one s with hmod | hmod
    · exact hmod
    · exact absurd (hf_odd s hs hmod) hne
  have heven_bij :
      (∑ s ∈ (Finset.Icc 2 B).filter (fun s ↦ s % 2 = 0), f s) =
        ∑ j ∈ Finset.Icc (k + 2) m, f (2 * j - 2 * k - 2) := by
    refine Finset.sum_bij (fun s _ ↦ (s + 2 * k + 2) / 2) ?_ ?_ ?_ ?_
    · intro s hs
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1 with ⟨_, _⟩
      have hmod : s % 2 = 0 := (Finset.mem_filter.mp hs).2
      dsimp only [B] at *
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro s₁ hs₁ s₂ hs₂ h
      have hm1 : s₁ % 2 = 0 := (Finset.mem_filter.mp hs₁).2
      have hm2 : s₂ % 2 = 0 := (Finset.mem_filter.mp hs₂).2
      omega
    · intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨_, _⟩
      dsimp only [B] at *
      have hsub_ge : 2 ≤ 2 * j - 2 * k - 2 := by omega
      have hsub_le : 2 * j - 2 * k - 2 ≤ 2 * m - 2 * k - 1 := by omega
      have hmod : (2 * j - 2 * k - 2) % 2 = 0 := by omega
      exact ⟨2 * j - 2 * k - 2,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsub_ge, hsub_le⟩, hmod⟩, by omega⟩
    · intro s hs
      have hmod : s % 2 = 0 := (Finset.mem_filter.mp hs).2
      rw [show 2 * ((s + 2 * k + 2) / 2) - 2 * k - 2 = s by omega]
  have hsum_f_zero :
      ∑ j ∈ Finset.Icc (k + 1) m, f (2 * j - 2 * k - 2) =
        (1 / 2 : ℚ) * (B : ℚ) * (((2 * k + 2).choose m : ℕ) : ℚ) := by
    have h0 : (∑ s ∈ Finset.range (B + 1), f s) = 0 := hvan
    have hIcc_ins : Finset.Icc (k + 1) m = insert (k + 1) (Finset.Icc (k + 2) m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc_ins, Finset.sum_insert (by simp), show 2 * (k + 1) - 2 * k - 2 = 0 by omega,
      hf0, zero_add, ← heven_bij]
    rw [hsplit01, hf0, zero_add, hfilter] at h0
    linear_combination h0 - hf1
  have hterm_eq : ∀ j ∈ Finset.Icc (k + 1) m,
      partitionMatrixEntry m j *
          ((((2 * j)! : ℚ) / (((2 * j - 2 * k - 2)! : ℕ) : ℚ)) *
            _root_.bernoulli (2 * j - 2 * k - 2)) =
        2 * (-1 : ℚ) ^ (m + 1) * (((2 * m + 1)! : ℚ) / ((B ! : ℕ) : ℚ)) *
          f (2 * j - 2 * k - 2) := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨_, _⟩
    have hA_eq : A + (2 * j - 2 * k - 2) = 2 * j - 1 := by omega
    have hchB := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * j - 2 * k - 2 ≤ B)
    rw [show B - (2 * j - 2 * k - 2) = 2 * m + 1 - 2 * j by omega] at hchB
    have hchBq : ((B.choose (2 * j - 2 * k - 2) : ℕ) : ℚ) *
        ((((2 * j - 2 * k - 2)! : ℕ) : ℚ) * (((2 * m + 1 - 2 * j)! : ℕ) : ℚ)) =
        ((B ! : ℕ) : ℚ) := by
      exact_mod_cast (mul_assoc (B.choose (2 * j - 2 * k - 2))
        ((2 * j - 2 * k - 2)!) (2 * m + 1 - 2 * j)!).symm.trans hchB
    have hchM := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * j ≤ 2 * m + 1)
    have hchMq : (((2 * m + 1).choose (2 * j) : ℕ) : ℚ) *
        ((((2 * j)! : ℕ) : ℚ) * (((2 * m + 1 - 2 * j)! : ℕ) : ℚ)) =
        (((2 * m + 1)! : ℕ) : ℚ) := by
      exact_mod_cast (mul_assoc ((2 * m + 1).choose (2 * j))
        ((2 * j)!) (2 * m + 1 - 2 * j)!).symm.trans hchM
    have hB_ne : ((B ! : ℕ) : ℚ) ≠ 0 := by positivity
    have hs_ne : (((2 * j - 2 * k - 2)! : ℕ) : ℚ) ≠ 0 := by positivity
    have hr_ne : (((2 * m + 1 - 2 * j)! : ℕ) : ℚ) ≠ 0 := by positivity
    have h2j_ne : (((2 * j)! : ℕ) : ℚ) ≠ 0 := by positivity
    have hchB_div : ((B.choose (2 * j - 2 * k - 2) : ℕ) : ℚ) =
        ((B ! : ℕ) : ℚ) /
          ((((2 * j - 2 * k - 2)! : ℕ) : ℚ) * (((2 * m + 1 - 2 * j)! : ℕ) : ℚ)) := by
      rw [eq_div_iff (mul_ne_zero hs_ne hr_ne)]
      exact hchBq
    have hchM_div : (((2 * m + 1).choose (2 * j) : ℕ) : ℚ) =
        (((2 * m + 1)! : ℕ) : ℚ) / ((((2 * j)! : ℕ) : ℚ) * (((2 * m + 1 - 2 * j)! : ℕ) : ℚ)) := by
      rw [eq_div_iff (mul_ne_zero h2j_ne hr_ne)]
      exact hchMq
    dsimp only [f]
    rw [hA_eq, hchB_div, partitionMatrixEntry_def, ite_eq_right (by omega), hchM_div]
    field_simp
  rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, hsum_f_zero]
  have hB_fac : ((B ! : ℕ) : ℚ) = (B : ℚ) * (((2 * m - 2 * k - 2)! : ℕ) : ℚ) := by
    have hnat : B ! = B * (2 * m - 2 * k - 2)! := by
      obtain ⟨t, ht⟩ : ∃ t, B = t + 1 := ⟨B - 1, by dsimp only [B]; omega⟩
      have ht_eq : t = 2 * m - 2 * k - 2 := by dsimp only [B] at ht; omega
      rw [ht, Nat.factorial_succ, ht_eq]
    exact_mod_cast hnat
  have hB_ne : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp only [B]; omega)
  have hsub_ne : (((2 * m - 2 * k - 2)! : ℕ) : ℚ) ≠ 0 := by positivity
  rw [hB_fac]
  field_simp [hB_ne, hsub_ne]

private lemma lower_inner_sum_eq {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1) :
    ∑ k ∈ Finset.range j,
        (((2 * n - 3 - 2 * k).descFactorial (n - 1) : ℕ) : ℚ) / (((2 * k + 1)! : ℕ) : ℚ) *
          (((2 * j)! : ℚ) / (((2 * j - 2 * k - 2)! : ℕ) : ℚ)) *
            _root_.bernoulli (2 * j - 2 * k - 2) =
      (j : ℚ) * (2 * (j : ℚ) - 1) * (((n - 1)! : ℕ) : ℚ) *
        (((2 * n - 2 * j).choose (n - 1) : ℕ) : ℚ) := by
  let A : ℕ := 2 * n - 2 * j - 1
  let B : ℕ := 2 * j - 1
  let M : ℕ := n - 1
  have hAB : A + B = 2 * M := by omega
  have hB : B % 2 = 1 := by omega
  have hvan := sum_choose_mul_choose_mul_bernoulli_eq_zero hAB hB
  let f : ℕ → ℚ := fun s ↦
    (B.choose s : ℚ) * ((A + s).choose M : ℚ) * _root_.bernoulli s
  have hf_odd : ∀ s ∈ Finset.Icc 2 B, s % 2 = 1 → f s = 0 := by
    intro s hs hmod
    have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
    have hb0 : _root_.bernoulli s = 0 :=
      _root_.bernoulli_eq_zero_of_odd (Nat.odd_iff.mpr hmod) (by omega)
    simp [f, hb0]
  have hf1 : f 1 = -(1 / 2 : ℚ) * (2 * (j : ℚ) - 1) *
      (((2 * n - 2 * j).choose (n - 1) : ℕ) : ℚ) := by
    simp only [f, Nat.choose_one_right, _root_.bernoulli_one, show A + 1 = 2 * n - 2 * j by omega]
    have hB_cast : (B : ℚ) = 2 * (j : ℚ) - 1 := by
      have hq : ((B + 1 : ℕ) : ℚ) = ((2 * j : ℕ) : ℚ) := by
        exact_mod_cast (by omega : B + 1 = 2 * j)
      push_cast at hq; linarith
    rw [hB_cast]; ring
  have heven_sum :
      (∑ s ∈ (Finset.range (B + 1)).filter (fun s ↦ s % 2 = 0), f s) =
        (1 / 2 : ℚ) * (2 * (j : ℚ) - 1) * (((2 * n - 2 * j).choose (n - 1) : ℕ) : ℚ) := by
    have hpart :=
      (Finset.sum_filter_add_sum_filter_not (Finset.range (B + 1)) (fun s ↦ s % 2 = 0) f).symm
    have hodd_sum :
        (∑ s ∈ (Finset.range (B + 1)).filter (fun s ↦ ¬ (s % 2 = 0)), f s) = f 1 := by
      refine Finset.sum_eq_single 1 (fun s hs hs1 ↦ ?_) fun hnot ↦
        absurd (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by dsimp only [B]; omega), by omega⟩) hnot
      have hsB : s ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)
      have hnot0 : ¬ (s % 2 = 0) := (Finset.mem_filter.mp hs).2
      rcases Nat.mod_two_eq_zero_or_one s with hmod | hmod
      · exact absurd hmod hnot0
      · rcases eq_or_ne s 0 with rfl | hs0
        · simp at hnot0
        · exact hf_odd s (Finset.mem_Icc.mpr ⟨by omega, hsB⟩) hmod
    rw [hpart, hodd_sum] at hvan
    linear_combination hvan - hf1
  have hbij :
      ∑ k ∈ Finset.range j,
          (((2 * n - 3 - 2 * k).descFactorial (n - 1) : ℕ) : ℚ) / (((2 * k + 1)! : ℕ) : ℚ) *
            (((2 * j)! : ℚ) / (((2 * j - 2 * k - 2)! : ℕ) : ℚ)) *
              _root_.bernoulli (2 * j - 2 * k - 2) =
        2 * (j : ℚ) * (((n - 1)! : ℕ) : ℚ) *
          ∑ s ∈ (Finset.range (B + 1)).filter (fun s ↦ s % 2 = 0), f s := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ 2 * j - 2 * k - 2) ?_ ?_ ?_ ?_
    · intro k hk
      have hk' : k < j := Finset.mem_range.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [B]; omega), by omega⟩
    · intro k₁ hk₁ k₂ hk₂ h
      have h1 : k₁ < j := Finset.mem_range.mp hk₁
      have h2 : k₂ < j := Finset.mem_range.mp hk₂
      omega
    · intro s hs
      have hsB : s ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)
      have hmod : s % 2 = 0 := (Finset.mem_filter.mp hs).2
      have hs2j : s ≤ 2 * j - 2 := by dsimp only [B] at hsB; omega
      have hdiv : (2 * j - 2 - s) / 2 < j :=
        Nat.div_lt_of_lt_mul (by omega : 2 * j - 2 - s < 2 * j)
      exact ⟨(2 * j - 2 - s) / 2, Finset.mem_range.mpr hdiv, by omega⟩
    · intro k hk
      have hk' : k < j := Finset.mem_range.mp hk
      have hch_desc : (2 * n - 3 - 2 * k).descFactorial (n - 1) =
          (n - 1)! * ((2 * n - 3 - 2 * k).choose (n - 1)) :=
        Nat.descFactorial_eq_factorial_mul_choose (2 * n - 3 - 2 * k) (n - 1)
      have hA_eq : A + (2 * j - 2 * k - 2) = 2 * n - 3 - 2 * k := by dsimp only [A]; omega
      have hch_B : B.choose (2 * j - 2 * k - 2) * (2 * j - 2 * k - 2)! * (2 * k + 1)! =
          (2 * j - 1)! := by
        have h := Nat.choose_mul_factorial_mul_factorial
          (by dsimp only [B]; omega : 2 * j - 2 * k - 2 ≤ B)
        rw [show B - (2 * j - 2 * k - 2) = 2 * k + 1 by dsimp only [B]; omega] at h
        exact h
      have h2j_eq : (2 * j)! = (2 * j) * (2 * j - 1)! := by
        cases h2j : 2 * j with
        | zero => omega
        | succ t => exact Nat.factorial_succ t
      have hch_desc_q : (((2 * n - 3 - 2 * k).descFactorial (n - 1) : ℕ) : ℚ) =
          (((A + (2 * j - 2 * k - 2)).choose M : ℕ) : ℚ) * (((n - 1)! : ℕ) : ℚ) := by
        rw [hA_eq, hch_desc]; push_cast; ring
      have hch_B_q : ((B.choose (2 * j - 2 * k - 2) : ℕ) : ℚ) *
          ((((2 * j - 2 * k - 2)! : ℕ) : ℚ) * (((2 * k + 1)! : ℕ) : ℚ)) =
          (((2 * j - 1)! : ℕ) : ℚ) := by
        exact_mod_cast (mul_assoc (B.choose (2 * j - 2 * k - 2))
          ((2 * j - 2 * k - 2)!) (2 * k + 1)!).symm.trans hch_B
      have h2j_q : (((2 * j)! : ℕ) : ℚ) = 2 * (j : ℚ) * (((2 * j - 1)! : ℕ) : ℚ) := by
        exact_mod_cast h2j_eq
      have h2k_ne : (((2 * k + 1)! : ℕ) : ℚ) ≠ 0 := by positivity
      have hs_ne : (((2 * j - 2 * k - 2)! : ℕ) : ℚ) ≠ 0 := by positivity
      dsimp only [f]
      rw [hch_desc_q, h2j_q, ← hch_B_q]
      field_simp
  rw [hbij, heven_sum]
  ring

private lemma factorial_two_mul_add_one_eq {n : ℕ} (hn : 2 ≤ n) :
    (((2 * n + 1)! : ℕ) : ℚ) =
      (2 * (n : ℚ) + 1) * (2 * (n : ℚ)) * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 2) *
        (((2 * n - 3)! : ℕ) : ℚ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [show 2 * (k + 2) + 1 = (2 * k + 4) + 1 by omega, Nat.factorial_succ,
    Nat.factorial_succ (2 * k + 3), Nat.factorial_succ (2 * k + 2),
    Nat.factorial_succ (2 * k + 1), show 2 * (k + 2) - 3 = 2 * k + 1 by omega]
  push_cast; ring

private lemma factorial_eq_mul_sub_two {n : ℕ} (hn : 2 ≤ n) :
    ((n ! : ℕ) : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * (((n - 2)! : ℕ) : ℚ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k, show k + 2 - 2 = k by omega]
  push_cast; ring

/-- **Infinite matrix inverse identity $\mathbf{M} \cdot \mathbf{M}^{-1} = I$**: for all
$m, n \ge 1$,
$$\sum_{j = 1}^{\max(m, n)} \mathbf{M}_{m, j} \mathbf{M}_{j, n}^{-1} = \delta_{m, n}.$$ -/
theorem partitionMatrix_mul_inv_eq_ite {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 (max m n), partitionMatrixEntry m j * partitionMatrixInvEntry j n =
      if m = n then 1 else 0 := by
  by_cases hmn : m < n
  · rw [ite_eq_right (by omega : m ≠ n)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hmj : m < j
    · rw [partitionMatrixEntry_eq_zero_of_lt hmj, zero_mul]
    · rw [partitionMatrixInvEntry_eq_zero_of_lt (by omega : j < n), mul_zero]
  · push Not at hmn
    rw [max_eq_left hmn]
    rcases eq_or_ne n 1 with rfl | hn2
    · have hsum1 :
          (∑ j ∈ Finset.Icc 1 m, partitionMatrixEntry m j * partitionMatrixInvEntry j 1) =
            partitionMatrixEntry m 1 * partitionMatrixInvEntry 1 1 := by
        refine Finset.sum_eq_single 1 ?_ ?_
        · intro j hj hj1
          rcases Finset.mem_Icc.mp hj with ⟨_, _⟩
          rw [partitionMatrixInvEntry_col_one_eq_zero (by omega : 2 ≤ j), mul_zero]
        · intro hnot
          exact absurd (Finset.mem_Icc.mpr ⟨by omega, hm⟩) hnot
      rw [hsum1, partitionMatrixInvEntry_one_one]
      rcases eq_or_ne m 1 with rfl | hm2
      · simp [partitionMatrixEntry_one_one]
      · rw [partitionMatrixEntry_col_one_eq_zero (by omega : 2 ≤ m), zero_mul,
          ite_eq_right (by omega)]
    · have hn2' : 2 ≤ n := by omega
      have hshrink :
          (∑ j ∈ Finset.Icc 1 m, partitionMatrixEntry m j * partitionMatrixInvEntry j n) =
            ∑ j ∈ Finset.Icc n m, partitionMatrixEntry m j * partitionMatrixInvEntry j n := by
        symm
        refine Finset.sum_subset (fun j hj ↦ by
          rcases Finset.mem_Icc.mp hj with ⟨_, hjm⟩
          exact Finset.mem_Icc.mpr ⟨by omega, hjm⟩) (fun j hj hnot ↦ ?_)
        rcases Finset.mem_Icc.mp hj with ⟨_, hjm⟩
        have hjlt : j < n := by
          by_contra hge
          exact hnot (Finset.mem_Icc.mpr ⟨by omega, hjm⟩)
        rw [partitionMatrixInvEntry_eq_zero_of_lt hjlt, mul_zero]
      rw [hshrink]
      let pref : ℚ := -((n - 2)! : ℚ) / (4 * (4 * (n : ℚ) ^ 2 - 1) * ((2 * n - 3)! : ℚ))
      let term : ℕ → ℕ → ℚ := fun j k ↦
        (((2 * n - 3 - 2 * k).descFactorial (n - 1) : ℕ) : ℚ) / (((2 * k + 1)! : ℕ) : ℚ) *
          (((2 * j)! : ℚ) / (((2 * j - 2 * k - 2)! : ℕ) : ℚ)) *
            _root_.bernoulli (2 * j - 2 * k - 2)
      have hterm_rewrite : ∀ j ∈ Finset.Icc n m,
          partitionMatrixEntry m j * partitionMatrixInvEntry j n =
            pref * ∑ k ∈ Finset.range (n / 2), partitionMatrixEntry m j * term j k := by
        intro j hj
        have hj_ge : n ≤ j := (Finset.mem_Icc.mp hj).1
        rw [partitionMatrixInvEntry_def,
          ite_eq_right (by omega : ¬ (j = 0 ∨ n = 0 ∨ j < n)),
          ite_eq_right (by omega : n ≠ 1), ← mul_assoc,
          mul_comm (partitionMatrixEntry m j) pref, mul_assoc]
        congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [pref, term]; ring
      rw [Finset.sum_congr rfl hterm_rewrite, ← Finset.mul_sum, Finset.sum_comm]
      have hIco : ∀ a b, 1 ≤ b → Finset.Ico a b = Finset.Icc a (b - 1) := fun a b hb ↦ by
        ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      have hsplit_k : ∀ k ∈ Finset.range (n / 2),
          (∑ j ∈ Finset.Icc n m, partitionMatrixEntry m j * term j k) =
            (∑ j ∈ Finset.Icc (k + 1) m, partitionMatrixEntry m j * term j k) -
              ∑ j ∈ Finset.Icc (k + 1) (n - 1), partitionMatrixEntry m j * term j k := by
        intro k hk
        have hk' : k < n / 2 := Finset.mem_range.mp hk
        have hcon := Finset.sum_Ico_consecutive
          (fun j ↦ partitionMatrixEntry m j * term j k)
          (by omega : k + 1 ≤ n) (by omega : n ≤ m + 1)
        rw [hIco (k + 1) (m + 1) (by omega), hIco (k + 1) n (by omega),
          hIco n (m + 1) (by omega)] at hcon
        simp only [Nat.add_sub_cancel] at hcon
        linarith
      rw [Finset.sum_congr rfl hsplit_k, Finset.sum_sub_distrib]
      have hS1 :
          (∑ k ∈ Finset.range (n / 2),
              ∑ j ∈ Finset.Icc (k + 1) m, partitionMatrixEntry m j * term j k) =
            ∑ k ∈ Finset.range (n / 2),
              (((2 * n - 3 - 2 * k).descFactorial (n - 1) : ℕ) : ℚ) / (((2 * k + 1)! : ℕ) : ℚ) *
                ((-1 : ℚ) ^ (m + 1) *
                  ((((2 * m + 1)! : ℕ) : ℚ) / (((2 * m - 2 * k - 2)! : ℕ) : ℚ)) *
                  (((2 * k + 2).choose m : ℕ) : ℚ)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k < n / 2 := Finset.mem_range.mp hk
        have hinner := partitionMatrixEntry_mul_inner_sum_eq (by omega : 2 * k + 2 ≤ m)
        rw [← hinner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [term]; ring
      have hterm_zero : ∀ j k : ℕ, n / 2 ≤ k → term j k = 0 := fun j k hk ↦ by
        simp [term, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 2 * n - 3 - 2 * k < n - 1)]
      have hS2 :
          (∑ k ∈ Finset.range (n / 2),
              ∑ j ∈ Finset.Icc (k + 1) (n - 1), partitionMatrixEntry m j * term j k) =
            ∑ j ∈ Finset.Icc 1 (n - 1),
              partitionMatrixEntry m j *
                ((j : ℚ) * (2 * (j : ℚ) - 1) * (((n - 1)! : ℕ) : ℚ) *
                  (((2 * n - 2 * j).choose (n - 1) : ℕ) : ℚ)) := by
        have hsub1 : ∀ k ∈ Finset.range (n / 2),
            (∑ j ∈ Finset.Icc (k + 1) (n - 1), partitionMatrixEntry m j * term j k) =
              ∑ j ∈ Finset.Icc 1 (n - 1),
                if k < j then partitionMatrixEntry m j * term j k else 0 := fun k _ ↦ by
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (by ext j; simp only [Finset.mem_Icc, Finset.mem_filter]; omega)
            fun _ _ ↦ rfl
        have hsub2 : ∀ j ∈ Finset.Icc 1 (n - 1),
            (∑ k ∈ Finset.range j, partitionMatrixEntry m j * term j k) =
              ∑ k ∈ Finset.range (n / 2),
                if k < j then partitionMatrixEntry m j * term j k else 0 := fun j _ ↦ by
          have h1 : (∑ k ∈ Finset.range j, partitionMatrixEntry m j * term j k) =
              ∑ k ∈ Finset.range (min j (n / 2)), partitionMatrixEntry m j * term j k := by
            symm; refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)
            · simp only [Finset.mem_range] at hk ⊢; omega
            · simp only [Finset.mem_range] at hk hnot
              rw [hterm_zero j k (by omega), mul_zero]
          have h2 : (∑ k ∈ Finset.range (n / 2),
                if k < j then partitionMatrixEntry m j * term j k else 0) =
              ∑ k ∈ Finset.range (min j (n / 2)),
                if k < j then partitionMatrixEntry m j * term j k else 0 := by
            symm; refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)
            · simp only [Finset.mem_range] at hk ⊢; omega
            · simp only [Finset.mem_range] at hk hnot
              exact ite_eq_right (by omega)
          rw [h1, h2]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [ite_eq_left (by simp only [Finset.mem_range] at hk; omega)]
        calc
          (∑ k ∈ Finset.range (n / 2),
              ∑ j ∈ Finset.Icc (k + 1) (n - 1), partitionMatrixEntry m j * term j k) =
            ∑ k ∈ Finset.range (n / 2),
              ∑ j ∈ Finset.Icc 1 (n - 1),
                if k < j then partitionMatrixEntry m j * term j k else 0 :=
            Finset.sum_congr rfl hsub1
          _ = ∑ j ∈ Finset.Icc 1 (n - 1),
              ∑ k ∈ Finset.range (n / 2),
                if k < j then partitionMatrixEntry m j * term j k else 0 := Finset.sum_comm
          _ = ∑ j ∈ Finset.Icc 1 (n - 1),
              ∑ k ∈ Finset.range j, partitionMatrixEntry m j * term j k :=
            Finset.sum_congr rfl fun j hj ↦ (hsub2 j hj).symm
          _ = ∑ j ∈ Finset.Icc 1 (n - 1),
              partitionMatrixEntry m j *
                ((j : ℚ) * (2 * (j : ℚ) - 1) * (((n - 1)! : ℕ) : ℚ) *
                  (((2 * n - 2 * j).choose (n - 1) : ℕ) : ℚ)) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
            rw [← Finset.mul_sum, lower_inner_sum_eq hn2' hj1 hj2]
      rw [hS1, hS2]
      have hpref_diag : ∀ r : ℕ, 2 ≤ r →
          (-((r - 2)! : ℚ) / (4 * (4 * (r : ℚ) ^ 2 - 1) * ((2 * r - 3)! : ℚ))) *
            (-(((2 * r + 1)! : ℕ) : ℚ) / ((r ! : ℕ) : ℚ)) = 1 := by
        intro r hr
        rw [factorial_two_mul_add_one_eq hr, factorial_eq_mul_sub_two hr]
        have hden : (4 * (r : ℚ) ^ 2 - 1) ≠ 0 ∧ (((2 * r - 3)! : ℕ) : ℚ) ≠ 0 ∧
            (((r - 2)! : ℕ) : ℚ) ≠ 0 ∧ (r : ℚ) ≠ 0 ∧ ((r : ℚ) - 1) ≠ 0 := by
          have : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
          refine ⟨by nlinarith, by positivity, by positivity, by positivity, by linarith⟩
        field_simp [hden.1, hden.2.1, hden.2.2.1, hden.2.2.2.1, hden.2.2.2.2]
        ring
      have hS1_vanish : ∀ r s : ℕ, 2 ≤ r → (r < s ∨ (r = s ∧ Odd r)) →
          (∑ k ∈ Finset.range (r / 2),
              (((2 * r - 3 - 2 * k).descFactorial (r - 1) : ℕ) : ℚ) /
                (((2 * k + 1)! : ℕ) : ℚ) *
                ((-1 : ℚ) ^ (s + 1) *
                  ((((2 * s + 1)! : ℕ) : ℚ) / (((2 * s - 2 * k - 2)! : ℕ) : ℚ)) *
                  (((2 * k + 2).choose s : ℕ) : ℚ))) = 0 := by
        intro r s hr hrs
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk' : k < r / 2 := Finset.mem_range.mp hk
        have hlt : 2 * k + 2 < s := by
          rcases hrs with hrs | ⟨rfl, ⟨K, rfl⟩⟩ <;> omega
        rw [Nat.choose_eq_zero_of_lt hlt]
        simp
      have hS2_vanish : ∀ r s : ℕ, 2 ≤ r → (s < r ∨ (r = s ∧ Even r)) →
          (∑ j ∈ Finset.Icc 1 (s - 1),
              partitionMatrixEntry r j *
                ((j : ℚ) * (2 * (j : ℚ) - 1) * (((s - 1)! : ℕ) : ℚ) *
                  (((2 * s - 2 * j).choose (s - 1) : ℕ) : ℚ))) = 0 := by
        intro r s hr hrs
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rcases Finset.mem_Icc.mp hj with ⟨_, _⟩
        by_cases hlt1 : 2 * j - 1 < r
        · rw [partitionMatrixEntry_def, ite_eq_right (by omega), Nat.choose_eq_zero_of_lt hlt1]
          simp
        · have hlt2 : 2 * s - 2 * j < s - 1 := by
            rcases hrs with hsr | ⟨rfl, ⟨K, rfl⟩⟩ <;> omega
          rw [Nat.choose_eq_zero_of_lt hlt2]
          simp
      by_cases hm_eq : m = n
      · subst hm_eq
        simp only [↓reduceIte]
        rcases Nat.even_or_odd m with ⟨K, rfl⟩ | ⟨K, rfl⟩
        · have hK1 : 1 ≤ K := by omega
          have hS2_zero := hS2_vanish (K + K) (K + K) hn2' (Or.inr ⟨rfl, ⟨K, rfl⟩⟩)
          have hS1_val :
              (∑ k ∈ Finset.range ((K + K) / 2),
                  (((2 * (K + K) - 3 - 2 * k).descFactorial (K + K - 1) : ℕ) : ℚ) /
                    (((2 * k + 1)! : ℕ) : ℚ) *
                    ((-1 : ℚ) ^ (K + K + 1) *
                      ((((2 * (K + K) + 1)! : ℕ) : ℚ) /
                        (((2 * (K + K) - 2 * k - 2)! : ℕ) : ℚ)) *
                      (((2 * k + 2).choose (K + K) : ℕ) : ℚ))) =
                -(((2 * (K + K) + 1)! : ℕ) : ℚ) / (((K + K)! : ℕ) : ℚ) := by
            rw [show (K + K) / 2 = K by omega, Finset.sum_eq_single (K - 1) (fun k hk _ ↦ by
              have hk' : k < K := Finset.mem_range.mp hk
              rw [Nat.choose_eq_zero_of_lt (by omega : 2 * k + 2 < K + K)]; simp)
              (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]
            have hodd : (-1 : ℚ) ^ (K + K + 1) = -1 :=
              Odd.neg_one_pow (⟨K, by omega⟩ : Odd (K + K + 1))
            rw [show 2 * (K + K) - 3 - 2 * (K - 1) = 2 * K - 1 by omega,
              show K + K - 1 = 2 * K - 1 by omega, show 2 * (K - 1) + 1 = 2 * K - 1 by omega,
              show 2 * (K + K) - 2 * (K - 1) - 2 = K + K by omega,
              show 2 * (K - 1) + 2 = K + K by omega, hodd, Nat.choose_self, Nat.descFactorial_self]
            have hne : (((2 * K - 1)! : ℕ) : ℚ) ≠ 0 := by positivity
            have hne2 : (((K + K)! : ℕ) : ℚ) ≠ 0 := by positivity
            push_cast; field_simp [hne, hne2]
          rw [hS1_val, hS2_zero, sub_zero]
          exact hpref_diag (K + K) hn2'
        · have hK1 : 1 ≤ K := by omega
          have hS1_zero := hS1_vanish (2 * K + 1) (2 * K + 1) hn2' (Or.inr ⟨rfl, ⟨K, rfl⟩⟩)
          have hS2_val :
              (∑ j ∈ Finset.Icc 1 (2 * K + 1 - 1),
                  partitionMatrixEntry (2 * K + 1) j *
                    ((j : ℚ) * (2 * (j : ℚ) - 1) * (((2 * K + 1 - 1)! : ℕ) : ℚ) *
                      (((2 * (2 * K + 1) - 2 * j).choose (2 * K + 1 - 1) : ℕ) : ℚ))) =
                (((2 * (2 * K + 1) + 1)! : ℕ) : ℚ) / (((2 * K + 1)! : ℕ) : ℚ) := by
            rw [Finset.sum_eq_single (K + 1) (fun j hj _ ↦ by
              rcases Finset.mem_Icc.mp hj with ⟨_, _⟩
              by_cases hlt1 : 2 * j - 1 < 2 * K + 1
              · rw [partitionMatrixEntry_def, ite_eq_right (by omega),
                  Nat.choose_eq_zero_of_lt hlt1]
                simp
              · rw [Nat.choose_eq_zero_of_lt (by omega : 2 * (2 * K + 1) - 2 * j < 2 * K + 1 - 1)]
                simp)
              (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot),
              partitionMatrixEntry_def, ite_eq_right (by omega)]
            have heven : (-1 : ℚ) ^ (2 * K + 1 + 1) = 1 := Even.neg_one_pow ⟨K + 1, by omega⟩
            rw [show 2 * (K + 1) - 1 = 2 * K + 1 by omega, show 2 * (K + 1) = 2 * K + 2 by omega,
              show 2 * K + 1 - 1 = 2 * K by omega,
              show 2 * (2 * K + 1) - (2 * K + 2) = 2 * K by omega,
              heven, Nat.choose_self, Nat.choose_self]
            have hch := Nat.choose_mul_factorial_mul_factorial
              (by omega : 2 * K + 2 ≤ 2 * (2 * K + 1) + 1)
            rw [show 2 * (2 * K + 1) + 1 - (2 * K + 2) = 2 * K + 1 by omega] at hch
            have hchq : (((2 * (2 * K + 1) + 1).choose (2 * K + 2) : ℕ) : ℚ) *
                ((((2 * K + 2)! : ℕ) : ℚ) * (((2 * K + 1)! : ℕ) : ℚ)) =
                (((2 * (2 * K + 1) + 1)! : ℕ) : ℚ) := by
              exact_mod_cast (mul_assoc ((2 * (2 * K + 1) + 1).choose (2 * K + 2))
                ((2 * K + 2)!) (2 * K + 1)!).symm.trans hch
            have hfac_2K2 :
                (((2 * K + 2)! : ℕ) : ℚ) =
                  (2 * ((K + 1 : ℕ) : ℚ)) * (2 * ((K + 1 : ℕ) : ℚ) - 1) *
                    (((2 * K)! : ℕ) : ℚ) := by
              have h := factorial_eq_mul_sub_two (n := 2 * K + 2) (by omega)
              rw [show 2 * K + 2 - 2 = 2 * K by omega] at h
              push_cast at h ⊢; linear_combination h
            have h2K_ne : (((2 * K)! : ℕ) : ℚ) ≠ 0 := by positivity
            have h2K1_ne : (((2 * K + 1)! : ℕ) : ℚ) ≠ 0 := by positivity
            have hK1_ne : ((K + 1 : ℕ) : ℚ) ≠ 0 := by positivity
            have h2K1_sub_ne : (2 * ((K + 1 : ℕ) : ℚ) - 1) ≠ 0 := by
              have : (1 : ℚ) ≤ (K : ℚ) := by exact_mod_cast hK1
              push_cast; linarith
            rw [← hchq, hfac_2K2]
            push_cast
            field_simp [h2K_ne, h2K1_ne, hK1_ne, h2K1_sub_ne]
          rw [hS1_zero, hS2_val, zero_sub, ← neg_div]
          exact hpref_diag (2 * K + 1) hn2'
      · rw [ite_eq_right hm_eq]
        have hlt_nm : n < m := by omega
        have hS1_zero := hS1_vanish n m hn2' (Or.inl hlt_nm)
        have hS2_zero := hS2_vanish m n (by omega) (Or.inl hlt_nm)
        rw [hS1_zero, hS2_zero, sub_zero, mul_zero]

/-- Finite $N \times N$ right inverse $\mathbf{M}_N \cdot \mathbf{M}_N^{-1} = I$ for every
$N \in \mathbb{N}$. -/
theorem partitionMatrixFin_mul_inv (N : ℕ) :
    partitionMatrixFin N * partitionMatrixInvFin N = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hid := partitionMatrix_mul_inv_eq_ite (m := i.1 + 1) (n := k.1 + 1) (by omega) (by omega)
  have hiff : (i.1 + 1 = k.1 + 1) ↔ (i = k) := ⟨fun h ↦ Fin.ext (by omega), fun h ↦ h ▸ rfl⟩
  have hite : (if i.1 + 1 = k.1 + 1 then (1 : ℚ) else 0) = if i = k then 1 else 0 := by
    by_cases hik : i = k
    · subst hik; simp
    · rw [ite_eq_right (fun h ↦ hik (hiff.mp h)), ite_eq_right hik]
  rw [← hite, ← hid]
  refine Finset.sum_bij_ne_zero (fun x _ _ ↦ x.1 + 1) ?_ ?_ ?_ ?_
  · intro x _ hne
    by_cases hx_le : x.1 + 1 ≤ max (i.1 + 1) (k.1 + 1)
    · exact Finset.mem_Icc.mpr ⟨by omega, hx_le⟩
    · exfalso
      simp only [partitionMatrixFin_apply, partitionMatrixInvFin_apply,
        partitionMatrixEntry_eq_zero_of_lt (by omega : i.1 + 1 < x.1 + 1), zero_mul, ne_eq,
        not_true_eq_false] at hne
  · intro x₁ _ _ x₂ _ _ h; exact Fin.ext (by omega)
  · intro j hj hne
    rcases Finset.mem_Icc.mp hj with ⟨_, _⟩
    have hjN : j - 1 < N := by omega
    have hne' :
        partitionMatrixFin N i ⟨j - 1, hjN⟩ * partitionMatrixInvFin N ⟨j - 1, hjN⟩ k ≠ 0 := by
      simpa [show j - 1 + 1 = j by omega] using hne
    exact ⟨⟨j - 1, hjN⟩, Finset.mem_univ _, hne', by dsimp; omega⟩
  · intro x _ _; simp [partitionMatrixFin_apply, partitionMatrixInvFin_apply]

/-- Finite $N \times N$ left inverse $\mathbf{M}_N^{-1} \cdot \mathbf{M}_N = I$ for every
$N \in \mathbb{N}$. -/
theorem partitionMatrixFin_inv_mul (N : ℕ) :
    partitionMatrixInvFin N * partitionMatrixFin N = 1 :=
  _root_.mul_eq_one_comm.mp (partitionMatrixFin_mul_inv N)

/-- Explicit matrix inverse identity $(\mathbf{M}_N)^{-1} = \mathbf{M}_N^{-1}$ for every
$N \in \mathbb{N}$. -/
theorem inv_partitionMatrixFin_eq (N : ℕ) :
    (partitionMatrixFin N)⁻¹ = partitionMatrixInvFin N :=
  Matrix.inv_eq_right_inv (partitionMatrixFin_mul_inv N)

/-- **Infinite matrix solution $\mathbf{B} = \mathbf{M}^{-1} \cdot \mathbf{1}$**: for every row
$m \ge 1$, the row sum of $\mathbf{M}^{-1}$ equals $B_{2m}$:
$$\sum_{n = 1}^m \mathbf{M}_{m, n}^{-1} = B_{2m}.$$ -/
theorem partitionMatrixInv_mul_one_eq_bernoulli {m : ℕ} (hm : 1 ≤ m) :
    ∑ n ∈ Finset.Icc 1 m, partitionMatrixInvEntry m n = _root_.bernoulli (2 * m) := by
  let b : Fin m → ℚ := fun j ↦ _root_.bernoulli (2 * (j.1 + 1))
  let i₀ : Fin m := ⟨m - 1, by omega⟩
  have hi0 : i₀.1 + 1 = m := by dsimp [i₀]; omega
  have hmul : (partitionMatrixInvFin m *ᵥ (partitionMatrixFin m *ᵥ b)) i₀ = (1 *ᵥ b) i₀ := by
    rw [Matrix.mulVec_mulVec, partitionMatrixFin_inv_mul m]
  rw [Matrix.one_mulVec] at hmul
  have hL : (partitionMatrixInvFin m *ᵥ (partitionMatrixFin m *ᵥ b)) i₀ =
      ∑ j : Fin m, partitionMatrixInvEntry m (j.1 + 1) := by
    change ∑ j : Fin m, partitionMatrixInvFin m i₀ j * (partitionMatrixFin m *ᵥ b) j = _
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (partitionMatrixFin m *ᵥ b) j = 1 := partitionMatrixFin_mulVec_bernoulli m j
    rw [partitionMatrixInvFin_apply, hi0, hj, mul_one]
  have hb_eq : b i₀ = _root_.bernoulli (2 * m) := by simp [b, hi0]
  rw [hL, hb_eq] at hmul
  rw [← hmul]
  symm
  refine Finset.sum_bij (fun j _ ↦ j.1 + 1)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, j.2⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun n hn ↦ by
      rcases Finset.mem_Icc.mp hn with ⟨_, _⟩
      exact ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩)
    (fun _ _ ↦ rfl)

/-- Partition identity for $\mathbf{M}^{-1}$ starting at column $n = 2$ for every row $m \ge 2$:
$$\sum_{n = 2}^m \mathbf{M}_{m, n}^{-1} = B_{2m}.$$ -/
theorem partitionMatrixInv_mul_one_eq_bernoulli_ge_two {m : ℕ} (hm : 2 ≤ m) :
    ∑ n ∈ Finset.Icc 2 m, partitionMatrixInvEntry m n = _root_.bernoulli (2 * m) := by
  rw [← partitionMatrixInv_mul_one_eq_bernoulli (by omega : 1 ≤ m)]
  have h1 : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp), partitionMatrixInvEntry_col_one_eq_zero hm, zero_add]

end Papers.arxiv_2502_09633
