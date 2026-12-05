module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck, "Further Results for the
   Capacity Statistic Distribution on Compositions of 1's and 2's", arXiv:2501.09931 (v1),
   https://arxiv.org/abs/2501.09931. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09931.ExplicitCapacity
public import Papers.arxiv_2501_09931.TotalCapacity
public import Papers.arxiv_2501_09931.SignBalance
public import Papers.arxiv_2501_09931.ColoredTotalCapacity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binomial Coefficient Identities and Colored Total Capacity Specialization

Formalization of Corollary 4 (equations `(11)`–`(13)`) and the Section 3 specialization remark
deducing Theorem 2 from Theorem 9 at $p = 1$ in Mark Shattuck, *Further Results for the Capacity
Statistic Distribution on Compositions of 1's and 2's* (`arXiv:2501.09931v1`), proved in Lean
with standard Lean axioms.

## Main declarations

* `one_add_sq_div_four_le_fibSeq`: bound $1 + \lfloor n^2 / 4 \rfloor \le f_n$ from $w(n, 0)$.
* `sum_choose_eq_fibSeq_sub`, `sum_choose_eq_fibSeq_sub_int`: Corollary 4, first binomial sum
  identity (`ℕ` and `ℤ` forms).
* `five_mul_sum_choose_eq`, `sum_choose_eq_div_five`, `sum_choose_eq_nat`: Corollary 4, second
  binomial sum identity (`ℤ` scaled by `5`, `ℚ` divided by `5`, and `ℕ` forms).
* `sum_alt_choose_eq`: Corollary 4, alternating binomial sum identity.
* `sum_cap_eq_of_coloredTotalCapacity`: derivation of Theorem 2 (`sum_cap_eq_div_five`) from
  Theorem 9 (`sum_cap_coloredBinComposition n 1`) at $p = 1$.

## Source correspondence

* Section 2.2, Corollary 4 (`binomcor`) and equations `(11)`–`(13)` (`binomcore1`–`binomcore3`,
  `main.tex`, lines 276–294): `one_add_sq_div_four_le_fibSeq`, `sum_choose_eq_fibSeq_sub`,
  `sum_choose_eq_fibSeq_sub_int`, `five_mul_sum_choose_eq`, `sum_choose_eq_div_five`,
  `sum_choose_eq_nat`, `sum_alt_choose_eq`.
* Section 3, Remark (`main.tex`, line 486): `sum_cap_eq_of_coloredTotalCapacity`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_09931

/-! ### Summation range reduction and index-interchange helpers -/

private lemma sum_Icc_one_eq_sum_Icc_one_sub_four {M : Type*} [AddCommMonoid M]
    (n : ℕ) (f : ℕ → ℕ → M) (hf : ∀ k, f k 0 = 0) :
    ∑ k ∈ Finset.Icc 1 n, f k (w n k) = ∑ k ∈ Finset.Icc 1 (n - 4), f k (w n k) := by
  refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le n 4))
    fun k hk hnot ↦ ?_).symm
  simp only [Finset.mem_Icc, not_and, not_le] at hk hnot
  rw [w_eq_zero_of_pos_of_lt hk.1 (by have := hnot hk.1; omega), hf]

private lemma sum_Icc_zero_eq_add_sum_Icc_one_sub_four {M : Type*} [AddCommMonoid M]
    (n : ℕ) (f : ℕ → ℕ → M) (hf : ∀ k, f k 0 = 0) :
    ∑ k ∈ Finset.Icc 0 n, f k (w n k) =
      f 0 (w n 0) + ∑ k ∈ Finset.Icc 1 (n - 4), f k (w n k) := by
  have hsplit : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, zero_le, true_and, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), sum_Icc_one_eq_sum_Icc_one_sub_four n f hf]

private lemma sum_Icc_swap {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 5 ≤ n)
    (g : ℕ → ℕ → M) :
    ∑ k ∈ Finset.Icc 1 (n - 4), ∑ r ∈ Finset.Icc 1 ((n - k - 2) / 2), g k r =
      ∑ r ∈ Finset.Icc 1 ((n - 3) / 2), ∑ k ∈ Finset.Icc (2 * r + 2) (n - 1),
        g (k - 2 * r - 1) r := by
  rw [← Finset.sum_sigma (Finset.Icc 1 (n - 4)) (fun k ↦ Finset.Icc 1 ((n - k - 2) / 2))
      (fun p ↦ g p.1 p.2),
    ← Finset.sum_sigma (Finset.Icc 1 ((n - 3) / 2)) (fun r ↦ Finset.Icc (2 * r + 2) (n - 1))
      (fun q ↦ g (q.2 - 2 * q.1 - 1) q.1)]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 + 2 * p.2 + 1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨k, r⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
    have h2r : 2 * r ≤ n - k - 2 :=
      (Nat.le_div_iff_mul_le (by omega)).mp hp.2.2 |>.trans_eq' (by rw [mul_comm])
    refine ⟨⟨hp.2.1, (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)⟩,
      ⟨by omega, by omega⟩⟩
  · rintro ⟨k₁, r₁⟩ _ ⟨k₂, r₂⟩ _ heq
    simp only [Sigma.mk.injEq] at heq
    obtain ⟨hr, hk⟩ := heq
    subst hr
    simp only [heq_eq_eq] at hk
    exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
  · rintro ⟨r, k'⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
    have h2r : 2 * r ≤ n - 3 :=
      (Nat.le_div_iff_mul_le (by omega)).mp hq.1.2 |>.trans_eq' (by rw [mul_comm])
    refine ⟨⟨k' - 2 * r - 1, r⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩,
        ⟨hq.1.1, (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)⟩⟩
    · exact Sigma.ext rfl (heq_of_eq (by dsimp only; omega))
  · rintro ⟨k, r⟩ _
    dsimp only
    rw [show k + 2 * r + 1 - 2 * r - 1 = k by omega]

/-! ### Corollary 4: Binomial coefficient identities -/

/-- The zero-capacity count `w n 0 = 1 + n ^ 2 / 4` never exceeds `fibSeq n`. -/
theorem one_add_sq_div_four_le_fibSeq (n : ℕ) : 1 + n ^ 2 / 4 ≤ fibSeq n := by
  rw [← w_zero_right n, ← sum_w_Icc n]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩)

private lemma choose_shift_symm {r k : ℕ} (hr : 1 ≤ r) (hk : 2 * r + 2 ≤ k) :
    (k - 2 * r - 1 + r - 1).choose (k - 2 * r - 1) = (k - r - 2).choose (r - 1) := by
  rw [show k - 2 * r - 1 + r - 1 = k - r - 2 by omega,
    ← Nat.choose_symm (by omega : r - 1 ≤ k - r - 2),
    show k - r - 2 - (r - 1) = k - 2 * r - 1 by omega]

private lemma term_shift_eq {n r k : ℕ} (hr : 1 ≤ r) (hk : 2 * r + 2 ≤ k) :
    (n - (k - 2 * r - 1) - 2 * r - 1) * (k - 2 * r - 1 + r - 1).choose (k - 2 * r - 1) =
      (n - k) * (k - r - 2).choose (r - 1) := by
  rw [show n - (k - 2 * r - 1) - 2 * r - 1 = n - k by omega, choose_shift_symm hr hk]

private lemma sum_w_eq_sum_choose {n : ℕ} (hn : 5 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n - 4), w n k =
      ∑ r ∈ Finset.Icc 1 ((n - 3) / 2), ∑ k ∈ Finset.Icc (2 * r + 2) (n - 1),
        (n - k) * (k - r - 2).choose (r - 1) := by
  have h1 : ∑ k ∈ Finset.Icc 1 (n - 4), w n k =
      ∑ k ∈ Finset.Icc 1 (n - 4), ∑ r ∈ Finset.Icc 1 ((n - k - 2) / 2),
        (n - k - 2 * r - 1) * (k + r - 1).choose k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    exact w_eq_sum_choose hn hk.1 hk.2
  rw [h1, sum_Icc_swap hn]
  refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hr hk
  exact term_shift_eq hr.1 hk.1

/-- Binomial sum identity for $\sum_{k=1}^{n-4} w(n, k)$ in `ℕ`: for `5 ≤ n`,
$\sum_{r=1}^{\lfloor (n-3)/2 \rfloor} \sum_{k=2r+2}^{n-1} (n - k) \binom{k - r - 2}{r - 1} =
f_n - 1 - \lfloor n^2 / 4 \rfloor$. -/
theorem sum_choose_eq_fibSeq_sub {n : ℕ} (hn : 5 ≤ n) :
    ∑ r ∈ Finset.Icc 1 ((n - 3) / 2), ∑ k ∈ Finset.Icc (2 * r + 2) (n - 1),
        (n - k) * (k - r - 2).choose (r - 1) =
      fibSeq n - 1 - n ^ 2 / 4 := by
  have htot := sum_w_Icc n
  rw [sum_Icc_zero_eq_add_sum_Icc_one_sub_four n (fun _ x ↦ x) (fun _ ↦ rfl),
    w_zero_right n, sum_w_eq_sum_choose hn] at htot
  omega

/-- Binomial sum identity for $\sum_{k=1}^{n-4} w(n, k)$ in `ℤ`: for `5 ≤ n`,
$\sum_{r=1}^{\lfloor (n-3)/2 \rfloor} \sum_{k=2r+2}^{n-1} (n - k) \binom{k - r - 2}{r - 1} =
f_n - 1 - \lfloor n^2 / 4 \rfloor$. -/
theorem sum_choose_eq_fibSeq_sub_int {n : ℕ} (hn : 5 ≤ n) :
    ∑ r ∈ Finset.Icc 1 ((n - 3) / 2), ∑ k ∈ Finset.Icc (2 * r + 2) (n - 1),
        ((n : ℤ) - k) * ((k - r - 2).choose (r - 1) : ℤ) =
      (fibSeq n : ℤ) - 1 - (n ^ 2 / 4 : ℕ) := by
  have hle := one_add_sq_div_four_le_fibSeq n
  have hnat := congrArg (Nat.cast (R := ℤ)) (sum_choose_eq_fibSeq_sub hn)
  have hsub : ((fibSeq n - 1 - n ^ 2 / 4 : ℕ) : ℤ) =
      (fibSeq n : ℤ) - 1 - (n ^ 2 / 4 : ℕ) := by omega
  rw [hsub, Nat.cast_sum] at hnat
  rw [← hnat]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n)]

private lemma sum_mul_w_eq_sum_choose {n : ℕ} (hn : 5 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, k * w n k =
      ∑ r ∈ Finset.Icc 1 ((n - 3) / 2), ∑ k ∈ Finset.Icc (2 * r + 2) (n - 1),
        (n - k) * (k - r - 2) * (k - r - 3).choose (r - 1) := by
  rw [sum_Icc_one_eq_sum_Icc_one_sub_four n (fun k x ↦ k * x) (fun _ ↦ mul_zero _)]
  have h1 : ∑ k ∈ Finset.Icc 1 (n - 4), k * w n k =
      ∑ k ∈ Finset.Icc 1 (n - 4), ∑ r ∈ Finset.Icc 1 ((n - k - 2) / 2),
        k * ((n - k - 2 * r - 1) * (k + r - 1).choose k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [w_eq_sum_choose hn hk.1 hk.2, Finset.mul_sum]
  rw [h1, sum_Icc_swap hn]
  refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hr hk
  have hchoose := Nat.choose_mul_succ_eq (k - r - 3) (r - 1)
  rw [show k - r - 3 + 1 = k - r - 2 by omega,
    show k - r - 2 - (r - 1) = k - 2 * r - 1 by omega] at hchoose
  rw [term_shift_eq hr.1 hk.1]
  calc
    (k - 2 * r - 1) * ((n - k) * (k - r - 2).choose (r - 1))
      = (n - k) * ((k - r - 2).choose (r - 1) * (k - 2 * r - 1)) := by ring
    _ = (n - k) * ((k - r - 3).choose (r - 1) * (k - r - 2)) := by rw [← hchoose]
    _ = (n - k) * (k - r - 2) * (k - r - 3).choose (r - 1) := by ring

/-- Binomial sum identity for $\sum_{k=1}^{n-4} k w(n, k)$ scaled by `5` in `ℤ`: for `5 ≤ n`,
$5 \sum_{r=1}^{\lfloor (n-3)/2 \rfloor} \sum_{k=2r+2}^{n-1}
(n - k)(k - r - 2)\binom{k - r - 3}{r - 1} = (n + 1) L_{n+1} - f_n - 10 f_{n+1} + 5 n + 10$. -/
theorem five_mul_sum_choose_eq {n : ℕ} (hn : 5 ≤ n) :
    5 * ∑ r ∈ Finset.Icc 1 ((n - 3) / 2), ∑ k ∈ Finset.Icc (2 * r + 2) (n - 1),
        ((n - k : ℕ) : ℤ) * ((k - r - 2 : ℕ) : ℤ) * ((k - r - 3).choose (r - 1) : ℤ) =
      ((n : ℤ) + 1) * Nat.lucas (n + 1) - fibSeq n - 10 * fibSeq (n + 1) + 5 * n + 10 := by
  have hcast :
      (∑ k ∈ Finset.Icc 1 n, (k : ℤ) * w n k) =
        ∑ r ∈ Finset.Icc 1 ((n - 3) / 2), ∑ k ∈ Finset.Icc (2 * r + 2) (n - 1),
          ((n - k : ℕ) : ℤ) * ((k - r - 2 : ℕ) : ℤ) * ((k - r - 3).choose (r - 1) : ℤ) := by
    exact_mod_cast sum_mul_w_eq_sum_choose hn
  rw [← hcast]
  exact five_mul_sum_cap n

/-- Binomial sum identity for $\sum_{k=1}^{n-4} k w(n, k)$ in `ℚ`: for `5 ≤ n`,
$\sum_{r=1}^{\lfloor (n-3)/2 \rfloor} \sum_{k=2r+2}^{n-1}
(n - k)(k - r - 2)\binom{k - r - 3}{r - 1} =
\frac{(n + 1) L_{n+1} - f_n}{5} - 2 f_{n+1} + n + 2$. -/
theorem sum_choose_eq_div_five {n : ℕ} (hn : 5 ≤ n) :
    (∑ r ∈ Finset.Icc 1 ((n - 3) / 2), ∑ k ∈ Finset.Icc (2 * r + 2) (n - 1),
        ((n - k : ℕ) : ℚ) * ((k - r - 2 : ℕ) : ℚ) * ((k - r - 3).choose (r - 1) : ℚ)) =
      (((n : ℚ) + 1) * Nat.lucas (n + 1) - fibSeq n) / 5 - 2 * fibSeq (n + 1) + n + 2 := by
  have h5 := congrArg (Int.cast (R := ℚ)) (five_mul_sum_choose_eq hn)
  push_cast at h5
  linarith

/-- Binomial sum identity for $\sum_{k=1}^{n-4} k w(n, k)$ in `ℕ` without subtraction
truncation: for `5 ≤ n`,
$5 \sum_{r=1}^{\lfloor (n-3)/2 \rfloor} \sum_{k=2r+2}^{n-1}
(n - k)(k - r - 2)\binom{k - r - 3}{r - 1} + 10 f_{n+1} + f_n =
(n + 1) L_{n+1} + 5 n + 10$. -/
theorem sum_choose_eq_nat {n : ℕ} (hn : 5 ≤ n) :
    5 * ∑ r ∈ Finset.Icc 1 ((n - 3) / 2), ∑ k ∈ Finset.Icc (2 * r + 2) (n - 1),
          (n - k) * (k - r - 2) * (k - r - 3).choose (r - 1) +
        10 * fibSeq (n + 1) + fibSeq n =
      (n + 1) * Nat.lucas (n + 1) + 5 * n + 10 := by
  have h5 := five_mul_sum_choose_eq hn
  exact_mod_cast (by linarith :
    5 * ((∑ r ∈ Finset.Icc 1 ((n - 3) / 2), ∑ k ∈ Finset.Icc (2 * r + 2) (n - 1),
      ((n - k : ℕ) : ℤ) * ((k - r - 2 : ℕ) : ℤ) * ((k - r - 3).choose (r - 1) : ℤ))) +
      10 * (fibSeq (n + 1) : ℤ) + fibSeq n =
    ((n : ℤ) + 1) * Nat.lucas (n + 1) + 5 * n + 10)

/-- Alternating binomial sum identity for $\sum_{k=1}^{n-4} (-1)^k w(n, k)$ in `ℤ`: for `5 ≤ n`,
$\sum_{r=1}^{\lfloor (n-3)/2 \rfloor} \sum_{k=2r+2}^{n-1} (-1)^{k-1} (n - k)
\binom{k - r - 2}{r - 1} = 2 n - 5 - \lfloor n^2 / 4 \rfloor + (-1)^n f_{n-6}$. -/
theorem sum_alt_choose_eq {n : ℕ} (hn : 5 ≤ n) :
    ∑ r ∈ Finset.Icc 1 ((n - 3) / 2), ∑ k ∈ Finset.Icc (2 * r + 2) (n - 1),
        (-1 : ℤ) ^ (k - 1) * ((n - k : ℕ) : ℤ) * ((k - r - 2).choose (r - 1) : ℤ) =
      2 * (n : ℤ) - 5 - (n ^ 2 / 4 : ℕ) + (-1 : ℤ) ^ n * fibSeqZ ((n : ℤ) - 6) := by
  have hbal := sum_neg_one_pow_mul_w n
  rw [sum_Icc_zero_eq_add_sum_Icc_one_sub_four n (fun k x ↦ (-1 : ℤ) ^ k * (x : ℤ))
    (fun _ ↦ by simp), w_zero_right n] at hbal
  simp only [pow_zero, one_mul, Nat.cast_add, Nat.cast_one] at hbal
  have h1 : ∑ k ∈ Finset.Icc 1 (n - 4), (-1 : ℤ) ^ k * (w n k : ℤ) =
      ∑ k ∈ Finset.Icc 1 (n - 4), ∑ r ∈ Finset.Icc 1 ((n - k - 2) / 2),
        (-1 : ℤ) ^ k * ((n - k - 2 * r - 1 : ℕ) : ℤ) * (((k + r - 1).choose k : ℕ) : ℤ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [w_eq_sum_choose hn hk.1 hk.2, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    push_cast; ring
  rw [h1, sum_Icc_swap hn] at hbal
  have h2 :
      ∑ r ∈ Finset.Icc 1 ((n - 3) / 2), ∑ k ∈ Finset.Icc (2 * r + 2) (n - 1),
          (-1 : ℤ) ^ (k - 2 * r - 1) * ((n - (k - 2 * r - 1) - 2 * r - 1 : ℕ) : ℤ) *
            (((k - 2 * r - 1 + r - 1).choose (k - 2 * r - 1) : ℕ) : ℤ) =
        ∑ r ∈ Finset.Icc 1 ((n - 3) / 2), ∑ k ∈ Finset.Icc (2 * r + 2) (n - 1),
          (-1 : ℤ) ^ (k - 1) * ((n - k : ℕ) : ℤ) * ((k - r - 2).choose (r - 1) : ℤ) := by
    refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hr hk
    have hpow : (-1 : ℤ) ^ (k - 2 * r - 1) = (-1 : ℤ) ^ (k - 1) := by
      rw [show k - 1 = (k - 2 * r - 1) + 2 * r by omega, pow_add, pow_mul]
      simp
    rw [hpow, show n - (k - 2 * r - 1) - 2 * r - 1 = n - k by omega, choose_shift_symm hr.1 hk.1]
  rw [h2] at hbal
  linarith

/-! ### Section 3 Remark: Deriving Theorem 2 from Theorem 9 at `p = 1` -/

private def coloredBinOneEquiv (n : ℕ) :
    ColoredBinComposition n 1 ≃ {π // π ∈ binCompositions n} where
  toFun c := ⟨c.comp, c.mem_bin⟩
  invFun π := ⟨π.1, π.2, fun _ ↦ 0⟩
  left_inv
    | ⟨_, _, col⟩ =>
      ColoredBinComposition.ext rfl (heq_of_eq (funext fun i ↦ (Fin.eq_zero (col i)).symm))
  right_inv _ := rfl

private lemma eval_one_fibPolyZ (R : Type*) [CommRing R] (n : ℤ) :
    (fibPolyZ R n).eval 1 = (fibSeqZ n : R) := by
  rw [fibPolyZ_def, Polynomial.eval_one_fibonacciPolyZ, ← fibSeqZ_def]

private lemma lucas_succ_eq_fibSeq_add_two_mul (n : ℕ) :
    (Nat.lucas (n + 1) : ℤ) = fibSeq n + 2 * fibSeqZ ((n : ℤ) - 1) := by
  have hL := lucas_intCast_eq_fibSeqZ_add (m := n + 1) (by omega)
  have hfib := fibSeqZ_add_two ((n : ℤ) - 1)
  rw [show (n : ℤ) - 1 + 2 = ((n + 1 : ℕ) : ℤ) by omega,
    show (n : ℤ) - 1 + 1 = (n : ℤ) by omega, fibSeqZ_natCast, fibSeqZ_natCast] at hfib
  rw [show ((n + 1 : ℕ) : ℤ) - 2 = (n : ℤ) - 1 by omega, fibSeqZ_natCast, hfib] at hL
  linarith

/-- Specialization of `sum_cap_coloredBinComposition` at $p = 1$, using
$L_{n+1} = F_n(1) + 2 F_{n-1}(1)$, yielding the uncolored total capacity formula:
$\sum_{k=1}^n k w(n, k) = \frac{(n + 1) L_{n+1} - f_n}{5} - 2 f_{n+1} + n + 2$. -/
theorem sum_cap_eq_of_coloredTotalCapacity (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (k : ℚ) * w n k) =
      (((n : ℚ) + 1) * Nat.lucas (n + 1) - fibSeq n) / 5 - 2 * fibSeq (n + 1) + n + 2 := by
  have hsum_nat : (∑ c : ColoredBinComposition n 1, cap c.comp) =
      ∑ k ∈ Finset.Icc 1 n, k * w n k := by
    rw [Fintype.sum_equiv (coloredBinOneEquiv n) (fun c ↦ cap c.comp)
      (fun π ↦ cap π.1) (fun _ ↦ rfl), Finset.univ_eq_attach,
      Finset.sum_attach (binCompositions n) (fun π ↦ cap π), ← sum_mul_w_Icc]
  have hsum_rat : ((∑ c : ColoredBinComposition n 1, cap c.comp : ℕ) : ℚ) =
      ∑ k ∈ Finset.Icc 1 n, (k : ℚ) * w n k := by
    rw [hsum_nat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [Nat.cast_mul]
  have hthm9 := sum_cap_coloredBinComposition n 1
  have hL : (Nat.lucas (n + 1) : ℚ) = fibSeq n + 2 * (fibSeqZ ((n : ℤ) - 1) : ℚ) := by
    exact_mod_cast lucas_succ_eq_fibSeq_add_two_mul n
  rw [hsum_rat, Nat.cast_one, eval_one_fibPoly, eval_one_fibPoly, eval_one_fibPolyZ] at hthm9
  rw [hthm9, hL]
  ring

end Papers.arxiv_2501_09931
