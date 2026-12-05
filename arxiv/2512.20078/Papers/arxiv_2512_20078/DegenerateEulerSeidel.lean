module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, Hyunseok Lee,
   Kyo-Shin Hwang, "Degenerate Euler- Seidel Method for degenerate Bernoulli, Euler, and
   Genocchi polynomials", arXiv:2512.20078 (v1), https://arxiv.org/abs/2512.20078. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20078.DegeneratePolynomials

/-!
# Degenerate Euler--Seidel Matrix Method and Generating Functions

This module formalizes the degenerate Euler--Seidel matrix $a_{k,n}(\lambda)$ associated with an
initial sequence $(a_n)_{n \ge 0}$ over a commutative ring $R$, the $\lambda$-generalized binomial
and inverse binomial transforms (Theorem 3.1), and the formal and real-analytic exponential
generating function relations (Theorem 3.2), together with their classical $\lambda = 0$
specializations.

## Main declarations

- `Papers.arxiv_2512_20078.degenerateEulerSeidel`: recursive definition of the degenerate
  Euler--Seidel matrix $a_{k,n}(\lambda)$
- `Papers.arxiv_2512_20078.classicalEulerSeidel`: $\lambda = 0$ classical Euler--Seidel matrix
- `Papers.arxiv_2512_20078.thm_3_1_forward`, `Papers.arxiv_2512_20078.thm_3_1_inverse`,
  `Papers.arxiv_2512_20078.thm_3_1`: $\lambda$-generalized forward and inverse binomial
  identities between initial and final sequences
- `Papers.arxiv_2512_20078.expGenSeries`, `Papers.arxiv_2512_20078.thm_3_2_formal`,
  `Papers.arxiv_2512_20078.thm_3_2_formal_inverse`,
  `Papers.arxiv_2512_20078.classicalEulerSeidel_expGenSeries`,
  `Papers.arxiv_2512_20078.thm_3_2_real`,
  `Papers.arxiv_2512_20078.classicalEulerSeidel_hasSum`: formal and convergent real exponential
  generating function identities $\overline{A}_\lambda(X) = e_\lambda^{1-\lambda}(X)\,A_\lambda(X)$

## Source correspondence

Source: `arXiv:2512.20078`
(`No.12_Degenerate_Euler-Seidel_matheod_for_degnerate_Bernoulli_and_Euler_polynomials.tex`,
`arXiv:2512.20078v1`):
- Equations `\eqref{11}`--`\eqref{14}`: `classicalEulerSeidel`, `classicalEulerSeidel_forward`,
  `classicalEulerSeidel_inverse`, `classicalEulerSeidel_expGenSeries`,
  `classicalEulerSeidel_hasSum`
- Equations `\eqref{15}` and `\eqref{25}`: `degenerateEulerSeidel`
- Equations `\eqref{26}`--`\eqref{27}` and Theorem 3.1: `thm_3_1_forward`,
  `thm_3_1_inverse`, `thm_3_1`
- Equations `\eqref{28}`--`\eqref{31}` and Theorem 3.2: `expGenSeries`,
  `thm_3_2_formal`, `thm_3_2_formal_inverse`, `thm_3_2_real`
-/

public section

namespace Papers.arxiv_2512_20078

open Combinatorics Finset
open scoped PowerSeries

/-! ### Degenerate Euler--Seidel matrix and $\lambda$-binomial inversion (Theorem 3.1) -/

section DegenerateEulerSeidelMatrix

variable {R : Type*} [CommRing R]

/-- The degenerate Euler--Seidel matrix $(a_{k,n}(\lambda))_{k,n \ge 0}$ associated with an
initial sequence $a : \mathbb{N} \to R$ and parameter $\lambda \in R$, determined by
$a_{0,n} = a_n$ and $a_{k+1,n} = (1 - (k + 1 - n)\lambda)\,a_{k,n} + a_{k,n+1}$. -/
def degenerateEulerSeidel (lam : R) (a : ℕ → R) : ℕ → ℕ → R
  | 0, n => a n
  | k + 1, n =>
    (1 - ((k + 1 : R) - (n : R)) * lam) * degenerateEulerSeidel lam a k n +
      degenerateEulerSeidel lam a k (n + 1)

/-- Initial row of `degenerateEulerSeidel`: $a_{0,n}(\lambda) = a_n$. -/
@[simp, grind =]
theorem degenerateEulerSeidel_zero (lam : R) (a : ℕ → R) (n : ℕ) :
    degenerateEulerSeidel lam a 0 n = a n := by rfl

/-- Step recurrence of `degenerateEulerSeidel`:
$a_{k+1,n}(\lambda) = (1 - (k + 1 - n)\lambda)\,a_{k,n}(\lambda) + a_{k,n+1}(\lambda)$. -/
theorem degenerateEulerSeidel_succ (lam : R) (a : ℕ → R) (k n : ℕ) :
    degenerateEulerSeidel lam a (k + 1) n =
      (1 - ((k + 1 : R) - (n : R)) * lam) * degenerateEulerSeidel lam a k n +
        degenerateEulerSeidel lam a k (n + 1) := by rfl

/-- The classical Euler--Seidel matrix obtained at $\lambda = 0$. -/
def classicalEulerSeidel (a : ℕ → R) : ℕ → ℕ → R :=
  degenerateEulerSeidel 0 a

/-- Initial row of `classicalEulerSeidel`: $a_{0,n} = a_n$. -/
@[simp, grind =]
theorem classicalEulerSeidel_zero (a : ℕ → R) (n : ℕ) :
    classicalEulerSeidel a 0 n = a n := by rfl

/-- Step recurrence of `classicalEulerSeidel`: $a_{k+1,n} = a_{k,n} + a_{k,n+1}$. -/
theorem classicalEulerSeidel_succ (a : ℕ → R) (k n : ℕ) :
    classicalEulerSeidel a (k + 1) n =
      classicalEulerSeidel a k n + classicalEulerSeidel a k (n + 1) := by
  simp [classicalEulerSeidel, degenerateEulerSeidel_succ]

private lemma degenerateDescFactorial_add_left_succ (lam x : R) (s : ℕ) :
    degenerateDescFactorial lam (x + lam) (s + 1) =
      (x + lam) * degenerateDescFactorial lam x s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [degenerateDescFactorial_succ, ih, degenerateDescFactorial_succ]
    push_cast
    ring

/-- General row-$r$, column-$m$ binomial expansion of the degenerate Euler--Seidel matrix:
$a_{r,m}(\lambda) = \sum_{k=0}^r \binom{r}{k} (1 - (1 - m)\lambda)_{r-k,\lambda}\,a_{0,m+k}$. -/
theorem degenerateEulerSeidel_eq_sum_choose (lam : R) (a : ℕ → R) (r m : ℕ) :
    degenerateEulerSeidel lam a r m =
      ∑ k ∈ Finset.range (r + 1),
        (r.choose k : R) *
          degenerateDescFactorial lam (1 - (1 - (m : R)) * lam) (r - k) * a (m + k) := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    set xm : R := 1 - (1 - (m : R)) * lam
    have hxm1 : 1 - (1 - ((m + 1 : ℕ) : R)) * lam = xm + lam := by
      dsimp only [xm]; push_cast; ring
    rw [degenerateEulerSeidel_succ, ih m, ih (m + 1), hxm1, Finset.mul_sum]
    have hsplit :
        ∑ k ∈ Finset.range (r + 1),
            (1 - ((r + 1 : R) - (m : R)) * lam) *
              ((r.choose k : R) * degenerateDescFactorial lam xm (r - k) * a (m + k)) =
          (∑ k ∈ Finset.range (r + 1),
            (r.choose k : R) * degenerateDescFactorial lam xm (r + 1 - k) * a (m + k)) -
          ∑ k ∈ Finset.range (r + 1),
            (r.choose k : R) * (k : R) * lam *
              degenerateDescFactorial lam xm (r - k) * a (m + k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hcast : (r : R) = (k : R) + ((r - k : ℕ) : R) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hkr]
      have hcoef : 1 - ((r + 1 : R) - (m : R)) * lam =
          (xm - ((r - k : ℕ) : R) * lam) - (k : R) * lam := by
        dsimp only [xm]; rw [hcast]; ring
      rw [hcoef, show r + 1 - k = (r - k) + 1 by omega, degenerateDescFactorial_succ]
      ring
    rw [hsplit, Finset.sum_range_succ' (fun k ↦ (r.choose k : R) * (k : R) * lam *
      degenerateDescFactorial lam xm (r - k) * a (m + k)) r]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ' (fun k ↦ (r.choose k : R) *
      degenerateDescFactorial lam xm (r + 1 - k) * a (m + k)) r,
      Finset.sum_range_succ (fun k ↦ (r.choose k : R) *
        degenerateDescFactorial lam (xm + lam) (r - k) * a (m + 1 + k)) r,
      Finset.sum_range_succ (fun k ↦ ((r + 1).choose k : R) *
        degenerateDescFactorial lam xm (r + 1 - k) * a (m + k)) (r + 1),
      Finset.sum_range_succ' (fun k ↦ ((r + 1).choose k : R) *
        degenerateDescFactorial lam xm (r + 1 - k) * a (m + k)) r]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, degenerateDescFactorial_zero,
      Nat.choose_zero_right, Nat.sub_zero, add_zero]
    have htop : a (m + 1 + r) = a (m + (r + 1)) := by ring_nf
    rw [htop]
    have hmid :
        (∑ k ∈ Finset.range r,
          (r.choose (k + 1) : R) * degenerateDescFactorial lam xm (r + 1 - (k + 1)) *
            a (m + (k + 1))) -
        (∑ k ∈ Finset.range r,
          (r.choose (k + 1) : R) * ((k + 1 : ℕ) : R) * lam *
            degenerateDescFactorial lam xm (r - (k + 1)) * a (m + (k + 1))) +
        (∑ k ∈ Finset.range r,
          (r.choose k : R) * degenerateDescFactorial lam (xm + lam) (r - k) * a (m + 1 + k)) =
        ∑ k ∈ Finset.range r,
          ((r + 1).choose (k + 1) : R) *
            degenerateDescFactorial lam xm (r + 1 - (k + 1)) * a (m + (k + 1)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkr : k < r := Finset.mem_range.mp hk
      have hch1 : (r.choose (k + 1) : R) * ((k + 1 : ℕ) : R) =
          (r.choose k : R) * ((r - k : ℕ) : R) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_succ_right_eq]
      have hsub1 : r - k = (r - (k + 1)) + 1 := by omega
      have hsub2 : r + 1 - (k + 1) = r - k := by omega
      have haddm : m + 1 + k = m + (k + 1) := by omega
      rw [haddm, hsub1, degenerateDescFactorial_add_left_succ, hsub2, hsub1,
        degenerateDescFactorial_succ, Nat.choose_succ_succ]
      rw [hsub1] at hch1
      push_cast at hch1 ⊢
      linear_combination
        (-lam * degenerateDescFactorial lam xm (r - (k + 1)) * a (m + (k + 1))) * hch1
    linear_combination hmid

/-- Forward $\lambda$-binomial identity for the degenerate Euler--Seidel matrix:
$a_{n,0}(\lambda) = \sum_{k=0}^n \binom{n}{k} (1 - \lambda)_{n-k,\lambda}\,a_{0,k}(\lambda)$. -/
theorem thm_3_1_forward (lam : R) (a : ℕ → R) (n : ℕ) :
    degenerateEulerSeidel lam a n 0 =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degenerateDescFactorial lam (1 - lam) (n - k) *
          degenerateEulerSeidel lam a 0 k := by
  simpa using degenerateEulerSeidel_eq_sum_choose lam a n 0

private lemma sum_choose_neg_one_pow_mul_degenerateAscFactorial_mul_desc (lam x : R) (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1),
      (m.choose j : R) * (-1 : R) ^ (m - j) *
        degenerateAscFactorial lam x (m - j) * degenerateDescFactorial lam x j) =
      if m = 0 then 1 else 0 := by
  have h := degenerateDescFactorial_add lam (-x) x m
  rw [neg_add_cancel] at h
  have hsum :
      (∑ j ∈ Finset.range (m + 1),
        (m.choose j : R) * (-1 : R) ^ (m - j) *
          degenerateAscFactorial lam x (m - j) * degenerateDescFactorial lam x j) =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : R) * degenerateDescFactorial lam (-x) (m - j) *
          degenerateDescFactorial lam x j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc (m.choose j : R),
      degenerateAscFactorial_eq_neg_one_pow_mul_degenerateDescFactorial,
      ← mul_assoc ((-1 : R) ^ (m - j)), ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, one_mul]
  have hswap :
      (∑ j ∈ Finset.range (m + 1),
        (m.choose j : R) * degenerateDescFactorial lam (-x) (m - j) *
          degenerateDescFactorial lam x j) =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : R) * degenerateDescFactorial lam (-x) j *
          degenerateDescFactorial lam x (m - j) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self hjm, Nat.choose_symm hjm]
  rw [hsum, hswap, ← h]
  cases m with
  | zero => simp
  | succ d => simp

/-- Inverse $\lambda$-binomial identity for the degenerate Euler--Seidel matrix:
$a_{0,n}(\lambda) = \sum_{k=0}^n \binom{n}{k} (-1)^{n-k}
\langle 1 - \lambda \rangle_{n-k,\lambda}\,a_{k,0}(\lambda)$. -/
theorem thm_3_1_inverse (lam : R) (a : ℕ → R) (n : ℕ) :
    degenerateEulerSeidel lam a 0 n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (-1 : R) ^ (n - k) *
          degenerateAscFactorial lam (1 - lam) (n - k) * degenerateEulerSeidel lam a k 0 := by
  simp_rw [thm_3_1_forward lam a, degenerateEulerSeidel_zero, Finset.mul_sum]
  have hinner :
      ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
        (n.choose k : R) * (-1 : R) ^ (n - k) * degenerateAscFactorial lam (1 - lam) (n - k) *
          ((k.choose i : R) * degenerateDescFactorial lam (1 - lam) (k - i) * a i) =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : R) * a i *
          ∑ j ∈ Finset.range (n - i + 1),
            ((n - i).choose j : R) * (-1 : R) ^ (n - i - j) *
              degenerateAscFactorial lam (1 - lam) (n - i - j) *
              degenerateDescFactorial lam (1 - lam) j := by
    have hreidx :
        (∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
          (n.choose k : R) * (-1 : R) ^ (n - k) * degenerateAscFactorial lam (1 - lam) (n - k) *
            ((k.choose i : R) * degenerateDescFactorial lam (1 - lam) (k - i) * a i)) =
        ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.Ico i (n + 1),
          (n.choose k : R) * (-1 : R) ^ (n - k) * degenerateAscFactorial lam (1 - lam) (n - k) *
            ((k.choose i : R) * degenerateDescFactorial lam (1 - lam) (k - i) * a i) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
        omega
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
        omega
      · intro _ _; rfl
      · intro _ _; rfl
      · intro _ _; rfl
    rw [hreidx]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Finset.mul_sum, Finset.sum_Ico_eq_sub _ (by omega : i ≤ n + 1)]
    have hsub_sum :
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * (-1 : R) ^ (n - k) * degenerateAscFactorial lam (1 - lam) (n - k) *
            ((k.choose i : R) * degenerateDescFactorial lam (1 - lam) (k - i) * a i)) -
        (∑ k ∈ Finset.range i,
          (n.choose k : R) * (-1 : R) ^ (n - k) * degenerateAscFactorial lam (1 - lam) (n - k) *
            ((k.choose i : R) * degenerateDescFactorial lam (1 - lam) (k - i) * a i)) =
        ∑ j ∈ Finset.range (n - i + 1),
          (n.choose (i + j) : R) * (-1 : R) ^ (n - (i + j)) *
            degenerateAscFactorial lam (1 - lam) (n - (i + j)) *
            (((i + j).choose i : R) * degenerateDescFactorial lam (1 - lam) (i + j - i) * a i) := by
      have hzero :
          (∑ k ∈ Finset.range i,
            (n.choose k : R) * (-1 : R) ^ (n - k) * degenerateAscFactorial lam (1 - lam) (n - k) *
              ((k.choose i : R) * degenerateDescFactorial lam (1 - lam) (k - i) * a i)) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]
          simp
      rw [hzero, sub_zero, show n + 1 = i + (n - i + 1) by omega, Finset.sum_range_add,
        show ∑ k ∈ Finset.range i,
          (n.choose k : R) * (-1 : R) ^ (n - k) * degenerateAscFactorial lam (1 - lam) (n - k) *
            ((k.choose i : R) * degenerateDescFactorial lam (1 - lam) (k - i) * a i) = 0 from hzero,
        zero_add]
    rw [hsub_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hch : (n.choose (i + j) : R) * ((i + j).choose i : R) =
        (n.choose i : R) * ((n - i).choose j : R) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul (Nat.le_add_right i j),
        Nat.add_sub_cancel_left]
    rw [show n - (i + j) = n - i - j by omega, show i + j - i = j by omega]
    linear_combination
      ((-1 : R) ^ (n - i - j) * degenerateAscFactorial lam (1 - lam) (n - i - j) *
        degenerateDescFactorial lam (1 - lam) j * a i) * hch
  rw [hinner]
  simp_rw [sum_choose_neg_one_pow_mul_degenerateAscFactorial_mul_desc]
  rw [Finset.sum_eq_single n]
  · simp
  · intro i hi hne
    have hni : n - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
    simp [hni]
  · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

/-- Combined forward and inverse $\lambda$-binomial identities for the degenerate Euler--Seidel
matrix. -/
theorem thm_3_1 (lam : R) (a : ℕ → R) (n : ℕ) :
    degenerateEulerSeidel lam a n 0 =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degenerateDescFactorial lam (1 - lam) (n - k) *
          degenerateEulerSeidel lam a 0 k ∧
    degenerateEulerSeidel lam a 0 n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (-1 : R) ^ (n - k) *
          degenerateAscFactorial lam (1 - lam) (n - k) * degenerateEulerSeidel lam a k 0 :=
  ⟨thm_3_1_forward lam a n, thm_3_1_inverse lam a n⟩

/-- Classical forward binomial transform ($\lambda = 0$):
$a_{n,0} = \sum_{k=0}^n \binom{n}{k} a_{0,k}$. -/
theorem classicalEulerSeidel_forward (a : ℕ → R) (n : ℕ) :
    classicalEulerSeidel a n 0 =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * classicalEulerSeidel a 0 k := by
  simpa [classicalEulerSeidel] using thm_3_1_forward (0 : R) a n

/-- Classical inverse binomial transform ($\lambda = 0$):
$a_{0,n} = \sum_{k=0}^n \binom{n}{k} (-1)^{n-k} a_{k,0}$. -/
theorem classicalEulerSeidel_inverse (a : ℕ → R) (n : ℕ) :
    classicalEulerSeidel a 0 n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (-1 : R) ^ (n - k) * classicalEulerSeidel a k 0 := by
  simpa [classicalEulerSeidel] using thm_3_1_inverse (0 : R) a n

end DegenerateEulerSeidelMatrix

/-! ### Generating function relations (Theorem 3.2) -/

section GeneratingFunctions

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Formal exponential generating power series $\sum_{n=0}^\infty a_n \frac{X^n}{n!} \in
R\llbracket X \rrbracket$ of a sequence $a : \mathbb{N} \to R$. -/
def expGenSeries (a : ℕ → R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • a n

/-- Definitional formula for `expGenSeries`. -/
theorem expGenSeries_def (a : ℕ → R) :
    expGenSeries a = PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • a n := by rfl

/-- Extracting the $n$-th coefficient of `expGenSeries a` yields $(n!)^{-1} a_n$. -/
@[simp, grind =]
theorem coeff_expGenSeries (a : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (expGenSeries a) = (n.factorial : ℚ)⁻¹ • a n :=
  PowerSeries.coeff_mk n _

private lemma inv_factorial_mul_inv_factorial_eq_mul_choose {n k : ℕ} (hk : k ≤ n) :
    (k.factorial : ℚ)⁻¹ * ((n - k).factorial : ℚ)⁻¹ =
      (n.factorial : ℚ)⁻¹ * (n.choose k : ℚ) := by
  have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hk0, hnk0, hn0]
  linarith

/-- Formal degenerate Euler--Seidel generating function identity:
$\overline{A}_\lambda(X) = e_\lambda^{1-\lambda}(X)\,A_\lambda(X)$ in $R\llbracket X \rrbracket$. -/
theorem thm_3_2_formal (lam : R) (a : ℕ → R) :
    expGenSeries (fun n ↦ degenerateEulerSeidel lam a n 0) =
      PowerSeries.degExp lam (1 - lam) * expGenSeries a := by
  ext n
  rw [coeff_expGenSeries, thm_3_1_forward, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [degenerateEulerSeidel_zero, PowerSeries.coeff_degExp, coeff_expGenSeries,
    Algebra.smul_def, Nat.add_sub_cancel, Nat.sub_sub_self hkn, Nat.choose_symm hkn]
  have hq : algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (n.choose k : R) =
      algebraMap ℚ R ((n - k).factorial : ℚ)⁻¹ * algebraMap ℚ R (k.factorial : ℚ)⁻¹ := by
    rw [← map_mul, ← map_natCast (algebraMap ℚ R) (n.choose k), ← map_mul,
      ← inv_factorial_mul_inv_factorial_eq_mul_choose hkn, mul_comm]
  linear_combination (degenerateDescFactorial lam (1 - lam) k * a (n - k)) * hq

/-- Formal inverse generating function relation
$A_\lambda(X) = e_\lambda^{-(1-\lambda)}(X)\,\overline{A}_\lambda(X)$. -/
theorem thm_3_2_formal_inverse (lam : R) (a : ℕ → R) :
    expGenSeries a =
      PowerSeries.degExp lam (-(1 - lam)) *
        expGenSeries (fun n ↦ degenerateEulerSeidel lam a n 0) := by
  rw [thm_3_2_formal, ← mul_assoc, mul_comm (PowerSeries.degExp lam (-(1 - lam))),
    PowerSeries.degExp_mul_neg, one_mul]

/-- Classical Euler--Seidel generating function identity ($\lambda = 0$):
$\overline{A}(X) = \exp(X)\,A(X)$ in $R\llbracket X \rrbracket$. -/
theorem classicalEulerSeidel_expGenSeries (a : ℕ → R) :
    expGenSeries (fun n ↦ classicalEulerSeidel a n 0) =
      PowerSeries.exp R * expGenSeries a := by
  simpa [classicalEulerSeidel, PowerSeries.degExp_zero_left, PowerSeries.rescale_one] using
    thm_3_2_formal (0 : R) a

/-- Real-analytic convergent degenerate Euler--Seidel generating function identity:
if $|\lambda t| < 1$ and $\sum_{n=0}^\infty a_n \frac{t^n}{n!} = S$, then
$\sum_{n=0}^\infty a_{n,0}(\lambda) \frac{t^n}{n!} = e_\lambda^{1-\lambda}(t)\,S$. -/
theorem thm_3_2_real {lam t S : ℝ} {a : ℕ → ℝ} (ht : |lam * t| < 1)
    (ha : HasSum (fun n : ℕ ↦ a n * (t ^ n / (n.factorial : ℝ))) S) :
    HasSum (fun n : ℕ ↦ degenerateEulerSeidel lam a n 0 * (t ^ n / (n.factorial : ℝ)))
      (Real.degenerateExp lam (1 - lam) t * S) := by
  have he := Real.hasSum_degenerateExp (x := 1 - lam) ht
  have hprod := hasSum_sum_range_mul_of_summable_norm he.summable.norm ha.summable.norm
  rw [he.tsum_eq, ha.tsum_eq] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  rw [thm_3_1_forward, Finset.sum_mul, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [degenerateEulerSeidel_zero, Nat.add_sub_cancel, Nat.sub_sub_self hkn,
    Nat.choose_symm hkn]
  have hch : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpow : t ^ (n - k) * t ^ k = t ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  have hrat : (n.choose k : ℝ) * (t ^ n / (n.factorial : ℝ)) =
      (t ^ (n - k) / ((n - k).factorial : ℝ)) * (t ^ k / (k.factorial : ℝ)) := by
    rw [← hpow]
    field_simp [hk0, hnk0, hn0]
    linear_combination (t ^ (n - k) * t ^ k) * hch
  simp only [div_eq_mul_inv] at hrat
  linear_combination (degenerateDescFactorial lam (1 - lam) k * a (n - k)) * hrat

/-- Real-analytic convergent classical Euler--Seidel generating function identity ($\lambda = 0$):
if $\sum_{n=0}^\infty a_n \frac{t^n}{n!} = S$, then
$\sum_{n=0}^\infty a_{n,0} \frac{t^n}{n!} = e^t S$. -/
theorem classicalEulerSeidel_hasSum {t S : ℝ} {a : ℕ → ℝ}
    (ha : HasSum (fun n : ℕ ↦ a n * (t ^ n / (n.factorial : ℝ))) S) :
    HasSum (fun n : ℕ ↦ classicalEulerSeidel a n 0 * (t ^ n / (n.factorial : ℝ)))
      (Real.exp t * S) := by
  have h := thm_3_2_real (lam := 0) (t := t) (by simp) ha
  simpa [classicalEulerSeidel, Real.degenerateExp_zero_left] using h

end GeneratingFunctions

end Papers.arxiv_2512_20078
