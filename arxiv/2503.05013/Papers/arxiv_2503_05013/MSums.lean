module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jovan Mikić, "On a New Congruence in the
   Catalan Triangle", arXiv:2503.05013, https://arxiv.org/abs/2503.05013. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BallotPath.SlopeBallot

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# General $M$-Sums, Alternating Catalan Triangle Convolutions, and $Q$-Sums

This module formalizes the general $M$-sum machinery for binomial-weighted sums over integers,
including the shift recurrence and binomial-product transformation, and applies it to the
alternating Catalan triangle convolution $S(2n, m)$ and the auxiliary family $Q(2n, m, a)$ in
arXiv:2503.05013. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_05013.binomWeightSum`, `Papers.arxiv_2503_05013.binomWeightSum_def`:
  general binomial-power weighted sum $S(n, m, a)$.
- `Papers.arxiv_2503_05013.mSum`, `Papers.arxiv_2503_05013.mSum_def`,
  `Papers.arxiv_2503_05013.mSum_eq_zero_of_lt`,
  `Papers.arxiv_2503_05013.binomWeightSum_eq_mSum_zero`, `Papers.arxiv_2503_05013.mSum_succ`:
  the associated $M$-sum $M_S(n, j, t; a)$, vanishing beyond $\lfloor n / 2 \rfloor$,
  base relation at $j = 0$, and the $t \mapsto t + 1$ shift recurrence.
- `Papers.arxiv_2503_05013.binomProdWeight`, `Papers.arxiv_2503_05013.binomProdWeight_def`,
  `Papers.arxiv_2503_05013.pSum`, `Papers.arxiv_2503_05013.pSum_def`,
  `Papers.arxiv_2503_05013.mSum_binomProdWeight`: binomial-product weighted sum $P(n, m, a)$
  and the $M$-sum expansion at $t = 0$.
- `Papers.arxiv_2503_05013.catalanKernel`, `Papers.arxiv_2503_05013.catalanKernel_def`,
  `Papers.arxiv_2503_05013.catalanAltSum`, `Papers.arxiv_2503_05013.catalanAltSum_def`,
  `Papers.arxiv_2503_05013.catalanAltSum_eq_sum`,
  `Papers.arxiv_2503_05013.catalanAltSum_eq_mSum_zero`: the alternating Catalan triangle
  convolution $S(2n, m)$ and its $M$-sum representation.
- `Papers.arxiv_2503_05013.qKernel`, `Papers.arxiv_2503_05013.qKernel_def`,
  `Papers.arxiv_2503_05013.qSum`, `Papers.arxiv_2503_05013.qSum_def`,
  `Papers.arxiv_2503_05013.mSum_qSum_zero`, `Papers.arxiv_2503_05013.mSum_qSum_one`,
  `Papers.arxiv_2503_05013.lcm_dvd_qSum`: the auxiliary sum $Q(2n, m, a)$, exact $M$-sum
  evaluations at $t = 0$ and $t = 1$, and divisibility by
  $\mathrm{lcm}(\binom{a + n}{a}, \binom{2n}{n})$.

## Source correspondence

- `main.tex` (`arXiv:2503.05013`, Section 2):
  - Eq. (3): `catalanAltSum`, `catalanAltSum_eq_sum`.
  - `\label{def:1}`, Eq. (6): `binomWeightSum`, `mSum`, `mSum_eq_zero_of_lt`.
  - Eq. (7): `binomWeightSum_eq_mSum_zero`, `catalanAltSum_eq_mSum_zero`.
  - Eq. (8): `mSum_succ`.
  - Eq. (9): `binomProdWeight`, `pSum`, `mSum_binomProdWeight`.
  - Eq. (11): `qKernel`, `qSum`, `mSum_qSum_zero`.
  - Eq. (12): `mSum_qSum_one`.
  - Section 2 `lcm` divisibility remark: `lcm_dvd_qSum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_05013

open PaperLib

/-! ### General $M$-Sum Machinery -/

/-- General binomial-power weighted sum
$S(n, m, a) = \sum_{k = 0}^n \binom{n}{k}^m F(n, k, a)$. -/
def binomWeightSum (F : ℕ → ℕ → ℤ → ℤ) (n m : ℕ) (a : ℤ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) ^ m * F n k a

/-- Definitional unfolding lemma for `binomWeightSum`. -/
theorem binomWeightSum_def (F : ℕ → ℕ → ℤ → ℤ) (n m : ℕ) (a : ℤ) :
    binomWeightSum F n m a = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) ^ m * F n k a :=
  rfl

/-- The $M$-sum associated to $F$, given by
$M_S(n, j, t; a) = \binom{n - j}{j} \sum_{v = 0}^{n - 2j} \binom{n - 2j}{v}
\binom{n}{j + v}^t F(n, j + v, a)$. -/
def mSum (F : ℕ → ℕ → ℤ → ℤ) (n j t : ℕ) (a : ℤ) : ℤ :=
  ((n - j).choose j : ℤ) *
    ∑ v ∈ Finset.range (n - 2 * j + 1),
      ((n - 2 * j).choose v : ℤ) * (n.choose (j + v) : ℤ) ^ t * F n (j + v) a

/-- Definitional unfolding lemma for `mSum`. -/
theorem mSum_def (F : ℕ → ℕ → ℤ → ℤ) (n j t : ℕ) (a : ℤ) :
    mSum F n j t a =
      ((n - j).choose j : ℤ) *
        ∑ v ∈ Finset.range (n - 2 * j + 1),
          ((n - 2 * j).choose v : ℤ) * (n.choose (j + v) : ℤ) ^ t * F n (j + v) a :=
  rfl

/-- Any $M$-sum vanishes when $n < 2j$. -/
theorem mSum_eq_zero_of_lt {F : ℕ → ℕ → ℤ → ℤ} {n j t : ℕ} {a : ℤ} (h : n < 2 * j) :
    mSum F n j t a = 0 := by
  rw [mSum_def, Nat.choose_eq_zero_of_lt (by omega)]
  simp

/-- Base relation expressing `binomWeightSum` at exponent $m \ge 1$ as `mSum` at $j = 0$ and
exponent $m - 1$. -/
theorem binomWeightSum_eq_mSum_zero (F : ℕ → ℕ → ℤ → ℤ) (n : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (a : ℤ) :
    binomWeightSum F n m a = mSum F n 0 (m - 1) a := by
  rw [binomWeightSum_def, mSum_def]
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.mul_zero,
    Nat.zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hm' : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  conv_lhs => rw [hm', pow_succ']

private lemma choose_tri_identity {n j u v : ℕ} (huv : u ≤ v) (hv : v ≤ n - j) :
    (n - j).choose u * (n - j - u).choose (j + u) * (n - 2 * j - 2 * u).choose (v - u) =
      (n - j).choose v * v.choose u * (n - j - v).choose (j + u) := by
  set A := n - j
  have h1 : A.choose u * (A - u).choose (v - u) = A.choose v * v.choose u :=
    (Nat.choose_mul huv).symm
  have h2 : (A - u).choose (j + u) * (n - 2 * j - 2 * u).choose (v - u) =
      (A - u).choose (j + v) * (j + v).choose (j + u) := by
    have hsub1 : A - u - (j + u) = n - 2 * j - 2 * u := by omega
    have hsub2 : j + v - (j + u) = v - u := by omega
    rw [← hsub1, ← hsub2]
    exact (Nat.choose_mul (by omega : j + u ≤ j + v)).symm
  have h3 : (A - u).choose (j + v) * (j + v).choose (v - u) =
      (A - u).choose (v - u) * (A - v).choose (j + u) := by
    have hsub1 : A - u - (v - u) = A - v := by omega
    have hsub2 : j + v - (v - u) = j + u := by omega
    rw [← hsub1, ← hsub2]
    exact Nat.choose_mul (by omega : v - u ≤ j + v)
  have hsym : (j + v).choose (j + u) = (j + v).choose (v - u) :=
    Nat.choose_symm_of_eq_add (by omega)
  calc
    A.choose u * (A - u).choose (j + u) * (n - 2 * j - 2 * u).choose (v - u)
      = A.choose u * ((A - u).choose (j + u) * (n - 2 * j - 2 * u).choose (v - u)) := by ring
    _ = A.choose u * ((A - u).choose (j + v) * (j + v).choose (j + u)) := by rw [h2]
    _ = A.choose u * ((A - u).choose (j + v) * (j + v).choose (v - u)) := by rw [hsym]
    _ = A.choose u * ((A - u).choose (v - u) * (A - v).choose (j + u)) := by rw [h3]
    _ = (A.choose u * (A - u).choose (v - u)) * (A - v).choose (j + u) := by ring
    _ = (A.choose v * v.choose u) * (A - v).choose (j + u) := by rw [h1]
    _ = A.choose v * v.choose u * (A - v).choose (j + u) := by ring

private lemma sum_choose_vandermonde_aux {n j v : ℕ} (hj : 2 * j ≤ n) (hv : v ≤ n - 2 * j) :
    ∑ u ∈ Finset.range ((n - 2 * j) / 2 + 1),
        v.choose u * (n - j - v).choose (j + u) =
      (n - j).choose (j + v) := by
  have hle1 : (n - 2 * j) / 2 + 1 ≤ n - 2 * j + 1 := by omega
  have hle2 : v + 1 ≤ n - 2 * j + 1 := by omega
  have hpad1 :
      ∑ u ∈ Finset.range ((n - 2 * j) / 2 + 1),
          v.choose u * (n - j - v).choose (j + u) =
        ∑ u ∈ Finset.range (n - 2 * j + 1),
          v.choose u * (n - j - v).choose (j + u) := by
    rw [← Finset.sum_range_add_sum_Ico _ hle1]
    have hzero : ∑ u ∈ Finset.Ico ((n - 2 * j) / 2 + 1) (n - 2 * j + 1),
        v.choose u * (n - j - v).choose (j + u) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [Finset.mem_Ico] at hu
      rcases le_or_gt u v with huv | huv
      · have hgt : n - j - v < j + u := by omega
        rw [Nat.choose_eq_zero_of_lt hgt, mul_zero]
      · rw [Nat.choose_eq_zero_of_lt huv, zero_mul]
    rw [hzero, add_zero]
  have hpad2 :
      ∑ u ∈ Finset.range (v + 1), v.choose u * (n - j - v).choose (j + u) =
        ∑ u ∈ Finset.range (n - 2 * j + 1),
          v.choose u * (n - j - v).choose (j + u) := by
    rw [← Finset.sum_range_add_sum_Ico _ hle2]
    have hzero : ∑ u ∈ Finset.Ico (v + 1) (n - 2 * j + 1),
        v.choose u * (n - j - v).choose (j + u) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [Finset.mem_Ico] at hu
      rw [Nat.choose_eq_zero_of_lt (by omega : v < u), zero_mul]
    rw [hzero, add_zero]
  rw [hpad1, ← hpad2]
  have href :
      ∑ u ∈ Finset.range (v + 1), v.choose u * (n - j - v).choose (j + u) =
        ∑ i ∈ Finset.range (v + 1), v.choose i * (n - j - v).choose (j + v - i) := by
    rw [← Finset.sum_range_reflect (fun i ↦ v.choose i * (n - j - v).choose (j + v - i)) (v + 1)]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mem_range] at hu
    have hu' : u ≤ v := Nat.lt_succ_iff.mp hu
    rw [Nat.add_sub_cancel, Nat.choose_symm hu', show j + v - (v - u) = j + u by omega]
  have hpad3 :
      ∑ i ∈ Finset.range (v + 1), v.choose i * (n - j - v).choose (j + v - i) =
        ∑ i ∈ Finset.range (j + v + 1), v.choose i * (n - j - v).choose (j + v - i) := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : v + 1 ≤ j + v + 1)]
    have hzero : ∑ i ∈ Finset.Ico (v + 1) (j + v + 1),
        v.choose i * (n - j - v).choose (j + v - i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      rw [Nat.choose_eq_zero_of_lt (by omega : v < i), zero_mul]
    rw [hzero, add_zero]
  rw [href, hpad3]
  have hvand := Nat.add_choose_eq v (n - j - v) (j + v)
  rw [show v + (n - j - v) = n - j by omega,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hvand
  exact hvand.symm

private lemma mSum_succ_coeff_identity {n j v : ℕ} (hj : 2 * j ≤ n) (hv : v ≤ n - 2 * j) :
    (n - j).choose j * (n - 2 * j).choose v * n.choose (j + v) =
      ∑ u ∈ Finset.range ((n - 2 * j) / 2 + 1),
        if u ≤ v then
          n.choose j * (n - j).choose u * (n - j - u).choose (j + u) *
            (n - 2 * j - 2 * u).choose (v - u)
        else 0 := by
  have hsum :
      ∑ u ∈ Finset.range ((n - 2 * j) / 2 + 1),
          (if u ≤ v then
            n.choose j * (n - j).choose u * (n - j - u).choose (j + u) *
              (n - 2 * j - 2 * u).choose (v - u)
          else 0) =
        ∑ u ∈ Finset.range ((n - 2 * j) / 2 + 1),
          n.choose j * (n - j).choose v * (v.choose u * (n - j - v).choose (j + u)) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs with huv
    · have hid := choose_tri_identity (n := n) (j := j) huv (by omega)
      calc
        n.choose j * (n - j).choose u * (n - j - u).choose (j + u) *
            (n - 2 * j - 2 * u).choose (v - u)
          = n.choose j *
              ((n - j).choose u * (n - j - u).choose (j + u) *
                (n - 2 * j - 2 * u).choose (v - u)) := by ring
        _ = n.choose j * ((n - j).choose v * v.choose u * (n - j - v).choose (j + u)) := by
              rw [hid]
        _ = n.choose j * (n - j).choose v * (v.choose u * (n - j - v).choose (j + u)) := by ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : v < u), zero_mul, mul_zero]
  rw [hsum, ← Finset.mul_sum, sum_choose_vandermonde_aux hj hv]
  have hpos : 0 < (j + v).choose j := Nat.choose_pos (Nat.le_add_right j v)
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  have hA : n.choose (j + v) * (j + v).choose j = n.choose j * (n - j).choose v := by
    simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (n := n) (k := j + v) (s := j)
      (Nat.le_add_right j v)
  have hB : (n - j).choose (j + v) * (j + v).choose j =
      (n - j).choose j * (n - 2 * j).choose v := by
    have h := Nat.choose_mul (n := n - j) (k := j + v) (s := j) (Nat.le_add_right j v)
    rwa [show n - j - j = n - 2 * j by omega, Nat.add_sub_cancel_left] at h
  calc
    (n - j).choose j * (n - 2 * j).choose v * n.choose (j + v) * (j + v).choose j
      = ((n - j).choose j * (n - 2 * j).choose v) * (n.choose (j + v) * (j + v).choose j) := by
          ring
    _ = ((n - j).choose (j + v) * (j + v).choose j) * (n.choose j * (n - j).choose v) := by
          rw [hA, hB]
    _ = n.choose j * (n - j).choose v * (n - j).choose (j + v) * (j + v).choose j := by ring

private lemma sum_shift_split {M u : ℕ} (hu : 2 * u ≤ M) (g : ℕ → ℤ) :
    ∑ w ∈ Finset.range (M - 2 * u + 1), ((M - 2 * u).choose w : ℤ) * g (u + w) =
      ∑ v ∈ Finset.range (M + 1),
        if u ≤ v then ((M - 2 * u).choose (v - u) : ℤ) * g v else 0 := by
  have hle1 : u ≤ M + 1 := by omega
  have hle2 : M - 2 * u + 1 ≤ M - u + 1 := by omega
  have hzero1 :
      ∑ v ∈ Finset.range u, (if u ≤ v then ((M - 2 * u).choose (v - u) : ℤ) * g v else 0) =
        0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    rw [Finset.mem_range] at hv
    exact ite_eq_right (Nat.not_le_of_gt hv)
  have hIco :
      ∑ v ∈ Finset.Ico u (M + 1),
          (if u ≤ v then ((M - 2 * u).choose (v - u) : ℤ) * g v else 0) =
        ∑ w ∈ Finset.range (M - u + 1), ((M - 2 * u).choose w : ℤ) * g (u + w) := by
    rw [Finset.sum_Ico_eq_sum_range, show M + 1 - u = M - u + 1 by omega]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [ite_eq_left (Nat.le_add_right u w), Nat.add_sub_cancel_left]
  have hzero2 :
      ∑ w ∈ Finset.Ico (M - 2 * u + 1) (M - u + 1),
          ((M - 2 * u).choose w : ℤ) * g (u + w) = 0 := by
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    rw [Finset.mem_Ico] at hw
    rw [Nat.choose_eq_zero_of_lt (by omega : M - 2 * u < w)]
    simp
  rw [← Finset.sum_range_add_sum_Ico _ hle1, hzero1, zero_add, hIco,
    ← Finset.sum_range_add_sum_Ico _ hle2, hzero2, add_zero]

/-- Main recurrence for $M$-sums increasing the binomial-weight exponent from $t$ to $t + 1$. -/
theorem mSum_succ (F : ℕ → ℕ → ℤ → ℤ) (n j t : ℕ) (a : ℤ) :
    mSum F n j (t + 1) a =
      (n.choose j : ℤ) *
        ∑ u ∈ Finset.range ((n - 2 * j) / 2 + 1),
          ((n - j).choose u : ℤ) * mSum F n (j + u) t a := by
  by_cases hj : 2 * j ≤ n
  · set g : ℕ → ℤ := fun k ↦ (n.choose k : ℤ) ^ t * F n k a
    have hL : mSum F n j (t + 1) a =
        ∑ v ∈ Finset.range (n - 2 * j + 1),
          (((n - j).choose j * (n - 2 * j).choose v * n.choose (j + v) : ℕ) : ℤ) *
            g (j + v) := by
      rw [mSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [g, pow_succ', Nat.cast_mul]
      ring
    have hR_inner : ∀ u ∈ Finset.range ((n - 2 * j) / 2 + 1),
        (n.choose j : ℤ) * (((n - j).choose u : ℤ) * mSum F n (j + u) t a) =
          ∑ v ∈ Finset.range (n - 2 * j + 1),
            ((if u ≤ v then
              n.choose j * (n - j).choose u * (n - j - u).choose (j + u) *
                (n - 2 * j - 2 * u).choose (v - u)
            else 0 : ℕ) : ℤ) * g (j + v) := by
      intro u hu
      rw [Finset.mem_range] at hu
      have hu2 : 2 * u ≤ n - 2 * j := by omega
      rw [mSum_def]
      have hsub1 : n - (j + u) = n - j - u := by omega
      have hsub2 : n - 2 * (j + u) = n - 2 * j - 2 * u := by omega
      rw [hsub1, hsub2]
      have hshift := sum_shift_split (M := n - 2 * j) hu2 (fun v ↦ g (j + v))
      have hterm :
          ∑ w ∈ Finset.range (n - 2 * j - 2 * u + 1),
              ((n - 2 * j - 2 * u).choose w : ℤ) * (n.choose (j + u + w) : ℤ) ^ t *
                F n (j + u + w) a =
            ∑ w ∈ Finset.range (n - 2 * j - 2 * u + 1),
              ((n - 2 * j - 2 * u).choose w : ℤ) * g (j + (u + w)) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp only [g, add_assoc]
        ring
      rw [hterm, hshift, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs with huv
      · push_cast
        ring
      · simp
    rw [hL, Finset.mul_sum, Finset.sum_congr rfl hR_inner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [Finset.mem_range] at hv
    rw [← Finset.sum_mul, ← Nat.cast_sum, mSum_succ_coeff_identity hj (Nat.lt_succ_iff.mp hv)]
  · have hlt : n < 2 * j := by omega
    rw [mSum_eq_zero_of_lt hlt]
    have hrange : (n - 2 * j) / 2 + 1 = 1 := by omega
    rw [hrange, Finset.sum_range_one, add_zero, mSum_eq_zero_of_lt hlt]
    simp

/-- Binomial-product kernel weight
$\binom{a + k}{a} \binom{a + (n - k)}{a} F(n, k, b)$. -/
def binomProdWeight (F : ℕ → ℕ → ℤ → ℤ) (a : ℕ) (n k : ℕ) (b : ℤ) : ℤ :=
  ((a + k).choose a : ℤ) * ((a + (n - k)).choose a : ℤ) * F n k b

/-- Definitional unfolding lemma for `binomProdWeight`. -/
theorem binomProdWeight_def (F : ℕ → ℕ → ℤ → ℤ) (a : ℕ) (n k : ℕ) (b : ℤ) :
    binomProdWeight F a n k b =
      ((a + k).choose a : ℤ) * ((a + (n - k)).choose a : ℤ) * F n k b :=
  rfl

/-- Auxiliary sum $P(n, m, a)$ formed from `binomProdWeight`. -/
def pSum (F : ℕ → ℕ → ℤ → ℤ) (n m a : ℕ) : ℤ :=
  binomWeightSum (binomProdWeight F a) n m (a : ℤ)

/-- Definitional unfolding lemma for `pSum`. -/
theorem pSum_def (F : ℕ → ℕ → ℤ → ℤ) (n m a : ℕ) :
    pSum F n m a = binomWeightSum (binomProdWeight F a) n m (a : ℤ) :=
  rfl

private def descTerm (j x y a s : ℕ) : ℕ :=
  (j + a).descFactorial (a - s) * (x + y + j + a - s).descFactorial (a - s) *
    x.descFactorial s * y.descFactorial s

private lemma descTerm_step {j x y a s : ℕ} (hsa : s ≤ a) :
    (j + a + 1) * (x + j + a + 1) * (y + j + a + 1) * descTerm j x y a s =
      (j + a + 1 + s) * descTerm j x y (a + 1) s +
        (j + s + 1) * descTerm j x y (a + 1) (s + 1) := by
  have h1 : descTerm j x y (a + 1) s =
      (j + a + 1) * (x + y + j + a + 1 - s) * descTerm j x y a s := by
    have hsub : a + 1 - s = (a - s) + 1 := by omega
    have hsub2 : x + y + j + (a + 1) - s = (x + y + j + a - s) + 1 := by omega
    simp only [descTerm, hsub, hsub2, show j + (a + 1) = j + a + 1 by omega]
    rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ]
    have hadd : x + y + j + a - s + 1 = x + y + j + a + 1 - s := by omega
    rw [hadd]
    ring
  have h2 : (j + s + 1) * descTerm j x y (a + 1) (s + 1) =
      (j + a + 1) * (x - s) * (y - s) * descTerm j x y a s := by
    have hsub1 : a + 1 - (s + 1) = a - s := by omega
    have hsub2 : x + y + j + (a + 1) - (s + 1) = x + y + j + a - s := by omega
    have hfac : (j + s + 1) * (j + a + 1).descFactorial (a - s) =
        (j + a + 1) * (j + a).descFactorial (a - s) := by
      have h := Nat.succ_descFactorial (j + a) (a - s)
      rwa [show j + a + 1 - (a - s) = j + s + 1 by omega] at h
    simp only [descTerm, hsub1, hsub2, show j + (a + 1) = j + a + 1 by omega,
      Nat.descFactorial_succ]
    calc
      (j + s + 1) *
          ((j + a + 1).descFactorial (a - s) * (x + y + j + a - s).descFactorial (a - s) *
            ((x - s) * x.descFactorial s) * ((y - s) * y.descFactorial s))
        = ((j + s + 1) * (j + a + 1).descFactorial (a - s)) *
            ((x + y + j + a - s).descFactorial (a - s) *
              ((x - s) * x.descFactorial s) * ((y - s) * y.descFactorial s)) := by ring
      _ = ((j + a + 1) * (j + a).descFactorial (a - s)) *
            ((x + y + j + a - s).descFactorial (a - s) *
              ((x - s) * x.descFactorial s) * ((y - s) * y.descFactorial s)) := by rw [hfac]
      _ = (j + a + 1) * (x - s) * (y - s) *
            ((j + a).descFactorial (a - s) * (x + y + j + a - s).descFactorial (a - s) *
              x.descFactorial s * y.descFactorial s) := by ring
  rw [h1, h2]
  rcases lt_or_ge x s with hxs | hsx
  · simp [descTerm, Nat.descFactorial_eq_zero_iff_lt.mpr hxs]
  rcases lt_or_ge y s with hys | hsy
  · simp [descTerm, Nat.descFactorial_eq_zero_iff_lt.mpr hys]
  have hpoly : (j + a + 1) * (x + j + a + 1) * (y + j + a + 1) =
      (j + a + 1 + s) * ((j + a + 1) * (x + y + j + a + 1 - s)) +
        (j + a + 1) * (x - s) * (y - s) := by
    have hsxy : s ≤ x + y + j + a + 1 := by omega
    zify [hsx, hsy, hsxy]
    ring
  rw [hpoly]
  ring

private lemma descTerm_sum_eq (j x y a : ℕ) :
    (x + j + a).descFactorial a * (y + j + a).descFactorial a =
      ∑ s ∈ Finset.range (a + 1), a.choose s * descTerm j x y a s := by
  induction a generalizing j with
  | zero => simp [descTerm]
  | succ a ih =>
    have hpos : 0 < j + a + 1 := Nat.succ_pos _
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    have hlhs :
        (j + a + 1) * ((x + j + (a + 1)).descFactorial (a + 1) *
            (y + j + (a + 1)).descFactorial (a + 1)) =
          (j + a + 1) * (x + j + a + 1) * (y + j + a + 1) *
            ((x + j + a).descFactorial a * (y + j + a).descFactorial a) := by
      rw [show x + j + (a + 1) = (x + j + a) + 1 by omega,
        show y + j + (a + 1) = (y + j + a) + 1 by omega,
        Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ]
      ring
    rw [hlhs, ih j, Finset.mul_sum]
    have hstep :
        ∑ s ∈ Finset.range (a + 1),
            (j + a + 1) * (x + j + a + 1) * (y + j + a + 1) * (a.choose s * descTerm j x y a s) =
          ∑ s ∈ Finset.range (a + 1),
            a.choose s * ((j + a + 1 + s) * descTerm j x y (a + 1) s) +
          ∑ s ∈ Finset.range (a + 1),
            a.choose s * ((j + s + 1) * descTerm j x y (a + 1) (s + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      have h := descTerm_step (j := j) (x := x) (y := y) (Nat.lt_succ_iff.mp hs)
      calc
        (j + a + 1) * (x + j + a + 1) * (y + j + a + 1) * (a.choose s * descTerm j x y a s)
          = a.choose s * ((j + a + 1) * (x + j + a + 1) * (y + j + a + 1) * descTerm j x y a s) :=
              by ring
        _ = a.choose s * ((j + a + 1 + s) * descTerm j x y (a + 1) s +
              (j + s + 1) * descTerm j x y (a + 1) (s + 1)) := by rw [h]
        _ = a.choose s * ((j + a + 1 + s) * descTerm j x y (a + 1) s) +
              a.choose s * ((j + s + 1) * descTerm j x y (a + 1) (s + 1)) := by ring
    rw [hstep]
    have hsum1 :
        ∑ s ∈ Finset.range (a + 1), a.choose s * ((j + a + 1 + s) * descTerm j x y (a + 1) s) =
          a.choose 0 * (j + a + 1) * descTerm j x y (a + 1) 0 +
            ∑ s ∈ Finset.range a,
              a.choose (s + 1) * (j + a + 1 + (s + 1)) * descTerm j x y (a + 1) (s + 1) := by
      rw [Finset.sum_range_succ', add_comm (∑ s ∈ Finset.range a, _)]
      simp only [add_zero]
      rw [mul_assoc (a.choose 0)]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    have hsum2 :
        ∑ s ∈ Finset.range (a + 1),
            a.choose s * ((j + s + 1) * descTerm j x y (a + 1) (s + 1)) =
          ∑ s ∈ Finset.range a,
              a.choose s * (j + s + 1) * descTerm j x y (a + 1) (s + 1) +
            a.choose a * (j + a + 1) * descTerm j x y (a + 1) (a + 1) := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun s _ ↦ by ring
      · ring
    have hrhs :
        (j + a + 1) * ∑ t ∈ Finset.range (a + 2), (a + 1).choose t * descTerm j x y (a + 1) t =
          (j + a + 1) * ((a + 1).choose 0 * descTerm j x y (a + 1) 0) +
            (∑ s ∈ Finset.range a,
                (j + a + 1) * ((a + 1).choose (s + 1) * descTerm j x y (a + 1) (s + 1))) +
              (j + a + 1) * ((a + 1).choose (a + 1) * descTerm j x y (a + 1) (a + 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ', mul_add, mul_add, Finset.mul_sum]
      ring
    rw [hsum1, hsum2, hrhs]
    have hmid :
        ∑ s ∈ Finset.range a,
            a.choose (s + 1) * (j + a + 1 + (s + 1)) * descTerm j x y (a + 1) (s + 1) +
          ∑ s ∈ Finset.range a,
            a.choose s * (j + s + 1) * descTerm j x y (a + 1) (s + 1) =
          ∑ s ∈ Finset.range a,
            (j + a + 1) * ((a + 1).choose (s + 1) * descTerm j x y (a + 1) (s + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      have hcr := Nat.choose_succ_right_eq a s
      have hc : a.choose (s + 1) * (s + 1) + a.choose s * (s + 1) =
          a.choose s * (a - s) + a.choose s * (s + 1) := by rw [hcr]
      have hcs : a.choose s * (a - s) + a.choose s * (s + 1) = a.choose s * (a + 1) := by
        rw [← Nat.mul_add, show a - s + (s + 1) = a + 1 by omega]
      rw [Nat.choose_succ_succ']
      have hlin : a.choose (s + 1) * (j + a + 1 + (s + 1)) + a.choose s * (j + s + 1) =
          (j + a + 1) * (a.choose s + a.choose (s + 1)) := by
        have hstep1 : a.choose (s + 1) * (j + a + 1 + (s + 1)) + a.choose s * (j + s + 1) =
            (j + a + 1) * a.choose (s + 1) + a.choose (s + 1) * (s + 1) +
              a.choose s * j + a.choose s * (s + 1) := by ring
        have hstep2 : a.choose (s + 1) * (s + 1) + a.choose s * (s + 1) = a.choose s * (a + 1) :=
          hc.trans hcs
        linarith
      calc
        a.choose (s + 1) * (j + a + 1 + (s + 1)) * descTerm j x y (a + 1) (s + 1) +
            a.choose s * (j + s + 1) * descTerm j x y (a + 1) (s + 1)
          = (a.choose (s + 1) * (j + a + 1 + (s + 1)) + a.choose s * (j + s + 1)) *
              descTerm j x y (a + 1) (s + 1) := by ring
        _ = (j + a + 1) * (a.choose s + a.choose (s + 1)) * descTerm j x y (a + 1) (s + 1) := by
              rw [hlin]
        _ = (j + a + 1) * ((a.choose s + a.choose (s + 1)) * descTerm j x y (a + 1) (s + 1)) := by
              ring
    simp only [Nat.choose_zero_right, Nat.choose_self]
    linarith [hmid]

private lemma binomProdWeight_term_identity {j x y a s : ℕ} (hsa : s ≤ a) :
    (if s ≤ x then
      (a + j).choose a * (x + y + j + a - s).choose (a - s) * (x + y + j).choose s *
        (x + y + j - s).choose (j + s) * (x + y - 2 * s).choose (x - s)
    else 0) * (a.factorial ^ 2 * j.factorial * x.factorial * y.factorial) =
      (x + y + j).factorial * (a.choose s * descTerm j x y a s) := by
  rcases lt_or_ge x s with hxs | hsx
  · rw [ite_eq_right (Nat.not_le_of_gt hxs), Nat.zero_mul]
    simp [descTerm, Nat.descFactorial_eq_zero_iff_lt.mpr hxs]
  rcases lt_or_ge y s with hys | hsy
  · rw [ite_eq_left hsx]
    have hzero : (x + y + j - s).choose (j + s) * (x + y - 2 * s).choose (x - s) = 0 := by
      rcases lt_or_ge (x + y) (2 * s) with hxy | hxy
      · rw [Nat.choose_eq_zero_of_lt (by omega : x + y + j - s < j + s), Nat.zero_mul]
      · rw [Nat.choose_eq_zero_of_lt (by omega : x + y - 2 * s < x - s), Nat.mul_zero]
    have hzero' : (a + j).choose a * (x + y + j + a - s).choose (a - s) * (x + y + j).choose s *
        (x + y + j - s).choose (j + s) * (x + y - 2 * s).choose (x - s) = 0 := by
      calc
        _ = (a + j).choose a * (x + y + j + a - s).choose (a - s) * (x + y + j).choose s *
              ((x + y + j - s).choose (j + s) * (x + y - 2 * s).choose (x - s)) := by ring
        _ = 0 := by rw [hzero, Nat.mul_zero]
    rw [hzero', Nat.zero_mul]
    simp [descTerm, Nat.descFactorial_eq_zero_iff_lt.mpr hys]
  rw [ite_eq_left hsx]
  have hpos : 0 < (x + y + j - s).factorial * (x + y - 2 * s).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  have hf1 : (a + j).choose a * a.factorial * j.factorial = (a + j).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a j)
    rwa [Nat.add_sub_cancel_left] at h
  have hf2 : (j + s).factorial * (j + a).descFactorial (a - s) = (a + j).factorial := by
    have h := Nat.factorial_mul_descFactorial (n := j + a) (k := a - s) (by omega)
    rw [show j + a - (a - s) = j + s by omega] at h
    conv at h =>
      rhs
      rw [Nat.add_comm j a]
    exact h
  have hf3 : a.choose s * s.factorial * (a - s).factorial = a.factorial :=
    Nat.choose_mul_factorial_mul_factorial hsa
  have hf4 : (x + y + j + a - s).choose (a - s) * (a - s).factorial =
      (x + y + j + a - s).descFactorial (a - s) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  have hf5 : (x + y + j).choose s * s.factorial * (x + y + j - s).factorial =
      (x + y + j).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega : s ≤ x + y + j)
  have hf6 : (x + y + j - s).choose (j + s) * (j + s).factorial * (x + y - 2 * s).factorial =
      (x + y + j - s).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : j + s ≤ x + y + j - s)
    rwa [show x + y + j - s - (j + s) = x + y - 2 * s by omega] at h
  have hf7 : (x + y - 2 * s).choose (x - s) * (x - s).factorial * (y - s).factorial =
      (x + y - 2 * s).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : x - s ≤ x + y - 2 * s)
    rwa [show x + y - 2 * s - (x - s) = y - s by omega] at h
  have hfx : (x - s).factorial * x.descFactorial s = x.factorial :=
    Nat.factorial_mul_descFactorial hsx
  have hfy : (y - s).factorial * y.descFactorial s = y.factorial :=
    Nat.factorial_mul_descFactorial hsy
  have hfac_prod :
      ((a + j).choose a * a.factorial * j.factorial) *
          ((x + y + j + a - s).choose (a - s) * (a - s).factorial) *
          ((x + y + j).choose s * s.factorial * (x + y + j - s).factorial) *
          ((x + y + j - s).choose (j + s) * (x + y - 2 * s).factorial) *
          ((x + y - 2 * s).choose (x - s) * (x - s).factorial * (y - s).factorial) =
        (j + a).descFactorial (a - s) * (x + y + j + a - s).descFactorial (a - s) *
          (x + y + j).factorial * ((x + y + j - s).factorial * (x + y - 2 * s).factorial) := by
    rw [hf1, ← hf2, hf4, hf5, hf7]
    calc
      ((j + s).factorial * (j + a).descFactorial (a - s)) *
          (x + y + j + a - s).descFactorial (a - s) * (x + y + j).factorial *
          ((x + y + j - s).choose (j + s) * (x + y - 2 * s).factorial) *
          (x + y - 2 * s).factorial
        = (j + a).descFactorial (a - s) * (x + y + j + a - s).descFactorial (a - s) *
            (x + y + j).factorial *
            (((x + y + j - s).choose (j + s) * (j + s).factorial * (x + y - 2 * s).factorial) *
              (x + y - 2 * s).factorial) := by ring
      _ = (j + a).descFactorial (a - s) * (x + y + j + a - s).descFactorial (a - s) *
            (x + y + j).factorial * ((x + y + j - s).factorial * (x + y - 2 * s).factorial) := by
            rw [hf6]
  calc
    (a + j).choose a * (x + y + j + a - s).choose (a - s) * (x + y + j).choose s *
        (x + y + j - s).choose (j + s) * (x + y - 2 * s).choose (x - s) *
        (a.factorial ^ 2 * j.factorial * x.factorial * y.factorial) *
        ((x + y + j - s).factorial * (x + y - 2 * s).factorial)
      = (((a + j).choose a * a.factorial * j.factorial) *
          ((x + y + j + a - s).choose (a - s) * (a - s).factorial) *
          ((x + y + j).choose s * s.factorial * (x + y + j - s).factorial) *
          ((x + y + j - s).choose (j + s) * (x + y - 2 * s).factorial) *
          ((x + y - 2 * s).choose (x - s) * (x - s).factorial * (y - s).factorial)) *
          (a.choose s * x.descFactorial s * y.descFactorial s) := by
          rw [← hfx, ← hfy, sq]
          nth_rw 2 [← hf3]
          ring
    _ = ((j + a).descFactorial (a - s) * (x + y + j + a - s).descFactorial (a - s) *
          (x + y + j).factorial * ((x + y + j - s).factorial * (x + y - 2 * s).factorial)) *
          (a.choose s * x.descFactorial s * y.descFactorial s) := by rw [hfac_prod]
    _ = (x + y + j).factorial * (a.choose s * descTerm j x y a s) *
          ((x + y + j - s).factorial * (x + y - 2 * s).factorial) := by
          simp only [descTerm]
          ring

private lemma binomProdWeight_coeff_identity (j x y a : ℕ) :
    (x + y + j).choose j * (x + y).choose x * (a + j + x).choose a * (a + j + y).choose a =
      ∑ s ∈ Finset.range (a + 1),
        if s ≤ x then
          (a + j).choose a * (x + y + j + a - s).choose (a - s) * (x + y + j).choose s *
            (x + y + j - s).choose (j + s) * (x + y - 2 * s).choose (x - s)
        else 0 := by
  have hpos : 0 < a.factorial ^ 2 * j.factorial * x.factorial * y.factorial := by positivity
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  have h1 : (x + y + j).choose j * j.factorial * (x + y).factorial = (x + y + j).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ x + y + j)
    rwa [show x + y + j - j = x + y by omega] at h
  have h2 : (x + y).choose x * x.factorial * y.factorial = (x + y).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right x y)
    rwa [Nat.add_sub_cancel_left] at h
  have h3 : (a + j + x).choose a * a.factorial = (x + j + a).descFactorial a := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm,
      show a + j + x = x + j + a by omega]
  have h4 : (a + j + y).choose a * a.factorial = (y + j + a).descFactorial a := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm,
      show a + j + y = y + j + a by omega]
  have hL :
      (x + y + j).choose j * (x + y).choose x * (a + j + x).choose a * (a + j + y).choose a *
          (a.factorial ^ 2 * j.factorial * x.factorial * y.factorial) =
        (x + y + j).factorial * ((x + j + a).descFactorial a * (y + j + a).descFactorial a) := by
    calc
      (x + y + j).choose j * (x + y).choose x * (a + j + x).choose a * (a + j + y).choose a *
          (a.factorial ^ 2 * j.factorial * x.factorial * y.factorial)
        = ((x + y + j).choose j * j.factorial * ((x + y).choose x * x.factorial * y.factorial)) *
            ((a + j + x).choose a * a.factorial) * ((a + j + y).choose a * a.factorial) := by ring
      _ = (x + y + j).factorial * (x + j + a).descFactorial a * (y + j + a).descFactorial a := by
            rw [h2, h1, h3, h4]
      _ = (x + y + j).factorial * ((x + j + a).descFactorial a * (y + j + a).descFactorial a) := by
            ring
  rw [hL, descTerm_sum_eq j x y a, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_range] at hs
  exact (binomProdWeight_term_identity (Nat.lt_succ_iff.mp hs)).symm

private lemma mSum_zero_shift (F : ℕ → ℕ → ℤ → ℤ) {n j : ℕ} (hj : 2 * j ≤ n) (s : ℕ) (b : ℤ) :
    mSum F n (j + s) 0 b =
      ∑ v ∈ Finset.range (n - 2 * j + 1),
        ((if s ≤ v then (n - j - s).choose (j + s) * (n - 2 * j - 2 * s).choose (v - s)
          else 0 : ℕ) : ℤ) * F n (j + v) b := by
  by_cases hjs : 2 * (j + s) ≤ n
  · rw [mSum_def]
    have hsub1 : n - (j + s) = n - j - s := by omega
    have hsub2 : n - 2 * (j + s) = n - 2 * j - 2 * s := by omega
    rw [hsub1, hsub2]
    have hterm :
        ∑ w ∈ Finset.range (n - 2 * j - 2 * s + 1),
            ((n - 2 * j - 2 * s).choose w : ℤ) * (n.choose (j + s + w) : ℤ) ^ 0 *
              F n (j + s + w) b =
          ∑ w ∈ Finset.range (n - 2 * j - 2 * s + 1),
            ((n - 2 * j - 2 * s).choose w : ℤ) * F n (j + (s + w)) b := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp [add_assoc]
    have hshift := sum_shift_split (M := n - 2 * j) (by omega : 2 * s ≤ n - 2 * j)
      (fun v ↦ F n (j + v) b)
    rw [hterm, hshift, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp [mul_assoc]
  · have hlt : n < 2 * (j + s) := by omega
    rw [mSum_eq_zero_of_lt hlt]
    symm
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hgt : n - j - s < j + s := by omega
    split_ifs <;> simp [Nat.choose_eq_zero_of_lt hgt]

/-- Expansion of `mSum (binomProdWeight F a) n j 0 b` as a linear combination of `mSum`s of $F$
at $t = 0$. -/
theorem mSum_binomProdWeight (F : ℕ → ℕ → ℤ → ℤ) (n j a : ℕ) (b : ℤ) :
    mSum (binomProdWeight F a) n j 0 b =
      ((a + j).choose a : ℤ) *
        ∑ l ∈ Finset.range (a + 1),
          ((n - j + l).choose l : ℤ) * ((n - j).choose (a - l) : ℤ) *
            mSum F n (j + a - l) 0 b := by
  by_cases hj : 2 * j ≤ n
  · have hL :
        mSum (binomProdWeight F a) n j 0 b =
          ∑ v ∈ Finset.range (n - 2 * j + 1),
            (((n - j).choose j * (n - 2 * j).choose v * (a + (j + v)).choose a *
                (a + (n - (j + v))).choose a : ℕ) : ℤ) * F n (j + v) b := by
      rw [mSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [binomProdWeight_def]
      simp only [pow_zero, mul_one, Nat.cast_mul]
      ring
    have href :
        ∑ l ∈ Finset.range (a + 1),
            ((n - j + l).choose l : ℤ) * ((n - j).choose (a - l) : ℤ) *
              mSum F n (j + a - l) 0 b =
          ∑ s ∈ Finset.range (a + 1),
            ((n - j + (a - s)).choose (a - s) : ℤ) * ((n - j).choose s : ℤ) *
              mSum F n (j + s) 0 b := by
      rw [← Finset.sum_range_reflect
        (fun l ↦ ((n - j + l).choose l : ℤ) * ((n - j).choose (a - l) : ℤ) *
          mSum F n (j + a - l) 0 b) (a + 1)]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      have hs' : s ≤ a := Nat.lt_succ_iff.mp hs
      rw [Nat.add_sub_cancel, show a - (a - s) = s by omega, show j + a - (a - s) = j + s by omega]
    have hR_inner : ∀ s ∈ Finset.range (a + 1),
        ((a + j).choose a : ℤ) *
            (((n - j + (a - s)).choose (a - s) : ℤ) * ((n - j).choose s : ℤ) *
              mSum F n (j + s) 0 b) =
          ∑ v ∈ Finset.range (n - 2 * j + 1),
            ((if s ≤ v then
              (a + j).choose a * (n - j + a - s).choose (a - s) * (n - j).choose s *
                (n - j - s).choose (j + s) * (n - 2 * j - 2 * s).choose (v - s)
            else 0 : ℕ) : ℤ) * F n (j + v) b := by
      intro s hs
      rw [Finset.mem_range] at hs
      have hs' : s ≤ a := Nat.lt_succ_iff.mp hs
      rw [mSum_zero_shift F hj s b, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs with hsv
      · rw [show n - j + (a - s) = n - j + a - s by omega]
        push_cast
        ring
      · simp
    rw [hL, href, Finset.mul_sum, Finset.sum_congr rfl hR_inner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [Finset.mem_range] at hv
    have hv' : v ≤ n - 2 * j := Nat.lt_succ_iff.mp hv
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    set x := v
    set y := n - 2 * j - v
    have hnj : n - j = x + y + j := by omega
    have hn_jv : n - (j + v) = j + y := by omega
    have hn2j : n - 2 * j = x + y := by omega
    have hcid := binomProdWeight_coeff_identity j x y a
    have hx1 : a + (j + v) = x + j + a := by omega
    have hy1 : a + (j + y) = y + j + a := by omega
    have hsum_eq :
        ∑ s ∈ Finset.range (a + 1),
            (if s ≤ v then
              (a + j).choose a * (n - j + a - s).choose (a - s) * (n - j).choose s *
                (n - j - s).choose (j + s) * (n - 2 * j - 2 * s).choose (v - s)
            else 0) =
          (n - j).choose j * (n - 2 * j).choose v * (a + (j + v)).choose a *
            (a + (n - (j + v))).choose a := by
      rw [hnj, hn_jv, hn2j, hx1, hy1, ← hcid]
      have hx2 : a + j + x = x + j + a := by omega
      have hy2 : a + j + y = y + j + a := by omega
      rw [hx2, hy2]
    rw [hsum_eq]
  · have hlt : n < 2 * j := by omega
    rw [mSum_eq_zero_of_lt hlt]
    symm
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l hl ↦ ?_)
    rw [Finset.mem_range] at hl
    have hl' : l ≤ a := Nat.lt_succ_iff.mp hl
    rw [mSum_eq_zero_of_lt (by omega : n < 2 * (j + a - l)), mul_zero]

/-! ### Alternating Catalan Triangle Sum $S(2n, m)$ and Auxiliary Sum $Q(2n, m, a)$ -/

/-- Kernel for the alternating Catalan triangle convolution:
$k \mapsto (-1)^k C(N, k) C(N, N - k)$. -/
def catalanKernel (N k : ℕ) (_ : ℤ) : ℤ :=
  (-1 : ℤ) ^ k * (Nat.catalanTriangle N k : ℤ) * (Nat.catalanTriangle N (N - k) : ℤ)

/-- Definitional unfolding lemma for `catalanKernel`. -/
theorem catalanKernel_def (N k : ℕ) (a : ℤ) :
    catalanKernel N k a =
      (-1 : ℤ) ^ k * (Nat.catalanTriangle N k : ℤ) * (Nat.catalanTriangle N (N - k) : ℤ) :=
  rfl

/-- Alternating Catalan triangle convolution sum
$S(2n, m) = \sum_{k = 0}^{2n} (-1)^k \binom{2n}{k}^m C(2n, k) C(2n, 2n - k)$. -/
def catalanAltSum (n m : ℕ) : ℤ :=
  binomWeightSum catalanKernel (2 * n) m 0

/-- Definitional unfolding lemma for `catalanAltSum`. -/
theorem catalanAltSum_def (n m : ℕ) :
    catalanAltSum n m = binomWeightSum catalanKernel (2 * n) m 0 :=
  rfl

/-- Explicit summation expansion of `catalanAltSum n m`. -/
theorem catalanAltSum_eq_sum (n m : ℕ) :
    catalanAltSum n m =
      ∑ k ∈ Finset.range (2 * n + 1),
        (-1 : ℤ) ^ k * ((2 * n).choose k : ℤ) ^ m *
          (Nat.catalanTriangle (2 * n) k : ℤ) *
          (Nat.catalanTriangle (2 * n) (2 * n - k) : ℤ) := by
  rw [catalanAltSum_def, binomWeightSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [catalanKernel_def]
  ring

/-- Base $M$-sum representation of `catalanAltSum n m` for $m \ge 1$. -/
theorem catalanAltSum_eq_mSum_zero (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    catalanAltSum n m = mSum catalanKernel (2 * n) 0 (m - 1) 0 :=
  binomWeightSum_eq_mSum_zero catalanKernel (2 * n) hm 0

/-- Kernel for the auxiliary binomial sum $Q(2n, m, a)$:
$k \mapsto (-1)^k \binom{a + k}{a} \binom{a + N - k}{a}$. -/
def qKernel (a N k : ℕ) (_ : ℤ) : ℤ :=
  (-1 : ℤ) ^ k * ((a + k).choose a : ℤ) * ((a + (N - k)).choose a : ℤ)

/-- Definitional unfolding lemma for `qKernel`. -/
theorem qKernel_def (a N k : ℕ) (b : ℤ) :
    qKernel a N k b =
      (-1 : ℤ) ^ k * ((a + k).choose a : ℤ) * ((a + (N - k)).choose a : ℤ) :=
  rfl

/-- Auxiliary binomial sum
$Q(2n, m, a) = \sum_{k = 0}^{2n} (-1)^k \binom{2n}{k}^m \binom{a + k}{a} \binom{a + 2n - k}{a}$. -/
def qSum (n m a : ℕ) : ℤ :=
  binomWeightSum (qKernel a) (2 * n) m (a : ℤ)

/-- Definitional unfolding lemma for `qSum`. -/
theorem qSum_def (n m a : ℕ) :
    qSum n m a = binomWeightSum (qKernel a) (2 * n) m (a : ℤ) :=
  rfl

private def altKernel (_ k : ℕ) (_ : ℤ) : ℤ := (-1 : ℤ) ^ k

private lemma mSum_altKernel_zero (n J : ℕ) (b : ℤ) :
    mSum altKernel (2 * n) J 0 b = if J = n then (-1 : ℤ) ^ n else 0 := by
  by_cases hJ : J ≤ n
  · rw [mSum_def]
    have hsum :
        ∑ v ∈ Finset.range (2 * n - 2 * J + 1),
            ((2 * n - 2 * J).choose v : ℤ) * ((2 * n).choose (J + v) : ℤ) ^ 0 *
              altKernel (2 * n) (J + v) b =
          (-1 : ℤ) ^ J *
            ∑ v ∈ Finset.range (2 * n - 2 * J + 1),
              (-1 : ℤ) ^ v * ((2 * n - 2 * J).choose v : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [altKernel, pow_zero, mul_one, pow_add]
      ring
    rw [hsum, Int.alternating_sum_range_choose]
    by_cases hJn : J = n
    · subst hJn
      simp [show 2 * J - J = J by omega]
    · have hne : 2 * n - 2 * J ≠ 0 := by omega
      rw [ite_eq_right hne, ite_eq_right hJn]
      simp
  · have hlt : 2 * n < 2 * J := by omega
    rw [mSum_eq_zero_of_lt hlt, ite_eq_right (by omega : J ≠ n)]

private lemma qKernel_eq_binomProdWeight (a : ℕ) :
    qKernel a = binomProdWeight altKernel a := by
  funext N k b
  rw [qKernel_def, binomProdWeight_def, altKernel]
  ring

/-- Exact closed form for `mSum (qKernel a) (2 * n) j 0 a` when $j \le n$. -/
theorem mSum_qSum_zero {n j a : ℕ} (hj : j ≤ n) :
    mSum (qKernel a) (2 * n) j 0 (a : ℤ) =
      (-1 : ℤ) ^ n * ((a + n).choose a : ℤ) * ((a + j).choose j : ℤ) *
        (a.choose (n - j) : ℤ) := by
  rw [qKernel_eq_binomProdWeight, mSum_binomProdWeight]
  by_cases ha : n - j ≤ a
  · have hsum_alt :
        ∑ l ∈ Finset.range (a + 1),
            ((2 * n - j + l).choose l : ℤ) * ((2 * n - j).choose (a - l) : ℤ) *
              mSum altKernel (2 * n) (j + a - l) 0 (a : ℤ) =
          ∑ l ∈ Finset.range (a + 1),
            if l = j + a - n then
              ((2 * n - j + l).choose l : ℤ) * ((2 * n - j).choose (a - l) : ℤ) * (-1 : ℤ) ^ n
            else 0 := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_range] at hl
      have hl' : l ≤ a := Nat.lt_succ_iff.mp hl
      rw [mSum_altKernel_zero]
      have hiff : j + a - l = n ↔ l = j + a - n := by omega
      by_cases hl0 : l = j + a - n
      · rw [ite_eq_left (hiff.mpr hl0), ite_eq_left hl0]
      · rw [ite_eq_right (mt hiff.mp hl0), ite_eq_right hl0, mul_zero]
    have hmem : j + a - n ∈ Finset.range (a + 1) := Finset.mem_range.mpr (by omega)
    rw [hsum_alt, Finset.sum_eq_single (j + a - n)
      (fun l _ hl ↦ by rw [ite_eq_right hl])
      (fun habs ↦ absurd hmem habs), ite_eq_left rfl]
    have hsub1 : a - (j + a - n) = n - j := by omega
    have hadd1 : 2 * n - j + (j + a - n) = a + n := by omega
    rw [hsub1, hadd1]
    have hbinom :
        (a + n).choose (j + a - n) * (2 * n - j).choose (n - j) =
          (a + n).choose a * a.choose (n - j) := by
      have hsym1 : (a + n).choose (j + a - n) = (a + n).choose (2 * n - j) :=
        Nat.choose_symm_of_eq_add (by omega)
      have h1 : (a + n).choose (2 * n - j) * (2 * n - j).choose (n - j) =
          (a + n).choose (n - j) * (a + j).choose n := by
        have h := Nat.choose_mul (n := a + n) (k := 2 * n - j) (s := n - j) (by omega)
        rwa [show a + n - (n - j) = a + j by omega,
          show 2 * n - j - (n - j) = n by omega] at h
      have hsym2 : (a + j).choose n = (a + j).choose (a - (n - j)) :=
        Nat.choose_symm_of_eq_add (by omega)
      have h2 : (a + n).choose a * a.choose (n - j) =
          (a + n).choose (n - j) * (a + j).choose (a - (n - j)) := by
        have h := Nat.choose_mul (n := a + n) (k := a) (s := n - j) ha
        rwa [show a + n - (n - j) = a + j by omega] at h
      rw [hsym1, h1, hsym2, h2]
    have hsym_aj : (a + j).choose a = (a + j).choose j := Nat.choose_symm_add
    calc
      ((a + j).choose a : ℤ) *
          (((a + n).choose (j + a - n) : ℤ) * ((2 * n - j).choose (n - j) : ℤ) * (-1 : ℤ) ^ n)
        = (-1 : ℤ) ^ n * (((a + n).choose (j + a - n) * (2 * n - j).choose (n - j) : ℕ) : ℤ) *
            ((a + j).choose a : ℤ) := by
            push_cast
            ring
      _ = (-1 : ℤ) ^ n * (((a + n).choose a * a.choose (n - j) : ℕ) : ℤ) *
            ((a + j).choose j : ℤ) := by
            rw [hbinom, hsym_aj]
      _ = (-1 : ℤ) ^ n * ((a + n).choose a : ℤ) * ((a + j).choose j : ℤ) *
            (a.choose (n - j) : ℤ) := by
            push_cast
            ring
  · have hja : j + a < n := by omega
    have hsum_zero :
        ∑ l ∈ Finset.range (a + 1),
            ((2 * n - j + l).choose l : ℤ) * ((2 * n - j).choose (a - l) : ℤ) *
              mSum altKernel (2 * n) (j + a - l) 0 (a : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [mSum_altKernel_zero, ite_eq_right (by omega : j + a - l ≠ n), mul_zero]
    rw [hsum_zero, mul_zero, Nat.choose_eq_zero_of_lt (by omega : a < n - j)]
    simp

/-- Exact closed form for `mSum (qKernel a) (2 * n) j 1 a` when $j \le n$. -/
theorem mSum_qSum_one {n j a : ℕ} (hj : j ≤ n) :
    mSum (qKernel a) (2 * n) j 1 (a : ℤ) =
      (-1 : ℤ) ^ n * ((2 * n).choose n : ℤ) *
        ∑ u ∈ Finset.range (n - j + 1),
          (n.choose (j + u) : ℤ) * ((j + u).choose u : ℤ) *
            ((a + j + u).choose (j + u) : ℤ) * ((a + n).choose (2 * n - j - u) : ℤ) := by
  rw [mSum_succ]
  have hhalf : (2 * n - 2 * j) / 2 = n - j := by omega
  rw [hhalf]
  have hLHS :
      ((2 * n).choose j : ℤ) *
          ∑ u ∈ Finset.range (n - j + 1),
            ((2 * n - j).choose u : ℤ) * mSum (qKernel a) (2 * n) (j + u) 0 (a : ℤ) =
        (-1 : ℤ) ^ n *
          ∑ u ∈ Finset.range (n - j + 1),
            (((2 * n).choose j * (2 * n - j).choose u * (a + n).choose a *
                (a + (j + u)).choose (j + u) * a.choose (n - (j + u)) : ℕ) : ℤ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mem_range] at hu
    have hju : j + u ≤ n := by omega
    rw [mSum_qSum_zero hju]
    push_cast
    ring
  rw [hLHS, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Finset.mem_range] at hu
  have hju : j + u ≤ n := by omega
  have hid1 : (2 * n).choose j * (2 * n - j).choose u =
      (2 * n).choose (j + u) * (j + u).choose u := by
    have h := Nat.choose_mul (n := 2 * n) (k := j + u) (s := j) (Nat.le_add_right j u)
    rw [Nat.add_sub_cancel_left] at h
    rw [← h, Nat.choose_symm_add]
  have hid2 : (a + n).choose a * a.choose (n - (j + u)) =
      (a + n).choose (2 * n - j - u) * (2 * n - j - u).choose n := by
    rcases lt_or_ge a (n - (j + u)) with ha | ha
    · have ha2 : a + n < 2 * n - j - u := by omega
      rw [Nat.choose_eq_zero_of_lt ha, Nat.choose_eq_zero_of_lt ha2, mul_zero, zero_mul]
    · have h := Nat.choose_mul (n := a + n) (k := 2 * n - j - u) (s := n) (by omega)
      rw [Nat.add_sub_cancel_right, show 2 * n - j - u - n = n - (j + u) by omega,
        ← Nat.choose_symm_add (a := a) (b := n)] at h
      exact h.symm
  have hid3 : (2 * n).choose (j + u) * (2 * n - j - u).choose n =
      (2 * n).choose n * n.choose (j + u) := by
    have hsym1 : (2 * n).choose (j + u) = (2 * n).choose (2 * n - j - u) :=
      Nat.choose_symm_of_eq_add (by omega)
    have h := Nat.choose_mul (n := 2 * n) (k := 2 * n - j - u) (s := n) (by omega)
    rw [hsym1, h, show 2 * n - n = n by omega, show 2 * n - j - u - n = n - (j + u) by omega,
      Nat.choose_symm hju]
  have hnat :
      (2 * n).choose j * (2 * n - j).choose u * (a + n).choose a *
          (a + (j + u)).choose (j + u) * a.choose (n - (j + u)) =
        (2 * n).choose n * (n.choose (j + u) * (j + u).choose u *
          (a + j + u).choose (j + u) * (a + n).choose (2 * n - j - u)) := by
    calc
      (2 * n).choose j * (2 * n - j).choose u * (a + n).choose a *
          (a + (j + u)).choose (j + u) * a.choose (n - (j + u))
        = ((2 * n).choose j * (2 * n - j).choose u) *
            ((a + n).choose a * a.choose (n - (j + u))) * (a + j + u).choose (j + u) := by
            rw [add_assoc]
            ring
      _ = ((2 * n).choose (j + u) * (j + u).choose u) *
            ((a + n).choose (2 * n - j - u) * (2 * n - j - u).choose n) *
            (a + j + u).choose (j + u) := by rw [hid1, hid2]
      _ = ((2 * n).choose (j + u) * (2 * n - j - u).choose n) *
            (j + u).choose u * (a + j + u).choose (j + u) * (a + n).choose (2 * n - j - u) := by
            ring
      _ = (2 * n).choose n * (n.choose (j + u) * (j + u).choose u *
            (a + j + u).choose (j + u) * (a + n).choose (2 * n - j - u)) := by
            rw [hid3]
            ring
  have hz :
      ((-1 : ℤ) ^ n) *
          (((2 * n).choose j * (2 * n - j).choose u * (a + n).choose a *
              (a + (j + u)).choose (j + u) * a.choose (n - (j + u)) : ℕ) : ℤ) =
        ((-1 : ℤ) ^ n) * ((2 * n).choose n : ℤ) *
          ((n.choose (j + u) : ℤ) * ((j + u).choose u : ℤ) *
            ((a + j + u).choose (j + u) : ℤ) * ((a + n).choose (2 * n - j - u) : ℤ)) := by
    have hnat' :
        (((2 * n).choose j * (2 * n - j).choose u * (a + n).choose a *
            (a + (j + u)).choose (j + u) * a.choose (n - (j + u)) : ℕ) : ℤ) =
          (((2 * n).choose n * (n.choose (j + u) * (j + u).choose u *
            (a + j + u).choose (j + u) * (a + n).choose (2 * n - j - u)) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    rw [hnat']
    push_cast
    ring
  simpa only [mul_assoc] using hz

private lemma dvd_mSum_qKernel_of_zero {n a : ℕ} (j t : ℕ) :
    ((a + n).choose a : ℤ) ∣ mSum (qKernel a) (2 * n) j t (a : ℤ) := by
  induction t generalizing j with
  | zero =>
    by_cases hj : j ≤ n
    · rw [mSum_qSum_zero hj]
      refine ⟨(-1 : ℤ) ^ n * ((a + j).choose j : ℤ) * (a.choose (n - j) : ℤ), by ring⟩
    · rw [mSum_eq_zero_of_lt (by omega)]
      exact dvd_zero _
  | succ t ih =>
    rw [mSum_succ]
    refine dvd_mul_of_dvd_right (Finset.dvd_sum fun u _ ↦ ?_) _
    exact dvd_mul_of_dvd_right (ih (j + u)) _

private lemma centralBinom_dvd_mSum_qKernel_succ {n a : ℕ} (j t : ℕ) :
    ((2 * n).choose n : ℤ) ∣ mSum (qKernel a) (2 * n) j (t + 1) (a : ℤ) := by
  induction t generalizing j with
  | zero =>
    by_cases hj : j ≤ n
    · rw [mSum_qSum_one hj]
      refine ⟨(-1 : ℤ) ^ n * ∑ u ∈ Finset.range (n - j + 1),
        (n.choose (j + u) : ℤ) * ((j + u).choose u : ℤ) *
          ((a + j + u).choose (j + u) : ℤ) * ((a + n).choose (2 * n - j - u) : ℤ), by ring⟩
    · rw [mSum_eq_zero_of_lt (by omega)]
      exact dvd_zero _
  | succ t ih =>
    rw [mSum_succ]
    refine dvd_mul_of_dvd_right (Finset.dvd_sum fun u _ ↦ ?_) _
    exact dvd_mul_of_dvd_right (ih (j + u)) _

/-- Divisibility of $Q(2n, m, a)$ by $\mathrm{lcm}(\binom{a + n}{a}, \binom{2n}{n})$ for all
$n \ge 0$, $m \ge 1$, and $a \ge 0$. -/
theorem lcm_dvd_qSum (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (a : ℕ) :
    (Nat.lcm ((a + n).choose a) ((2 * n).choose n) : ℤ) ∣ qSum n m a := by
  have hdvd1 : ((a + n).choose a : ℤ) ∣ qSum n m a := by
    rw [qSum_def, binomWeightSum_eq_mSum_zero _ _ hm]
    exact dvd_mSum_qKernel_of_zero 0 (m - 1)
  have hdvd2 : ((2 * n).choose n : ℤ) ∣ qSum n m a := by
    rcases eq_or_lt_of_le hm with rfl | hm2
    · rw [qSum_def, binomWeightSum_eq_mSum_zero _ _ le_rfl, Nat.sub_self,
        mSum_qSum_zero (Nat.zero_le n)]
      have hbin : (a + n).choose a * a.choose n = (a + n).choose (2 * n) * (2 * n).choose n := by
        rcases lt_or_ge a n with ha | ha
        · rw [Nat.choose_eq_zero_of_lt ha, Nat.choose_eq_zero_of_lt (by omega : a + n < 2 * n),
            mul_zero, zero_mul]
        · have h := Nat.choose_mul (n := a + n) (k := 2 * n) (s := n) (by omega)
          rw [Nat.add_sub_cancel_right, show 2 * n - n = n by omega,
            ← Nat.choose_symm_add (a := a) (b := n)] at h
          exact h.symm
      have hmul :
          (-1 : ℤ) ^ n * ((a + n).choose a : ℤ) * ((a + 0).choose 0 : ℤ) *
              (a.choose (n - 0) : ℤ) =
            (-1 : ℤ) ^ n * ((a + n).choose (2 * n) : ℤ) * ((2 * n).choose n : ℤ) := by
        simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero]
        have hbin' : (((a + n).choose a * a.choose n : ℕ) : ℤ) =
            (((a + n).choose (2 * n) * (2 * n).choose n : ℕ) : ℤ) := congrArg Nat.cast hbin
        calc
          (-1 : ℤ) ^ n * ((a + n).choose a : ℤ) * (a.choose n : ℤ)
            = (-1 : ℤ) ^ n * (((a + n).choose a * a.choose n : ℕ) : ℤ) := by
              push_cast
              ring
          _ = (-1 : ℤ) ^ n * (((a + n).choose (2 * n) * (2 * n).choose n : ℕ) : ℤ) := by
              rw [hbin']
          _ = (-1 : ℤ) ^ n * ((a + n).choose (2 * n) : ℤ) * ((2 * n).choose n : ℤ) := by
              push_cast
              ring
      rw [hmul]
      exact ⟨(-1 : ℤ) ^ n * ((a + n).choose (2 * n) : ℤ), by ring⟩
    · have hm' : m - 1 = (m - 2) + 1 := by omega
      rw [qSum_def, binomWeightSum_eq_mSum_zero _ _ hm, hm']
      exact centralBinom_dvd_mSum_qKernel_succ 0 (m - 2)
  have hlcm : Nat.lcm ((a + n).choose a) ((2 * n).choose n) ∣ (qSum n m a).natAbs :=
    Nat.lcm_dvd (Int.natCast_dvd.mp hdvd1) (Int.natCast_dvd.mp hdvd2)
  exact Int.natCast_dvd.mpr hlcm

end Papers.arxiv_2503_05013
