module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeck Lim, Akshat Mudgal, Cosmin Pohoata,
   Xuancheng Shao, "On exponential Freiman dimension", arXiv:2512.14403,
   https://arxiv.org/abs/2512.14403. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14403.Defs
public import Papers.arxiv_2512_14403.OddModifiedIneq

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2512_14403.Parallelepiped
import Papers.arxiv_2512_14403.Preliminary
import Papers.arxiv_2512_14403.SmallDim

/-!
# Odd Dimensions and Exception Classification

This module completes Section 5 of *On exponential Freiman dimension* (`arXiv:2512.14403`),
classifying the one-step redistribution exceptions via `kefPoly` and `kef_pos_iff` and
establishing Theorem 1.2 (`mainIneq_odd`) for all odd dimensions $d = 2m + 1 \ge 7$ ($m \ge 3$).
The modified strong inequalities (`strongIneq2`, `strongIneq3`, `strongIneq4`) and the middle-slice
bound (`mainIneq_odd_mid`) live in `Papers.arxiv_2512_14403.OddModifiedIneq`.

## Main declarations

* `Papers.arxiv_2512_14403.kefPoly`,
  `Papers.arxiv_2512_14403.kef_pos_iff`: exception polynomial and classification.
* `Papers.arxiv_2512_14403.mainIneq_odd`: Theorem 1.2 for all odd $d = 2m + 1 \ge 7$
  and $0 \le k < 2m + 1$.

## Source correspondence

From `A+A_cubes_arxiv.tex`, Section 5:
* Subsection 5.2: `kefPoly`, `kef_pos_iff`.
* Subsection 5.2: `mainIneq_odd` (using `strongIneq2`, `mainIneq_odd_mid`, `strongIneq3`, and
  `strongIneq4` from `OddModifiedIneq`).

## Source notes

In Subsection 5.2, the one-step redistribution sufficiency inequality writes $\frac{m+1}{k-m}$
rather than $\frac{m+2}{k-m-1}$ as the coefficient of $C_d - D_{k-m-1}$; at $(k, m) = (15, 8)$
this makes $f_1(15, 8) = -87 \le 0$ even though single-step redistribution from $X_5$ alone does
not cover $X_6$ and $X_7$. In `mainIneq_odd`, $(15, 8)$ is closed via two-step redistribution
from $D_4$ and $D_5$. (For the $k = 3$ counterexample and repair to `\label{lem:strongineq3}`,
see `Papers.arxiv_2512_14403.OddModifiedIneq`.)
-/

public section

namespace Papers.arxiv_2512_14403

/-! ### Section 1: Exception Classification (`lem:kef`) -/

/-- Exception classification polynomial $f_1(k, m)$ from Subsection 5.2. -/
@[expose] noncomputable def kefPoly (k m : ℕ) : ℝ :=
  (m + 2 : ℝ) * (m + 1) * ((2 : ℝ) ^ (k - m) - 3 / 2) +
  (m + 1) * ((k : ℝ) - m - 1) * ((2 : ℝ) ^ (k - m - 1) - 3 / 2) -
  ((k : ℝ) - m - 1) * (k - m) * (3 * (2 : ℝ) ^ (m - 1) - (2 : ℝ) ^ (k - m - 2) + 3 / 2)

/-- Definitional unfolding of `kefPoly`. -/
theorem kefPoly_def (k m : ℕ) :
    kefPoly k m =
      (m + 2 : ℝ) * (m + 1) * ((2 : ℝ) ^ (k - m) - 3 / 2) +
      (m + 1) * ((k : ℝ) - m - 1) * ((2 : ℝ) ^ (k - m - 1) - 3 / 2) -
      ((k : ℝ) - m - 1) * (k - m) * (3 * (2 : ℝ) ^ (m - 1) - (2 : ℝ) ^ (k - m - 2) + 3 / 2) :=
  rfl

private def kefInt (x m : ℕ) : ℤ :=
  ((m : ℤ) + 2) * ((m : ℤ) + 1) * (4 * (2 : ℤ) ^ x - 6) +
  ((m : ℤ) + 1) * ((x : ℤ) - 1) * (2 * (2 : ℤ) ^ x - 6) -
  ((x : ℤ) - 1) * (x : ℤ) * (12 * (2 : ℤ) ^ (m - 1) - (2 : ℤ) ^ x + 6)

private theorem kefPoly_eq_kefInt {m x : ℕ} (hx : 2 ≤ x) :
    4 * kefPoly (m + x) m = (kefInt x m : ℝ) := by
  rw [kefPoly_def, show m + x - m = x by omega]
  have hp1 : (2 : ℝ) ^ (x - 1) = 2 * (2 : ℝ) ^ (x - 2) := by
    rw [show x - 1 = x - 2 + 1 by omega, pow_succ']
  have hp2 : (2 : ℝ) ^ x = 4 * (2 : ℝ) ^ (x - 2) := by
    rw [show x = x - 2 + 2 by omega, pow_add]; norm_num; ring
  simp only [kefInt]; push_cast; rw [hp2, hp1]; ring

private theorem sq_bound_exp_half :
    ∀ k : ℕ, 8 ≤ k → ∀ m : ℕ, m ≤ 2 * k + 3 → 5 * m ^ 2 ≤ 12 * 2 ^ k := by
  intro k hk; induction k, hk using Nat.le_induction with
  | base => intro m hm; nlinarith
  | succ k hk ih =>
    intro m hm; have hp := ih (2 * k + 3) le_rfl
    have hpow : 12 * 2 ^ (k + 1) = 2 * (12 * 2 ^ k) := by ring
    have hmono := Nat.pow_le_pow_left hm 2; nlinarith

private theorem nat_bound_m_le_17 {m x : ℕ} (hx2 : 2 ≤ x) (hxm : x ≤ m - 1)
    (hineq : 6 * x * (x - 1) * 2 ^ (m - 1) < 5 * m ^ 2 * 2 ^ x) : m ≤ 17 := by
  by_contra hm18; have hm_ge : 18 ≤ m := by omega
  rcases le_or_gt x (m / 2) with hhalf | hhalf
  · have hx_prod : 2 ≤ x * (x - 1) := by nlinarith [show 1 ≤ x - 1 by omega]
    have hpm : 2 ^ ((m - 2) / 2) * 2 ^ (m / 2) ≤ 2 ^ (m - 1) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have hsq := sq_bound_exp_half ((m - 2) / 2) (by omega) m (by omega)
    have h1 : 12 * 2 ^ (m - 1) ≤ 6 * x * (x - 1) * 2 ^ (m - 1) := by
      nlinarith [Nat.two_pow_pos (m - 1)]
    have h2 := Nat.mul_le_mul_left (5 * m ^ 2) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hhalf)
    have h3 := Nat.mul_le_mul_right (2 ^ (m / 2)) hsq
    have h4 : 12 * 2 ^ ((m - 2) / 2) * 2 ^ (m / 2) ≤ 12 * 2 ^ (m - 1) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 12 hpm
    omega
  · by_cases hx_small : x ≤ m - 3
    · have hpm : 4 * 2 ^ x ≤ 2 ^ (m - 1) := by
        rw [show 4 * 2 ^ x = 2 ^ (x + 2) by ring]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have h5m : 5 * m ^ 2 < 24 * x * (x - 1) := by
        zify [show 1 ≤ x by omega]
        nlinarith [show (m : ℤ) + 1 ≤ 2 * x by omega, show (18 : ℤ) ≤ m by omega]
      have hmul : 5 * m ^ 2 * 2 ^ x < 24 * x * (x - 1) * 2 ^ x := by nlinarith [Nat.two_pow_pos x]
      have hrhs : 24 * x * (x - 1) * 2 ^ x ≤ 6 * x * (x - 1) * 2 ^ (m - 1) := by
        rw [show 24 * x * (x - 1) * 2 ^ x = 6 * x * (x - 1) * (4 * 2 ^ x) by ring]
        exact Nat.mul_le_mul_left _ hpm
      omega
    · rcases (by omega : x = m - 2 ∨ x = m - 1) with rfl | rfl
      · have hpow : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
          rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
        rw [hpow, show m - 2 - 1 = m - 3 by omega] at hineq
        have hlin : 5 * m ^ 2 ≤ 12 * (m - 2) * (m - 3) := by
          zify [show 2 ≤ m by omega, show 3 ≤ m by omega]; nlinarith
        nlinarith [Nat.mul_le_mul_right (2 ^ (m - 2)) hlin]
      · rw [show m - 1 - 1 = m - 2 by omega] at hineq
        have hlin : 5 * m ^ 2 ≤ 6 * (m - 1) * (m - 2) := by
          zify [show 1 ≤ m by omega, show 2 ≤ m by omega]; nlinarith
        nlinarith [Nat.mul_le_mul_right (2 ^ (m - 1)) hlin]

private theorem int_poly_contra_m17 {m x : ℕ} (hx2 : 2 ≤ x) (hxm : x ≤ m - 1) (hm17 : ¬ m ≤ 17)
    (A : ℤ) (hA : A ≤ 10 * (m : ℤ) ^ 2)
    (hP : 0 < A * (2 : ℤ) ^ x - 12 * (x : ℤ) * ((x : ℤ) - 1) * (2 : ℤ) ^ (m - 1)) : False := by
  have hmul := mul_le_mul_of_nonneg_right hA (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ x)
  have hlt1 : 6 * (x : ℤ) * ((x : ℤ) - 1) * (2 : ℤ) ^ (m - 1) <
      5 * (m : ℤ) ^ 2 * (2 : ℤ) ^ x := by linarith
  have hx1 : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := Nat.cast_sub (by omega)
  rw [← hx1] at hlt1; exact hm17 (nat_bound_m_le_17 hx2 hxm (by exact_mod_cast hlt1))

private theorem kefInt_pos_small_decide :
    ∀ m ∈ Finset.Icc 3 17, ∀ x ∈ Finset.Icc 2 (m - 1),
      (0 < kefInt x m ↔
        (m + x, m) ∈ ([(5, 3), (6, 4), (7, 4), (7, 5), (8, 5), (9, 5), (11, 6), (13, 7)] :
          List (ℕ × ℕ))) := by
  decide

/-- Classification of exceptions to one-step redistribution: for $m \ge 3$ and $m + 2 \le k \le
2m - 1$, $f_1(k, m) > 0$
precisely for the eight pairs $(5,3), (6,4), (7,4), (7,5), (8,5), (9,5), (11,6), (13,7)$. -/
theorem kef_pos_iff {k m : ℕ} (hm : 3 ≤ m) (hkm1 : m + 2 ≤ k) (hkm2 : k ≤ 2 * m - 1) :
    0 < kefPoly k m ↔
      (k, m) ∈ ([(5, 3), (6, 4), (7, 4), (7, 5), (8, 5), (9, 5), (11, 6), (13, 7)] :
        List (ℕ × ℕ)) := by
  let x := k - m; have hkx : k = m + x := by omega
  have hx2 : 2 ≤ x := by omega
  have hxm : x ≤ m - 1 := by omega
  have h4 : 4 * kefPoly k m = (kefInt x m : ℝ) := by rw [hkx]; exact kefPoly_eq_kefInt hx2
  have hiff : 0 < kefPoly k m ↔ 0 < kefInt x m :=
    ⟨fun hp ↦ by exact_mod_cast (by linarith : (0 : ℝ) < (kefInt x m : ℝ)),
     fun hp ↦ by have : (0 : ℝ) < (kefInt x m : ℝ) := Int.cast_pos.mpr hp; linarith⟩
  rw [hiff]
  by_cases hm17 : m ≤ 17
  · simpa [← hkx] using kefInt_pos_small_decide m
      (Finset.mem_Icc.mpr ⟨hm, hm17⟩) x (Finset.mem_Icc.mpr ⟨hx2, hxm⟩)
  · have hnot : ¬ (k, m) ∈ ([(5, 3), (6, 4), (7, 4), (7, 5), (8, 5), (9, 5), (11, 6),
        (13, 7)] : List (ℕ × ℕ)) := by
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]; omega
    refine ⟨fun hpos ↦ False.elim ?_, fun hmem ↦ absurd hmem hnot⟩
    have hcoeff_int : 4 * ((m : ℤ) + 2) * ((m : ℤ) + 1) + 2 * ((m : ℤ) + 1) * ((x : ℤ) - 1) +
        ((x : ℤ) - 1) * (x : ℤ) ≤ 10 * (m : ℤ) ^ 2 := by
      nlinarith [show (18 : ℤ) ≤ m by omega, show (x : ℤ) ≤ m - 1 by omega,
        show (2 : ℤ) ≤ x by omega]
    have hkef_lt : kefInt x m < (4 * ((m : ℤ) + 2) * ((m : ℤ) + 1) +
        2 * ((m : ℤ) + 1) * ((x : ℤ) - 1) + ((x : ℤ) - 1) * (x : ℤ)) * (2 : ℤ) ^ x -
        12 * (x : ℤ) * ((x : ℤ) - 1) * (2 : ℤ) ^ (m - 1) := by
      simp only [kefInt]
      linarith [show (0 : ℤ) < ((m : ℤ) + 2) * ((m : ℤ) + 1) by positivity,
        show (0 : ℤ) ≤ ((m : ℤ) + 1) * ((x : ℤ) - 1) by nlinarith,
        show (0 : ℤ) ≤ ((x : ℤ) - 1) * (x : ℤ) by nlinarith]
    exact int_poly_contra_m17 hx2 hxm hm17 _ hcoeff_int (lt_trans hpos hkef_lt)

/-! ### Section 2: Main Odd Theorem (`mainIneq_odd`) -/

private theorem odd_strongCoeff_ge_of_le {m k s : ℕ} (hm : 3 ≤ m) (hk : k ≤ m) :
    3 * (2 : ℝ) ^ m - 3 / 2 ≤ strongCoeff (2 * m + 1) k s := by
  rw [strongCoeff_def]
  by_cases hs0 : s = 0
  · subst hs0; rw [pow_zero, mul_one, Nat.sub_zero]
    rcases eq_or_ne k m with hkm | hkm
    · rw [hkm, show 2 * m + 1 - m = m + 1 by omega, pow_succ' (2 : ℝ) m]; linarith
    · have hpow : 4 * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (2 * m + 1 - k) := by
        rw [show 4 * (2 : ℝ) ^ m = (2 : ℝ) ^ (m + 2) by rw [pow_add]; norm_num; ring]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity,
        (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ (2 : ℝ) ^ m)]
  · have h2s : (2 : ℝ) ≤ (2 : ℝ) ^ s :=
      le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega : 1 ≤ s))
    have h2m1 : 2 * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (2 * m + 1 - k) := by
      rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h2m8 : (8 : ℝ) ≤ (2 : ℝ) ^ m :=
      le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hm)
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (k - s) by positivity]

private theorem odd_strongCoeff_ge_outside {m k s : ℕ} (hm : 3 ≤ m)
    (hkm1 : m + 2 ≤ k) (hkm2 : k ≤ 2 * m - 1) (hs1 : s ≠ k - m - 1) (hs2 : s ≠ k - m) :
    3 * (2 : ℝ) ^ m - 3 / 2 ≤ strongCoeff (2 * m + 1) k s := by
  rw [strongCoeff_def]
  have h2m8 : (8 : ℝ) ≤ (2 : ℝ) ^ m := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hm)
  rcases lt_or_gt_of_ne hs1 with hlt1 | hgt1
  · have hpow : 4 * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (k - s) := by
      rw [show 4 * (2 : ℝ) ^ m = (2 : ℝ) ^ (m + 2) by rw [pow_add]; norm_num; ring]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h2r : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m + 1 - k) := one_le_pow₀ (by norm_num)
    linarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ (2 * m + 1 - k) - 1) * (2 : ℝ) ^ s by positivity]
  · rcases eq_or_ne s (k - m + 1) with rfl | hs_ne
    · have hps : (2 : ℝ) ^ (2 * m + 1 - k) * (2 : ℝ) ^ (k - m + 1) = 4 * (2 : ℝ) ^ m := by
        rw [← pow_add, show 2 * m + 1 - k + (k - m + 1) = m + 2 by omega, pow_add]; norm_num; ring
      have hpl : (2 : ℝ) ^ (k - m + 1) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [sub_mul, hps]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (k - (k - m + 1)) by positivity]
    · have hpp : 8 * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (2 * m + 1 - k) * (2 : ℝ) ^ s := by
        rw [show 8 * (2 : ℝ) ^ m = (2 : ℝ) ^ (m + 3) by rw [pow_add]; norm_num; ring, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have h2r : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * m + 1 - k) :=
        le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega : 2 ≤ 2 * m + 1 - k))
      rw [sub_mul]; nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (k - s) by positivity]

private theorem odd_redistribution_pair {m k : ℕ} (hm : 3 ≤ m)
    (hkm1 : m + 2 ≤ k) (hkm2 : k ≤ 2 * m - 1)
    {x : (Fin k → Fin 2) → ℝ} {y : (Fin k → Fin 3) → ℝ} (h : ValidCubeSeq k x y) :
    ((k - m - 1 : ℕ) : ℝ) * ((k - m : ℕ) : ℝ) *
        ((3 * (2 : ℝ) ^ m - 3 / 2 - strongCoeff (2 * m + 1) k (k - m)) *
          sliceSum k (2 * m + 1 - k) x (k - m) +
         (3 * (2 : ℝ) ^ m - 3 / 2 - strongCoeff (2 * m + 1) k (k - m - 1)) *
          sliceSum k (2 * m + 1 - k) x (k - m - 1)) ≤
      ((m + 2 : ℝ) * (m + 1) * (3 * (2 : ℝ) ^ m - 3 / 2 - strongCoeff (2 * m + 1) k (k - m)) +
        (m + 2 : ℝ) * ((k - m : ℕ) : ℝ) *
          (3 * (2 : ℝ) ^ m - 3 / 2 - strongCoeff (2 * m + 1) k (k - m - 1))) *
        sliceSum k (2 * m + 1 - k) x (k - m - 2) := by
  let r := 2 * m + 1 - k
  have hred1 : ((k - m - 1 : ℕ) : ℝ) * sliceSum k r x (k - m - 1) ≤
      (m + 2 : ℝ) * sliceSum k r x (k - m - 2) := by
    have h0 := redistribution_mul (r := r) h (k - m - 2)
    rw [show (k - m - 2) + 1 = k - m - 1 by omega, show k - (k - m - 2) = m + 2 by omega] at h0
    push_cast at h0 ⊢; linarith
  have hred2 : ((k - m : ℕ) : ℝ) * sliceSum k r x (k - m) ≤
      (m + 1 : ℝ) * sliceSum k r x (k - m - 1) := by
    have h0 := redistribution_mul (r := r) h (k - m - 1)
    rw [show (k - m - 1) + 1 = k - m by omega, show k - (k - m - 1) = m + 1 by omega] at h0
    push_cast at h0 ⊢; linarith
  have hc_x : 0 ≤ 3 * (2 : ℝ) ^ m - 3 / 2 - strongCoeff (2 * m + 1) k (k - m) := by
    rw [strongCoeff_def, show k - (k - m) = m by omega, sub_mul,
      show (2 : ℝ) ^ (2 * m + 1 - k) * (2 : ℝ) ^ (k - m) = 2 * (2 : ℝ) ^ m from by
        rw [← pow_add, show 2 * m + 1 - k + (k - m) = m + 1 by omega, pow_succ']]
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k - m) :=
      le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega : 2 ≤ k - m))
    linarith
  have hc_xm1 : 0 ≤ 3 * (2 : ℝ) ^ m - 3 / 2 - strongCoeff (2 * m + 1) k (k - m - 1) := by
    rw [strongCoeff_def, show k - (k - m - 1) = m + 1 by omega, sub_mul,
      show (2 : ℝ) ^ (2 * m + 1 - k) * (2 : ℝ) ^ (k - m - 1) = (2 : ℝ) ^ m from by
        rw [← pow_add, show 2 * m + 1 - k + (k - m - 1) = m by omega], pow_succ' (2 : ℝ) m]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k - m - 1) :=
      le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega : 1 ≤ k - m - 1))
    linarith
  have h1 := mul_le_mul_of_nonneg_left hred2 (mul_nonneg (Nat.cast_nonneg (k - m - 1)) hc_x)
  have h2 := mul_le_mul_of_nonneg_left hred1 (add_nonneg
    (mul_nonneg (by positivity : (0 : ℝ) ≤ m + 1) hc_x)
    (mul_nonneg (Nat.cast_nonneg (k - m)) hc_xm1))
  dsimp only [r] at h1 h2
  have h1' := add_le_add_right h1 (((k - m - 1 : ℕ) : ℝ) * ((k - m : ℕ) : ℝ) *
    (3 * (2 : ℝ) ^ m - 3 / 2 - strongCoeff (2 * m + 1) k (k - m - 1)) *
    sliceSum k (2 * m + 1 - k) x (k - m - 1))
  exact le_trans (le_of_eq_of_le (by ring) h1')
    (le_trans (le_of_eq_of_le (by ring) h2) (le_of_eq (by ring)))

private theorem mainIneq_odd_split {m k : ℕ} (hm : 3 ≤ m)
    (hkm1 : m + 2 ≤ k) (hkm2 : k ≤ 2 * m - 1)
    {x : (Fin k → Fin 2) → ℝ} {y : (Fin k → Fin 3) → ℝ} (h : ValidCubeSeq k x y)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.range (k + 1))
    (hS_out : ∀ s ∈ Finset.range (k + 1) \ S, s ≠ k - m - 1 ∧ s ≠ k - m)
    (hS_in : ∑ s ∈ S, (3 * (2 : ℝ) ^ m - 3 / 2) * sliceSum k (2 * m + 1 - k) x s ≤
      ∑ s ∈ S, strongCoeff (2 * m + 1) k s * sliceSum k (2 * m + 1 - k) x s) :
    expFreimanConst (2 * m + 1) * ∑ u : Fin k → Fin 2, (x u) ^ (2 * m + 1 - k) ≤
      ∑ w : Fin k → Fin 3, (y w) ^ (2 * m + 1 - k) := by
  have hsi := strongIneq (d := 2 * m + 1) (k := k) (by omega) h
  rw [← sum_sliceSum_eq k (2 * m + 1 - k) x, Finset.mul_sum, expFreimanConst_two_mul_add_one hm,
    ← Finset.sum_sdiff hS_sub]
  rw [← Finset.sum_sdiff hS_sub] at hsi
  linarith [Finset.sum_le_sum fun s (hs : s ∈ Finset.range (k + 1) \ S) ↦
    mul_le_mul_of_nonneg_right (odd_strongCoeff_ge_outside hm hkm1 hkm2 (hS_out s hs).1
      (hS_out s hs).2) (sliceSum_nonneg (r := 2 * m + 1 - k) h.x_nonneg s)]

private theorem mainIneq_odd_redistribute {m k : ℕ} (hm : 3 ≤ m)
    (hkm1 : m + 2 ≤ k) (hkm2 : k ≤ 2 * m - 1)
    {x : (Fin k → Fin 2) → ℝ} {y : (Fin k → Fin 3) → ℝ} (h : ValidCubeSeq k x y)
    (hbound :
      (m + 2 : ℝ) * (m + 1) * (3 * (2 : ℝ) ^ m - 3 / 2 - strongCoeff (2 * m + 1) k (k - m)) +
      (m + 2 : ℝ) * ((k - m : ℕ) : ℝ) *
        (3 * (2 : ℝ) ^ m - 3 / 2 - strongCoeff (2 * m + 1) k (k - m - 1)) ≤
      ((k - m - 1 : ℕ) : ℝ) * ((k - m : ℕ) : ℝ) *
        (strongCoeff (2 * m + 1) k (k - m - 2) - (3 * (2 : ℝ) ^ m - 3 / 2))) :
    expFreimanConst (2 * m + 1) * ∑ u : Fin k → Fin 2, (x u) ^ (2 * m + 1 - k) ≤
      ∑ w : Fin k → Fin 3, (y w) ^ (2 * m + 1 - k) := by
  let r := 2 * m + 1 - k; let C := 3 * (2 : ℝ) ^ m - 3 / 2
  have hmul_c := le_trans (odd_redistribution_pair hm hkm1 hkm2 h)
    (mul_le_mul_of_nonneg_right hbound (sliceSum_nonneg (r := r) h.x_nonneg (k - m - 2)))
  have hpos : (0 : ℝ) < ((k - m - 1 : ℕ) : ℝ) * ((k - m : ℕ) : ℝ) := mul_pos
    (by exact_mod_cast (by omega : 0 < k - m - 1)) (by exact_mod_cast (by omega : 0 < k - m))
  have hcomb : (C - strongCoeff (2 * m + 1) k (k - m)) * sliceSum k r x (k - m) +
      (C - strongCoeff (2 * m + 1) k (k - m - 1)) * sliceSum k r x (k - m - 1) ≤
      (strongCoeff (2 * m + 1) k (k - m - 2) - C) * sliceSum k r x (k - m - 2) :=
    le_of_mul_le_mul_left (by dsimp [C, r]; linarith) hpos
  refine mainIneq_odd_split hm hkm1 hkm2 h {k - m - 2, k - m - 1, k - m}
    (fun s hs ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hs
                   rw [Finset.mem_range]; omega)
    (fun s hs ↦ by rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert,
                     Finset.mem_singleton, not_or, not_or] at hs; exact hs.2.2) ?_
  have hsum_eq : ∀ f : ℕ → ℝ,
      ∑ s ∈ ({k - m - 2, k - m - 1, k - m} : Finset ℕ), f s =
        f (k - m - 2) + f (k - m - 1) + f (k - m) := fun f ↦ by
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_singleton]
    ring
  rw [hsum_eq, hsum_eq]
  dsimp [C, r] at hcomb; linarith

private theorem mainIneq_odd_twoStep {m k : ℕ} (hm : 3 ≤ m)
    (hkm1 : m + 3 ≤ k) (hkm2 : k ≤ 2 * m - 1)
    {x : (Fin k → Fin 2) → ℝ} {y : (Fin k → Fin 3) → ℝ} (h : ValidCubeSeq k x y)
    (hbound :
      ((m + 2 : ℝ) * (m + 1) * (3 * (2 : ℝ) ^ m - 3 / 2 - strongCoeff (2 * m + 1) k (k - m)) +
        (m + 2 : ℝ) * ((k - m : ℕ) : ℝ) *
          (3 * (2 : ℝ) ^ m - 3 / 2 - strongCoeff (2 * m + 1) k (k - m - 1))) /
        (((k - m - 1 : ℕ) : ℝ) * ((k - m : ℕ) : ℝ)) ≤
      (strongCoeff (2 * m + 1) k (k - m - 2) - (3 * (2 : ℝ) ^ m - 3 / 2)) +
      ((k - m - 2 : ℕ) : ℝ) / (m + 3 : ℝ) *
        (strongCoeff (2 * m + 1) k (k - m - 3) - (3 * (2 : ℝ) ^ m - 3 / 2))) :
    expFreimanConst (2 * m + 1) * ∑ u : Fin k → Fin 2, (x u) ^ (2 * m + 1 - k) ≤
      ∑ w : Fin k → Fin 3, (y w) ^ (2 * m + 1 - k) := by
  let r := 2 * m + 1 - k; let C := 3 * (2 : ℝ) ^ m - 3 / 2
  have hred0' : ((k - m - 2 : ℕ) : ℝ) * sliceSum k r x (k - m - 2) ≤
      (m + 3 : ℝ) * sliceSum k r x (k - m - 3) := by
    have h0 := redistribution_mul (r := r) h (k - m - 3)
    rw [show (k - m - 3) + 1 = k - m - 2 by omega, show k - (k - m - 3) = m + 3 by omega] at h0
    push_cast at h0 ⊢; linarith
  have hxm_ge : 0 ≤ strongCoeff (2 * m + 1) k (k - m - 3) - C :=
    sub_nonneg.mpr (odd_strongCoeff_ge_outside hm (by omega) hkm2 (by omega) (by omega))
  have hpos : (0 : ℝ) < ((k - m - 1 : ℕ) : ℝ) * ((k - m : ℕ) : ℝ) := mul_pos
    (by exact_mod_cast (by omega : 0 < k - m - 1)) (by exact_mod_cast (by omega : 0 < k - m))
  have hdiv_pair :
      (C - strongCoeff (2 * m + 1) k (k - m)) * sliceSum k r x (k - m) +
        (C - strongCoeff (2 * m + 1) k (k - m - 1)) * sliceSum k r x (k - m - 1) ≤
      ((m + 2 : ℝ) * (m + 1) * (C - strongCoeff (2 * m + 1) k (k - m)) +
        (m + 2 : ℝ) * ((k - m : ℕ) : ℝ) * (C - strongCoeff (2 * m + 1) k (k - m - 1))) /
        (((k - m - 1 : ℕ) : ℝ) * ((k - m : ℕ) : ℝ)) * sliceSum k r x (k - m - 2) := by
    have hpair := odd_redistribution_pair hm (by omega) hkm2 h
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]; dsimp [C]; linarith
  have hstep0 : ((k - m - 2 : ℕ) : ℝ) / (m + 3 : ℝ) *
        (strongCoeff (2 * m + 1) k (k - m - 3) - C) * sliceSum k r x (k - m - 2) ≤
      (strongCoeff (2 * m + 1) k (k - m - 3) - C) * sliceSum k r x (k - m - 3) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < m + 3)]
    linarith [mul_le_mul_of_nonneg_left hred0' hxm_ge]
  refine mainIneq_odd_split hm (by omega) hkm2 h {k - m - 3, k - m - 2, k - m - 1, k - m}
    (fun s hs ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hs
                   rw [Finset.mem_range]; omega)
    (fun s hs ↦ by rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
                     Finset.mem_singleton, not_or, not_or, not_or] at hs; exact hs.2.2.2) ?_
  have hsum_eq : ∀ f : ℕ → ℝ,
      ∑ s ∈ ({k - m - 3, k - m - 2, k - m - 1, k - m} : Finset ℕ), f s =
        f (k - m - 3) + f (k - m - 2) + f (k - m - 1) + f (k - m) := fun f ↦ by
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_singleton]
    ring
  rw [hsum_eq, hsum_eq]
  dsimp [C, r] at hdiv_pair hstep0
  linarith [mul_le_mul_of_nonneg_right hbound (sliceSum_nonneg (r := r) h.x_nonneg (k - m - 2))]

private def kefTrueInt (x m : ℕ) : ℤ :=
  ((m : ℤ) + 2) * ((m : ℤ) + 1) * (4 * (2 : ℤ) ^ x - 6) +
  ((m : ℤ) + 2) * (x : ℤ) * (2 * (2 : ℤ) ^ x - 6) -
  ((x : ℤ) - 1) * (x : ℤ) * (12 * (2 : ℤ) ^ (m - 1) - (2 : ℤ) ^ x + 6)

private theorem kefTrue_small_decide :
    ∀ m ∈ Finset.Icc 3 17, ∀ x ∈ Finset.Icc 2 (m - 1),
      (m + x, m) ∉ ([(5, 3), (6, 4), (7, 4), (7, 5), (8, 5), (9, 5), (11, 6), (13, 7),
          (15, 8)] : List (ℕ × ℕ)) →
        kefTrueInt x m ≤ 0 := by
  decide

private theorem kefTrue_nonpos {k m : ℕ} (hm : 3 ≤ m) (hkm1 : m + 2 ≤ k) (hkm2 : k ≤ 2 * m - 1)
    (hnot : (k, m) ∉ ([(5, 3), (6, 4), (7, 4), (7, 5), (8, 5), (9, 5), (11, 6), (13, 7),
        (15, 8)] : List (ℕ × ℕ))) :
    (m + 2 : ℝ) * (m + 1) * (3 * (2 : ℝ) ^ m - 3 / 2 - strongCoeff (2 * m + 1) k (k - m)) +
      (m + 2 : ℝ) * ((k - m : ℕ) : ℝ) *
        (3 * (2 : ℝ) ^ m - 3 / 2 - strongCoeff (2 * m + 1) k (k - m - 1)) ≤
      ((k - m - 1 : ℕ) : ℝ) * ((k - m : ℕ) : ℝ) *
        (strongCoeff (2 * m + 1) k (k - m - 2) - (3 * (2 : ℝ) ^ m - 3 / 2)) := by
  set x := k - m; have hkx : k = m + x := by omega
  have hx2 : 2 ≤ x := by omega
  have hxm : x ≤ m - 1 := by omega
  have hdiff :
      4 * ((m + 2 : ℝ) * (m + 1) * (3 * (2 : ℝ) ^ m - 3 / 2 - strongCoeff (2 * m + 1) k x) +
        (m + 2 : ℝ) * (x : ℝ) * (3 * (2 : ℝ) ^ m - 3 / 2 - strongCoeff (2 * m + 1) k (x - 1)) -
        ((x - 1 : ℕ) : ℝ) * (x : ℝ) *
          (strongCoeff (2 * m + 1) k (x - 2) - (3 * (2 : ℝ) ^ m - 3 / 2))) =
      (kefTrueInt x m : ℝ) := by
    simp only [strongCoeff_def, kefTrueInt]
    have pm : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
      rw [← pow_succ', show m - 1 + 1 = m by omega]
    have pm1 : (2 : ℝ) ^ (m + 1) = 4 * (2 : ℝ) ^ (m - 1) := by rw [pow_succ', pm]; ring
    have pm2 : (2 : ℝ) ^ (m + 2) = 8 * (2 : ℝ) ^ (m - 1) := by rw [pow_succ', pm1]; ring
    have px1 : (2 : ℝ) ^ (x - 1) = 2 * (2 : ℝ) ^ (x - 2) := by
      rw [← pow_succ', show x - 2 + 1 = x - 1 by omega]
    have px2 : (2 : ℝ) ^ x = 4 * (2 : ℝ) ^ (x - 2) := by
      rw [show x = (x - 2) + 2 by omega, pow_add]; norm_num; ring
    have hx1 : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [show k - x = m by omega, show 2 * m + 1 - k = m + 1 - x by omega,
      show k - (x - 1) = m + 1 by omega, show k - (x - 2) = m + 2 by omega,
      sub_mul, sub_mul, sub_mul,
      show (2 : ℝ) ^ (m + 1 - x) * (2 : ℝ) ^ x = 2 * (2 : ℝ) ^ m from by
        rw [← pow_add, show m + 1 - x + x = m + 1 by omega, pow_succ'],
      show (2 : ℝ) ^ (m + 1 - x) * (2 : ℝ) ^ (x - 1) = (2 : ℝ) ^ m from by
        rw [← pow_add, show m + 1 - x + (x - 1) = m by omega],
      show (2 : ℝ) ^ (m + 1 - x) * (2 : ℝ) ^ (x - 2) = (2 : ℝ) ^ (m - 1) from by
        rw [← pow_add, show m + 1 - x + (x - 2) = m - 1 by omega]]
    push_cast; rw [hx1, pm2, pm1, pm, px2, px1]; ring
  have hint : kefTrueInt x m ≤ 0 := by
    by_cases hm17 : m ≤ 17
    · exact kefTrue_small_decide m (Finset.mem_Icc.mpr ⟨hm, hm17⟩)
        x (Finset.mem_Icc.mpr ⟨hx2, hxm⟩) (by simpa [← hkx] using hnot)
    · by_contra hpos_gt
      have hA : 4 * ((m : ℤ) + 2) * ((m : ℤ) + 1) + 2 * ((m : ℤ) + 2) * (x : ℤ) +
          ((x : ℤ) - 1) * (x : ℤ) ≤ 10 * (m : ℤ) ^ 2 := by
        nlinarith [show (18 : ℤ) ≤ m by omega, show (x : ℤ) ≤ m - 1 by omega,
          show (2 : ℤ) ≤ x by omega]
      refine int_poly_contra_m17 hx2 hxm hm17 _ hA (lt_trans (by omega : 0 < kefTrueInt x m) ?_)
      simp only [kefTrueInt]
      linarith [show (0 : ℤ) < ((m : ℤ) + 2) * ((m : ℤ) + 1) by positivity,
        show (0 : ℤ) ≤ ((m : ℤ) + 2) * (x : ℤ) by positivity,
        show (0 : ℤ) ≤ ((x : ℤ) - 1) * (x : ℤ) by nlinarith]
  linarith [show (kefTrueInt x m : ℝ) ≤ 0 from Int.cast_nonpos.mpr hint]

private theorem mainIneq_odd_si_si3 {m k : ℕ} (hm : 3 ≤ m) (hk4 : 4 ≤ k) (hkd : k < 2 * m + 1)
    {x : (Fin k → Fin 2) → ℝ} {y : (Fin k → Fin 3) → ℝ} (h : ValidCubeSeq k x y)
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hcoeff : ∀ s ∈ Finset.range (k + 1), 3 * (2 : ℝ) ^ m - 3 / 2 ≤
      (1 - w) * strongCoeff (2 * m + 1) k s + w * strongCoeffMod3 (2 * m + 1) k s) :
    expFreimanConst (2 * m + 1) * ∑ u : Fin k → Fin 2, (x u) ^ (2 * m + 1 - k) ≤
      ∑ w' : Fin k → Fin 3, (y w') ^ (2 * m + 1 - k) := by
  have havg : ∑ s ∈ Finset.range (k + 1),
      ((1 - w) * strongCoeff (2 * m + 1) k s + w * strongCoeffMod3 (2 * m + 1) k s) *
        sliceSum k (2 * m + 1 - k) x s ≤ ∑ w' : Fin k → Fin 3, (y w') ^ (2 * m + 1 - k) := by
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left (strongIneq hkd h) (sub_nonneg.mpr hw1),
      mul_le_mul_of_nonneg_left (strongIneq3 hk4 hkd h) hw0]
  rw [← sum_sliceSum_eq k (2 * m + 1 - k) x, Finset.mul_sum, expFreimanConst_two_mul_add_one hm]
  exact le_trans (Finset.sum_le_sum fun s hs ↦
    mul_le_mul_of_nonneg_right (hcoeff s hs) (sliceSum_nonneg h.x_nonneg s)) havg

private theorem mainIneq_odd_7_4
    {x : (Fin 7 → Fin 2) → ℝ} {y : (Fin 7 → Fin 3) → ℝ} (h : ValidCubeSeq 7 x y) :
    expFreimanConst 9 * ∑ u : Fin 7 → Fin 2, (x u) ^ (9 - 7) ≤
      ∑ w : Fin 7 → Fin 3, (y w) ^ (9 - 7) := by
  have hsi4 := strongIneq4 (d := 9) (k := 7) (t := 4) (by omega) (by omega) (by omega) h
  have hr0 := redistribution_mul (r := 2) h 0
  have hr1 := redistribution_mul (r := 2) h 1
  have hr2 := redistribution_mul (r := 2) h 2
  have hx_nn := sliceSum_nonneg (k := 7) (r := 2) h.x_nonneg
  have hsum : ∑ u : Fin 7 → Fin 2, (x u) ^ (9 - 7) = ∑ s ∈ Finset.range 8, sliceSum 7 2 x s :=
    (sum_sliceSum_eq 7 2 x).symm
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsi4 hsum
  norm_num [strongCoeffMod4_def, strongCoeff_def, Nat.choose] at hsi4 hr0 hr1 hr2
  have hC := expFreimanConst_two_mul_add_one (m := 4) (by omega); norm_num at hC
  rw [hC, hsum]; change (93 / 2 : ℝ) * _ ≤ _
  linarith [hx_nn 0, hx_nn 4, hx_nn 5, hx_nn 6, hx_nn 7]

private theorem mainIneq_odd_twoStep_cases {m k : ℕ}
    (hmem : (k, m) ∈ ([(8, 5), (9, 5), (11, 6), (13, 7), (15, 8)] : List (ℕ × ℕ)))
    {x : (Fin k → Fin 2) → ℝ} {y : (Fin k → Fin 3) → ℝ} (h : ValidCubeSeq k x y) :
    expFreimanConst (2 * m + 1) * ∑ u : Fin k → Fin 2, (x u) ^ (2 * m + 1 - k) ≤
      ∑ w : Fin k → Fin 3, (y w) ^ (2 * m + 1 - k) := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact mainIneq_odd_twoStep (by omega) (by omega) (by omega) h (by norm_num [strongCoeff_def])

/-- **Theorem 1.2 for odd $d = 2m + 1 \ge 7$**. Under `ValidCubeSeq k x y` with $m \ge 3$ and
$0 \le k < 2m + 1$,
$$C_{2m+1} \sum_{u \in \{0,1\}^k} x_u^{2m+1-k} \le \sum_{w \in \{0,1,2\}^k} y_w^{2m+1-k}.$$ -/
theorem mainIneq_odd {m k : ℕ} (hm : 3 ≤ m) (hk : k < 2 * m + 1)
    {x : (Fin k → Fin 2) → ℝ} {y : (Fin k → Fin 3) → ℝ} (h : ValidCubeSeq k x y) :
    expFreimanConst (2 * m + 1) * ∑ u : Fin k → Fin 2, (x u) ^ (2 * m + 1 - k) ≤
      ∑ w : Fin k → Fin 3, (y w) ^ (2 * m + 1 - k) := by
  by_cases hk0 : k = 0; · subst hk0; exact mainIneq_k_zero (by omega) h
  by_cases hkm : k ≤ m
  · have hsi := strongIneq (d := 2 * m + 1) (k := k) hk h
    rw [← sum_sliceSum_eq k (2 * m + 1 - k) x, Finset.mul_sum]
    exact le_trans (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right
      (expFreimanConst_two_mul_add_one hm ▸ odd_strongCoeff_ge_of_le hm hkm)
      (sliceSum_nonneg h.x_nonneg s)) hsi
  by_cases hkmid : k = m + 1; · subst hkmid; exact mainIneq_odd_mid hm h
  by_cases hktop : k = 2 * m
  · subst hktop; simpa [Nat.add_sub_cancel] using mainIneq_k_pred (d := 2 * m + 1) (by omega) h
  have hkm1 : m + 2 ≤ k := by omega
  have hkm2 : k ≤ 2 * m - 1 := by omega
  by_cases h53 : k = 5 ∧ m = 3
  · obtain ⟨rfl, rfl⟩ := h53
    refine mainIneq_odd_si_si3 hm (by omega) (by omega) h (5 / 6) (by norm_num) (by norm_num)
      fun s hs ↦ by have := Finset.mem_range.mp hs; interval_cases s <;>
        norm_num [strongCoeffMod3_def, strongCoeff_def, Nat.choose]
  by_cases h64 : k = 6 ∧ m = 4
  · obtain ⟨rfl, rfl⟩ := h64
    refine mainIneq_odd_si_si3 hm (by omega) (by omega) h (1 / 2) (by norm_num) (by norm_num)
      fun s hs ↦ by have := Finset.mem_range.mp hs; interval_cases s <;>
        norm_num [strongCoeffMod3_def, strongCoeff_def, Nat.choose]
  by_cases h75 : k = 7 ∧ m = 5
  · obtain ⟨rfl, rfl⟩ := h75
    refine mainIneq_odd_si_si3 hm (by omega) (by omega) h (1 / 2) (by norm_num) (by norm_num)
      fun s hs ↦ by have := Finset.mem_range.mp hs; interval_cases s <;>
        norm_num [strongCoeffMod3_def, strongCoeff_def, Nat.choose]
  by_cases h74 : k = 7 ∧ m = 4; · obtain ⟨rfl, rfl⟩ := h74; exact mainIneq_odd_7_4 h
  by_cases h2s : (k, m) ∈ ([(8, 5), (9, 5), (11, 6), (13, 7), (15, 8)] : List (ℕ × ℕ))
  · exact mainIneq_odd_twoStep_cases h2s h
  have hnot : (k, m) ∉ ([(5, 3), (6, 4), (7, 4), (7, 5), (8, 5), (9, 5), (11, 6), (13, 7),
      (15, 8)] : List (ℕ × ℕ)) := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h2s ⊢
    rintro (h1 | h1 | h1 | h1 | h1) <;>
      [exact h53 h1; exact h64 h1; exact h74 h1; exact h75 h1; exact h2s h1]
  exact mainIneq_odd_redistribute hm hkm1 hkm2 h (kefTrue_nonpos hm hkm1 hkm2 hnot)

end Papers.arxiv_2512_14403
