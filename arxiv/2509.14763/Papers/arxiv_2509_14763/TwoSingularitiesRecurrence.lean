module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Jonathan Chapman, "Large-order
   perturbation theory of linear eigenvalue problems", arXiv:2509.14763,
   https://arxiv.org/abs/2509.14763. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inner Perturbation Recurrence and Polynomial ODE for Section 5 (`arXiv:2509.14763`)

Formalization of Section 5.1 (`\eqref{ex5:eqn}`, `\eqref{ex5:rec}`, lines 1136–1197) of
`arXiv:2509.14763`: inner-region series coefficients `tsCoeff`, eigenvalue perturbation
coefficients `tsEigenvalue`, polynomial eigenfunctions `tsPoly`, parity symmetry in `b`,
leading-order base cases, the sign counterexample for line 1162, and the polynomial differential
recurrence `tsPoly_ode`.
-/

public section

noncomputable section

open Finset Polynomial

namespace Papers.arxiv_2509_14763

/-! ### Section 5.1: Inner perturbation recurrence and polynomial ODE -/

private def tsRec (b c : ℝ) (isEig : Bool) (n i : ℕ) : ℝ :=
  if isEig then
    if n = 0 then 1 else tsRec b c false n 1
  else if n = 0 then
    if i = 0 then 1 else 0
  else if i = 0 ∨ n < i then
    0
  else
    (∑ k ∈ (Finset.Icc 1 (n - 1)).attach,
        tsRec b c true k.1 0 * tsRec b c false (n - k.1) i -
      ((i + 1 : ℕ) : ℝ) ^ 2 * tsRec b c false n (i + 1) -
      (c / (b ^ 2 + c ^ 2)) *
        (-2 * ∑ k ∈ (Finset.Icc 0 (n - 1)).attach,
            tsRec b c true k.1 0 * tsRec b c false (n - 1 - k.1) (i - 1) +
          (2 * ((i - 1 : ℕ) : ℝ) + 1) * tsRec b c false (n - 1) (i - 1) +
          ((i : ℕ) : ℝ) ^ 2 * tsRec b c false (n - 1) i) -
      (1 / (b ^ 2 + c ^ 2)) *
        (if 2 ≤ n ∧ 2 ≤ i then
          -(∑ k ∈ (Finset.Icc 0 (n - 2)).attach,
              tsRec b c true k.1 0 * tsRec b c false (n - 2 - k.1) (i - 2)) +
            ((i - 2 : ℕ) : ℝ) * tsRec b c false (n - 2) (i - 2)
        else 0)) / (i : ℝ)
termination_by (n, if isEig then n + 1 else n + 1 - i)
decreasing_by
  all_goals simp_wf
  all_goals
    try
      have hk := k.2
      rw [Finset.mem_Icc] at hk
  all_goals split_ifs; omega

/-- Inner-region series coefficients `a_{n, i}` of the `n`-th order eigenfunction
`g_n(x) = ∑_{i=1}^n a_{n, i} x^i` (`\eqref{ex5:rec}`). -/
def tsCoeff (b c : ℝ) (n i : ℕ) : ℝ :=
  tsRec b c false n i

/-- Perturbation coefficients `ω_n` of the eigenvalue expansion `ω ~ ∑_{n=0}^∞ ε^n ω_n`
(line 1196). -/
def tsEigenvalue (b c : ℝ) (n : ℕ) : ℝ :=
  tsRec b c true n 0

@[simp]
theorem tsCoeff_zero_zero (b c : ℝ) : tsCoeff b c 0 0 = 1 := by
  rw [tsCoeff, tsRec]; simp

@[simp]
theorem tsCoeff_zero_of_ne_zero (b c : ℝ) {i : ℕ} (hi : i ≠ 0) : tsCoeff b c 0 i = 0 := by
  rw [tsCoeff, tsRec]; simp [hi]

@[simp]
theorem tsCoeff_of_ne_zero_zero (b c : ℝ) {n : ℕ} (hn : n ≠ 0) : tsCoeff b c n 0 = 0 := by
  rw [tsCoeff, tsRec]; simp [hn]

@[simp]
theorem tsCoeff_of_lt (b c : ℝ) {n i : ℕ} (hi : n < i) : tsCoeff b c n i = 0 := by
  rw [tsCoeff, tsRec]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> simp_all

@[simp]
theorem tsEigenvalue_zero (b c : ℝ) : tsEigenvalue b c 0 = 1 := by
  rw [tsEigenvalue, tsRec]; simp

theorem tsEigenvalue_of_ne_zero (b c : ℝ) {n : ℕ} (hn : n ≠ 0) :
    tsEigenvalue b c n = tsCoeff b c n 1 := by
  rw [tsEigenvalue, tsRec, tsCoeff]; simp [hn]

/-- Linear recurrence (`\eqref{ex5:rec}`) determining `a_{n, i}` for `1 ≤ i ≤ n` from `i = n`
down to `1`. -/
theorem tsCoeff_recurrence (b c : ℝ) {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    (i : ℝ) * tsCoeff b c n i =
      ∑ k ∈ Finset.Icc 1 n, tsEigenvalue b c k * tsCoeff b c (n - k) i -
        ((i + 1 : ℕ) : ℝ) ^ 2 * tsCoeff b c n (i + 1) -
        (c / (b ^ 2 + c ^ 2)) *
          (-2 * ∑ k ∈ Finset.Icc 0 (n - 1), tsEigenvalue b c k * tsCoeff b c (n - 1 - k) (i - 1) +
            (2 * ((i : ℝ) - 1) + 1) * tsCoeff b c (n - 1) (i - 1) +
            ((i : ℝ) ^ 2) * tsCoeff b c (n - 1) i) -
        (1 / (b ^ 2 + c ^ 2)) *
          (if 2 ≤ n ∧ 2 ≤ i then
            -(∑ k ∈ Finset.Icc 0 (n - 2), tsEigenvalue b c k * tsCoeff b c (n - 2 - k) (i - 2)) +
              ((i : ℝ) - 2) * tsCoeff b c (n - 2) (i - 2)
          else 0) := by
  have hn0 : n ≠ 0 := by omega
  have hi0 : i ≠ 0 := by omega
  have hni : ¬ n < i := Nat.not_lt.mpr hin
  have hi_pos : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi0
  have hsum_top :
      ∑ k ∈ Finset.Icc 1 (n - 1), tsEigenvalue b c k * tsCoeff b c (n - k) i =
        ∑ k ∈ Finset.Icc 1 n, tsEigenvalue b c k * tsCoeff b c (n - k) i := by
    have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n ∉ Finset.Icc 1 (n - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem, Nat.sub_self, tsCoeff_zero_of_ne_zero b c hi0,
      mul_zero, zero_add]
  rw [← hsum_top]
  simp only [tsCoeff, tsEigenvalue]
  rw [tsRec]
  simp only [Bool.false_eq_true, ↓reduceIte, hn0, hi0, hni, or_self]
  rw [Finset.sum_attach (Finset.Icc 1 (n - 1))
      (fun x ↦ tsRec b c true x 0 * tsRec b c false (n - x) i),
    Finset.sum_attach (Finset.Icc 0 (n - 1))
      (fun x ↦ tsRec b c true x 0 * tsRec b c false (n - 1 - x) (i - 1))]
  have hcast1 : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    rw [Nat.cast_sub hi1, Nat.cast_one]
  rw [hcast1]
  by_cases h2 : 2 ≤ n ∧ 2 ≤ i
  · simp only [h2, and_self, ↓reduceIte]
    rw [Finset.sum_attach (Finset.Icc 0 (n - 2))
      (fun x ↦ tsRec b c true x 0 * tsRec b c false (n - 2 - x) (i - 2))]
    have hcast2 : ((i - 2 : ℕ) : ℝ) = (i : ℝ) - 2 := by
      rw [Nat.cast_sub h2.2]
      norm_num
    rw [hcast2]
    field_simp [hi_pos]
  · simp only [h2, ↓reduceIte]
    field_simp [hi_pos]

/-- Even parity `tsCoeff (-b) c n i = tsCoeff b c n i` and
`tsEigenvalue (-b) c n = tsEigenvalue b c n` in the branch-point parameter `b`. -/
theorem tsCoeff_and_eigenvalue_neg (b c : ℝ) (n : ℕ) :
    (∀ i, tsCoeff (-b) c n i = tsCoeff b c n i) ∧ tsEigenvalue (-b) c n = tsEigenvalue b c n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · refine ⟨fun i ↦ ?_, by simp⟩
      rcases eq_or_ne i 0 with rfl | hi0
      · simp
      · simp [hi0]
    · have hcoeff : ∀ i, tsCoeff (-b) c n i = tsCoeff b c n i := by
        intro i
        by_cases hin : i ≤ n
        · rcases eq_or_ne i 0 with rfl | hi0
          · rw [tsCoeff_of_ne_zero_zero (-b) c hn0, tsCoeff_of_ne_zero_zero b c hn0]
          · obtain ⟨d, hd⟩ : ∃ d, i = n - d := ⟨n - i, by omega⟩
            induction d generalizing i with
            | zero =>
              rw [hd, Nat.sub_zero]
              have h1 := tsCoeff_recurrence (-b) c (n := n) (i := n) (by omega) le_rfl
              have h2 := tsCoeff_recurrence b c (n := n) (i := n) (by omega) le_rfl
              rw [neg_sq] at h1
              rw [tsCoeff_of_lt (-b) c (by omega : n < n + 1)] at h1
              rw [tsCoeff_of_lt b c (by omega : n < n + 1)] at h2
              have hs1 : ∑ k ∈ Finset.Icc 1 n, tsEigenvalue (-b) c k * tsCoeff (-b) c (n - k) n =
                  ∑ k ∈ Finset.Icc 1 n, tsEigenvalue b c k * tsCoeff b c (n - k) n := by
                refine Finset.sum_congr rfl fun k hk ↦ ?_
                rw [Finset.mem_Icc] at hk
                rw [tsCoeff_of_lt (-b) c (by omega), tsCoeff_of_lt b c (by omega), mul_zero,
                  mul_zero]
              have hs2 : ∑ k ∈ Finset.Icc 0 (n - 1),
                    tsEigenvalue (-b) c k * tsCoeff (-b) c (n - 1 - k) (n - 1) =
                  ∑ k ∈ Finset.Icc 0 (n - 1),
                    tsEigenvalue b c k * tsCoeff b c (n - 1 - k) (n - 1) := by
                refine Finset.sum_congr rfl fun k hk ↦ ?_
                rw [Finset.mem_Icc] at hk
                rcases eq_or_ne k 0 with rfl | hk0
                · simp [(ih (n - 1) (by omega)).1]
                · rw [tsCoeff_of_lt (-b) c (by omega), tsCoeff_of_lt b c (by omega), mul_zero,
                    mul_zero]
              have hite :
                  (if 2 ≤ n ∧ 2 ≤ n then
                    -(∑ k ∈ Finset.Icc 0 (n - 2),
                        tsEigenvalue (-b) c k * tsCoeff (-b) c (n - 2 - k) (n - 2)) +
                      ((n : ℝ) - 2) * tsCoeff (-b) c (n - 2) (n - 2)
                  else 0) =
                  (if 2 ≤ n ∧ 2 ≤ n then
                    -(∑ k ∈ Finset.Icc 0 (n - 2),
                        tsEigenvalue b c k * tsCoeff b c (n - 2 - k) (n - 2)) +
                      ((n : ℝ) - 2) * tsCoeff b c (n - 2) (n - 2)
                  else 0) := by
                split_ifs with h2n
                · congr 1
                  · congr 1
                    refine Finset.sum_congr rfl fun k hk ↦ ?_
                    rw [Finset.mem_Icc] at hk
                    rcases eq_or_ne k 0 with rfl | hk0
                    · simp [(ih (n - 2) (by omega)).1]
                    · rw [tsCoeff_of_lt (-b) c (by omega), tsCoeff_of_lt b c (by omega), mul_zero,
                        mul_zero]
                  · rw [(ih (n - 2) (by omega)).1]
                · rfl
              rw [hs1, hs2, hite, (ih (n - 1) (by omega)).1 (n - 1),
                (ih (n - 1) (by omega)).1 n] at h1
              have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
              exact mul_left_cancel₀ hn_ne (h1.trans h2.symm)
            | succ d ih_d =>
              have hi1 : 1 ≤ i := by omega
              have h1 := tsCoeff_recurrence (-b) c (n := n) (i := i) hi1 hin
              have h2 := tsCoeff_recurrence b c (n := n) (i := i) hi1 hin
              rw [neg_sq] at h1
              have hnext : tsCoeff (-b) c n (i + 1) = tsCoeff b c n (i + 1) :=
                ih_d (i := i + 1) (by omega) (by omega) (by omega)
              have hs1 : ∑ k ∈ Finset.Icc 1 n, tsEigenvalue (-b) c k * tsCoeff (-b) c (n - k) i =
                  ∑ k ∈ Finset.Icc 1 n, tsEigenvalue b c k * tsCoeff b c (n - k) i := by
                refine Finset.sum_congr rfl fun k hk ↦ ?_
                rw [Finset.mem_Icc] at hk
                rcases eq_or_lt_of_le hk.2 with rfl | hkn
                · simp [tsCoeff_zero_of_ne_zero _ _ hi0]
                · rw [(ih k hkn).2, (ih (n - k) (by omega)).1 i]
              have hs2 : ∑ k ∈ Finset.Icc 0 (n - 1),
                    tsEigenvalue (-b) c k * tsCoeff (-b) c (n - 1 - k) (i - 1) =
                  ∑ k ∈ Finset.Icc 0 (n - 1),
                    tsEigenvalue b c k * tsCoeff b c (n - 1 - k) (i - 1) := by
                refine Finset.sum_congr rfl fun k hk ↦ ?_
                rw [Finset.mem_Icc] at hk
                rcases eq_or_ne k 0 with rfl | hk0
                · simp [(ih (n - 1) (by omega)).1 (i - 1)]
                · rw [(ih k (by omega)).2, (ih (n - 1 - k) (by omega)).1 (i - 1)]
              have hite :
                  (if 2 ≤ n ∧ 2 ≤ i then
                    -(∑ k ∈ Finset.Icc 0 (n - 2),
                        tsEigenvalue (-b) c k * tsCoeff (-b) c (n - 2 - k) (i - 2)) +
                      ((i : ℝ) - 2) * tsCoeff (-b) c (n - 2) (i - 2)
                  else 0) =
                  (if 2 ≤ n ∧ 2 ≤ i then
                    -(∑ k ∈ Finset.Icc 0 (n - 2),
                        tsEigenvalue b c k * tsCoeff b c (n - 2 - k) (i - 2)) +
                      ((i : ℝ) - 2) * tsCoeff b c (n - 2) (i - 2)
                  else 0) := by
                split_ifs with h2ni
                · congr 1
                  · congr 1
                    refine Finset.sum_congr rfl fun k hk ↦ ?_
                    rw [Finset.mem_Icc] at hk
                    rcases eq_or_ne k 0 with rfl | hk0
                    · simp [(ih (n - 2) (by omega)).1 (i - 2)]
                    · rw [(ih k (by omega)).2, (ih (n - 2 - k) (by omega)).1 (i - 2)]
                  · rw [(ih (n - 2) (by omega)).1 (i - 2)]
                · rfl
              rw [hnext, hs1, hs2, hite, (ih (n - 1) (by omega)).1 (i - 1),
                (ih (n - 1) (by omega)).1 i] at h1
              have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi0
              exact mul_left_cancel₀ hi_ne (h1.trans h2.symm)
        · rw [tsCoeff_of_lt (-b) c (Nat.not_le.mp hin), tsCoeff_of_lt b c (Nat.not_le.mp hin)]
      refine ⟨hcoeff, ?_⟩
      rw [tsEigenvalue_of_ne_zero (-b) c hn0, tsEigenvalue_of_ne_zero b c hn0, hcoeff 1]

@[simp]
theorem tsCoeff_neg (b c : ℝ) (n i : ℕ) : tsCoeff (-b) c n i = tsCoeff b c n i :=
  (tsCoeff_and_eigenvalue_neg b c n).1 i

@[simp]
theorem tsEigenvalue_neg (b c : ℝ) (n : ℕ) : tsEigenvalue (-b) c n = tsEigenvalue b c n :=
  (tsCoeff_and_eigenvalue_neg b c n).2

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

private theorem coeff_X_mul_derivative (P : ℝ[X]) (m : ℕ) :
    (X * derivative P).coeff m = (m : ℝ) * P.coeff m := by
  cases m with
  | zero => simp
  | succ r =>
    simp only [coeff_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one]
    ring

private theorem coeff_X_sq_mul (P : ℝ[X]) (m : ℕ) :
    (X ^ 2 * P).coeff m = if 2 ≤ m then P.coeff (m - 2) else 0 := by
  rcases m with _ | _ | r
  · simp [sq, mul_assoc]
  · simp [sq, mul_assoc]
  · simp [sq, mul_assoc]

/-- Polynomial eigenfunction term `g_n(x) = ∑_{i=0}^n a_{n, i} x^i` in the inner region. -/
def tsPoly (b c : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ i ∈ range (n + 1), monomial i (tsCoeff b c n i)

theorem tsPoly_def (b c : ℝ) (n : ℕ) :
    tsPoly b c n = ∑ i ∈ range (n + 1), monomial i (tsCoeff b c n i) := by
  rw [tsPoly]

@[simp]
theorem coeff_tsPoly (b c : ℝ) (n i : ℕ) : (tsPoly b c n).coeff i = tsCoeff b c n i := by
  rw [tsPoly_def, coeff_finset_sum]
  simp only [coeff_monomial]
  by_cases hi : i ≤ n
  · rw [sum_eq_single i]
    · simp
    · intro a _ ha; simp [ha]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hnot
  · rw [sum_eq_zero]
    · exact (tsCoeff_of_lt b c (Nat.not_le.mp hi)).symm
    · intro a ha
      have hane : a ≠ i := by rw [Finset.mem_range] at ha; omega
      simp [hane]

@[simp]
theorem tsPoly_zero (b c : ℝ) : tsPoly b c 0 = 1 := by
  ext i
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · simp [coeff_one, hi]

@[simp]
theorem tsEigenvalue_one (b c : ℝ) : tsEigenvalue b c 1 = c / (b ^ 2 + c ^ 2) := by
  have hrec := tsCoeff_recurrence b c (n := 1) (i := 1) le_rfl le_rfl
  simp only [Nat.cast_one, Nat.reduceAdd, Nat.sub_self, Finset.Icc_self, sum_singleton,
    tsCoeff_zero_of_ne_zero b c one_ne_zero, tsCoeff_zero_zero, tsEigenvalue_zero,
    mul_zero, mul_one, sub_self, zero_add, Nat.not_ofNat_le_one, false_and, ↓reduceIte] at hrec
  rw [tsCoeff_of_lt b c (by omega : (1 : ℕ) < 2)] at hrec
  have hc11 : tsCoeff b c 1 1 = c / (b ^ 2 + c ^ 2) := by linarith
  rw [tsEigenvalue_of_ne_zero b c one_ne_zero, hc11]

@[simp]
theorem tsPoly_one (b c : ℝ) : tsPoly b c 1 = (c / (b ^ 2 + c ^ 2)) • X := by
  have hc11 : tsCoeff b c 1 1 = c / (b ^ 2 + c ^ 2) := by
    rw [← tsEigenvalue_of_ne_zero b c one_ne_zero, tsEigenvalue_one]
  ext i
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · rcases eq_or_ne i 1 with rfl | hi1
    · simp [hc11]
    · simp [coeff_X, hi1.symm, tsCoeff_of_lt b c (by omega : 1 < i)]

/-- Counterexample at `b = 1, c = 1` showing that the minus-sign formula
`g_1 = -(c / (b^2 + c^2)) x` printed in line 1162 of `DivergentEigenvaluesRevision.tex` fails
the first-order inner ODE `-(c x / (b^2 + c^2)) + (-ω_1 + x g_1') + (x g_1')' = 0`. -/
theorem tsPoly_one_sign_counterexample :
    let P : ℝ[X] := -((1 : ℝ) / (1 ^ 2 + 1 ^ 2)) • X;
    -C ((1 : ℝ) / (1 ^ 2 + 1 ^ 2)) * X +
      (-C (tsEigenvalue 1 1 1) + X * derivative P) +
      derivative (X * derivative P) = -1 - X ∧
    -C ((1 : ℝ) / (1 ^ 2 + 1 ^ 2)) * X +
      (-C (tsEigenvalue 1 1 1) + X * derivative P) +
      derivative (X * derivative P) ≠ 0 := by
  intro P
  have hP : P = -(1 / 2 : ℝ) • X := by
    dsimp only [P]
    norm_num
  have hω : tsEigenvalue 1 1 1 = 1 / 2 := by
    rw [tsEigenvalue_one]
    norm_num
  have hval : -C ((1 : ℝ) / (1 ^ 2 + 1 ^ 2)) * X +
      (-C (tsEigenvalue 1 1 1) + X * derivative P) +
      derivative (X * derivative P) = -1 - X := by
    rw [hP, hω]
    ext i
    rcases i with _ | _ | i
    · simp [coeff_X]
      norm_num
    · simp [coeff_one, coeff_X]
      norm_num
    · simp [coeff_one, coeff_X]
  refine ⟨hval, ?_⟩
  rw [hval]
  intro hzero
  have h0 := congr_arg (fun Q : ℝ[X] ↦ Q.coeff 0) hzero
  simp at h0

private theorem range_succ_eq_Icc_zero (m : ℕ) : Finset.range (m + 1) = Finset.Icc 0 m := by
  ext x
  simp

/-- Polynomial differential recurrence (lines 1169–1171) satisfied by `g_n` and `ω_n` for all
`n ≥ 1` when `b^2 + c^2 ≠ 0`. -/
theorem tsPoly_ode {b c : ℝ} (hbc : b ^ 2 + c ^ 2 ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    C (b ^ 2 + c ^ 2) *
      (-(∑ k ∈ range (n + 1), C (tsEigenvalue b c k) * tsPoly b c (n - k)) +
        X * derivative (tsPoly b c n) + tsPoly b c n +
        derivative (X * derivative (tsPoly b c n))) +
    C c * X *
      (-2 * ∑ k ∈ range n, C (tsEigenvalue b c k) * tsPoly b c (n - 1 - k) +
        2 * X * derivative (tsPoly b c (n - 1)) + tsPoly b c (n - 1) +
        derivative (X * derivative (tsPoly b c (n - 1)))) +
    (if 2 ≤ n then
      X ^ 2 *
        (-(∑ k ∈ range (n - 1), C (tsEigenvalue b c k) * tsPoly b c (n - 2 - k)) +
          X * derivative (tsPoly b c (n - 2)))
    else 0) = 0 := by
  have hn0 : n ≠ 0 := by omega
  ext j
  rcases eq_or_ne j 0 with rfl | hj0
  · have hsum0 : ∑ k ∈ range (n + 1), tsEigenvalue b c k * tsCoeff b c (n - k) 0 =
        tsEigenvalue b c n := by
      rw [sum_eq_single n]
      · simp
      · intro k hk hkn
        rw [Finset.mem_range] at hk
        rw [tsCoeff_of_ne_zero_zero b c (by omega : n - k ≠ 0), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
    have hthird0 :
        ((if 2 ≤ n then
            X ^ 2 *
              (-(∑ k ∈ range (n - 1), C (tsEigenvalue b c k) * tsPoly b c (n - 2 - k)) +
                X * derivative (tsPoly b c (n - 2)))
          else 0) : ℝ[X]).coeff 0 = 0 := by
      split_ifs <;> simp
    rw [coeff_add, hthird0]
    simp only [coeff_add, coeff_C_mul, coeff_neg, coeff_finset_sum, coeff_tsPoly,
      coeff_X_mul_derivative, coeff_derivative, Nat.cast_zero, zero_add, Nat.cast_one,
      mul_assoc (C c) X, coeff_X_mul_zero, mul_zero, add_zero, coeff_zero]
    rw [hsum0, tsCoeff_of_ne_zero_zero b c hn0, tsEigenvalue_of_ne_zero b c hn0]
    ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    by_cases hmn : m + 1 ≤ n
    · have hm1 : 1 ≤ m + 1 := by omega
      have hrec := tsCoeff_recurrence b c hm1 hmn
      have hsplit : ∑ k ∈ range (n + 1), tsEigenvalue b c k * tsCoeff b c (n - k) (m + 1) =
          tsCoeff b c n (m + 1) +
            ∑ k ∈ Finset.Icc 1 n, tsEigenvalue b c k * tsCoeff b c (n - k) (m + 1) := by
        have hmem0 : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
        rw [← Finset.add_sum_erase (Finset.range (n + 1)) _ hmem0]
        simp only [tsEigenvalue_zero, Nat.sub_zero, one_mul]
        congr 1
        refine sum_congr ?_ fun _ _ ↦ rfl
        ext x
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
        omega
      have hrange1 : range n = Finset.Icc 0 (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        exact range_succ_eq_Icc_zero (n - 1)
      have hthird :
          ((if 2 ≤ n then
              X ^ 2 *
                (-(∑ k ∈ range (n - 1), C (tsEigenvalue b c k) * tsPoly b c (n - 2 - k)) +
                  X * derivative (tsPoly b c (n - 2)))
            else 0) : ℝ[X]).coeff (m + 1) =
          if 2 ≤ n ∧ 2 ≤ m + 1 then
            -(∑ k ∈ Finset.Icc 0 (n - 2),
                tsEigenvalue b c k * tsCoeff b c (n - 2 - k) (m + 1 - 2)) +
              (((m + 1 : ℕ) : ℝ) - 2) * tsCoeff b c (n - 2) (m + 1 - 2)
          else 0 := by
        by_cases h2n : 2 ≤ n
        · simp only [h2n, ↓reduceIte, coeff_X_sq_mul, true_and]
          by_cases h2m : 2 ≤ m + 1
          · simp only [h2m, ↓reduceIte, coeff_add, coeff_neg, coeff_finset_sum, coeff_C_mul,
              coeff_tsPoly, coeff_X_mul_derivative]
            have hrange2 : range (n - 1) = Finset.Icc 0 (n - 2) := by
              conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega]
              exact range_succ_eq_Icc_zero (n - 2)
            have hcast2 : ((m + 1 - 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - 2 := by
              rw [Nat.cast_sub h2m]
              norm_num
            rw [hrange2, hcast2]
          · simp [h2m]
        · simp [h2n]
      rw [coeff_add, coeff_add, hthird]
      have hsec :
          (C c * X *
            (-2 * ∑ k ∈ range n, C (tsEigenvalue b c k) * tsPoly b c (n - 1 - k) +
              2 * X * derivative (tsPoly b c (n - 1)) + tsPoly b c (n - 1) +
              derivative (X * derivative (tsPoly b c (n - 1))))).coeff (m + 1) =
          c * (-2 * ∑ k ∈ Finset.Icc 0 (n - 1), tsEigenvalue b c k * tsCoeff b c (n - 1 - k) m +
            2 * (m : ℝ) * tsCoeff b c (n - 1) m + tsCoeff b c (n - 1) m +
            tsCoeff b c (n - 1) (m + 1) * ((m : ℝ) + 1) * ((m : ℝ) + 1)) := by
        have hneg2 : (-2 : ℝ[X]) = -(2 : ℝ[X]) := rfl
        rw [mul_assoc (C c) X, coeff_C_mul, coeff_X_mul, hneg2]
        simp only [coeff_add, neg_mul, coeff_neg, coeff_C_mul, coeff_finset_sum, coeff_tsPoly,
          mul_assoc (2 : ℝ[X]) X, coeff_ofNat_mul, coeff_X_mul_derivative, coeff_derivative,
          Nat.cast_add, Nat.cast_one]
        rw [hrange1]
        ring
      rw [hsec]
      simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, coeff_add, coeff_C_mul,
        coeff_neg, coeff_finset_sum, coeff_tsPoly, coeff_X_mul_derivative, coeff_derivative,
        coeff_zero]
      rw [hsplit]
      have hlhs :
          (b ^ 2 + c ^ 2) *
            (-(tsCoeff b c n (m + 1) +
                ∑ k ∈ Finset.Icc 1 n, tsEigenvalue b c k * tsCoeff b c (n - k) (m + 1)) +
              ((m : ℝ) + 1) * tsCoeff b c n (m + 1) + tsCoeff b c n (m + 1) +
              ((m : ℝ) + 1 + 1) * tsCoeff b c n (m + 1 + 1) * ((m : ℝ) + 1 + 1)) +
          c * (-2 * ∑ k ∈ Finset.Icc 0 (n - 1), tsEigenvalue b c k * tsCoeff b c (n - 1 - k) m +
            2 * (m : ℝ) * tsCoeff b c (n - 1) m + tsCoeff b c (n - 1) m +
            tsCoeff b c (n - 1) (m + 1) * ((m : ℝ) + 1) * ((m : ℝ) + 1)) +
          (if 2 ≤ n ∧ 2 ≤ m + 1 then
            -(∑ k ∈ Finset.Icc 0 (n - 2),
                tsEigenvalue b c k * tsCoeff b c (n - 2 - k) (m + 1 - 2)) +
              ((m : ℝ) + 1 - 2) * tsCoeff b c (n - 2) (m + 1 - 2)
          else 0) =
          (b ^ 2 + c ^ 2) *
            (((m + 1 : ℕ) : ℝ) * tsCoeff b c n (m + 1) -
              (∑ k ∈ Finset.Icc 1 n, tsEigenvalue b c k * tsCoeff b c (n - k) (m + 1) -
                ((m + 1 + 1 : ℕ) : ℝ) ^ 2 * tsCoeff b c n (m + 1 + 1) -
                (c / (b ^ 2 + c ^ 2)) *
                  (-2 * ∑ k ∈ Finset.Icc 0 (n - 1),
                      tsEigenvalue b c k * tsCoeff b c (n - 1 - k) m +
                    (2 * (((m + 1 : ℕ) : ℝ) - 1) + 1) * tsCoeff b c (n - 1) m +
                    ((m + 1 : ℕ) : ℝ) ^ 2 * tsCoeff b c (n - 1) (m + 1)) -
                (1 / (b ^ 2 + c ^ 2)) *
                  (if 2 ≤ n ∧ 2 ≤ m + 1 then
                    -(∑ k ∈ Finset.Icc 0 (n - 2),
                        tsEigenvalue b c k * tsCoeff b c (n - 2 - k) (m + 1 - 2)) +
                      (((m + 1 : ℕ) : ℝ) - 2) * tsCoeff b c (n - 2) (m + 1 - 2)
                  else 0))) := by
        push_cast
        field_simp [hbc]
        ring
      rw [hlhs, hrec]
      simp only [Nat.add_sub_cancel]
      ring
    · have hmgt : n < m + 1 := Nat.not_le.mp hmn
      have hthird0 :
          ((if 2 ≤ n then
              X ^ 2 *
                (-(∑ k ∈ range (n - 1), C (tsEigenvalue b c k) * tsPoly b c (n - 2 - k)) +
                  X * derivative (tsPoly b c (n - 2)))
            else 0) : ℝ[X]).coeff (m + 1) = 0 := by
        by_cases h2n : 2 ≤ n
        · have h2m : 2 ≤ m + 1 := by omega
          simp only [h2n, h2m, ↓reduceIte, coeff_X_sq_mul, coeff_add, coeff_neg, coeff_finset_sum,
            coeff_C_mul, coeff_tsPoly, coeff_X_mul_derivative]
          rw [tsCoeff_of_lt b c (by omega : n - 2 < m + 1 - 2)]
          have hsum3 : ∑ k ∈ range (n - 1),
              tsEigenvalue b c k * tsCoeff b c (n - 2 - k) (m + 1 - 2) = 0 := by
            refine sum_eq_zero fun k _ ↦ ?_
            rw [tsCoeff_of_lt b c (by omega : n - 2 - k < m + 1 - 2), mul_zero]
          rw [hsum3]
          ring
        · simp [h2n]
      have hsec0 :
          (C c * X *
            (-2 * ∑ k ∈ range n, C (tsEigenvalue b c k) * tsPoly b c (n - 1 - k) +
              2 * X * derivative (tsPoly b c (n - 1)) + tsPoly b c (n - 1) +
              derivative (X * derivative (tsPoly b c (n - 1))))).coeff (m + 1) = 0 := by
        have hneg2 : (-2 : ℝ[X]) = -(2 : ℝ[X]) := rfl
        rw [mul_assoc (C c) X, coeff_C_mul, coeff_X_mul, hneg2]
        simp only [coeff_add, neg_mul, coeff_neg, coeff_C_mul, coeff_finset_sum, coeff_tsPoly,
          mul_assoc (2 : ℝ[X]) X, coeff_ofNat_mul, coeff_X_mul_derivative, coeff_derivative]
        rw [tsCoeff_of_lt b c (by omega : n - 1 < m),
          tsCoeff_of_lt b c (by omega : n - 1 < m + 1)]
        have hsum2 : ∑ k ∈ range n, tsEigenvalue b c k * tsCoeff b c (n - 1 - k) m = 0 := by
          refine sum_eq_zero fun k _ ↦ ?_
          rw [tsCoeff_of_lt b c (by omega : n - 1 - k < m), mul_zero]
        rw [hsum2]
        ring
      rw [coeff_add, coeff_add, hsec0, hthird0]
      simp only [coeff_add, coeff_C_mul, coeff_neg, coeff_finset_sum, coeff_tsPoly,
        coeff_X_mul_derivative, coeff_derivative, coeff_zero]
      rw [tsCoeff_of_lt b c hmgt, tsCoeff_of_lt b c (by omega : n < m + 1 + 1)]
      have hsum1 : ∑ k ∈ range (n + 1), tsEigenvalue b c k * tsCoeff b c (n - k) (m + 1) = 0 := by
        refine sum_eq_zero fun k _ ↦ ?_
        rw [tsCoeff_of_lt b c (by omega : n - k < m + 1), mul_zero]
      rw [hsum1]
      ring

end Papers.arxiv_2509_14763
