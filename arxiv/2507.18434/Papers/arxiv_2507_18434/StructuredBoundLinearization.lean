module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González Nevado, "Guessing
   sequences of eigenvectors for LMPs defining spectrahedral relaxations of Eulerian rigidly
   convex sets", arXiv:2507.18434v1, https://arxiv.org/abs/2507.18434. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18434.RelaxationAndLForms
public import Papers.arxiv_2507_18434.BoundExpressions

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linearization of the Structured Dyadic Guess Vector (Proposition 12.1)

Formalization of the exact quadratic form evaluations for the structured dyadic guess vector
`structuredGuessVector m y` along Schweighofer's spectrahedral relaxation of the dehomogenized
multivariate Eulerian polynomial `eulerianMultivariate (2 * m)`, the printed line-break erratum
counterexample in `main.tex:610`, and the general diagonal linearized root bounds for `1 ≤ m`,
from Section 12 of Alejandro González Nevado, *Guessing sequences of eigenvectors for LMPs
defining spectrahedral relaxations of Eulerian rigidly convex sets* (`arXiv:2507.18434v1`),
under standard Lean axioms.

## Main declarations

* **Proposition 12.1 quadratic forms**: `dotProduct_structuredGuessVector_constMatrix`,
  `dotProduct_structuredGuessVector_diagCoordMatrix`,
  `dotProduct_structuredGuessVector_diagPencil`.
* **Erratum 2 counterexample (`main.tex:610`)**: `erratum2PrintedD`, `erratum2PrintedD_def`,
  `erratum2PrintedD_apply`, `erratum2PrintedD_eq`, `erratum2_counterexample_at_zero`,
  `erratum2_counterexample_at_one`.
* **General linearized root bounds (`1 ≤ m`)**: `newD_pos_of_newN_pos`,
  `neg_newD_div_newN_le_rightmostEulerianRoot`, `newN_div_newD_le_abs_leftmostEulerianRoot`.

## Source correspondence

* `main.tex:605–634` (Section 12, Proposition 12.1):
  `dotProduct_structuredGuessVector_constMatrix`,
  `dotProduct_structuredGuessVector_diagCoordMatrix`,
  `dotProduct_structuredGuessVector_diagPencil`,
  `neg_newD_div_newN_le_rightmostEulerianRoot`, `newN_div_newD_le_abs_leftmostEulerianRoot`.

## Formalization Notes

* `main.tex:610–611` (Section 12, Proposition 12.1): A missing `+` sign between
  `+ 2^{-4+2m} m^2` and `(-3 + 2^{-1+m} + \cdots) y` causes the printed formula `erratum2PrintedD`
  for `D(m, y)` to multiply `2^{-4+2m} m^2` against the linear coefficient of `y` instead of
  adding them. At `m = 2`, this differs from the true quadratic form `newD 2 y` at both `y = 0`
  (by `4`) and `y = 1` (by `137`), established via `erratum2_counterexample_at_zero` and
  `erratum2_counterexample_at_one`.
-/

public section

namespace Papers.arxiv_2507_18434

/-! ### 1. General Quadratic Form Reductions in Terms of Geometric and Pair Sums -/

section GuessSums

private noncomputable def guessS1 {n : ℕ} (w : Fin n → ℝ) (r : ℝ) : ℝ :=
  ∑ j : Fin n, w j * r ^ (j.val + 1)

private noncomputable def guessS2 {n : ℕ} (w : Fin n → ℝ) (r : ℝ) : ℝ :=
  ∑ j : Fin n, w j ^ 2 * r ^ (j.val + 1)

private noncomputable def guessSpair {n : ℕ} (w : Fin n → ℝ) (a b : ℝ) : ℝ :=
  ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (· < j),
    w i * w j * a ^ (i.val + 1) * b ^ (j.val + 1)

private lemma sum_fin_split_diag {n : ℕ} (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) :
    (∑ i : Fin n, ∑ j : Fin n, f i j) =
      (∑ i : Fin n, f i i) + 2 * ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (· < j), f i j := by
  have hrow : ∀ j : Fin n,
      (∑ i : Fin n, f i j) =
        f j j + (∑ i ∈ Finset.univ.filter (· < j), f i j) +
          ∑ i ∈ Finset.univ.filter (j < ·), f i j := fun j ↦ by
    have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (· = j)
      (fun i ↦ f i j)).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (· ≠ j)) (· < j)
      (fun i ↦ f i j)).symm
    have heq : Finset.univ.filter (· = j) = {j} := by
      rw [Finset.filter_eq' Finset.univ j,
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ j) h]
    have hlt : (Finset.univ.filter (· ≠ j)).filter (· < j) = Finset.univ.filter (· < j) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, and_iff_right_iff_imp]
      exact ne_of_lt
    have hgt : (Finset.univ.filter (· ≠ j)).filter (fun i ↦ ¬ i < j) =
        Finset.univ.filter (j < ·) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      constructor
      · rintro ⟨hne, hnot⟩
        exact lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm hne)
      · intro hji
        exact ⟨ne_of_gt hji, not_lt_of_gt hji⟩
    rw [heq, Finset.sum_singleton] at h1
    rw [hlt, hgt] at h2
    rw [h1, h2, add_assoc]
  have hswap : (∑ j : Fin n, ∑ i ∈ Finset.univ.filter (j < ·), f i j) =
      ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (· < j), f i j := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hf j i]
  rw [Finset.sum_comm]
  simp_rw [hrow, Finset.sum_add_distrib]
  rw [hswap]
  ring

private lemma two_mul_guessSpair_diag {n : ℕ} (w : Fin n → ℝ) (a : ℝ) :
    2 * guessSpair w a a = (guessS1 w a) ^ 2 - guessS2 w (a ^ 2) := by
  let f : Fin n → Fin n → ℝ := fun i j ↦ (w i * a ^ (i.val + 1)) * (w j * a ^ (j.val + 1))
  have hf : ∀ i j, f i j = f j i := fun i j ↦ by dsimp [f]; ring
  have hsplit := sum_fin_split_diag f hf
  have htot : (∑ i : Fin n, ∑ j : Fin n, f i j) = (guessS1 w a) ^ 2 := by
    dsimp [f]
    rw [← Finset.sum_mul_sum, ← sq]
    rfl
  have hdiag : (∑ i : Fin n, f i i) = guessS2 w (a ^ 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [f]
    rw [← pow_mul, mul_comm 2 (i.val + 1), pow_mul]
    ring
  have hoff : (∑ j : Fin n, ∑ i ∈ Finset.univ.filter (· < j), f i j) = guessSpair w a a := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [f]; ring
  rw [htot, hdiag, hoff] at hsplit
  linarith

private lemma eulerianLForm_C_mul (n : ℕ) (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    eulerianLForm n (MvPolynomial.C c * p) = c * eulerianLForm n p := by
  rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

private lemma eulerianLForm_X_mul_X_of_lt' (n : ℕ) {i j : Fin n} (hij : i < j) :
    eulerianLForm n (MvPolynomial.X i * MvPolynomial.X j) =
      (2 : ℝ) ^ (i.val + 1) * (2 : ℝ) ^ (j.val + 1) -
        (3 / 2 : ℝ) ^ (i.val + 1) * (2 : ℝ) ^ (j.val + 1) := by
  rw [eulerianLForm_X_mul_X n hij, pow_add]
  have h32 : (3 / 2 : ℝ) ^ (i.val + 1) * (2 : ℝ) ^ (j.val + 1) =
      (2 : ℝ) ^ (j.val - i.val) * (3 : ℝ) ^ (i.val + 1) := by
    rw [div_pow, div_mul_eq_mul_div]
    apply div_eq_of_eq_mul (by positivity)
    calc (3 : ℝ) ^ (i.val + 1) * (2 : ℝ) ^ (j.val + 1)
      _ = (3 : ℝ) ^ (i.val + 1) * ((2 : ℝ) ^ (j.val - i.val) * (2 : ℝ) ^ (i.val + 1)) := by
          rw [← pow_add, show j.val - i.val + (i.val + 1) = j.val + 1 by
            have : i.val ≤ j.val := hij.le; omega]
      _ = (2 : ℝ) ^ (j.val - i.val) * (3 : ℝ) ^ (i.val + 1) * (2 : ℝ) ^ (i.val + 1) := by ring
  rw [h32]

private lemma dotProduct_constMatrix_eq_guessSums (n : ℕ) (v : Option (Fin n) → ℝ) :
    dotProduct v ((eulerianSpectrahedralMatrix₀ n).mulVec v) =
      (n : ℝ) * v none ^ 2 +
        2 * v none * (guessS1 (fun j ↦ v (some j)) 2 - guessS1 (fun j ↦ v (some j)) 1) +
        (guessS1 (fun j ↦ v (some j)) 2) ^ 2 - 2 * guessS2 (fun j ↦ v (some j)) 2 +
        guessS2 (fun j ↦ v (some j)) 1 - 2 * guessSpair (fun j ↦ v (some j)) (3 / 2) 2 := by
  let w : Fin n → ℝ := fun j ↦ v (some j)
  let S : MvPolynomial (Fin n) ℝ := ∑ i : Fin n, MvPolynomial.C (w i) * MvPolynomial.X i
  have hsq :
      (MvPolynomial.C (v none) + S) ^ 2 =
        MvPolynomial.C (v none ^ 2) * 1 +
          MvPolynomial.C (2 * v none) * S + S * S := by
    rw [map_pow, map_mul, map_ofNat]
    ring
  have hL_y :
      eulerianLForm n S = guessS1 w 2 - guessS1 w 1 := by
    dsimp [S]
    rw [map_sum]
    simp_rw [eulerianLForm_C_mul, eulerianLForm_X, mul_sub, mul_one, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin n, w i) = guessS1 w 1 := by simp [guessS1]
    rw [h1]
    rfl
  have hL_SS :
      eulerianLForm n (S * S) =
        ∑ i : Fin n, ∑ j : Fin n,
          w i * w j * eulerianLForm n (MvPolynomial.X i * MvPolynomial.X j) := by
    dsimp [S]
    rw [Finset.sum_mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show MvPolynomial.C (w i) * MvPolynomial.X i * (MvPolynomial.C (w j) * MvPolynomial.X j) =
        MvPolynomial.C (w i * w j) * (MvPolynomial.X i * MvPolynomial.X j) by
      rw [map_mul]; ring, eulerianLForm_C_mul]
  have hSS_split := sum_fin_split_diag
    (fun i j : Fin n ↦ w i * w j * eulerianLForm n (MvPolynomial.X i * MvPolynomial.X j))
    (fun i j ↦ by rw [mul_comm (w i), mul_comm (MvPolynomial.X i)])
  have hdiag :
      (∑ i : Fin n, w i * w i * eulerianLForm n (MvPolynomial.X i * MvPolynomial.X i)) =
        guessS2 w 4 - 2 * guessS2 w 2 + guessS2 w 1 := by
    have hterm : ∀ i : Fin n,
        w i * w i * eulerianLForm n (MvPolynomial.X i * MvPolynomial.X i) =
          w i ^ 2 * (4 : ℝ) ^ (i.val + 1) - 2 * (w i ^ 2 * (2 : ℝ) ^ (i.val + 1)) +
            w i ^ 2 * (1 : ℝ) ^ (i.val + 1) := fun i ↦ by
      rw [← sq (MvPolynomial.X i), eulerianLForm_X_sq]
      have h4 : (4 : ℝ) ^ (i.val + 1) = ((2 : ℝ) ^ (i.val + 1)) ^ 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
      rw [h4, one_pow]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  have hoff :
      (∑ j : Fin n, ∑ i ∈ Finset.univ.filter (· < j),
          w i * w j * eulerianLForm n (MvPolynomial.X i * MvPolynomial.X j)) =
        guessSpair w 2 2 - guessSpair w (3 / 2) 2 := by
    have hterm : ∀ j : Fin n, ∀ i ∈ Finset.univ.filter (· < j),
        w i * w j * eulerianLForm n (MvPolynomial.X i * MvPolynomial.X j) =
          w i * w j * (2 : ℝ) ^ (i.val + 1) * (2 : ℝ) ^ (j.val + 1) -
            w i * w j * (3 / 2 : ℝ) ^ (i.val + 1) * (2 : ℝ) ^ (j.val + 1) := fun j i hi ↦ by
      rw [eulerianLForm_X_mul_X_of_lt' n (Finset.mem_filter.mp hi).2]
      ring
    simp_rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl (hterm j),
      Finset.sum_sub_distrib]
    rfl
  rw [dotProduct_eulerianSpectrahedralMatrix₀_mulVec]
  change eulerianLForm n ((MvPolynomial.C (v none) + S) ^ 2) = _
  rw [hsq, map_add, map_add, eulerianLForm_C_mul, eulerianLForm_C_mul, eulerianLForm_one,
    hL_y, hL_SS, hSS_split, hdiag, hoff]
  have hsp2 := two_mul_guessSpair_diag w 2
  norm_num at hsp2
  dsimp [w] at hsp2 ⊢
  linarith

private lemma dotProduct_diagCoordMatrix_eq_guessSums (n : ℕ) (v : Option (Fin n) → ℝ) :
    dotProduct v ((eulerianDiagCoordMatrix n).mulVec v) =
      v none ^ 2 * ((2 : ℝ) ^ (n + 1) - 2 - (n : ℝ)) +
        2 * v none * ((2 : ℝ) ^ (n + 1) * (guessS1 (fun j ↦ v (some j)) 2 -
            guessS1 (fun j ↦ v (some j)) (3 / 2)) -
          (guessS1 (fun j ↦ v (some j)) 2 - guessS1 (fun j ↦ v (some j)) 1)) +
        ((2 : ℝ) ^ (n + 1) - 1) *
          ((guessS1 (fun j ↦ v (some j)) 2) ^ 2 - 2 * guessSpair (fun j ↦ v (some j)) (3 / 2) 2) +
        (2 : ℝ) ^ (n + 1) * (-guessS2 (fun j ↦ v (some j)) 3 - guessS2 (fun j ↦ v (some j)) 2 +
          guessS2 (fun j ↦ v (some j)) (3 / 2)) +
        2 * guessS2 (fun j ↦ v (some j)) 2 - guessS2 (fun j ↦ v (some j)) 1 -
        (2 : ℝ) ^ (n + 1) * (guessSpair (fun j ↦ v (some j)) 2 (3 / 2) -
          guessSpair (fun j ↦ v (some j)) (4 / 3) (3 / 2)) := by
  let w : Fin n → ℝ := fun j ↦ v (some j)
  let K : MvPolynomial (Fin n) ℝ := ∑ k : Fin n, MvPolynomial.X k
  let S : MvPolynomial (Fin n) ℝ := ∑ i : Fin n, MvPolynomial.C (w i) * MvPolynomial.X i
  have hpoly :
      K * (MvPolynomial.C (v none) + S) ^ 2 =
        MvPolynomial.C (v none ^ 2) * K +
          MvPolynomial.C (2 * v none) * (K * S) + K * (S * S) := by
    rw [map_pow, map_mul, map_ofNat]
    ring
  have hLK : eulerianLForm n K = (2 : ℝ) ^ (n + 1) - 2 - (n : ℝ) := by
    dsimp [K]
    rw [map_sum]
    exact sum_eulerianLForm_X n
  have hLKS :
      eulerianLForm n (K * S) =
        (2 : ℝ) ^ (n + 1) * (guessS1 w 2 - guessS1 w (3 / 2)) - (guessS1 w 2 - guessS1 w 1) := by
    have hmul : K * S =
        ∑ i : Fin n, MvPolynomial.C (w i) * ∑ k : Fin n, MvPolynomial.X i * MvPolynomial.X k := by
      dsimp [K, S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hmul, map_sum]
    simp_rw [eulerianLForm_C_mul, map_sum, sum_eulerianLForm_X_mul]
    have hterm : ∀ i : Fin n,
        w i * ((2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ (i.val + 1) - (3 / 2 : ℝ) ^ (i.val + 1)) -
            ((2 : ℝ) ^ (i.val + 1) - 1)) =
          (2 : ℝ) ^ (n + 1) * (w i * (2 : ℝ) ^ (i.val + 1) - w i * (3 / 2 : ℝ) ^ (i.val + 1)) -
            (w i * (2 : ℝ) ^ (i.val + 1) - w i * (1 : ℝ) ^ (i.val + 1)) := fun i ↦ by
      rw [one_pow]; ring
    simp_rw [hterm]
    simp only [guessS1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hLKSS :
      eulerianLForm n (K * (S * S)) =
        ∑ i : Fin n, ∑ j : Fin n,
          w i * w j *
            ∑ k : Fin n,
              eulerianLForm n (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k) := by
    have hmul : K * (S * S) =
        ∑ i : Fin n, ∑ j : Fin n, MvPolynomial.C (w i * w j) *
          ∑ k : Fin n, MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k := by
      dsimp [K, S]
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul]; ring
    rw [hmul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eulerianLForm_C_mul, map_sum]
  have hKSS_split := sum_fin_split_diag
    (fun i j : Fin n ↦
      w i * w j *
        ∑ k : Fin n, eulerianLForm n (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k))
    (fun i j ↦ by
      rw [mul_comm (w i), mul_comm (MvPolynomial.X i)])
  have hdiag :
      (∑ i : Fin n, w i * w i *
          ∑ k : Fin n, eulerianLForm n (MvPolynomial.X i * MvPolynomial.X i * MvPolynomial.X k)) =
        (2 : ℝ) ^ (n + 1) * (guessS2 w 4 - guessS2 w 3 - guessS2 w 2 + guessS2 w (3 / 2)) -
          (guessS2 w 4 - 2 * guessS2 w 2 + guessS2 w 1) := by
    have hterm : ∀ i : Fin n,
        w i * w i *
            ∑ k : Fin n,
              eulerianLForm n (MvPolynomial.X i * MvPolynomial.X i * MvPolynomial.X k) =
          (2 : ℝ) ^ (n + 1) * (w i ^ 2 * (4 : ℝ) ^ (i.val + 1) -
              w i ^ 2 * (3 : ℝ) ^ (i.val + 1) - w i ^ 2 * (2 : ℝ) ^ (i.val + 1) +
              w i ^ 2 * (3 / 2 : ℝ) ^ (i.val + 1)) -
            (w i ^ 2 * (4 : ℝ) ^ (i.val + 1) - 2 * (w i ^ 2 * (2 : ℝ) ^ (i.val + 1)) +
              w i ^ 2 * (1 : ℝ) ^ (i.val + 1)) := fun i ↦ by
      simp_rw [← sq (MvPolynomial.X i), sum_eulerianLForm_X_sq_mul]
      have h4 : (4 : ℝ) ^ (i.val + 1) = ((2 : ℝ) ^ (i.val + 1)) ^ 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
      have h3 : (3 : ℝ) ^ (i.val + 1) = (2 : ℝ) ^ (i.val + 1) * (3 / 2 : ℝ) ^ (i.val + 1) := by
        rw [← mul_pow]; norm_num
      rw [h4, h3, one_pow]
      ring
    simp_rw [hterm]
    simp only [guessS2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hoff :
      (∑ j : Fin n, ∑ i ∈ Finset.univ.filter (· < j),
          w i * w j * ∑ k : Fin n,
            eulerianLForm n (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k)) =
        ((2 : ℝ) ^ (n + 1) - 1) * (guessSpair w 2 2 - guessSpair w (3 / 2) 2) -
          (2 : ℝ) ^ n * (guessSpair w 2 (3 / 2) - guessSpair w (4 / 3) (3 / 2)) := by
    have hterm : ∀ j : Fin n, ∀ i ∈ Finset.univ.filter (· < j),
        w i * w j * ∑ k : Fin n,
            eulerianLForm n (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k) =
          ((2 : ℝ) ^ (n + 1) - 1) *
              (w i * w j * (2 : ℝ) ^ (i.val + 1) * (2 : ℝ) ^ (j.val + 1) -
                w i * w j * (3 / 2 : ℝ) ^ (i.val + 1) * (2 : ℝ) ^ (j.val + 1)) -
            (2 : ℝ) ^ n *
              (w i * w j * (2 : ℝ) ^ (i.val + 1) * (3 / 2 : ℝ) ^ (j.val + 1) -
                w i * w j * (4 / 3 : ℝ) ^ (i.val + 1) * (3 / 2 : ℝ) ^ (j.val + 1)) := by
      intro j i hi
      rw [sum_eulerianLForm_X_mul_X_mul n (Finset.mem_filter.mp hi).2,
        eulerianLForm_X_mul_X_of_lt' n (Finset.mem_filter.mp hi).2, pow_succ' (2 : ℝ) n]
      ring
    simp_rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl (hterm j)]
    simp only [guessSpair, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [dotProduct_eulerianDiagCoordMatrix_mulVec]
  change eulerianLForm n (K * (MvPolynomial.C (v none) + S) ^ 2) = _
  rw [hpoly, map_add, map_add, eulerianLForm_C_mul, eulerianLForm_C_mul, hLK, hLKS, hLKSS,
    hKSS_split, hdiag, hoff, pow_succ' (2 : ℝ) n]
  have hsp2 : guessSpair w 2 2 = ((guessS1 w 2) ^ 2 - guessS2 w 4) / 2 := by
    have h := two_mul_guessSpair_diag w 2
    norm_num at h
    linarith
  rw [hsp2]
  dsimp [w]
  ring

end GuessSums

/-! ### 2. Closed-Form Sum Evaluations for `structuredGuessVector` (`2 ≤ m`) -/

section StructuredSums

private lemma sum_Ico_pow_succ_ne {a b : ℕ} (hab : a ≤ b) {r : ℝ} (hr : r ≠ 1) :
    (∑ k ∈ Finset.Ico a b, r ^ (k + 1)) = (r ^ (b + 1) - r ^ (a + 1)) / (r - 1) := by
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have h1 : (∑ k ∈ Finset.Ico a b, r ^ (k + 1)) = r * ∑ k ∈ Finset.Ico a b, r ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
  rw [h1]
  have h2 := geom_sum_Ico_mul r hab
  apply eq_div_of_mul_eq hr1
  rw [mul_assoc, h2]
  ring

private lemma sum_Ico_pow_succ_one {a b : ℕ} (hab : a ≤ b) :
    (∑ k ∈ Finset.Ico a b, (1 : ℝ) ^ (k + 1)) = (b : ℝ) - (a : ℝ) := by
  simp only [one_pow, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hab]

private lemma sum_Ico_zero_mul_pow_succ (k : ℕ) {v : ℝ} (hv : v ≠ 1) :
    (∑ j ∈ Finset.Ico 0 k, (j : ℝ) * v ^ (j + 1)) =
      (((k : ℝ) * (v - 1) - v) * v ^ (k + 1) + v ^ 2) / (v - 1) ^ 2 := by
  have hmul : (v - 1) ^ 2 * (∑ j ∈ Finset.Ico 0 k, (j : ℝ) * v ^ (j + 1)) =
      ((k : ℝ) * (v - 1) - v) * v ^ (k + 1) + v ^ 2 := by
    induction k with
    | zero => simp; ring
    | succ k ih =>
      rw [Finset.sum_Ico_succ_top (Nat.zero_le k), mul_add, ih]
      push_cast
      rw [pow_succ _ (k + 1)]
      ring
  exact eq_div_of_mul_eq (pow_ne_zero 2 (sub_ne_zero.mpr hv)) (by linarith)

private lemma sum_Ico_zero_pow_pair_v_one (k : ℕ) {u : ℝ} (hu : u ≠ 1) :
    (∑ j ∈ Finset.Ico 0 k, (1 : ℝ) ^ (j + 1) * ∑ i ∈ Finset.Ico 0 j, u ^ (i + 1)) =
      ((u ^ (k + 1) - u) / (u - 1) - (k : ℝ) * u) / (u - 1) := by
  have hterm : ∀ j ∈ Finset.Ico 0 k,
      (1 : ℝ) ^ (j + 1) * (∑ i ∈ Finset.Ico 0 j, u ^ (i + 1)) =
        (u ^ (j + 1) - u) / (u - 1) := fun j _ ↦ by
    rw [one_pow, one_mul, sum_Ico_pow_succ_ne (Nat.zero_le j) hu, zero_add, pow_one]
  rw [Finset.sum_congr rfl hterm]
  simp_rw [sub_div, Finset.sum_sub_distrib, ← Finset.sum_div,
    sum_Ico_pow_succ_ne (Nat.zero_le k) hu, zero_add, pow_one, Finset.sum_const, Nat.card_Ico,
    tsub_zero, nsmul_eq_mul]
  ring

private lemma sum_Ico_zero_pow_pair_u_one (k : ℕ) {v : ℝ} (hv : v ≠ 1) :
    (∑ j ∈ Finset.Ico 0 k, v ^ (j + 1) * ∑ i ∈ Finset.Ico 0 j, (1 : ℝ) ^ (i + 1)) =
      (((k : ℝ) * (v - 1) - v) * v ^ (k + 1) + v ^ 2) / (v - 1) ^ 2 := by
  have hterm : ∀ j ∈ Finset.Ico 0 k,
      v ^ (j + 1) * (∑ i ∈ Finset.Ico 0 j, (1 : ℝ) ^ (i + 1)) = (j : ℝ) * v ^ (j + 1) :=
    fun j _ ↦ by rw [sum_Ico_pow_succ_one (Nat.zero_le j), Nat.cast_zero, sub_zero]; ring
  rw [Finset.sum_congr rfl hterm, sum_Ico_zero_mul_pow_succ k hv]

private lemma sum_Ico_zero_pow_pair_ne (k : ℕ) {u v : ℝ} (hu : u ≠ 1) (hv : v ≠ 1)
    (huv : u * v ≠ 1) :
    (∑ j ∈ Finset.Ico 0 k, v ^ (j + 1) * ∑ i ∈ Finset.Ico 0 j, u ^ (i + 1)) =
      ((((u * v) ^ (k + 1) - u * v) / (u * v - 1)) -
        u * ((v ^ (k + 1) - v) / (v - 1))) / (u - 1) := by
  have hterm : ∀ j ∈ Finset.Ico 0 k,
      v ^ (j + 1) * (∑ i ∈ Finset.Ico 0 j, u ^ (i + 1)) =
        ((u * v) ^ (j + 1) - u * v ^ (j + 1)) / (u - 1) := fun j _ ↦ by
    rw [sum_Ico_pow_succ_ne (Nat.zero_le j) hu, zero_add, pow_one, mul_pow]
    ring
  rw [Finset.sum_congr rfl hterm]
  simp_rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_Ico_pow_succ_ne (Nat.zero_le k) huv, sum_Ico_pow_succ_ne (Nat.zero_le k) hv, zero_add,
    pow_one]

private noncomputable def wNat (m j : ℕ) : ℝ :=
  if j + 2 < m then -((2 : ℝ) ^ (m - 2)) * (1 / 2 : ℝ) ^ (j + 1)
  else if j + 2 = m then 0
  else if j + 1 = m then (1 / 2 : ℝ)
  else 1

private lemma structuredGuessVector_some_eq_wNat (m : ℕ) (y : ℝ) (j : Fin (2 * m)) :
    structuredGuessVector m y (some j) = wNat m j.val := by
  by_cases h1 : j.val + 2 < m
  · rw [structuredGuessVector_some_lt y h1]
    simp only [wNat, h1, ↓reduceIte]
    have hsub : m - 3 - j.val + (j.val + 1) = m - 2 := by omega
    have hpow : (2 : ℝ) ^ (m - 2) = (2 : ℝ) ^ (m - 3 - j.val) * (2 : ℝ) ^ (j.val + 1) := by
      rw [← pow_add, hsub]
    rw [hpow, neg_mul, mul_assoc, ← mul_pow]
    norm_num
  · rw [structuredGuessVector_some, wNat]
    simp [h1]

private lemma wNat_lt {m j : ℕ} (hj : j + 2 < m) :
    wNat m j = -((2 : ℝ) ^ (m - 2)) * (1 / 2 : ℝ) ^ (j + 1) := by
  simp [wNat, hj]

private lemma wNat_pred_two {m : ℕ} (hm : 2 ≤ m) : wNat m (m - 2) = 0 := by
  have h2 : (m - 2) + 2 = m := by omega
  simp [wNat, h2]

private lemma wNat_pred_one {m : ℕ} (hm : 2 ≤ m) : wNat m (m - 1) = 1 / 2 := by
  have h1 : ¬ (m - 1) + 2 < m := by omega
  have h2 : (m - 1) + 2 ≠ m := by omega
  have h3 : (m - 1) + 1 = m := by omega
  simp [wNat, h1, h2, h3]

private lemma wNat_ge {m j : ℕ} (hj : m ≤ j) : wNat m j = 1 := by
  have h1 : ¬ j + 2 < m := by omega
  have h2 : j + 2 ≠ m := by omega
  have h3 : j + 1 ≠ m := by omega
  simp [wNat, h1, h2, h3]

private lemma sum_fin_double_split {m : ℕ} (hm : 2 ≤ m) (f : ℕ → ℝ) (hf : f (m - 2) = 0) :
    (∑ j : Fin (2 * m), f j.val) =
      (∑ j ∈ Finset.Ico 0 (m - 2), f j) + f (m - 1) + ∑ j ∈ Finset.Ico m (2 * m), f j := by
  rw [Fin.sum_univ_eq_sum_range f, ← Nat.Ico_zero_eq_range]
  have h12 : m - 2 ≤ m - 1 := by omega
  have h23 : m - 1 ≤ m := by omega
  have h34 : m ≤ 2 * m := by omega
  rw [← Finset.sum_Ico_consecutive f (Nat.zero_le (m - 2)) (le_trans h12 (le_trans h23 h34)),
    ← Finset.sum_Ico_consecutive f h12 (le_trans h23 h34),
    ← Finset.sum_Ico_consecutive f h23 h34]
  have hm2 : Finset.Ico (m - 2) (m - 1) = {m - 2} := by
    rw [show m - 1 = (m - 2) + 1 by omega, Nat.Ico_succ_singleton]
  have hm1 : Finset.Ico (m - 1) m = {m - 1} := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [hm2, hm1, Finset.sum_singleton, Finset.sum_singleton, hf, zero_add, add_assoc]

private lemma guessS1_structured_eq {m : ℕ} (hm : 2 ≤ m) (y r : ℝ) :
    guessS1 (fun j : Fin (2 * m) ↦ structuredGuessVector m y (some j)) r =
      -((2 : ℝ) ^ (m - 2)) * (∑ j ∈ Finset.Ico 0 (m - 2), (r / 2) ^ (j + 1)) +
        (1 / 2 : ℝ) * r ^ m + ∑ j ∈ Finset.Ico m (2 * m), r ^ (j + 1) := by
  simp_rw [guessS1, structuredGuessVector_some_eq_wNat]
  rw [sum_fin_double_split hm (fun j ↦ wNat m j * r ^ (j + 1))
    (by rw [wNat_pred_two hm, zero_mul])]
  have h1 : (∑ j ∈ Finset.Ico 0 (m - 2), wNat m j * r ^ (j + 1)) =
      -((2 : ℝ) ^ (m - 2)) * ∑ j ∈ Finset.Ico 0 (m - 2), (r / 2) ^ (j + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [wNat_lt (by have := (Finset.mem_Ico.mp hj).2; omega), mul_assoc, ← mul_pow]
    ring_nf
  have h3 : wNat m (m - 1) * r ^ (m - 1 + 1) = (1 / 2 : ℝ) * r ^ m := by
    rw [wNat_pred_one hm, show m - 1 + 1 = m by omega]
  have h4 : (∑ j ∈ Finset.Ico m (2 * m), wNat m j * r ^ (j + 1)) =
      ∑ j ∈ Finset.Ico m (2 * m), r ^ (j + 1) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [wNat_ge (Finset.mem_Ico.mp hj).1, one_mul]
  rw [h1, h3, h4]

private lemma guessS2_structured_eq {m : ℕ} (hm : 2 ≤ m) (y r : ℝ) :
    guessS2 (fun j : Fin (2 * m) ↦ structuredGuessVector m y (some j)) r =
      (4 : ℝ) ^ (m - 2) * (∑ j ∈ Finset.Ico 0 (m - 2), (r / 4) ^ (j + 1)) +
        (1 / 4 : ℝ) * r ^ m + ∑ j ∈ Finset.Ico m (2 * m), r ^ (j + 1) := by
  simp_rw [guessS2, structuredGuessVector_some_eq_wNat]
  rw [sum_fin_double_split hm (fun j ↦ wNat m j ^ 2 * r ^ (j + 1))
    (by rw [wNat_pred_two hm]; norm_num)]
  have h1 : (∑ j ∈ Finset.Ico 0 (m - 2), wNat m j ^ 2 * r ^ (j + 1)) =
      (4 : ℝ) ^ (m - 2) * ∑ j ∈ Finset.Ico 0 (m - 2), (r / 4) ^ (j + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [wNat_lt (by have := (Finset.mem_Ico.mp hj).2; omega)]
    have h4m : (4 : ℝ) ^ (m - 2) = ((2 : ℝ) ^ (m - 2)) ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
    have hr4 : (r / 4 : ℝ) ^ (j + 1) = ((1 / 2 : ℝ) ^ (j + 1)) ^ 2 * r ^ (j + 1) := by
      rw [← pow_mul', pow_mul, ← mul_pow]
      ring_nf
    rw [h4m, hr4]
    ring
  have h3 : wNat m (m - 1) ^ 2 * r ^ (m - 1 + 1) = (1 / 4 : ℝ) * r ^ m := by
    rw [wNat_pred_one hm, show m - 1 + 1 = m by omega]
    norm_num
  have h4 : (∑ j ∈ Finset.Ico m (2 * m), wNat m j ^ 2 * r ^ (j + 1)) =
      ∑ j ∈ Finset.Ico m (2 * m), r ^ (j + 1) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [wNat_ge (Finset.mem_Ico.mp hj).1, one_pow, one_mul]
  rw [h1, h3, h4]

private lemma sum_filter_lt_eq_Ico {n : ℕ} (j : Fin n) (g : ℕ → ℝ) :
    (∑ i ∈ Finset.univ.filter (· < j), g i.val) = ∑ i ∈ Finset.Ico 0 j.val, g i := by
  refine Finset.sum_bij (fun i _ ↦ i.val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi
    exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, (Finset.mem_filter.mp hi).2⟩
  · intro i₁ _ i₂ _ h
    exact Fin.val_injective h
  · intro k hk
    obtain ⟨_, hkj⟩ := Finset.mem_Ico.mp hk
    exact ⟨⟨k, lt_trans hkj j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩, rfl⟩

private lemma guessSpair_structured_eq {m : ℕ} (hm : 2 ≤ m) (y : ℝ) {a b : ℝ} (ha : a ≠ 1)
    (hb : b ≠ 1) (hab : a * b ≠ 1) :
    guessSpair (fun j : Fin (2 * m) ↦ structuredGuessVector m y (some j)) a b =
      (4 : ℝ) ^ (m - 2) *
          (∑ j ∈ Finset.Ico 0 (m - 2),
            (b / 2) ^ (j + 1) * ∑ i ∈ Finset.Ico 0 j, (a / 2) ^ (i + 1)) -
        (1 / 2 : ℝ) * (2 : ℝ) ^ (m - 2) * b ^ m *
            (∑ i ∈ Finset.Ico 0 (m - 2), (a / 2) ^ (i + 1)) +
        (-(2 : ℝ) ^ (m - 2) * (∑ i ∈ Finset.Ico 0 (m - 2), (a / 2) ^ (i + 1)) +
            (1 / 2 : ℝ) * a ^ m) *
          ((b ^ (2 * m + 1) - b ^ (m + 1)) / (b - 1)) +
        (((a * b) ^ (2 * m + 1) - (a * b) ^ (m + 1)) / (a * b - 1) -
          a ^ (m + 1) * ((b ^ (2 * m + 1) - b ^ (m + 1)) / (b - 1))) / (a - 1) := by
  let F : ℕ → ℝ := fun i ↦ wNat m i * a ^ (i + 1)
  let G : ℕ → ℝ := fun j ↦ wNat m j * b ^ (j + 1)
  have hsp :
      guessSpair (fun j : Fin (2 * m) ↦ structuredGuessVector m y (some j)) a b =
        ∑ j : Fin (2 * m), G j.val * ∑ i ∈ Finset.Ico 0 j.val, F i := by
    simp_rw [guessSpair, structuredGuessVector_some_eq_wNat]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinner :
        (∑ i ∈ Finset.univ.filter (· < j),
            wNat m i.val * wNat m j.val * a ^ (i.val + 1) * b ^ (j.val + 1)) =
          G j.val * ∑ i ∈ Finset.univ.filter (· < j), F i.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [F, G]; ring
    rw [hinner, sum_filter_lt_eq_Ico]
  rw [hsp, sum_fin_double_split hm (fun j ↦ G j * ∑ i ∈ Finset.Ico 0 j, F i)
    (by dsimp [G]; rw [wNat_pred_two hm]; norm_num)]
  have hB1 : (∑ j ∈ Finset.Ico 0 (m - 2), G j * ∑ i ∈ Finset.Ico 0 j, F i) =
      (4 : ℝ) ^ (m - 2) *
        ∑ j ∈ Finset.Ico 0 (m - 2),
          (b / 2) ^ (j + 1) * ∑ i ∈ Finset.Ico 0 j, (a / 2) ^ (i + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j + 2 < m := by have := (Finset.mem_Ico.mp hj).2; omega
    have hGj : G j = -((2 : ℝ) ^ (m - 2)) * (b / 2) ^ (j + 1) := by
      dsimp [G]
      rw [wNat_lt hj_lt, mul_assoc, ← mul_pow]
      ring_nf
    have hFi : (∑ i ∈ Finset.Ico 0 j, F i) =
        -((2 : ℝ) ^ (m - 2)) * ∑ i ∈ Finset.Ico 0 j, (a / 2) ^ (i + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i + 2 < m := by have := (Finset.mem_Ico.mp hi).2; omega
      dsimp [F]
      rw [wNat_lt hi_lt, mul_assoc, ← mul_pow]
      ring_nf
    have h4m : (4 : ℝ) ^ (m - 2) = ((2 : ℝ) ^ (m - 2)) ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
    rw [hGj, hFi, h4m]
    ring
  have hFB1 : (∑ i ∈ Finset.Ico 0 (m - 2), F i) =
      -((2 : ℝ) ^ (m - 2)) * ∑ i ∈ Finset.Ico 0 (m - 2), (a / 2) ^ (i + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i + 2 < m := by have := (Finset.mem_Ico.mp hi).2; omega
    dsimp [F]
    rw [wNat_lt hi_lt, mul_assoc, ← mul_pow]
    ring_nf
  have hF0m : (∑ i ∈ Finset.Ico 0 m, F i) =
      -((2 : ℝ) ^ (m - 2)) * (∑ i ∈ Finset.Ico 0 (m - 2), (a / 2) ^ (i + 1)) +
        (1 / 2 : ℝ) * a ^ m := by
    have h12 : m - 2 ≤ m - 1 := by omega
    have h23 : m - 1 ≤ m := by omega
    rw [← Finset.sum_Ico_consecutive F (Nat.zero_le (m - 2)) (le_trans h12 h23),
      ← Finset.sum_Ico_consecutive F h12 h23]
    have hm2 : Finset.Ico (m - 2) (m - 1) = {m - 2} := by
      rw [show m - 1 = (m - 2) + 1 by omega, Nat.Ico_succ_singleton]
    have hm1 : Finset.Ico (m - 1) m = {m - 1} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [hm2, hm1, Finset.sum_singleton, Finset.sum_singleton, hFB1]
    have hFm2 : F (m - 2) = 0 := by dsimp [F]; rw [wNat_pred_two hm, zero_mul]
    have hFm1 : F (m - 1) = (1 / 2 : ℝ) * a ^ m := by
      dsimp [F]; rw [wNat_pred_one hm, show m - 1 + 1 = m by omega]
    rw [hFm2, hFm1, zero_add]
  have hB3 : G (m - 1) * (∑ i ∈ Finset.Ico 0 (m - 1), F i) =
      -(1 / 2 : ℝ) * (2 : ℝ) ^ (m - 2) * b ^ m *
        (∑ i ∈ Finset.Ico 0 (m - 2), (a / 2) ^ (i + 1)) := by
    rw [← Finset.sum_Ico_consecutive F (Nat.zero_le (m - 2)) (by omega)]
    have hm2 : Finset.Ico (m - 2) (m - 1) = {m - 2} := by
      rw [show m - 1 = (m - 2) + 1 by omega, Nat.Ico_succ_singleton]
    have hFm2 : F (m - 2) = 0 := by dsimp [F]; rw [wNat_pred_two hm, zero_mul]
    have hGm1 : G (m - 1) = (1 / 2 : ℝ) * b ^ m := by
      dsimp [G]; rw [wNat_pred_one hm, show m - 1 + 1 = m by omega]
    rw [hm2, Finset.sum_singleton, hFm2, add_zero, hFB1, hGm1]
    ring
  have hB4 : (∑ j ∈ Finset.Ico m (2 * m), G j * ∑ i ∈ Finset.Ico 0 j, F i) =
      (-(2 : ℝ) ^ (m - 2) * (∑ i ∈ Finset.Ico 0 (m - 2), (a / 2) ^ (i + 1)) +
          (1 / 2 : ℝ) * a ^ m) *
        ((b ^ (2 * m + 1) - b ^ (m + 1)) / (b - 1)) +
      (((a * b) ^ (2 * m + 1) - (a * b) ^ (m + 1)) / (a * b - 1) -
        a ^ (m + 1) * ((b ^ (2 * m + 1) - b ^ (m + 1)) / (b - 1))) / (a - 1) := by
    have hterm : ∀ j ∈ Finset.Ico m (2 * m),
        G j * (∑ i ∈ Finset.Ico 0 j, F i) =
          (∑ i ∈ Finset.Ico 0 m, F i) * b ^ (j + 1) +
            ((a * b) ^ (j + 1) - a ^ (m + 1) * b ^ (j + 1)) / (a - 1) := fun j hj ↦ by
      have hmj : m ≤ j := (Finset.mem_Ico.mp hj).1
      have hGj : G j = b ^ (j + 1) := by dsimp [G]; rw [wNat_ge hmj, one_mul]
      have hFmj : (∑ i ∈ Finset.Ico m j, F i) = (a ^ (j + 1) - a ^ (m + 1)) / (a - 1) := by
        have hFge : ∀ i ∈ Finset.Ico m j, F i = a ^ (i + 1) := fun i hi ↦ by
          dsimp [F]; rw [wNat_ge (Finset.mem_Ico.mp hi).1, one_mul]
        rw [Finset.sum_congr rfl hFge, sum_Ico_pow_succ_ne hmj ha]
      rw [hGj, ← Finset.sum_Ico_consecutive F (Nat.zero_le m) hmj, hFmj, mul_add, mul_pow]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hF0m,
      sum_Ico_pow_succ_ne (by omega : m ≤ 2 * m) hb,
      sum_Ico_pow_succ_ne (by omega : m ≤ 2 * m) hab]
  rw [hB1, hB3, hB4]
  ring

end StructuredSums

/-! ### 3. Proposition 12.1 Quadratic Form Identities -/

section Proposition12_1

private lemma zpow_two_mul_nat (b : ℝ) (m : ℕ) :
    b ^ ((2 : ℤ) * (m : ℤ)) = (b ^ m) ^ 2 := by
  rw [mul_comm (2 : ℤ), zpow_mul, zpow_natCast]; rfl

private lemma zpow_three_mul_nat (b : ℝ) (m : ℕ) :
    b ^ ((3 : ℤ) * (m : ℤ)) = (b ^ m) ^ 3 := by
  rw [mul_comm (3 : ℤ), zpow_mul, zpow_natCast]; rfl

private lemma zpow_four_mul_nat (b : ℝ) (m : ℕ) :
    b ^ ((4 : ℤ) * (m : ℤ)) = (b ^ m) ^ 4 := by
  rw [mul_comm (4 : ℤ), zpow_mul, zpow_natCast]; rfl

private lemma zpow_five_mul_nat (b : ℝ) (m : ℕ) :
    b ^ ((5 : ℤ) * (m : ℤ)) = (b ^ m) ^ 5 := by
  rw [mul_comm (5 : ℤ), zpow_mul, zpow_natCast]; rfl

private lemma zpow_six_mul_nat (b : ℝ) (m : ℕ) :
    b ^ ((6 : ℤ) * (m : ℤ)) = (b ^ m) ^ 6 := by
  rw [mul_comm (6 : ℤ), zpow_mul, zpow_natCast]; rfl

private lemma pow_sub_two_eq {b : ℝ} (hb : b ≠ 0) {m : ℕ} (hm : 2 ≤ m) :
    b ^ (m - 2) = b ^ m / b ^ 2 :=
  eq_div_of_mul_eq (pow_ne_zero 2 hb) (by
    rw [← pow_add, show m - 2 + 2 = m by omega])

private lemma pow_sub_one_eq {b : ℝ} (hb : b ≠ 0) {m : ℕ} (hm : 2 ≤ m) :
    b ^ (m - 1) = b ^ m / b :=
  eq_div_of_mul_eq hb (by
    rw [← pow_succ, show m - 1 + 1 = m by omega])

private lemma pow_base4_eq (m : ℕ) : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 m, pow_mul]

private lemma pow_base6_eq (m : ℕ) : (6 : ℝ) ^ m = (2 : ℝ) ^ m * (3 : ℝ) ^ m := by
  rw [← mul_pow]; norm_num

private lemma pow_base8_eq (m : ℕ) : (8 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 3 := by
  rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul, mul_comm 3 m, pow_mul]

private lemma pow_three_fourth_pred {m : ℕ} (hm : 2 ≤ m) :
    (3 / 4 : ℝ) ^ (m - 1) = (4 / 3 : ℝ) * (3 : ℝ) ^ m / ((2 : ℝ) ^ m) ^ 2 := by
  rw [pow_sub_one_eq (b := (3 / 4 : ℝ)) (by norm_num) hm, div_pow, pow_base4_eq]
  have hp2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [hp2]

private lemma pow_three_half_eq {m : ℕ} :
    (3 / 2 : ℝ) ^ m = (3 : ℝ) ^ m / (2 : ℝ) ^ m := div_pow 3 2 m

private lemma pow_three_half_succ {m : ℕ} :
    (3 / 2 : ℝ) ^ (m + 1) = (3 / 2 : ℝ) * ((3 : ℝ) ^ m / (2 : ℝ) ^ m) := by
  rw [pow_succ', pow_three_half_eq]

private lemma pow_three_half_two_mul_succ {m : ℕ} :
    (3 / 2 : ℝ) ^ (2 * m + 1) = (3 / 2 : ℝ) * ((3 : ℝ) ^ m / (2 : ℝ) ^ m) ^ 2 := by
  rw [pow_succ', pow_mul, ← pow_mul, mul_comm 2 m, pow_mul, pow_three_half_eq]

private lemma pow_one_fourth_pred {m : ℕ} (hm : 2 ≤ m) :
    (1 / 4 : ℝ) ^ (m - 1) = 4 / ((2 : ℝ) ^ m) ^ 2 := by
  rw [pow_sub_one_eq (b := (1 / 4 : ℝ)) (by norm_num) hm, div_pow, one_pow, pow_base4_eq]
  have hp2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [hp2]

private lemma pow_three_eighth_pred {m : ℕ} (hm : 2 ≤ m) :
    (3 / 8 : ℝ) ^ (m - 1) = (8 / 3 : ℝ) * (3 : ℝ) ^ m / ((2 : ℝ) ^ m) ^ 3 := by
  rw [pow_sub_one_eq (b := (3 / 8 : ℝ)) (by norm_num) hm, div_pow, pow_base8_eq]
  have hp2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [hp2]

private lemma pow_two_third_pred {m : ℕ} (hm : 2 ≤ m) :
    (2 / 3 : ℝ) ^ (m - 1) = (3 / 2 : ℝ) * (2 : ℝ) ^ m / (3 : ℝ) ^ m := by
  rw [pow_sub_one_eq (b := (2 / 3 : ℝ)) (by norm_num) hm, div_pow]
  have hp3 : (3 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [hp3]

private lemma pow_two_two_mul_succ (m : ℕ) :
    (2 : ℝ) ^ (2 * m + 1) = 2 * ((2 : ℝ) ^ m) ^ 2 := by
  rw [pow_succ', pow_mul, ← pow_mul, mul_comm 2 m, pow_mul]

private lemma pow_two_succ (m : ℕ) : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := pow_succ' 2 m

private lemma pow_three_two_mul_succ (m : ℕ) :
    (3 : ℝ) ^ (2 * m + 1) = 3 * ((3 : ℝ) ^ m) ^ 2 := by
  rw [pow_succ', pow_mul, ← pow_mul, mul_comm 2 m, pow_mul]

private lemma pow_three_succ (m : ℕ) : (3 : ℝ) ^ (m + 1) = 3 * (3 : ℝ) ^ m := pow_succ' 3 m

private lemma guessS1_structured_one {m : ℕ} (hm : 2 ≤ m) (y : ℝ) :
    guessS1 (fun j : Fin (2 * m) ↦ structuredGuessVector m y (some j)) 1 =
      -(1 / 4 : ℝ) * (2 : ℝ) ^ m * (1 - 4 / (2 : ℝ) ^ m) + (1 / 2 : ℝ) + (m : ℝ) := by
  rw [guessS1_structured_eq hm, sum_Ico_pow_succ_ne (Nat.zero_le (m - 2)) (by norm_num),
    sum_Ico_pow_succ_one (by omega : m ≤ 2 * m), zero_add, pow_one,
    show m - 2 + 1 = m - 1 by omega]
  have h2m : (2 : ℝ) ^ (m - 2) = (2 : ℝ) ^ m / 4 := by
    rw [pow_sub_two_eq (b := (2 : ℝ)) (by norm_num) hm]
    norm_num
  have h12 : (1 / 2 : ℝ) ^ (m - 1) = 2 / (2 : ℝ) ^ m := by
    rw [pow_sub_one_eq (b := (1 / 2 : ℝ)) (by norm_num) hm, div_pow, one_pow]
    have hp2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [hp2]
  rw [h2m, h12, one_pow]
  have hp2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  push_cast
  field_simp [hp2]
  ring

private lemma guessS1_structured_two {m : ℕ} (hm : 2 ≤ m) (y : ℝ) :
    guessS1 (fun j : Fin (2 * m) ↦ structuredGuessVector m y (some j)) 2 =
      -(1 / 4 : ℝ) * (2 : ℝ) ^ m * ((m : ℝ) - 2) + (1 / 2 : ℝ) * (2 : ℝ) ^ m +
        2 * ((2 : ℝ) ^ m) ^ 2 - 2 * (2 : ℝ) ^ m := by
  rw [guessS1_structured_eq hm, show (2 / 2 : ℝ) = 1 by norm_num,
    sum_Ico_pow_succ_one (Nat.zero_le (m - 2)),
    sum_Ico_pow_succ_ne (by omega : m ≤ 2 * m) (by norm_num),
    pow_two_two_mul_succ, pow_two_succ]
  have h2m : (2 : ℝ) ^ (m - 2) = (2 : ℝ) ^ m / 4 := by
    rw [pow_sub_two_eq (b := (2 : ℝ)) (by norm_num) hm]
    norm_num
  rw [h2m, Nat.cast_sub hm, Nat.cast_zero, sub_zero]
  push_cast
  ring

private lemma guessS1_structured_three_half {m : ℕ} (hm : 2 ≤ m) (y : ℝ) :
    guessS1 (fun j : Fin (2 * m) ↦ structuredGuessVector m y (some j)) (3 / 2) =
      (2 : ℝ) ^ m * ((4 / 3 : ℝ) * (3 : ℝ) ^ m / ((2 : ℝ) ^ m) ^ 2 - 3 / 4) +
        (1 / 2 : ℝ) * ((3 : ℝ) ^ m / (2 : ℝ) ^ m) +
        (2 : ℝ) * ((3 / 2 : ℝ) * ((3 : ℝ) ^ m / (2 : ℝ) ^ m) ^ 2 -
          (3 / 2 : ℝ) * ((3 : ℝ) ^ m / (2 : ℝ) ^ m)) := by
  rw [guessS1_structured_eq hm,
    sum_Ico_pow_succ_ne (Nat.zero_le (m - 2)) (by norm_num),
    sum_Ico_pow_succ_ne (by omega : m ≤ 2 * m) (by norm_num),
    zero_add, pow_one, show m - 2 + 1 = m - 1 by omega,
    show (3 / 2 / 2 : ℝ) = 3 / 4 by norm_num,
    pow_three_fourth_pred hm, pow_three_half_two_mul_succ, pow_three_half_succ,
    pow_three_half_eq]
  have h2m : (2 : ℝ) ^ (m - 2) = (2 : ℝ) ^ m / 4 := by
    rw [pow_sub_two_eq (b := (2 : ℝ)) (by norm_num) hm]
    norm_num
  rw [h2m]
  ring

private lemma guessS2_structured_one {m : ℕ} (hm : 2 ≤ m) (y : ℝ) :
    guessS2 (fun j : Fin (2 * m) ↦ structuredGuessVector m y (some j)) 1 =
      (1 / 16 : ℝ) * ((2 : ℝ) ^ m) ^ 2 * ((4 / ((2 : ℝ) ^ m) ^ 2 - 1 / 4) / (-3 / 4)) +
        (1 / 4 : ℝ) + (m : ℝ) := by
  rw [guessS2_structured_eq hm, sum_Ico_pow_succ_ne (Nat.zero_le (m - 2)) (by norm_num),
    sum_Ico_pow_succ_one (by omega : m ≤ 2 * m), zero_add, pow_one,
    show m - 2 + 1 = m - 1 by omega, pow_one_fourth_pred hm, one_pow, mul_one]
  have h4m : (4 : ℝ) ^ (m - 2) = (1 / 16 : ℝ) * ((2 : ℝ) ^ m) ^ 2 := by
    rw [pow_sub_two_eq (b := (4 : ℝ)) (by norm_num) hm, pow_base4_eq]
    ring
  rw [h4m]
  push_cast
  ring

private lemma guessS2_structured_two {m : ℕ} (hm : 2 ≤ m) (y : ℝ) :
    guessS2 (fun j : Fin (2 * m) ↦ structuredGuessVector m y (some j)) 2 =
      (1 / 16 : ℝ) * ((2 : ℝ) ^ m) ^ 2 * ((2 / (2 : ℝ) ^ m - 1 / 2) / (-1 / 2)) +
        (1 / 4 : ℝ) * (2 : ℝ) ^ m + 2 * ((2 : ℝ) ^ m) ^ 2 - 2 * (2 : ℝ) ^ m := by
  rw [guessS2_structured_eq hm, sum_Ico_pow_succ_ne (Nat.zero_le (m - 2)) (by norm_num),
    sum_Ico_pow_succ_ne (by omega : m ≤ 2 * m) (by norm_num),
    zero_add, pow_one, show m - 2 + 1 = m - 1 by omega,
    pow_two_two_mul_succ, pow_two_succ]
  have h4m : (4 : ℝ) ^ (m - 2) = (1 / 16 : ℝ) * ((2 : ℝ) ^ m) ^ 2 := by
    rw [pow_sub_two_eq (b := (4 : ℝ)) (by norm_num) hm, pow_base4_eq]
    ring
  have h12 : (2 / 4 : ℝ) ^ (m - 1) = 2 / (2 : ℝ) ^ m := by
    rw [show (2 / 4 : ℝ) = 1 / 2 by norm_num,
      pow_sub_one_eq (b := (1 / 2 : ℝ)) (by norm_num) hm, div_pow, one_pow]
    have hp2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [hp2]
  rw [h4m, h12]
  norm_num
  ring

private lemma guessS2_structured_three_half {m : ℕ} (hm : 2 ≤ m) (y : ℝ) :
    guessS2 (fun j : Fin (2 * m) ↦ structuredGuessVector m y (some j)) (3 / 2) =
      (1 / 16 : ℝ) * ((2 : ℝ) ^ m) ^ 2 *
          (((8 / 3 : ℝ) * (3 : ℝ) ^ m / ((2 : ℝ) ^ m) ^ 3 - 3 / 8) / (-5 / 8)) +
        (1 / 4 : ℝ) * ((3 : ℝ) ^ m / (2 : ℝ) ^ m) +
        2 * ((3 / 2 : ℝ) * ((3 : ℝ) ^ m / (2 : ℝ) ^ m) ^ 2 -
          (3 / 2 : ℝ) * ((3 : ℝ) ^ m / (2 : ℝ) ^ m)) := by
  rw [guessS2_structured_eq hm, sum_Ico_pow_succ_ne (Nat.zero_le (m - 2)) (by norm_num),
    sum_Ico_pow_succ_ne (by omega : m ≤ 2 * m) (by norm_num),
    zero_add, pow_one, show m - 2 + 1 = m - 1 by omega,
    show (3 / 2 / 4 : ℝ) = 3 / 8 by norm_num, pow_three_eighth_pred hm,
    pow_three_half_two_mul_succ, pow_three_half_succ, pow_three_half_eq]
  have h4m : (4 : ℝ) ^ (m - 2) = (1 / 16 : ℝ) * ((2 : ℝ) ^ m) ^ 2 := by
    rw [pow_sub_two_eq (b := (4 : ℝ)) (by norm_num) hm, pow_base4_eq]
    ring
  rw [h4m]
  ring

private lemma guessS2_structured_three {m : ℕ} (hm : 2 ≤ m) (y : ℝ) :
    guessS2 (fun j : Fin (2 * m) ↦ structuredGuessVector m y (some j)) 3 =
      (1 / 16 : ℝ) * ((2 : ℝ) ^ m) ^ 2 *
          (((4 / 3 : ℝ) * (3 : ℝ) ^ m / ((2 : ℝ) ^ m) ^ 2 - 3 / 4) / (-1 / 4)) +
        (1 / 4 : ℝ) * (3 : ℝ) ^ m +
        (3 * ((3 : ℝ) ^ m) ^ 2 - 3 * (3 : ℝ) ^ m) / 2 := by
  rw [guessS2_structured_eq hm, sum_Ico_pow_succ_ne (Nat.zero_le (m - 2)) (by norm_num),
    sum_Ico_pow_succ_ne (by omega : m ≤ 2 * m) (by norm_num),
    zero_add, pow_one, show m - 2 + 1 = m - 1 by omega,
    pow_three_fourth_pred hm, pow_three_two_mul_succ, pow_three_succ]
  have h4m : (4 : ℝ) ^ (m - 2) = (1 / 16 : ℝ) * ((2 : ℝ) ^ m) ^ 2 := by
    rw [pow_sub_two_eq (b := (4 : ℝ)) (by norm_num) hm, pow_base4_eq]
    ring
  rw [h4m]
  norm_num

private lemma guessSpair_structured_3_2_2 {m : ℕ} (hm : 2 ≤ m) (y : ℝ) :
    guessSpair (fun j : Fin (2 * m) ↦ structuredGuessVector m y (some j)) (3 / 2) 2 =
      (1 / 16 : ℝ) * ((2 : ℝ) ^ m) ^ 2 *
          ((((4 / 3 : ℝ) * (3 : ℝ) ^ m / ((2 : ℝ) ^ m) ^ 2 - 3 / 4) / (-1 / 4) -
            ((m : ℝ) - 2) * (3 / 4 : ℝ)) / (-1 / 4)) -
        (1 / 8 : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ m *
          (((4 / 3 : ℝ) * (3 : ℝ) ^ m / ((2 : ℝ) ^ m) ^ 2 - 3 / 4) / (-1 / 4)) +
        (-(1 / 4 : ℝ) * (2 : ℝ) ^ m *
            (((4 / 3 : ℝ) * (3 : ℝ) ^ m / ((2 : ℝ) ^ m) ^ 2 - 3 / 4) / (-1 / 4)) +
          (1 / 2 : ℝ) * ((3 : ℝ) ^ m / (2 : ℝ) ^ m)) *
          (2 * ((2 : ℝ) ^ m) ^ 2 - 2 * (2 : ℝ) ^ m) +
        ((3 * ((3 : ℝ) ^ m) ^ 2 - 3 * (3 : ℝ) ^ m) / 2 -
          (3 / 2 : ℝ) * ((3 : ℝ) ^ m / (2 : ℝ) ^ m) * (2 * ((2 : ℝ) ^ m) ^ 2 - 2 * (2 : ℝ) ^ m)) /
          (1 / 2 : ℝ) := by
  rw [guessSpair_structured_eq hm y (by norm_num) (by norm_num) (by norm_num),
    show (2 / 2 : ℝ) = 1 by norm_num, show (3 / 2 / 2 : ℝ) = 3 / 4 by norm_num,
    show (3 / 2 : ℝ) * 2 = 3 by norm_num,
    sum_Ico_zero_pow_pair_v_one (m - 2) (by norm_num),
    sum_Ico_pow_succ_ne (Nat.zero_le (m - 2)) (by norm_num),
    zero_add, pow_one, show m - 2 + 1 = m - 1 by omega,
    pow_three_fourth_pred hm, pow_three_half_succ, pow_three_half_eq,
    pow_two_two_mul_succ, pow_two_succ, pow_three_two_mul_succ, pow_three_succ]
  have h2m : (2 : ℝ) ^ (m - 2) = (1 / 4 : ℝ) * (2 : ℝ) ^ m := by
    rw [pow_sub_two_eq (b := (2 : ℝ)) (by norm_num) hm]
    ring
  have h4m : (4 : ℝ) ^ (m - 2) = (1 / 16 : ℝ) * ((2 : ℝ) ^ m) ^ 2 := by
    rw [pow_sub_two_eq (b := (4 : ℝ)) (by norm_num) hm, pow_base4_eq]
    ring
  rw [h2m, h4m, Nat.cast_sub hm]
  push_cast
  ring

private lemma guessSpair_structured_2_3_2 {m : ℕ} (hm : 2 ≤ m) (y : ℝ) :
    guessSpair (fun j : Fin (2 * m) ↦ structuredGuessVector m y (some j)) 2 (3 / 2) =
      (1 / 16 : ℝ) * ((2 : ℝ) ^ m) ^ 2 *
          ((((((m : ℝ) - 2) * (-1 / 4 : ℝ) - 3 / 4) *
              ((4 / 3 : ℝ) * (3 : ℝ) ^ m / ((2 : ℝ) ^ m) ^ 2)) + 9 / 16) / (-1 / 4) ^ 2) -
        (1 / 8 : ℝ) * (2 : ℝ) ^ m * ((3 : ℝ) ^ m / (2 : ℝ) ^ m) * ((m : ℝ) - 2) +
        (-(1 / 4 : ℝ) * (2 : ℝ) ^ m * ((m : ℝ) - 2) + (1 / 2 : ℝ) * (2 : ℝ) ^ m) *
          (2 * ((3 / 2 : ℝ) * ((3 : ℝ) ^ m / (2 : ℝ) ^ m) ^ 2 -
            (3 / 2 : ℝ) * ((3 : ℝ) ^ m / (2 : ℝ) ^ m))) +
        ((3 * ((3 : ℝ) ^ m) ^ 2 - 3 * (3 : ℝ) ^ m) / 2 -
          2 * (2 : ℝ) ^ m *
            (2 * ((3 / 2 : ℝ) * ((3 : ℝ) ^ m / (2 : ℝ) ^ m) ^ 2 -
              (3 / 2 : ℝ) * ((3 : ℝ) ^ m / (2 : ℝ) ^ m)))) := by
  rw [guessSpair_structured_eq hm y (by norm_num) (by norm_num) (by norm_num),
    show (2 / 2 : ℝ) = 1 by norm_num, show (3 / 2 / 2 : ℝ) = 3 / 4 by norm_num,
    show (2 : ℝ) * (3 / 2) = 3 by norm_num,
    sum_Ico_zero_pow_pair_u_one (m - 2) (by norm_num),
    sum_Ico_pow_succ_one (Nat.zero_le (m - 2)),
    show m - 2 + 1 = m - 1 by omega,
    pow_three_fourth_pred hm, pow_three_half_two_mul_succ, pow_three_half_succ, pow_three_half_eq,
    pow_two_succ, pow_three_two_mul_succ, pow_three_succ]
  have h2m : (2 : ℝ) ^ (m - 2) = (1 / 4 : ℝ) * (2 : ℝ) ^ m := by
    rw [pow_sub_two_eq (b := (2 : ℝ)) (by norm_num) hm]
    ring
  have h4m : (4 : ℝ) ^ (m - 2) = (1 / 16 : ℝ) * ((2 : ℝ) ^ m) ^ 2 := by
    rw [pow_sub_two_eq (b := (4 : ℝ)) (by norm_num) hm, pow_base4_eq]
    ring
  rw [h2m, h4m, Nat.cast_sub hm, Nat.cast_zero, sub_zero]
  push_cast
  ring

private lemma guessSpair_structured_4_3_3_2 {m : ℕ} (hm : 2 ≤ m) (y : ℝ) :
    guessSpair (fun j : Fin (2 * m) ↦ structuredGuessVector m y (some j)) (4 / 3) (3 / 2) =
      (1 / 16 : ℝ) * ((2 : ℝ) ^ m) ^ 2 *
          ((((2 / (2 : ℝ) ^ m - 1 / 2) / (-1 / 2)) -
            (2 / 3 : ℝ) * (((4 / 3 : ℝ) * (3 : ℝ) ^ m / ((2 : ℝ) ^ m) ^ 2 - 3 / 4) / (-1 / 4))) /
            (-1 / 3 : ℝ)) -
        (1 / 8 : ℝ) * (2 : ℝ) ^ m * ((3 : ℝ) ^ m / (2 : ℝ) ^ m) *
          (((3 / 2 : ℝ) * (2 : ℝ) ^ m / (3 : ℝ) ^ m - 2 / 3) / (-1 / 3 : ℝ)) +
        (-(1 / 4 : ℝ) * (2 : ℝ) ^ m *
            (((3 / 2 : ℝ) * (2 : ℝ) ^ m / (3 : ℝ) ^ m - 2 / 3) / (-1 / 3 : ℝ)) +
          (1 / 2 : ℝ) * (((2 : ℝ) ^ m) ^ 2 / (3 : ℝ) ^ m)) *
          (2 * ((3 / 2 : ℝ) * ((3 : ℝ) ^ m / (2 : ℝ) ^ m) ^ 2 -
            (3 / 2 : ℝ) * ((3 : ℝ) ^ m / (2 : ℝ) ^ m))) +
        ((2 * ((2 : ℝ) ^ m) ^ 2 - 2 * (2 : ℝ) ^ m) -
          (4 / 3 : ℝ) * (((2 : ℝ) ^ m) ^ 2 / (3 : ℝ) ^ m) *
            (2 * ((3 / 2 : ℝ) * ((3 : ℝ) ^ m / (2 : ℝ) ^ m) ^ 2 -
              (3 / 2 : ℝ) * ((3 : ℝ) ^ m / (2 : ℝ) ^ m)))) / (1 / 3 : ℝ) := by
  rw [guessSpair_structured_eq hm y (by norm_num) (by norm_num) (by norm_num),
    show (4 / 3 / 2 : ℝ) = 2 / 3 by norm_num, show (3 / 2 / 2 : ℝ) = 3 / 4 by norm_num,
    show (4 / 3 : ℝ) * (3 / 2) = 2 by norm_num,
    sum_Ico_zero_pow_pair_ne (m - 2) (by norm_num) (by norm_num) (by norm_num),
    sum_Ico_pow_succ_ne (Nat.zero_le (m - 2)) (by norm_num),
    zero_add, pow_one, show m - 2 + 1 = m - 1 by omega,
    show (2 / 3 : ℝ) * (3 / 4) = 1 / 2 by norm_num,
    show (1 / 2 : ℝ) ^ (m - 1) = 2 / (2 : ℝ) ^ m by
      rw [pow_sub_one_eq (b := (1 / 2 : ℝ)) (by norm_num) hm, div_pow, one_pow]
      have hp2 : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [hp2],
    pow_two_third_pred hm, pow_three_fourth_pred hm, pow_three_half_two_mul_succ,
    pow_three_half_succ, pow_three_half_eq, pow_two_two_mul_succ, pow_two_succ]
  have h2m : (2 : ℝ) ^ (m - 2) = (1 / 4 : ℝ) * (2 : ℝ) ^ m := by
    rw [pow_sub_two_eq (b := (2 : ℝ)) (by norm_num) hm]
    ring
  have h4m : (4 : ℝ) ^ (m - 2) = (1 / 16 : ℝ) * ((2 : ℝ) ^ m) ^ 2 := by
    rw [pow_sub_two_eq (b := (4 : ℝ)) (by norm_num) hm, pow_base4_eq]
    ring
  have h43m : (4 / 3 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 / (3 : ℝ) ^ m := by
    rw [div_pow, pow_base4_eq]
  have h43m1 : (4 / 3 : ℝ) ^ (m + 1) = (4 / 3 : ℝ) * (((2 : ℝ) ^ m) ^ 2 / (3 : ℝ) ^ m) := by
    rw [pow_succ', h43m]
  rw [h2m, h4m, h43m, h43m1]
  ring

private lemma newD_eq_poly (m : ℕ) (y : ℝ) :
    newD m y =
      -(1 / 12 : ℝ) + ((2 : ℝ) ^ m) ^ 3 + 4 * (2 : ℝ) ^ m +
        (5 / 8 : ℝ) * ((2 : ℝ) ^ m) ^ 2 - (7 / 2 : ℝ) * ((2 : ℝ) ^ m) ^ 2 +
        6 * ((2 : ℝ) ^ m) ^ 3 - 8 * ((2 : ℝ) ^ m) ^ 3 +
        (4 / 3 : ℝ) * ((2 : ℝ) ^ m) ^ 4 + (8 / 3 : ℝ) * ((2 : ℝ) ^ m) ^ 4 -
        (2 / 3 : ℝ) * (3 : ℝ) ^ m - (16 / 3 : ℝ) * (2 : ℝ) ^ m * (3 : ℝ) ^ m +
        (3 : ℝ) ^ m - 2 * (2 : ℝ) ^ m * (3 : ℝ) ^ m - 3 * (3 : ℝ) ^ m +
        12 * (2 : ℝ) ^ m * (3 : ℝ) ^ m - 6 * ((3 : ℝ) ^ m) ^ 2 -
        (11 / 48 : ℝ) * ((2 : ℝ) ^ m) ^ 2 + (m : ℝ) - ((2 : ℝ) ^ m) ^ 3 * (m : ℝ) -
        (5 / 16 : ℝ) * ((2 : ℝ) ^ m) ^ 2 * (m : ℝ) - (1 / 8 : ℝ) * ((2 : ℝ) ^ m) ^ 2 * (m : ℝ) +
        (1 / 2 : ℝ) * ((2 : ℝ) ^ m) ^ 2 * (m : ℝ) + (1 / 16 : ℝ) * ((2 : ℝ) ^ m) ^ 2 * (m : ℝ) +
        (1 / 16 : ℝ) * ((2 : ℝ) ^ m) ^ 2 * (m : ℝ) ^ 2 +
        (-3 + (1 / 2 : ℝ) * (2 : ℝ) ^ m + 2 * (2 : ℝ) ^ m - 4 * (2 : ℝ) ^ m +
          4 * ((2 : ℝ) ^ m) ^ 2 - 2 * (m : ℝ) - (1 / 2 : ℝ) * (2 : ℝ) ^ m * (m : ℝ)) * y +
        2 * (m : ℝ) * y ^ 2 := by
  rw [newD_apply]
  have h2nz : (2 : ℝ) ≠ 0 := by norm_num
  have h3nz : (3 : ℝ) ≠ 0 := by norm_num
  have h4nz : (4 : ℝ) ≠ 0 := by norm_num
  simp only [zpow_add₀ h2nz, zpow_add₀ h3nz, zpow_add₀ h4nz, zpow_two_mul_nat,
    zpow_three_mul_nat, zpow_four_mul_nat, zpow_natCast, pow_base4_eq]
  norm_num
  ring

private lemma newN_eq_poly (m : ℕ) (y : ℝ) :
    newN m y =
      (1 / 12 : ℝ) + ((2 : ℝ) ^ m) ^ 2 - ((2 : ℝ) ^ m) ^ 3 + 5 * ((2 : ℝ) ^ m) ^ 4 -
        4 * (2 : ℝ) ^ m + (11 / 48 : ℝ) * ((2 : ℝ) ^ m) ^ 2 - (5 / 8 : ℝ) * ((2 : ℝ) ^ m) ^ 2 -
        (7 / 2 : ℝ) * ((2 : ℝ) ^ m) ^ 2 + 6 * ((2 : ℝ) ^ m) ^ 2 +
        (9 / 8 : ℝ) * ((2 : ℝ) ^ m) ^ 3 - (47 / 4 : ℝ) * ((2 : ℝ) ^ m) ^ 3 +
        (3 / 2 : ℝ) * ((2 : ℝ) ^ m) ^ 3 - 4 * ((2 : ℝ) ^ m) ^ 3 -
        (8 / 7 : ℝ) * ((2 : ℝ) ^ m) ^ 3 + (16 / 7 : ℝ) * ((2 : ℝ) ^ m) ^ 3 +
        (160 / 7 : ℝ) * ((2 : ℝ) ^ m) ^ 3 - (27 / 40 : ℝ) * ((2 : ℝ) ^ m) ^ 4 +
        (5 / 2 : ℝ) * ((2 : ℝ) ^ m) ^ 4 - 2 * ((2 : ℝ) ^ m) ^ 4 +
        2 * ((2 : ℝ) ^ m) ^ 5 + 12 * ((2 : ℝ) ^ m) ^ 5 - 16 * ((2 : ℝ) ^ m) ^ 5 +
        (8 / 7 : ℝ) * ((2 : ℝ) ^ m) ^ 6 + (16 / 3 : ℝ) * ((2 : ℝ) ^ m) ^ 6 +
        (32 / 21 : ℝ) * ((2 : ℝ) ^ m) ^ 6 + (2 / 3 : ℝ) * (3 : ℝ) ^ m -
        (11 / 3 : ℝ) * ((2 : ℝ) ^ m) ^ 2 * (3 : ℝ) ^ m -
        (8 / 15 : ℝ) * (2 : ℝ) ^ m * (3 : ℝ) ^ m + (16 / 3 : ℝ) * (2 : ℝ) ^ m * (3 : ℝ) ^ m +
        (52 / 3 : ℝ) * ((2 : ℝ) ^ m) ^ 2 * (3 : ℝ) ^ m -
        (32 / 3 : ℝ) * ((2 : ℝ) ^ m) ^ 3 * (3 : ℝ) ^ m - (3 : ℝ) ^ m -
        (1 / 2 : ℝ) * (2 : ℝ) ^ m * (3 : ℝ) ^ m + 2 * (2 : ℝ) ^ m * (3 : ℝ) ^ m +
        (7 / 2 : ℝ) * ((2 : ℝ) ^ m) ^ 2 * (3 : ℝ) ^ m - 4 * ((2 : ℝ) ^ m) ^ 3 * (3 : ℝ) ^ m +
        3 * (3 : ℝ) ^ m - 12 * (2 : ℝ) ^ m * (3 : ℝ) ^ m -
        24 * ((2 : ℝ) ^ m) ^ 2 * (3 : ℝ) ^ m + 24 * ((2 : ℝ) ^ m) ^ 3 * (3 : ℝ) ^ m -
        18 * ((2 : ℝ) ^ m) ^ 2 * (3 : ℝ) ^ m + (27 / 4 : ℝ) * ((2 : ℝ) ^ m) ^ 2 * (3 : ℝ) ^ m +
        12 * ((3 : ℝ) ^ m) ^ 2 - 3 * (2 : ℝ) ^ m * ((3 : ℝ) ^ m) ^ 2 -
        6 * (2 : ℝ) ^ m * ((3 : ℝ) ^ m) ^ 2 + 12 * (2 : ℝ) ^ m * ((3 : ℝ) ^ m) ^ 2 -
        (12 / 5 : ℝ) * ((2 : ℝ) ^ m) ^ 2 * ((3 : ℝ) ^ m) ^ 2 + (2 : ℝ) ^ m * (3 : ℝ) ^ m -
        6 * (2 : ℝ) ^ m * (3 : ℝ) ^ m - (78 / 5 : ℝ) * ((2 : ℝ) ^ m) ^ 2 * ((3 : ℝ) ^ m) ^ 2 -
        (m : ℝ) - ((2 : ℝ) ^ m) ^ 2 * (m : ℝ) + ((2 : ℝ) ^ m) ^ 3 * (m : ℝ) +
        (5 / 8 : ℝ) * ((2 : ℝ) ^ m) ^ 2 * (m : ℝ) + (1 / 4 : ℝ) * ((2 : ℝ) ^ m) ^ 2 * (m : ℝ) -
        (5 / 4 : ℝ) * ((2 : ℝ) ^ m) ^ 4 * (m : ℝ) - (1 / 2 : ℝ) * ((2 : ℝ) ^ m) ^ 4 * (m : ℝ) +
        2 * ((2 : ℝ) ^ m) ^ 4 * (m : ℝ) - 2 * ((2 : ℝ) ^ m) ^ 5 * (m : ℝ) +
        (2 / 3 : ℝ) * ((2 : ℝ) ^ m) ^ 2 * (3 : ℝ) ^ m * (m : ℝ) +
        (1 / 4 : ℝ) * ((2 : ℝ) ^ m) ^ 2 * (3 : ℝ) ^ m * (m : ℝ) -
        (3 / 2 : ℝ) * ((2 : ℝ) ^ m) ^ 2 * (3 : ℝ) ^ m * (m : ℝ) +
        (3 / 2 : ℝ) * (2 : ℝ) ^ m * ((3 : ℝ) ^ m) ^ 2 * (m : ℝ) -
        (1 / 16 : ℝ) * ((2 : ℝ) ^ m) ^ 2 * (m : ℝ) ^ 2 +
        (1 / 8 : ℝ) * ((2 : ℝ) ^ m) ^ 4 * (m : ℝ) ^ 2 +
        y * (3 - (3 / 2 : ℝ) * (2 : ℝ) ^ m + (2 : ℝ) ^ m + 5 * ((2 : ℝ) ^ m) ^ 3 +
          2 * (2 : ℝ) ^ m - 4 * ((2 : ℝ) ^ m) ^ 2 + 2 * ((2 : ℝ) ^ m) ^ 3 -
          8 * ((2 : ℝ) ^ m) ^ 3 + 8 * ((2 : ℝ) ^ m) ^ 4 -
          (16 / 3 : ℝ) * (2 : ℝ) ^ m * (3 : ℝ) ^ m - 2 * (2 : ℝ) ^ m * (3 : ℝ) ^ m +
          12 * (2 : ℝ) ^ m * (3 : ℝ) ^ m - 12 * ((3 : ℝ) ^ m) ^ 2 + 2 * (m : ℝ) +
          (1 / 2 : ℝ) * (2 : ℝ) ^ m * (m : ℝ) - ((2 : ℝ) ^ m) ^ 3 * (m : ℝ)) +
        y ^ 2 * (-2 + 2 * ((2 : ℝ) ^ m) ^ 2 - 2 * (m : ℝ)) := by
  rw [newN_apply]
  have h2nz : (2 : ℝ) ≠ 0 := by norm_num
  have h3nz : (3 : ℝ) ≠ 0 := by norm_num
  have h6nz : (6 : ℝ) ≠ 0 := by norm_num
  simp only [zpow_add₀ h2nz, zpow_add₀ h3nz, zpow_add₀ h6nz, zpow_two_mul_nat,
    zpow_three_mul_nat, zpow_four_mul_nat, zpow_five_mul_nat, zpow_six_mul_nat, zpow_natCast,
    pow_base6_eq]
  norm_num
  ring

/-- **Proposition 12.1 (Denominator quadratic form)**: For all `1 ≤ m` and `y : ℝ`, the
constant-matrix quadratic form of `structuredGuessVector m y` equals `newD m y`. -/
theorem dotProduct_structuredGuessVector_constMatrix {m : ℕ} (hm : 1 ≤ m) (y : ℝ) :
    dotProduct (structuredGuessVector m y)
        ((eulerianSpectrahedralMatrix₀ (2 * m)).mulVec (structuredGuessVector m y)) =
      newD m y := by
  rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm2
  · have hw0 : structuredGuessVector 1 y (some 0) = 1 / 2 := by
      rw [structuredGuessVector_some]; norm_num
    have hw1 : structuredGuessVector 1 y (some 1) = 1 := by
      rw [structuredGuessVector_some]; norm_num
    rw [dotProduct_constMatrix_eq_guessSums]
    have hs1_1 : guessS1 (fun j : Fin 2 ↦ structuredGuessVector 1 y (some j)) 1 = 3 / 2 := by
      simp [guessS1, Fin.sum_univ_two, hw0, hw1]; norm_num
    have hs1_2 : guessS1 (fun j : Fin 2 ↦ structuredGuessVector 1 y (some j)) 2 = 5 := by
      simp [guessS1, Fin.sum_univ_two, hw0, hw1]; norm_num
    have hs2_1 : guessS2 (fun j : Fin 2 ↦ structuredGuessVector 1 y (some j)) 1 = 5 / 4 := by
      simp [guessS2, Fin.sum_univ_two, hw0, hw1]; norm_num
    have hs2_2 : guessS2 (fun j : Fin 2 ↦ structuredGuessVector 1 y (some j)) 2 = 9 / 2 := by
      simp [guessS2, Fin.sum_univ_two, hw0, hw1]; norm_num
    have hsp : guessSpair (fun j : Fin 2 ↦ structuredGuessVector 1 y (some j)) (3 / 2) 2 = 3 := by
      simp only [guessSpair, Fin.sum_univ_two]
      have h0 : Finset.univ.filter (· < (0 : Fin 2)) = ∅ := by ext i; fin_cases i <;> simp
      have h1 : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by ext i; fin_cases i <;> simp
      rw [h0, h1, Finset.sum_empty, Finset.sum_singleton, hw0, hw1]
      norm_num
    rw [structuredGuessVector_none, hs1_1, hs1_2, hs2_1, hs2_2, hsp, newD_eq_poly]
    norm_num
    ring
  · rw [dotProduct_constMatrix_eq_guessSums, structuredGuessVector_none,
      guessS1_structured_one hm2 y, guessS1_structured_two hm2 y,
      guessS2_structured_one hm2 y, guessS2_structured_two hm2 y,
      guessSpair_structured_3_2_2 hm2 y, newD_eq_poly]
    have hp2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    have hp3 : (3 : ℝ) ^ m ≠ 0 := by positivity
    push_cast
    field_simp [hp2, hp3]
    ring

/-- **Proposition 12.1 (Numerator quadratic form)**: For all `1 ≤ m` and `y : ℝ`, the
diagonal-coordinate-matrix quadratic form of `structuredGuessVector m y` equals `newN m y`. -/
theorem dotProduct_structuredGuessVector_diagCoordMatrix {m : ℕ} (hm : 1 ≤ m) (y : ℝ) :
    dotProduct (structuredGuessVector m y)
        ((eulerianDiagCoordMatrix (2 * m)).mulVec (structuredGuessVector m y)) =
      newN m y := by
  rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm2
  · have hw0 : structuredGuessVector 1 y (some 0) = 1 / 2 := by
      rw [structuredGuessVector_some]; norm_num
    have hw1 : structuredGuessVector 1 y (some 1) = 1 := by
      rw [structuredGuessVector_some]; norm_num
    rw [dotProduct_diagCoordMatrix_eq_guessSums]
    have hs1_1 : guessS1 (fun j : Fin 2 ↦ structuredGuessVector 1 y (some j)) 1 = 3 / 2 := by
      simp [guessS1, Fin.sum_univ_two, hw0, hw1]; norm_num
    have hs1_32 : guessS1 (fun j : Fin 2 ↦ structuredGuessVector 1 y (some j)) (3 / 2) = 3 := by
      simp [guessS1, Fin.sum_univ_two, hw0, hw1]; norm_num
    have hs1_2 : guessS1 (fun j : Fin 2 ↦ structuredGuessVector 1 y (some j)) 2 = 5 := by
      simp [guessS1, Fin.sum_univ_two, hw0, hw1]; norm_num
    have hs2_1 : guessS2 (fun j : Fin 2 ↦ structuredGuessVector 1 y (some j)) 1 = 5 / 4 := by
      simp [guessS2, Fin.sum_univ_two, hw0, hw1]; norm_num
    have hs2_32 :
        guessS2 (fun j : Fin 2 ↦ structuredGuessVector 1 y (some j)) (3 / 2) = 21 / 8 := by
      simp [guessS2, Fin.sum_univ_two, hw0, hw1]; norm_num
    have hs2_2 : guessS2 (fun j : Fin 2 ↦ structuredGuessVector 1 y (some j)) 2 = 9 / 2 := by
      simp [guessS2, Fin.sum_univ_two, hw0, hw1]; norm_num
    have hs2_3 : guessS2 (fun j : Fin 2 ↦ structuredGuessVector 1 y (some j)) 3 = 39 / 4 := by
      simp [guessS2, Fin.sum_univ_two, hw0, hw1]; norm_num
    have hsp_32_2 :
        guessSpair (fun j : Fin 2 ↦ structuredGuessVector 1 y (some j)) (3 / 2) 2 = 3 := by
      simp only [guessSpair, Fin.sum_univ_two]
      have h0 : Finset.univ.filter (· < (0 : Fin 2)) = ∅ := by ext i; fin_cases i <;> simp
      have h1 : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by ext i; fin_cases i <;> simp
      rw [h0, h1, Finset.sum_empty, Finset.sum_singleton, hw0, hw1]; norm_num
    have hsp_2_32 :
        guessSpair (fun j : Fin 2 ↦ structuredGuessVector 1 y (some j)) 2 (3 / 2) = 9 / 4 := by
      simp only [guessSpair, Fin.sum_univ_two]
      have h0 : Finset.univ.filter (· < (0 : Fin 2)) = ∅ := by ext i; fin_cases i <;> simp
      have h1 : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by ext i; fin_cases i <;> simp
      rw [h0, h1, Finset.sum_empty, Finset.sum_singleton, hw0, hw1]; norm_num
    have hsp_43_32 :
        guessSpair (fun j : Fin 2 ↦ structuredGuessVector 1 y (some j)) (4 / 3) (3 / 2) =
          3 / 2 := by
      simp only [guessSpair, Fin.sum_univ_two]
      have h0 : Finset.univ.filter (· < (0 : Fin 2)) = ∅ := by ext i; fin_cases i <;> simp
      have h1 : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by ext i; fin_cases i <;> simp
      rw [h0, h1, Finset.sum_empty, Finset.sum_singleton, hw0, hw1]; norm_num
    rw [structuredGuessVector_none, hs1_1, hs1_32, hs1_2, hs2_1, hs2_32, hs2_2, hs2_3,
      hsp_32_2, hsp_2_32, hsp_43_32, newN_eq_poly]
    norm_num
    ring
  · rw [dotProduct_diagCoordMatrix_eq_guessSums, structuredGuessVector_none,
      guessS1_structured_one hm2 y, guessS1_structured_three_half hm2 y,
      guessS1_structured_two hm2 y, guessS2_structured_one hm2 y,
      guessS2_structured_three_half hm2 y, guessS2_structured_two hm2 y,
      guessS2_structured_three hm2 y, guessSpair_structured_3_2_2 hm2 y,
      guessSpair_structured_2_3_2 hm2 y, guessSpair_structured_4_3_3_2 hm2 y, newN_eq_poly]
    have hp2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    have hp3 : (3 : ℝ) ^ m ≠ 0 := by positivity
    rw [show 2 * m + 1 = (2 * m : ℕ) + 1 from rfl, pow_two_two_mul_succ]
    push_cast
    field_simp [hp2, hp3]
    ring

/-- **Proposition 12.1 (Diagonal pencil quadratic form)**: For all `1 ≤ m` and `x, y : ℝ`, the
diagonal LMP `eulerianDiagPencil (2 * m) x` evaluated on `structuredGuessVector m y` equals
`newD m y + x * newN m y`. -/
theorem dotProduct_structuredGuessVector_diagPencil {m : ℕ} (hm : 1 ≤ m) (x y : ℝ) :
    dotProduct (structuredGuessVector m y)
        ((eulerianDiagPencil (2 * m) x).mulVec (structuredGuessVector m y)) =
      newD m y + x * newN m y := by
  rw [eulerianDiagPencil_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, dotProduct_structuredGuessVector_constMatrix hm y,
    dotProduct_structuredGuessVector_diagCoordMatrix hm y]

end Proposition12_1

/-! ### 4. Erratum 2 Counterexample (`main.tex:610–611`) -/

section Erratum2

/-- The literal printed expression for `D(m, y)` in `main.tex:606–611` where a missing `+` sign
before `(-3 + 2^{-1+m} + \cdots) y` causes `2^{-4+2m} m^2` to multiply the linear coefficient
of `y` instead of standing as part of the constant term. -/
noncomputable def erratum2PrintedD (m : ℕ) (y : ℝ) : ℝ :=
  -(1 / 12 : ℝ) + (2 : ℝ) ^ (3 * (m : ℤ)) + (2 : ℝ) ^ (2 + (m : ℤ)) +
    5 * (2 : ℝ) ^ (-3 + 2 * (m : ℤ)) - 7 * (2 : ℝ) ^ (-1 + 2 * (m : ℤ)) +
    3 * (2 : ℝ) ^ (1 + 3 * (m : ℤ)) - (2 : ℝ) ^ (3 + 3 * (m : ℤ)) +
    (1 / 3 : ℝ) * (2 : ℝ) ^ (2 + 4 * (m : ℤ)) + (1 / 3 : ℝ) * (2 : ℝ) ^ (3 + 4 * (m : ℤ)) -
    2 * (3 : ℝ) ^ (-1 + (m : ℤ)) - (2 : ℝ) ^ (4 + (m : ℤ)) * (3 : ℝ) ^ (-1 + (m : ℤ)) +
    (3 : ℝ) ^ (m : ℤ) - (2 : ℝ) ^ (1 + (m : ℤ)) * (3 : ℝ) ^ (m : ℤ) - (3 : ℝ) ^ (1 + (m : ℤ)) +
    (2 : ℝ) ^ (2 + (m : ℤ)) * (3 : ℝ) ^ (1 + (m : ℤ)) - 2 * (3 : ℝ) ^ (1 + 2 * (m : ℤ)) -
    11 * (4 : ℝ) ^ (-2 + (m : ℤ)) / 3 + (m : ℝ) - (2 : ℝ) ^ (3 * (m : ℤ)) * (m : ℝ) -
    5 * (2 : ℝ) ^ (-4 + 2 * (m : ℤ)) * (m : ℝ) - (2 : ℝ) ^ (-3 + 2 * (m : ℤ)) * (m : ℝ) +
    (2 : ℝ) ^ (-1 + 2 * (m : ℤ)) * (m : ℝ) + (4 : ℝ) ^ (-2 + (m : ℤ)) * (m : ℝ) +
    ((2 : ℝ) ^ (-4 + 2 * (m : ℤ)) * (m : ℝ) ^ 2 *
      (-3 + (2 : ℝ) ^ (-1 + (m : ℤ)) + (2 : ℝ) ^ (1 + (m : ℤ)) - (2 : ℝ) ^ (2 + (m : ℤ)) +
        (2 : ℝ) ^ (2 + 2 * (m : ℤ)) - 2 * (m : ℝ) - (2 : ℝ) ^ (-1 + (m : ℤ)) * (m : ℝ))) * y +
    2 * (m : ℝ) * y ^ 2

/-- Unapplied function equation for `erratum2PrintedD`. -/
theorem erratum2PrintedD_def :
    erratum2PrintedD = fun (m : ℕ) (y : ℝ) ↦
      -(1 / 12 : ℝ) + (2 : ℝ) ^ (3 * (m : ℤ)) + (2 : ℝ) ^ (2 + (m : ℤ)) +
        5 * (2 : ℝ) ^ (-3 + 2 * (m : ℤ)) - 7 * (2 : ℝ) ^ (-1 + 2 * (m : ℤ)) +
        3 * (2 : ℝ) ^ (1 + 3 * (m : ℤ)) - (2 : ℝ) ^ (3 + 3 * (m : ℤ)) +
        (1 / 3 : ℝ) * (2 : ℝ) ^ (2 + 4 * (m : ℤ)) + (1 / 3 : ℝ) * (2 : ℝ) ^ (3 + 4 * (m : ℤ)) -
        2 * (3 : ℝ) ^ (-1 + (m : ℤ)) - (2 : ℝ) ^ (4 + (m : ℤ)) * (3 : ℝ) ^ (-1 + (m : ℤ)) +
        (3 : ℝ) ^ (m : ℤ) - (2 : ℝ) ^ (1 + (m : ℤ)) * (3 : ℝ) ^ (m : ℤ) -
        (3 : ℝ) ^ (1 + (m : ℤ)) + (2 : ℝ) ^ (2 + (m : ℤ)) * (3 : ℝ) ^ (1 + (m : ℤ)) -
        2 * (3 : ℝ) ^ (1 + 2 * (m : ℤ)) - 11 * (4 : ℝ) ^ (-2 + (m : ℤ)) / 3 + (m : ℝ) -
        (2 : ℝ) ^ (3 * (m : ℤ)) * (m : ℝ) - 5 * (2 : ℝ) ^ (-4 + 2 * (m : ℤ)) * (m : ℝ) -
        (2 : ℝ) ^ (-3 + 2 * (m : ℤ)) * (m : ℝ) + (2 : ℝ) ^ (-1 + 2 * (m : ℤ)) * (m : ℝ) +
        (4 : ℝ) ^ (-2 + (m : ℤ)) * (m : ℝ) +
        ((2 : ℝ) ^ (-4 + 2 * (m : ℤ)) * (m : ℝ) ^ 2 *
          (-3 + (2 : ℝ) ^ (-1 + (m : ℤ)) + (2 : ℝ) ^ (1 + (m : ℤ)) - (2 : ℝ) ^ (2 + (m : ℤ)) +
            (2 : ℝ) ^ (2 + 2 * (m : ℤ)) - 2 * (m : ℝ) -
            (2 : ℝ) ^ (-1 + (m : ℤ)) * (m : ℝ))) * y +
        2 * (m : ℝ) * y ^ 2 := by
  rfl

/-- Evaluation formula for `erratum2PrintedD`. -/
@[simp]
theorem erratum2PrintedD_apply (m : ℕ) (y : ℝ) :
    erratum2PrintedD m y =
      -(1 / 12 : ℝ) + (2 : ℝ) ^ (3 * (m : ℤ)) + (2 : ℝ) ^ (2 + (m : ℤ)) +
        5 * (2 : ℝ) ^ (-3 + 2 * (m : ℤ)) - 7 * (2 : ℝ) ^ (-1 + 2 * (m : ℤ)) +
        3 * (2 : ℝ) ^ (1 + 3 * (m : ℤ)) - (2 : ℝ) ^ (3 + 3 * (m : ℤ)) +
        (1 / 3 : ℝ) * (2 : ℝ) ^ (2 + 4 * (m : ℤ)) + (1 / 3 : ℝ) * (2 : ℝ) ^ (3 + 4 * (m : ℤ)) -
        2 * (3 : ℝ) ^ (-1 + (m : ℤ)) - (2 : ℝ) ^ (4 + (m : ℤ)) * (3 : ℝ) ^ (-1 + (m : ℤ)) +
        (3 : ℝ) ^ (m : ℤ) - (2 : ℝ) ^ (1 + (m : ℤ)) * (3 : ℝ) ^ (m : ℤ) -
        (3 : ℝ) ^ (1 + (m : ℤ)) + (2 : ℝ) ^ (2 + (m : ℤ)) * (3 : ℝ) ^ (1 + (m : ℤ)) -
        2 * (3 : ℝ) ^ (1 + 2 * (m : ℤ)) - 11 * (4 : ℝ) ^ (-2 + (m : ℤ)) / 3 + (m : ℝ) -
        (2 : ℝ) ^ (3 * (m : ℤ)) * (m : ℝ) - 5 * (2 : ℝ) ^ (-4 + 2 * (m : ℤ)) * (m : ℝ) -
        (2 : ℝ) ^ (-3 + 2 * (m : ℤ)) * (m : ℝ) + (2 : ℝ) ^ (-1 + 2 * (m : ℤ)) * (m : ℝ) +
        (4 : ℝ) ^ (-2 + (m : ℤ)) * (m : ℝ) +
        ((2 : ℝ) ^ (-4 + 2 * (m : ℤ)) * (m : ℝ) ^ 2 *
          (-3 + (2 : ℝ) ^ (-1 + (m : ℤ)) + (2 : ℝ) ^ (1 + (m : ℤ)) - (2 : ℝ) ^ (2 + (m : ℤ)) +
            (2 : ℝ) ^ (2 + 2 * (m : ℤ)) - 2 * (m : ℝ) -
            (2 : ℝ) ^ (-1 + (m : ℤ)) * (m : ℝ))) * y +
        2 * (m : ℝ) * y ^ 2 := by
  rfl

/-- Equivalent decomposition of `erratum2PrintedD` in terms of `newD m 0` and `newD1 m`. -/
theorem erratum2PrintedD_eq (m : ℕ) (y : ℝ) :
    erratum2PrintedD m y =
      newD m 0 - (2 : ℝ) ^ (-4 + 2 * (m : ℤ)) * (m : ℝ) ^ 2 +
        ((2 : ℝ) ^ (-4 + 2 * (m : ℤ)) * (m : ℝ) ^ 2 * newD1 m) * y + 2 * (m : ℝ) * y ^ 2 := by
  simp only [erratum2PrintedD_apply, newD_apply, newD1_apply]
  ring

/-- Counterexample at `(m, y) = (2, 0)` refuting the printed line-break expression in
`main.tex:610` (the true quadratic form equals `newD 2 0`, exceeding `erratum2PrintedD 2 0`
by `4`). -/
theorem erratum2_counterexample_at_zero :
    dotProduct (structuredGuessVector 2 0)
        ((eulerianSpectrahedralMatrix₀ 4).mulVec (structuredGuessVector 2 0)) ≠
      erratum2PrintedD 2 0 := by
  have h := dotProduct_structuredGuessVector_constMatrix (m := 2) (by omega) 0
  change dotProduct (structuredGuessVector 2 0)
      ((eulerianSpectrahedralMatrix₀ 4).mulVec (structuredGuessVector 2 0)) = newD 2 0 at h
  rw [h, erratum2PrintedD_eq]
  norm_num

/-- Counterexample at `(m, y) = (2, 1)` refuting the printed line-break expression in
`main.tex:610–611` (the true quadratic form equals `newD 2 1`, differing from
`erratum2PrintedD 2 1` by `-137`). -/
theorem erratum2_counterexample_at_one :
    dotProduct (structuredGuessVector 2 1)
        ((eulerianSpectrahedralMatrix₀ 4).mulVec (structuredGuessVector 2 1)) ≠
      erratum2PrintedD 2 1 := by
  have h := dotProduct_structuredGuessVector_constMatrix (m := 2) (by omega) 1
  change dotProduct (structuredGuessVector 2 1)
      ((eulerianSpectrahedralMatrix₀ 4).mulVec (structuredGuessVector 2 1)) = newD 2 1 at h
  rw [h, erratum2PrintedD_eq, newD_eq_quad]
  simp only [newD1_apply]
  norm_num

end Erratum2

/-! ### 5. General Linearized Root Bounds for `structuredGuessVector` (`1 ≤ m`) -/

section LinearizedRootBounds

/-- Positivity of `newD m y` whenever `1 ≤ m` and `0 < newN m y`. -/
theorem newD_pos_of_newN_pos {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < newN m y) :
    0 < newD m y := by
  rw [← dotProduct_structuredGuessVector_constMatrix hm y]
  refine dotProduct_eulerianSpectrahedralMatrix₀_pos_of_diag_pos (by omega : 1 ≤ 2 * m) ?_
  rwa [dotProduct_structuredGuessVector_diagCoordMatrix hm y]

/-- **Structured Linearization Rightmost Root Bound**: for all `1 ≤ m` and `y : ℝ` with
`0 < newN m y`, `-(newD m y / newN m y) ≤ rightmostEulerianRoot (2 * m)`. -/
theorem neg_newD_div_newN_le_rightmostEulerianRoot {m : ℕ} (hm : 1 ≤ m) {y : ℝ}
    (hy : 0 < newN m y) :
    -(newD m y / newN m y) ≤ rightmostEulerianRoot (2 * m) := by
  rw [← dotProduct_structuredGuessVector_constMatrix hm y,
    ← dotProduct_structuredGuessVector_diagCoordMatrix hm y]
  refine neg_div_le_rightmostEulerianRoot (by omega : 1 ≤ 2 * m) ?_
  rwa [dotProduct_structuredGuessVector_diagCoordMatrix hm y]

/-- **Structured Linearization Leftmost Root Bound**: for all `1 ≤ m` and `y : ℝ` with
`0 < newN m y`, `newN m y / newD m y ≤ |leftmostEulerianRoot (2 * m)|`. -/
theorem newN_div_newD_le_abs_leftmostEulerianRoot {m : ℕ} (hm : 1 ≤ m) {y : ℝ}
    (hy : 0 < newN m y) :
    newN m y / newD m y ≤ |leftmostEulerianRoot (2 * m)| := by
  rw [← dotProduct_structuredGuessVector_constMatrix hm y,
    ← dotProduct_structuredGuessVector_diagCoordMatrix hm y]
  refine div_le_abs_leftmostEulerianRoot (by omega : 1 ≤ 2 * m) ?_
  rwa [dotProduct_structuredGuessVector_diagCoordMatrix hm y]

end LinearizedRootBounds

end Papers.arxiv_2507_18434
