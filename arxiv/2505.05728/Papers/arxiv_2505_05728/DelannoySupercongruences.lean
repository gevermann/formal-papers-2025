module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong-Hua Wang, Michael X. X. Zhong,
   "Congruences for sums of Delannoy numbers and polynomials", arXiv:2505.05728,
   https://arxiv.org/abs/2505.05728. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_05728/README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2505_05728.DelannoyPolyCongruences
public import Papers.arxiv_2505_05728.TwoPowerCongruences

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Supercongruences for Sums of Central Delannoy Numbers

This module formalizes the $2$-adic supercongruences for non-alternating and alternating sums of
central Delannoy numbers weighted by odd powers of $(2k + 1)$ modulo $(2^a)^3$ ($a \ge 1$) from
Rong-Hua Wang and Michael X. X. Zhong, *"Congruences for sums of Delannoy numbers and polynomials"*
(`arXiv:2505.05728`), proved under standard Lean axioms.

## Main declarations

- **Adjoint preimage polynomials**: `yPoly`, `yPoly_zero`, `yPoly_succ`, `yPoly_def`,
  `delannoyAdjoint_yPoly_eq`, `yTildePoly`, `yTildePoly_zero`, `yTildePoly_succ`, `yTildePoly_def`,
  `delannoyAdjoint_yTildePoly_eq`.
- **Integral lifts and supercongruence coefficients**: `twoMulYInt`, `fourMulYTildeInt`,
  `yTildeDerivInt`, `rhoCoeff`, `rhoCoeff_eq_rat`, `odd_rhoCoeff`, `rhoCoeff_modEq_four`,
  `rhoTildeCoeff`, `rhoTildeCoeff_eq_rat`, `even_rhoTildeCoeff`.
- **Main supercongruences**: `sum_odd_pow_mul_delannoy_modEq` and
  `sum_neg_one_pow_odd_pow_mul_delannoy_modEq`.
- **Explicit evaluations and Guo–Zeng conjecture**: `rhoCoeff_zero`, `rhoCoeff_one`,
  `rhoCoeff_two`, `rhoTildeCoeff_zero`, `rhoTildeCoeff_one`, `rhoTildeCoeff_two`,
  `guo_zeng_conjecture`, `sum_odd_mul_delannoy_modEq`, `sum_odd_cube_mul_delannoy_modEq`,
  `sum_odd_fifth_mul_delannoy_modEq`, `sum_neg_one_pow_odd_mul_delannoy_modEq`, and
  `sum_neg_one_pow_odd_fifth_mul_delannoy_modEq`.

## Source correspondence

- `Dn-20250509.tex`:
  - Section 1 & Section 3: `yPoly`, `yTildePoly`, `rhoCoeff`, `rhoTildeCoeff`,
    `sum_odd_pow_mul_delannoy_modEq`, `sum_neg_one_pow_odd_pow_mul_delannoy_modEq`,
    `guo_zeng_conjecture`, and the $v = 0, 1, 2$ specializations.

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial PaperLib

namespace Papers.arxiv_2505_05728

/-! ### Adjoint Preimage Polynomials `yPoly` and `yTildePoly` -/

/-- Recursive rational polynomial $y_v(X) \in \mathbb{Q}[X]$ whose formal adjoint under
`delannoyShiftOp ℚ 1 1` equals $(2X + 1)^{2v + 1}$. -/
noncomputable def yPoly : ℕ → ℚ[X]
  | 0 => Polynomial.C (-1 / 2)
  | v + 1 =>
    Polynomial.C (-1 / 2) * (2 * Polynomial.X + 3) ^ (2 * (v + 1)) +
      ∑ j ∈ (Finset.Icc 1 (v + 1)).attach,
        Polynomial.C (eCoeff (2 * (v + 1)) j.1 : ℚ) * yPoly (v + 1 - j.1)
termination_by v => v
decreasing_by have hj := (Finset.mem_Icc.mp j.2).1; omega

/-- Base case `yPoly 0 = Polynomial.C (-1 / 2)`. -/
@[simp]
theorem yPoly_zero : yPoly 0 = Polynomial.C (-1 / 2) := by rw [yPoly]

/-- Recurrence relation for `yPoly (v + 1)`. -/
theorem yPoly_succ (v : ℕ) :
    yPoly (v + 1) =
      Polynomial.C (-1 / 2) * (2 * Polynomial.X + 3) ^ (2 * (v + 1)) +
        ∑ j ∈ Finset.Icc 1 (v + 1),
          Polynomial.C (eCoeff (2 * (v + 1)) j : ℚ) * yPoly (v + 1 - j) := by
  rw [yPoly]; congr 1
  exact Finset.sum_attach (Finset.Icc 1 (v + 1)) fun j ↦
    Polynomial.C (eCoeff (2 * (v + 1)) j : ℚ) * yPoly (v + 1 - j)

/-- Definitional unfolding lemma for `yPoly`. -/
theorem yPoly_def (v : ℕ) :
    yPoly v = match v with
      | 0 => Polynomial.C (-1 / 2)
      | n + 1 => Polynomial.C (-1 / 2) * (2 * Polynomial.X + 3) ^ (2 * (n + 1)) +
          ∑ j ∈ Finset.Icc 1 (n + 1),
            Polynomial.C (eCoeff (2 * (n + 1)) j : ℚ) * yPoly (n + 1 - j) := by
  cases v with | zero => exact yPoly_zero | succ n => exact yPoly_succ n

/-- Recursive rational polynomial $\tilde{y}_v(X) \in \mathbb{Q}[X]$ whose formal adjoint under
`delannoyShiftOp ℚ (-1) 1` equals $(2X + 1)^{2v + 1}$. -/
noncomputable def yTildePoly : ℕ → ℚ[X]
  | 0 => Polynomial.C (1 / 4)
  | v + 1 =>
    Polynomial.C (1 / 4) * (2 * Polynomial.X + 3) ^ (2 * (v + 1)) -
      ∑ j ∈ (Finset.Icc 1 (v + 1)).attach,
        Polynomial.C ((eCoeff (2 * (v + 1)) j.1 : ℚ) / 2) * yTildePoly (v + 1 - j.1)
termination_by v => v
decreasing_by have hj := (Finset.mem_Icc.mp j.2).1; omega

/-- Base case `yTildePoly 0 = Polynomial.C (1 / 4)`. -/
@[simp]
theorem yTildePoly_zero : yTildePoly 0 = Polynomial.C (1 / 4) := by rw [yTildePoly]

/-- Recurrence relation for `yTildePoly (v + 1)`. -/
theorem yTildePoly_succ (v : ℕ) :
    yTildePoly (v + 1) =
      Polynomial.C (1 / 4) * (2 * Polynomial.X + 3) ^ (2 * (v + 1)) -
        ∑ j ∈ Finset.Icc 1 (v + 1),
          Polynomial.C ((eCoeff (2 * (v + 1)) j : ℚ) / 2) * yTildePoly (v + 1 - j) := by
  rw [yTildePoly]; congr 1
  exact Finset.sum_attach (Finset.Icc 1 (v + 1)) fun j ↦
    Polynomial.C ((eCoeff (2 * (v + 1)) j : ℚ) / 2) * yTildePoly (v + 1 - j)

/-- Definitional unfolding lemma for `yTildePoly`. -/
theorem yTildePoly_def (v : ℕ) :
    yTildePoly v = match v with
      | 0 => Polynomial.C (1 / 4)
      | n + 1 => Polynomial.C (1 / 4) * (2 * Polynomial.X + 3) ^ (2 * (n + 1)) -
          ∑ j ∈ Finset.Icc 1 (n + 1),
            Polynomial.C ((eCoeff (2 * (n + 1)) j : ℚ) / 2) * yTildePoly (n + 1 - j) := by
  cases v with | zero => exact yTildePoly_zero | succ n => exact yTildePoly_succ n

private lemma delannoyAdjoint_scaled_rec_eq
    (ε α : ℚ) (β : ℕ → ℕ → ℚ) (y : ℕ → ℚ[X])
    (hα : α * (-2 * ε - ε + 1) = 1)
    (hβ : ∀ m j : ℕ, 1 ≤ j → α * 2 * (eCoeff (2 * m) j : ℚ) + β m j = 0)
    (hy : ∀ m : ℕ, y m =
      Polynomial.C α * (2 * Polynomial.X + 3) ^ (2 * m) +
        ∑ j ∈ Finset.Icc 1 m, Polynomial.C (β m j) * y (m - j))
    (v : ℕ) :
    (delannoyShiftOp ℚ ε 1).adjoint (y v) = (2 * Polynomial.X + 1) ^ (2 * v + 1) := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    rw [hy v]; simp_rw [← Polynomial.smul_eq_C_mul]; rw [map_add, map_smul, map_sum]
    simp_rw [map_smul, Polynomial.smul_eq_C_mul]
    have hPow := delannoyAdjoint_two_mul_add_three_pow ε 1 (2 * v)
    rw [show (2 * v + 1) / 2 = v by omega] at hPow
    rw [hPow, mul_add, Finset.mul_sum, Finset.mul_sum]
    have hHead : Polynomial.C α * (Polynomial.C (-2 * ε * 1 - ε + 1 : ℚ) *
        (2 * Polynomial.X + 1) ^ (2 * v + 1)) = (2 * Polynomial.X + 1) ^ (2 * v + 1) := by
      rw [← mul_assoc, ← Polynomial.C_mul, mul_one, hα, Polynomial.C_1, one_mul]
    have hTail : (∑ j ∈ Finset.Icc 1 v, Polynomial.C α * (2 * (Polynomial.C (eCoeff (2 * v) j : ℚ) *
        (2 * Polynomial.X + 1) ^ (2 * v + 1 - 2 * j)))) + ∑ j ∈ Finset.Icc 1 v,
        Polynomial.C (β v j) * (delannoyShiftOp ℚ ε 1).adjoint (y (v - j)) = 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjIcc := Finset.mem_Icc.mp hj
      rw [ih (v - j) (by omega), show 2 * (v - j) + 1 = 2 * v + 1 - 2 * j by omega,
        show (2 : ℚ[X]) = Polynomial.C 2 from rfl, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul,
        ← Polynomial.C_mul, ← add_mul, ← Polynomial.C_add, hβ v j hjIcc.1, Polynomial.C_0, zero_mul]
    rw [hHead, add_assoc, hTail, add_zero]

/-- Adjoint identity `(delannoyShiftOp ℚ 1 1).adjoint (yPoly v) = (2 * X + 1) ^ (2 * v + 1)`. -/
theorem delannoyAdjoint_yPoly_eq (v : ℕ) :
    (delannoyShiftOp ℚ 1 1).adjoint (yPoly v) = (2 * Polynomial.X + 1) ^ (2 * v + 1) := by
  refine delannoyAdjoint_scaled_rec_eq 1 (-1 / 2) (fun m j ↦ (eCoeff (2 * m) j : ℚ)) yPoly
    (by norm_num) (fun m j _hj ↦ by ring) (fun m ↦ ?_) v
  cases m with | zero => simp | succ n => exact yPoly_succ n

/-- Adjoint identity
`(delannoyShiftOp ℚ (-1) 1).adjoint (yTildePoly v) = (2 * X + 1) ^ (2 * v + 1)`. -/
theorem delannoyAdjoint_yTildePoly_eq (v : ℕ) :
    (delannoyShiftOp ℚ (-1) 1).adjoint (yTildePoly v) = (2 * Polynomial.X + 1) ^ (2 * v + 1) := by
  refine delannoyAdjoint_scaled_rec_eq (-1) (1 / 4) (fun m j ↦ -(eCoeff (2 * m) j : ℚ) / 2)
    yTildePoly (by norm_num) (fun m j _hj ↦ by ring) (fun m ↦ ?_) v
  cases m with
  | zero => simp
  | succ n =>
    rw [yTildePoly_succ n, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _hj ↦ ?_; rw [← neg_mul, ← Polynomial.C_neg, neg_div]

/-! ### Integral Polynomial Lifts and `rhoCoeff`, `rhoTildeCoeff` -/

private lemma four_dvd_eCoeff_two_mul {v j : ℕ} (hj : 1 ≤ j) : 4 ∣ eCoeff (2 * v) j := by
  rw [eCoeff_def]
  rcases eq_or_lt_of_le hj with rfl | hj2
  · simp only [mul_one, Nat.reduceSub, pow_one, pow_zero]
    have hNat := Nat.choose_succ_right_eq (2 * v) 1; simp only [Nat.choose_one_right] at hNat
    have hch2 : ((2 * v).choose 2 : ℤ) * 2 = (2 * v : ℤ) * ((2 * v : ℤ) - 1) := by
      rcases eq_or_lt_of_le (Nat.zero_le v) with rfl | hv
      · simp
      · have hcast : ((2 * v).choose 2 : ℤ) * 2 = (2 * v : ℤ) * ((2 * v - 1 : ℕ) : ℤ) :=
          by exact_mod_cast hNat
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
    have hZ : (((2 * v).choose 2 * 2 + (2 * v).choose 1 : ℕ) : ℤ) = 4 * (v : ℤ) ^ 2 := by
      push_cast; rw [hch2, Nat.choose_one_right]; push_cast; ring
    exact ⟨v ^ 2, by exact_mod_cast hZ⟩
  · have h1 : 4 ∣ 2 ^ (2 * j - 1) :=
      ⟨2 ^ (2 * j - 3), by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; congr 1; omega⟩
    have h2 : 4 ∣ 2 ^ (2 * j - 2) :=
      ⟨2 ^ (2 * j - 4), by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; congr 1; omega⟩
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)

private lemma rat_cast_ediv_two_of_even {m : ℕ} (hm : Even m) :
    (((m : ℤ) / 2 : ℤ) : ℚ) = (m : ℚ) / 2 := by
  obtain ⟨k, rfl⟩ := hm; have hk : ((k + k : ℕ) : ℤ) / 2 = (k : ℤ) := by omega
  rw [hk]; push_cast; ring

private lemma two_mul_ediv_two_of_even {m : ℕ} (hm : Even m) : 2 * ((m : ℤ) / 2) = (m : ℤ) := by
  obtain ⟨k, rfl⟩ := hm; omega

private lemma intPoly_eval_cast_rat (p : ℤ[X]) (x : ℤ) :
    ((p.eval x : ℤ) : ℚ) = (p.map (Int.castRingHom ℚ)).eval (x : ℚ) := by
  have h := (Polynomial.hom_eval₂ p (RingHom.id ℤ) (Int.castRingHom ℚ) x).symm
  simp only [RingHom.comp_id, Polynomial.eval₂_id, eq_intCast] at h
  rw [Polynomial.eval_map]; exact h.symm

private lemma intPolyFamily_map_rat
    (P : ℕ → ℤ[X]) (y : ℕ → ℚ[X]) (c0 : ℤ) (M : ℚ) (hM : M ≠ 0) (f : ℕ → ℕ → ℤ)
    (hP : ∀ m : ℕ, P m =
      Polynomial.C c0 * (2 * Polynomial.X + 3) ^ (2 * m) +
        ∑ j ∈ Finset.Icc 1 m, Polynomial.C (f m j) * P (m - j))
    (hy : ∀ m : ℕ, y m =
      Polynomial.C ((c0 : ℚ) / M) * (2 * Polynomial.X + 3) ^ (2 * m) +
        ∑ j ∈ Finset.Icc 1 m, Polynomial.C (f m j : ℚ) * y (m - j))
    (v : ℕ) :
    (P v).map (Int.castRingHom ℚ) = Polynomial.C M * y v := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    rw [hP v, hy v]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_sum, Int.coe_castRingHom]
    have hSum :
        (∑ j ∈ Finset.Icc 1 v,
          Polynomial.C (f v j : ℚ) * (P (v - j)).map (Int.castRingHom ℚ)) =
        Polynomial.C M * ∑ j ∈ Finset.Icc 1 v, Polynomial.C (f v j : ℚ) * y (v - j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjIcc := Finset.mem_Icc.mp hj
      rw [ih (v - j) (by omega)]; ring
    rw [hSum, mul_add, ← mul_assoc, ← Polynomial.C_mul, mul_div_cancel₀ _ hM]

/-- Integer polynomial lift of $2 y_v(X)$ in $\mathbb{Z}[X]$. -/
noncomputable def twoMulYInt : ℕ → ℤ[X]
  | 0 => -1
  | v + 1 =>
    -(2 * Polynomial.X + 3) ^ (2 * (v + 1)) +
      ∑ j ∈ (Finset.Icc 1 (v + 1)).attach,
        Polynomial.C (eCoeff (2 * (v + 1)) j.1 : ℤ) * twoMulYInt (v + 1 - j.1)
termination_by v => v
decreasing_by have hj := (Finset.mem_Icc.mp j.2).1; omega

/-- Base case `twoMulYInt 0 = -1`. -/
@[simp]
theorem twoMulYInt_zero : twoMulYInt 0 = -1 := by rw [twoMulYInt]

/-- Recurrence relation for `twoMulYInt (v + 1)`. -/
theorem twoMulYInt_succ (v : ℕ) :
    twoMulYInt (v + 1) =
      -(2 * Polynomial.X + 3) ^ (2 * (v + 1)) +
        ∑ j ∈ Finset.Icc 1 (v + 1),
          Polynomial.C (eCoeff (2 * (v + 1)) j : ℤ) * twoMulYInt (v + 1 - j) := by
  rw [twoMulYInt]; congr 1
  exact Finset.sum_attach (Finset.Icc 1 (v + 1)) fun j ↦
    Polynomial.C (eCoeff (2 * (v + 1)) j : ℤ) * twoMulYInt (v + 1 - j)

private lemma twoMulYInt_eq_rec (m : ℕ) :
    twoMulYInt m = Polynomial.C (-1) * (2 * Polynomial.X + 3) ^ (2 * m) +
      ∑ j ∈ Finset.Icc 1 m, Polynomial.C (eCoeff (2 * m) j : ℤ) * twoMulYInt (m - j) := by
  cases m with
  | zero => simp
  | succ n => rw [twoMulYInt_succ n, Polynomial.C_neg, Polynomial.C_1, neg_one_mul]

/-- Casting `twoMulYInt v` to $\mathbb{Q}[X]$ recovers `2 * yPoly v`. -/
theorem twoMulYInt_map_rat (v : ℕ) :
    (twoMulYInt v).map (Int.castRingHom ℚ) = 2 * yPoly v := by
  rw [show (2 : ℚ[X]) = Polynomial.C 2 from rfl]
  refine intPolyFamily_map_rat twoMulYInt yPoly (-1) 2 (by norm_num)
    (fun m j ↦ (eCoeff (2 * m) j : ℤ)) twoMulYInt_eq_rec (fun m ↦ ?_) v
  cases m with
  | zero => simp
  | succ n => rw [yPoly_succ n]; norm_num

/-- Integer supercongruence coefficient
$\rho_v = -2 \sum_{j=1}^v e_j^{(2v)} y_{v-j}(-1) + 1 \in \mathbb{Z}$. -/
noncomputable def rhoCoeff (v : ℕ) : ℤ :=
  -∑ j ∈ Finset.Icc 1 v, (eCoeff (2 * v) j : ℤ) * (twoMulYInt (v - j)).eval (-1) + 1

/-- Definitional unfolding lemma for `rhoCoeff`. -/
theorem rhoCoeff_def (v : ℕ) :
    rhoCoeff v =
      -∑ j ∈ Finset.Icc 1 v, (eCoeff (2 * v) j : ℤ) * (twoMulYInt (v - j)).eval (-1) + 1 := rfl

/-- Rational formula for `rhoCoeff v` in terms of `yPoly`. -/
theorem rhoCoeff_eq_rat (v : ℕ) :
    (rhoCoeff v : ℚ) =
      -2 * ∑ j ∈ Finset.Icc 1 v, (eCoeff (2 * v) j : ℚ) * (yPoly (v - j)).eval (-1) + 1 := by
  rw [rhoCoeff_def]; push_cast
  have hSum :
      (∑ j ∈ Finset.Icc 1 v,
        (eCoeff (2 * v) j : ℚ) * (((twoMulYInt (v - j)).eval (-1) : ℤ) : ℚ)) =
      2 * ∑ j ∈ Finset.Icc 1 v, (eCoeff (2 * v) j : ℚ) * (yPoly (v - j)).eval (-1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _hj ↦ ?_
    rw [intPoly_eval_cast_rat, twoMulYInt_map_rat, Int.cast_neg, Int.cast_one,
      Polynomial.eval_mul, Polynomial.eval_ofNat]; ring
  rw [hSum]; ring

private lemma rhoCoeff_eq_neg_twoMulYInt_eval (v : ℕ) :
    rhoCoeff v = -(twoMulYInt v).eval (-1) := by
  cases v with
  | zero => simp [rhoCoeff_def]
  | succ n =>
    rw [rhoCoeff_def, twoMulYInt_succ n]
    simp only [Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_C]
    rw [show (2 * (-1 : ℤ) + 3 : ℤ) = 1 by ring, one_pow]; ring

/-- Congruence `rhoCoeff v ≡ 1 [ZMOD 4]` for every `v : ℕ`. -/
theorem rhoCoeff_modEq_four (v : ℕ) : rhoCoeff v ≡ 1 [ZMOD 4] := by
  rw [rhoCoeff_def, Int.modEq_iff_dvd]
  have hdvd : (4 : ℤ) ∣
      ∑ j ∈ Finset.Icc 1 v, (eCoeff (2 * v) j : ℤ) * (twoMulYInt (v - j)).eval (-1) :=
    Finset.dvd_sum fun j hj ↦
      dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (four_dvd_eCoeff_two_mul (Finset.mem_Icc.mp hj).1)) _
  obtain ⟨q, hq⟩ := hdvd
  exact ⟨q, by rw [hq]; ring⟩

/-- Every `rhoCoeff v` is an odd integer. -/
theorem odd_rhoCoeff (v : ℕ) : Odd (rhoCoeff v) := by
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (rhoCoeff_modEq_four v)
  exact ⟨-2 * q, by omega⟩

/-- Integer polynomial lift of $4 \tilde{y}_v(X)$ in $\mathbb{Z}[X]$. -/
noncomputable def fourMulYTildeInt : ℕ → ℤ[X]
  | 0 => 1
  | v + 1 =>
    (2 * Polynomial.X + 3) ^ (2 * (v + 1)) -
      ∑ j ∈ (Finset.Icc 1 (v + 1)).attach,
        Polynomial.C ((eCoeff (2 * (v + 1)) j.1 : ℤ) / 2) * fourMulYTildeInt (v + 1 - j.1)
termination_by v => v
decreasing_by have hj := (Finset.mem_Icc.mp j.2).1; omega

/-- Base case `fourMulYTildeInt 0 = 1`. -/
@[simp]
theorem fourMulYTildeInt_zero : fourMulYTildeInt 0 = 1 := by rw [fourMulYTildeInt]

/-- Recurrence relation for `fourMulYTildeInt (v + 1)`. -/
theorem fourMulYTildeInt_succ (v : ℕ) :
    fourMulYTildeInt (v + 1) =
      (2 * Polynomial.X + 3) ^ (2 * (v + 1)) -
        ∑ j ∈ Finset.Icc 1 (v + 1),
          Polynomial.C ((eCoeff (2 * (v + 1)) j : ℤ) / 2) * fourMulYTildeInt (v + 1 - j) := by
  rw [fourMulYTildeInt]; congr 1
  exact Finset.sum_attach (Finset.Icc 1 (v + 1)) fun j ↦
    Polynomial.C ((eCoeff (2 * (v + 1)) j : ℤ) / 2) * fourMulYTildeInt (v + 1 - j)

private lemma fourMulYTildeInt_eq_rec (m : ℕ) :
    fourMulYTildeInt m = Polynomial.C 1 * (2 * Polynomial.X + 3) ^ (2 * m) +
      ∑ j ∈ Finset.Icc 1 m,
        Polynomial.C (-((eCoeff (2 * m) j : ℤ) / 2)) * fourMulYTildeInt (m - j) := by
  cases m with
  | zero => simp
  | succ n =>
    rw [fourMulYTildeInt_succ n, Polynomial.C_1, one_mul, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _hj ↦ ?_; rw [Polynomial.C_neg, neg_mul]

/-- Casting `fourMulYTildeInt v` to $\mathbb{Q}[X]$ recovers `4 * yTildePoly v`. -/
theorem fourMulYTildeInt_map_rat (v : ℕ) :
    (fourMulYTildeInt v).map (Int.castRingHom ℚ) = 4 * yTildePoly v := by
  rw [show (4 : ℚ[X]) = Polynomial.C 4 from rfl]
  refine intPolyFamily_map_rat fourMulYTildeInt yTildePoly 1 4 (by norm_num)
    (fun m j ↦ -((eCoeff (2 * m) j : ℤ) / 2)) fourMulYTildeInt_eq_rec (fun m ↦ ?_) v
  cases m with
  | zero => simp
  | succ n =>
    rw [yTildePoly_succ n, sub_eq_add_neg, ← Finset.sum_neg_distrib,
      show (1 / 4 : ℚ) = ((1 : ℤ) : ℚ) / 4 by norm_num]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Int.cast_neg, rat_cast_ediv_two_of_even (even_eCoeff_two_mul (Finset.mem_Icc.mp hj).1),
      Polynomial.C_neg, neg_mul]

/-- Integer polynomial lift of the derivative $\tilde{y}_v'(X)$ in $\mathbb{Z}[X]$. -/
noncomputable def yTildeDerivInt : ℕ → ℤ[X]
  | 0 => 0
  | v + 1 =>
    Polynomial.C ((v + 1 : ℕ) : ℤ) * (2 * Polynomial.X + 3) ^ (2 * v + 1) -
      ∑ j ∈ (Finset.Icc 1 (v + 1)).attach,
        Polynomial.C ((eCoeff (2 * (v + 1)) j.1 : ℤ) / 2) * yTildeDerivInt (v + 1 - j.1)
termination_by v => v
decreasing_by have hj := (Finset.mem_Icc.mp j.2).1; omega

/-- Base case `yTildeDerivInt 0 = 0`. -/
@[simp]
theorem yTildeDerivInt_zero : yTildeDerivInt 0 = 0 := by rw [yTildeDerivInt]

/-- Recurrence relation for `yTildeDerivInt (v + 1)`. -/
theorem yTildeDerivInt_succ (v : ℕ) :
    yTildeDerivInt (v + 1) =
      Polynomial.C ((v + 1 : ℕ) : ℤ) * (2 * Polynomial.X + 3) ^ (2 * v + 1) -
        ∑ j ∈ Finset.Icc 1 (v + 1),
          Polynomial.C ((eCoeff (2 * (v + 1)) j : ℤ) / 2) * yTildeDerivInt (v + 1 - j) := by
  rw [yTildeDerivInt]; congr 1
  exact Finset.sum_attach (Finset.Icc 1 (v + 1)) fun j ↦
    Polynomial.C ((eCoeff (2 * (v + 1)) j : ℤ) / 2) * yTildeDerivInt (v + 1 - j)

/-- Casting `yTildeDerivInt v` to $\mathbb{Q}[X]$ recovers
`Polynomial.derivative (yTildePoly v)`. -/
theorem yTildeDerivInt_map_rat (v : ℕ) :
    (yTildeDerivInt v).map (Int.castRingHom ℚ) = Polynomial.derivative (yTildePoly v) := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    cases v with
    | zero => simp
    | succ n =>
      rw [yTildeDerivInt_succ n, yTildePoly_succ n, Polynomial.derivative_sub,
        Polynomial.derivative_C_mul, Polynomial.derivative_pow, map_sum]
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_add, Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_sum,
        Int.coe_castRingHom]
      have hLin : Polynomial.derivative (2 * Polynomial.X + 3 : ℚ[X]) = 2 := by
        simp [Polynomial.derivative_add, Polynomial.derivative_X]
      rw [hLin, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
      have hHead : Polynomial.C (((n + 1 : ℕ) : ℤ) : ℚ) * (2 * Polynomial.X + 3) ^ (2 * n + 1) =
          Polynomial.C (1 / 4 : ℚ) * (Polynomial.C ((2 * (n + 1) : ℕ) : ℚ) *
            (2 * Polynomial.X + 3) ^ (2 * n + 1) * 2) := by
        rw [show (2 : ℚ[X]) = Polynomial.C 2 from rfl, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul,
          mul_right_comm _ _ (Polynomial.C 2), ← Polynomial.C_mul]
        congr 2; push_cast; ring
      have hSum :
          (∑ j ∈ Finset.Icc 1 (n + 1),
            Polynomial.C (((eCoeff (2 * (n + 1)) j : ℤ) / 2 : ℤ) : ℚ) *
              (yTildeDerivInt (n + 1 - j)).map (Int.castRingHom ℚ)) =
          ∑ j ∈ Finset.Icc 1 (n + 1), Polynomial.derivative
            (Polynomial.C ((eCoeff (2 * (n + 1)) j : ℚ) / 2) * yTildePoly (n + 1 - j)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjIcc := Finset.mem_Icc.mp hj
        rw [Polynomial.derivative_C_mul, ih (n + 1 - j) (by omega),
          rat_cast_ediv_two_of_even (even_eCoeff_two_mul hjIcc.1)]
      rw [hHead, hSum]

/-- Integer supercongruence coefficient
$\tilde{\rho}_v = 2v - \sum_{j=1}^v e_j^{(2v)} \tilde{y}_{v-j}'(-1) \in \mathbb{Z}$. -/
noncomputable def rhoTildeCoeff (v : ℕ) : ℤ :=
  2 * (v : ℤ) -
    ∑ j ∈ Finset.Icc 1 v, (eCoeff (2 * v) j : ℤ) * (yTildeDerivInt (v - j)).eval (-1)

/-- Definitional unfolding lemma for `rhoTildeCoeff`. -/
theorem rhoTildeCoeff_def (v : ℕ) :
    rhoTildeCoeff v =
      2 * (v : ℤ) -
        ∑ j ∈ Finset.Icc 1 v, (eCoeff (2 * v) j : ℤ) * (yTildeDerivInt (v - j)).eval (-1) := rfl

/-- Rational formula for `rhoTildeCoeff v` in terms of `Polynomial.derivative (yTildePoly _)`. -/
theorem rhoTildeCoeff_eq_rat (v : ℕ) :
    (rhoTildeCoeff v : ℚ) =
      2 * (v : ℚ) -
        ∑ j ∈ Finset.Icc 1 v,
          (eCoeff (2 * v) j : ℚ) * (Polynomial.derivative (yTildePoly (v - j))).eval (-1) := by
  rw [rhoTildeCoeff_def]; push_cast; congr 1
  refine Finset.sum_congr rfl fun j _hj ↦ ?_
  rw [intPoly_eval_cast_rat, yTildeDerivInt_map_rat, Int.cast_neg, Int.cast_one]

private lemma rhoTildeCoeff_eq_two_mul_deriv (v : ℕ) :
    rhoTildeCoeff v = 2 * (yTildeDerivInt v).eval (-1) := by
  cases v with
  | zero => simp [rhoTildeCoeff_def]
  | succ n =>
    rw [rhoTildeCoeff_def, yTildeDerivInt_succ n]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_finsetSum]
    rw [show (2 * (-1 : ℤ) + 3 : ℤ) = 1 by ring, one_pow, mul_one, mul_sub, Finset.mul_sum]
    have hSum :
        (∑ j ∈ Finset.Icc 1 (n + 1),
          2 * (((eCoeff (2 * (n + 1)) j : ℤ) / 2) * (yTildeDerivInt (n + 1 - j)).eval (-1))) =
        ∑ j ∈ Finset.Icc 1 (n + 1),
          (eCoeff (2 * (n + 1)) j : ℤ) * (yTildeDerivInt (n + 1 - j)).eval (-1) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← mul_assoc, two_mul_ediv_two_of_even (even_eCoeff_two_mul (Finset.mem_Icc.mp hj).1)]
    rw [hSum]

/-- Every `rhoTildeCoeff v` is an even integer. -/
theorem even_rhoTildeCoeff (v : ℕ) : Even (rhoTildeCoeff v) := by
  rw [rhoTildeCoeff_eq_two_mul_deriv]; exact even_two_mul _

/-! ### Shifted Polynomial Expansions and Congruence Modulo `4 * n^2` -/

private lemma two_mul_X_add_three_pow_comp (m : ℕ) :
    ((2 * Polynomial.X + 3 : ℤ[X]) ^ m).comp (Polynomial.X - 1) =
      (2 * Polynomial.X + 1 : ℤ[X]) ^ m := by
  rw [Polynomial.pow_comp]; congr 1
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.ofNat_comp]
  ring

private lemma coeff_two_mul_X_add_one_pow (m r : ℕ) :
    ((2 * Polynomial.X + 1 : ℤ[X]) ^ m).coeff r =
      if r ≤ m then ((m.choose r : ℤ) * 2 ^ r) else 0 := by
  rw [add_pow, Polynomial.finsetSum_coeff]
  have hTerm : ∀ i ∈ Finset.range (m + 1),
      ((2 * Polynomial.X : ℤ[X]) ^ i * 1 ^ (m - i) * (m.choose i : ℤ[X])).coeff r =
        if r = i then ((m.choose r : ℤ) * 2 ^ r) else 0 := by
    intro i _hi
    have hCast : (2 * Polynomial.X : ℤ[X]) ^ i * 1 ^ (m - i) * (m.choose i : ℤ[X]) =
        Polynomial.C ((m.choose i : ℤ) * 2 ^ i) * Polynomial.X ^ i := by
      rw [mul_pow, one_pow, mul_one, show (2 : ℤ[X]) = Polynomial.C 2 from rfl,
        show (m.choose i : ℤ[X]) = Polynomial.C (m.choose i : ℤ) from rfl,
        ← Polynomial.C_pow, mul_right_comm _ (Polynomial.X ^ i), ← Polynomial.C_mul,
        mul_comm (2 ^ i : ℤ)]
    rw [hCast, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hri
    · subst hri; rfl
    · rfl
  rw [Finset.sum_congr rfl hTerm, Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

private lemma four_dvd_coeff_two_mul_X_add_one_pow_two_mul {m r : ℕ} (hr : 1 ≤ r) :
    (4 : ℤ) ∣ ((2 * Polynomial.X + 1 : ℤ[X]) ^ (2 * m)).coeff r := by
  rw [coeff_two_mul_X_add_one_pow]
  split_ifs with hrm
  · rcases eq_or_lt_of_le hr with rfl | hr2
    · rw [Nat.choose_one_right, pow_one]; exact ⟨m, by push_cast; ring⟩
    · have h2 : (4 : ℤ) ∣ (2 : ℤ) ^ r :=
        ⟨2 ^ (r - 2), by rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add]; congr 2; omega⟩
      exact dvd_mul_of_dvd_right h2 _
  · exact dvd_zero 4

private lemma two_mul_X_add_three_pow_even_eval_sub_two (m : ℕ) (k : ℤ) :
    ((2 * Polynomial.X + 3 : ℤ[X]) ^ (2 * m)).eval (k - 2) =
      ((2 * Polynomial.X + 3 : ℤ[X]) ^ (2 * m)).eval (-k - 1) := by
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X]
  rw [show 2 * (-k - 1) + 3 = -(2 * (k - 2) + 3) by ring, pow_mul, pow_mul, neg_sq]

private lemma even_power_family_eval_sub_two {P : ℕ → ℤ[X]} (c0 : ℤ) (f : ℕ → ℕ → ℤ)
    (hP : ∀ m : ℕ, P m =
      Polynomial.C c0 * (2 * Polynomial.X + 3) ^ (2 * m) +
        ∑ j ∈ Finset.Icc 1 m, Polynomial.C (f m j) * P (m - j))
    (v : ℕ) (k : ℤ) :
    (P v).eval (k - 2) = (P v).eval (-k - 1) := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    rw [hP v]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_finsetSum, two_mul_X_add_three_pow_even_eval_sub_two]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjIcc := Finset.mem_Icc.mp hj; rw [ih (v - j) (by omega)]

private lemma even_power_family_four_dvd_coeff_comp {P : ℕ → ℤ[X]} (c0 : ℤ) (f : ℕ → ℕ → ℤ)
    (hP : ∀ m : ℕ, P m =
      Polynomial.C c0 * (2 * Polynomial.X + 3) ^ (2 * m) +
        ∑ j ∈ Finset.Icc 1 m, Polynomial.C (f m j) * P (m - j))
    (v r : ℕ) (hr : 1 ≤ r) :
    (4 : ℤ) ∣ ((P v).comp (Polynomial.X - 1)).coeff r := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    rw [hP v, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
      two_mul_X_add_three_pow_comp, Polynomial.sum_comp, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    refine dvd_add
      (dvd_mul_of_dvd_right (four_dvd_coeff_two_mul_X_add_one_pow_two_mul hr) c0)
      (Finset.dvd_sum fun j hj ↦ ?_)
    have hjIcc := Finset.mem_Icc.mp hj
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.coeff_C_mul]
    exact dvd_mul_of_dvd_right (ih (v - j) (by omega)) _

private lemma coeff_one_comp_fourMulYTildeInt (v : ℕ) :
    ((fourMulYTildeInt v).comp (Polynomial.X - 1)).coeff 1 = 2 * rhoTildeCoeff v := by
  rw [rhoTildeCoeff_eq_two_mul_deriv, ← mul_assoc]
  have hDeriv :
      ((fourMulYTildeInt v).comp (Polynomial.X - 1)).coeff 1 =
        4 * (yTildeDerivInt v).eval (-1) := by
    induction v using Nat.strong_induction_on with
    | ind v ih =>
      cases v with
      | zero => simp [Polynomial.coeff_one]
      | succ n =>
        rw [fourMulYTildeInt_succ n, Polynomial.sub_comp, two_mul_X_add_three_pow_comp,
          Polynomial.sum_comp, Polynomial.coeff_sub, Polynomial.finsetSum_coeff,
          coeff_two_mul_X_add_one_pow, ite_eq_left (by omega : 1 ≤ 2 * (n + 1)),
          Nat.choose_one_right, pow_one]
        have hSum :
            (∑ j ∈ Finset.Icc 1 (n + 1),
              ((Polynomial.C ((eCoeff (2 * (n + 1)) j : ℤ) / 2) *
                fourMulYTildeInt (n + 1 - j)).comp (Polynomial.X - 1)).coeff 1) =
            4 * ∑ j ∈ Finset.Icc 1 (n + 1),
              ((eCoeff (2 * (n + 1)) j : ℤ) / 2) * (yTildeDerivInt (n + 1 - j)).eval (-1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjIcc := Finset.mem_Icc.mp hj
          rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.coeff_C_mul,
            ih (n + 1 - j) (by omega)]; ring
        rw [hSum, yTildeDerivInt_succ n]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_X,
          Polynomial.eval_finsetSum]
        rw [show (2 * (-1 : ℤ) + 3 : ℤ) = 1 by ring, one_pow]; push_cast; ring
  simpa [show (2 : ℤ) * 2 = 4 by norm_num] using hDeriv

private lemma poly_comp_eval_modEq_four_mul_sq {q : ℤ[X]}
    (hDiv4 : ∀ r : ℕ, 1 ≤ r → (4 : ℤ) ∣ q.coeff r) (n x : ℤ) (hx2 : n ^ 2 ∣ x ^ 2) :
    q.eval x ≡ q.coeff 0 + q.coeff 1 * x [ZMOD 4 * n ^ 2] := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_add_of_pos_right (by decide : 0 < 2)),
    ← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ q.natDegree + 2),
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, mul_one, pow_one, Int.modEq_iff_dvd]
  have hdvd : (4 * n ^ 2) ∣ ∑ r ∈ Finset.Ico 2 (q.natDegree + 2), q.coeff r * x ^ r := by
    refine Finset.dvd_sum fun r hr ↦ ?_
    have hrMem := Finset.mem_Ico.mp hr
    have hPow : n ^ 2 ∣ x ^ r := by
      rw [show x ^ r = x ^ 2 * x ^ (r - 2) by rw [← pow_add, Nat.add_sub_cancel' hrMem.1]]
      exact dvd_mul_of_dvd_left hx2 _
    exact mul_dvd_mul (hDiv4 r (by omega)) hPow
  obtain ⟨t, ht⟩ := hdvd; exact ⟨-t, by rw [ht]; ring⟩

private lemma intPoly_eval_sub_one_and_two_modEq {p : ℤ[X]}
    (hSymm : ∀ k : ℤ, p.eval (k - 2) = p.eval (-k - 1))
    (hDiv4 : ∀ r : ℕ, 1 ≤ r → (4 : ℤ) ∣ (p.comp (Polynomial.X - 1)).coeff r) (n : ℤ) :
    p.eval (n - 1) ≡
      (p.comp (Polynomial.X - 1)).coeff 0 + (p.comp (Polynomial.X - 1)).coeff 1 * n
        [ZMOD 4 * n ^ 2] ∧
    p.eval (n - 2) ≡
      (p.comp (Polynomial.X - 1)).coeff 0 - (p.comp (Polynomial.X - 1)).coeff 1 * n
        [ZMOD 4 * n ^ 2] := by
  set q : ℤ[X] := p.comp (Polynomial.X - 1)
  have hEv1 : p.eval (n - 1) = q.eval n := by simp [q]
  have hEv2 : p.eval (n - 2) = q.eval (-n) := by rw [hSymm n]; simp [q]
  have h1 := poly_comp_eval_modEq_four_mul_sq hDiv4 n n dvd_rfl
  have h2 := poly_comp_eval_modEq_four_mul_sq hDiv4 n (-n) (by rw [neg_sq])
  rw [mul_neg, ← sub_eq_add_neg] at h2; exact ⟨hEv1 ▸ h1, hEv2 ▸ h2⟩

/-! ### Main Supercongruences for Central Delannoy Sums -/

private lemma sum_eps_odd_pow_mul_delannoy_scaled_eq
    (ε : ℤ) (hε : ε ^ 2 = 1) (v : ℕ) (y : ℚ[X]) (P : ℤ[X]) (M : ℤ)
    (hAdj : (delannoyShiftOp ℚ (ε : ℚ) 1).adjoint y = (2 * Polynomial.X + 1) ^ (2 * v + 1))
    (hMap : P.map (Int.castRingHom ℚ) = Polynomial.C (M : ℚ) * y)
    {a : ℕ} (ha : 2 ≤ a) :
    M * ∑ k ∈ Finset.range (2 ^ a),
        ε ^ k * (2 * (k : ℤ) + 1) ^ (2 * v + 1) * (Nat.centralDelannoyNumber k : ℤ) =
      (2 ^ a : ℤ) *
        (ε * P.eval ((2 ^ a : ℤ) - 1) * (Nat.centralDelannoyNumber (2 ^ a - 1) : ℤ) -
          P.eval ((2 ^ a : ℤ) - 2) * (Nat.centralDelannoyNumber (2 ^ a) : ℤ)) := by
  have hPos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
  have hεQ : (ε : ℚ) ^ 2 = 1 := by exact_mod_cast hε
  have hQ := sum_delannoyAdjoint_mul (ε : ℚ) 1 hεQ y hPos
  simp only [hAdj, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one,
    centralDelannoyPoly_eval_one] at hQ
  have h2aEq : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', show a - 1 + 1 = a by omega]
  have hPow2a : (ε : ℚ) ^ (2 ^ a) = 1 := by rw [h2aEq, pow_mul, hεQ, one_pow]
  have hPowSub : (ε : ℚ) ^ (2 ^ a - 1) = ε := by
    have hPos1 : 1 ≤ 2 ^ (a - 1) := Nat.one_le_pow (a - 1) 2 (by decide)
    rw [show 2 ^ a - 1 = 2 * (2 ^ (a - 1) - 1) + 1 by rw [h2aEq]; omega,
      pow_succ, pow_mul, hεQ, one_pow, one_mul]
  rw [hPow2a, hPowSub, one_mul] at hQ
  have hMQ := congrArg ((M : ℚ) * ·) hQ
  set x1 : ℤ := ((2 ^ a : ℕ) : ℤ) - 1; set x2 : ℤ := ((2 ^ a : ℕ) : ℤ) - 2
  have hSub1 : (((2 ^ a - 1 : ℕ) : ℚ)) = (x1 : ℚ) := by rw [Nat.cast_sub hPos]; push_cast [x1]; rfl
  have hL :
      (M : ℚ) * ∑ k ∈ Finset.range (2 ^ a),
        (2 * (k : ℚ) + 1) ^ (2 * v + 1) * ((ε : ℚ) ^ k * (Nat.centralDelannoyNumber k : ℚ)) =
      ((M * ∑ k ∈ Finset.range (2 ^ a),
        ε ^ k * (2 * (k : ℤ) + 1) ^ (2 * v + 1) * (Nat.centralDelannoyNumber k : ℤ) : ℤ) : ℚ) := by
    push_cast; refine congrArg ((M : ℚ) * ·) (Finset.sum_congr rfl fun k _hk ↦ ?_); ring
  have hEv : ∀ x : ℤ, (M : ℚ) * y.eval (x : ℚ) = ((P.eval x : ℤ) : ℚ) := fun x ↦ by
    rw [intPoly_eval_cast_rat, hMap, Polynomial.eval_mul, Polynomial.eval_C]
  have hR :
      (M : ℚ) * (((2 ^ a : ℕ) : ℚ) *
        (y.eval (x1 : ℚ) * ((ε : ℚ) * (Nat.centralDelannoyNumber (2 ^ a - 1) : ℚ)) -
          y.eval (x2 : ℚ) * (Nat.centralDelannoyNumber (2 ^ a) : ℚ))) =
      (((2 ^ a : ℤ) * (ε * P.eval x1 * (Nat.centralDelannoyNumber (2 ^ a - 1) : ℤ) -
          P.eval x2 * (Nat.centralDelannoyNumber (2 ^ a) : ℤ)) : ℤ) : ℚ) := by
    push_cast; rw [← hEv x1, ← hEv x2]; ring
  rw [hSub1] at hMQ; rw [hL, hR] at hMQ; exact Int.cast_injective hMQ

private lemma four_mul_two_pow_sq_eq (a : ℕ) : 4 * (2 ^ a : ℤ) ^ 2 = ((4 ^ (a + 1) : ℕ) : ℤ) := by
  push_cast; rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; ring_nf

private lemma delannoy_two_pow_pair_modEq {a : ℕ} (ha : 2 ≤ a) :
    (Nat.centralDelannoyNumber (2 ^ a) : ℤ) ≡ 1 [ZMOD 4 * (2 ^ a : ℤ) ^ 2] ∧
    (Nat.centralDelannoyNumber (2 ^ a - 1) : ℤ) ≡ -1 [ZMOD 4 * (2 ^ a : ℤ) ^ 2] := by
  rw [four_mul_two_pow_sq_eq]
  exact ⟨by exact_mod_cast centralDelannoyNumber_two_pow_modEq ha,
    centralDelannoyNumber_two_pow_sub_one_modEq ha⟩

private lemma modEq_cube_of_inner_modEq {S R0 inner : ℤ} {a : ℕ} (M q : ℤ)
    (hM : M ≠ 0) (hMq : M * q = 4) (hMul : M * S = (2 ^ a : ℤ) * inner)
    (hMod : inner ≡ M * R0 [ZMOD 4 * (2 ^ a : ℤ) ^ 2]) :
    S ≡ R0 * (2 ^ a : ℤ) [ZMOD (2 ^ a : ℤ) ^ 3] := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hMod
  rw [Int.modEq_iff_dvd]; refine ⟨q * t, ?_⟩
  apply mul_left_cancel₀ hM
  calc M * (R0 * (2 ^ a : ℤ) - S) = (2 ^ a : ℤ) * (M * R0) - M * S := by ring
    _ = (2 ^ a : ℤ) * (M * R0 - inner) := by rw [hMul]; ring
    _ = (2 ^ a : ℤ) * (4 * (2 ^ a : ℤ) ^ 2 * t) := by rw [ht]
    _ = M * ((2 ^ a : ℤ) ^ 3 * (q * t)) := by rw [← hMq]; ring

private lemma sum_eps_odd_pow_mul_delannoy_two_pow_modEq
    (ε : ℤ) (hε : ε ^ 2 = 1) (M q : ℤ) (hM : M ≠ 0) (hMq : M * q = 4)
    (v : ℕ) (y : ℚ[X]) (P : ℕ → ℤ[X]) (c0 : ℤ) (f : ℕ → ℕ → ℤ) (R0 : ℤ)
    (hP : ∀ m : ℕ, P m =
      Polynomial.C c0 * (2 * Polynomial.X + 3) ^ (2 * m) +
        ∑ j ∈ Finset.Icc 1 m, Polynomial.C (f m j) * P (m - j))
    (hAdj : (delannoyShiftOp ℚ (ε : ℚ) 1).adjoint y = (2 * Polynomial.X + 1) ^ (2 * v + 1))
    (hMap : (P v).map (Int.castRingHom ℚ) = Polynomial.C (M : ℚ) * y)
    {a : ℕ} (ha : 2 ≤ a)
    (hSimp :
      ε * (((P v).comp (Polynomial.X - 1)).coeff 0 +
          ((P v).comp (Polynomial.X - 1)).coeff 1 * (2 ^ a : ℤ)) * (-1) -
        (((P v).comp (Polynomial.X - 1)).coeff 0 -
          ((P v).comp (Polynomial.X - 1)).coeff 1 * (2 ^ a : ℤ)) * 1 =
      M * R0) :
    ∑ k ∈ Finset.range (2 ^ a),
        ε ^ k * (2 * (k : ℤ) + 1) ^ (2 * v + 1) * (Nat.centralDelannoyNumber k : ℤ) ≡
      R0 * (2 ^ a : ℤ) [ZMOD (2 ^ a : ℤ) ^ 3] := by
  have hEv := intPoly_eval_sub_one_and_two_modEq
    (even_power_family_eval_sub_two c0 f hP v)
    (even_power_family_four_dvd_coeff_comp c0 f hP v) (2 ^ a : ℤ)
  obtain ⟨hDn, hDnSub⟩ := delannoy_two_pow_pair_modEq ha
  have hInner :
      ε * (P v).eval ((2 ^ a : ℤ) - 1) * (Nat.centralDelannoyNumber (2 ^ a - 1) : ℤ) -
        (P v).eval ((2 ^ a : ℤ) - 2) * (Nat.centralDelannoyNumber (2 ^ a) : ℤ) ≡
      M * R0 [ZMOD 4 * (2 ^ a : ℤ) ^ 2] :=
    (((hEv.1.mul_left ε).mul hDnSub).sub (hEv.2.mul hDn)).trans (by rw [hSimp])
  have hMS := sum_eps_odd_pow_mul_delannoy_scaled_eq ε hε v y (P v) M hAdj hMap ha
  exact modEq_cube_of_inner_modEq M q hM hMq hMS hInner

private lemma one_add_eps_mul_three_pow_modEq_eight (ε : ℤ) (v : ℕ) :
    1 + ε * (2 * (1 : ℤ) + 1) ^ (2 * v + 1) * 3 ≡ 1 + ε [ZMOD (2 : ℤ) ^ 3] := by
  have hPow : 1 + ε * (2 * (1 : ℤ) + 1) ^ (2 * v + 1) * 3 = 1 + ε * 9 ^ (v + 1) := by
    rw [show (2 * (1 : ℤ) + 1 : ℤ) = 3 by ring, mul_assoc ε,
      show (3 : ℤ) ^ (2 * v + 1) * 3 = 3 ^ (2 * (v + 1)) by
        rw [← pow_succ, show 2 * v + 1 + 1 = 2 * (v + 1) by omega],
      pow_mul]
    norm_num
  have h9 : (9 : ℤ) ≡ 1 [ZMOD (2 : ℤ) ^ 3] := by decide
  rw [hPow]
  simpa using (Int.ModEq.refl 1).add ((Int.ModEq.refl ε).mul (h9.pow (v + 1)))

/-- Supercongruence for non-alternating central Delannoy sums:
for every $v \in \mathbb{N}$ and $a \ge 1$, $\rho_v$ is odd and
$$\sum_{k=0}^{2^a - 1} (2k + 1)^{2v + 1} D_k \equiv \rho_v \cdot 2^a \pmod{(2^a)^3}.$$ -/
theorem sum_odd_pow_mul_delannoy_modEq (v : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    Odd (rhoCoeff v) ∧
      ∑ k ∈ Finset.range (2 ^ a),
          (2 * (k : ℤ) + 1) ^ (2 * v + 1) * (Nat.centralDelannoyNumber k : ℤ) ≡
        rhoCoeff v * (2 ^ a : ℤ) [ZMOD (2 ^ a : ℤ) ^ 3] := by
  refine ⟨odd_rhoCoeff v, ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha2
  · rw [show 2 ^ 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, mul_zero, zero_add, one_pow, Nat.centralDelannoyNumber_zero,
      Nat.cast_one, mul_one, Nat.centralDelannoyNumber_one, Nat.cast_ofNat]
    have hLHS := one_add_eps_mul_three_pow_modEq_eight 1 v
    simp only [one_mul] at hLHS
    have hRHS : rhoCoeff v * 2 ≡ 1 + 1 [ZMOD (2 : ℤ) ^ 3] := by
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (rhoCoeff_modEq_four v)
      rw [Int.modEq_iff_dvd]; exact ⟨q, by linear_combination 2 * hq⟩
    exact hLHS.trans hRHS.symm
  · have hCoeff0 : ((twoMulYInt v).comp (Polynomial.X - 1)).coeff 0 = -rhoCoeff v := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_one, zero_sub, rhoCoeff_eq_neg_twoMulYInt_eval, neg_neg]
    simpa using sum_eps_odd_pow_mul_delannoy_two_pow_modEq 1 (by decide) 2 2 (by decide) (by decide)
      v (yPoly v) twoMulYInt (-1) _ (rhoCoeff v) twoMulYInt_eq_rec
      (by simpa using delannoyAdjoint_yPoly_eq v) (by rw [twoMulYInt_map_rat]; rfl) ha2
      (by rw [hCoeff0]; ring)

/-- Supercongruence for alternating central Delannoy sums:
for every $v \in \mathbb{N}$ and $a \ge 1$, $\tilde{\rho}_v$ is even and
$$\sum_{k=0}^{2^a - 1} (-1)^k (2k + 1)^{2v + 1} D_k \equiv \tilde{\rho}_v \cdot (2^a)^2
  \pmod{(2^a)^3}.$$ -/
theorem sum_neg_one_pow_odd_pow_mul_delannoy_modEq (v : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    Even (rhoTildeCoeff v) ∧
      ∑ k ∈ Finset.range (2 ^ a),
          (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) ^ (2 * v + 1) * (Nat.centralDelannoyNumber k : ℤ) ≡
        rhoTildeCoeff v * (2 ^ a : ℤ) ^ 2 [ZMOD (2 ^ a : ℤ) ^ 3] := by
  refine ⟨even_rhoTildeCoeff v, ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha2
  · rw [show 2 ^ 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, Nat.cast_zero, mul_zero, zero_add, one_pow, one_mul,
      Nat.centralDelannoyNumber_zero, Nat.cast_one, pow_one, Nat.centralDelannoyNumber_one,
      Nat.cast_ofNat]
    have hLHS := one_add_eps_mul_three_pow_modEq_eight (-1) v
    have hRHS : rhoTildeCoeff v * (2 : ℤ) ^ 2 ≡ 1 + (-1 : ℤ) [ZMOD (2 : ℤ) ^ 3] := by
      obtain ⟨q, hq⟩ := even_iff_two_dvd.mp (even_rhoTildeCoeff v)
      rw [Int.modEq_iff_dvd]; exact ⟨-q, by rw [hq]; ring⟩
    exact hLHS.trans hRHS.symm
  · have hRes := sum_eps_odd_pow_mul_delannoy_two_pow_modEq (-1) (by decide) 4 1 (by decide)
      (by decide) v (yTildePoly v) fourMulYTildeInt 1 _ (rhoTildeCoeff v * (2 ^ a : ℤ))
      fourMulYTildeInt_eq_rec (by simpa using delannoyAdjoint_yTildePoly_eq v)
      (by rw [fourMulYTildeInt_map_rat]; rfl) ha2 ?_
    · rwa [mul_assoc, ← sq] at hRes
    · rw [coeff_one_comp_fourMulYTildeInt v]; ring

/-! ### Explicit Small-`v` Evaluations and the Guo–Zeng Conjecture -/

/-- Explicit value `rhoCoeff 0 = 1`. -/
@[simp]
theorem rhoCoeff_zero : rhoCoeff 0 = 1 := by simp [rhoCoeff_def]

/-- Explicit value `rhoCoeff 1 = 5`. -/
@[simp]
theorem rhoCoeff_one : rhoCoeff 1 = 5 := by
  rw [rhoCoeff_def, Finset.Icc_self, Finset.sum_singleton, twoMulYInt_zero,
    show eCoeff 2 1 = 4 by rw [eCoeff_def]; decide]
  simp

/-- Explicit value `rhoCoeff 2 = 105`. -/
@[simp]
theorem rhoCoeff_two : rhoCoeff 2 = 105 := by
  have h1 : (twoMulYInt 1).eval (-1) = -5 := by
    linarith [rhoCoeff_eq_neg_twoMulYInt_eval 1, rhoCoeff_one]
  rw [rhoCoeff_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
    show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl, h1, twoMulYInt_zero,
    show eCoeff 4 1 = 16 by rw [eCoeff_def]; decide,
    show eCoeff 4 2 = 24 by rw [eCoeff_def]; decide]
  simp

/-- Explicit value `rhoTildeCoeff 0 = 0`. -/
@[simp]
theorem rhoTildeCoeff_zero : rhoTildeCoeff 0 = 0 := by simp [rhoTildeCoeff_def]

/-- Explicit value `rhoTildeCoeff 1 = 2`. -/
@[simp]
theorem rhoTildeCoeff_one : rhoTildeCoeff 1 = 2 := by
  rw [rhoTildeCoeff_def, Finset.Icc_self, Finset.sum_singleton, yTildeDerivInt_zero]; simp

/-- Explicit value `rhoTildeCoeff 2 = -12`. -/
@[simp]
theorem rhoTildeCoeff_two : rhoTildeCoeff 2 = -12 := by
  have h1 : (yTildeDerivInt 1).eval (-1) = 1 := by
    linarith [rhoTildeCoeff_eq_two_mul_deriv 1, rhoTildeCoeff_one]
  rw [rhoTildeCoeff_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
    show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl, h1, yTildeDerivInt_zero,
    show eCoeff 4 1 = 16 by rw [eCoeff_def]; decide,
    show eCoeff 4 2 = 24 by rw [eCoeff_def]; decide]
  simp

/-- Confirmation of the Guo–Zeng conjecture: for all $a \ge 1$,
$$\sum_{k=0}^{2^a - 1} (-1)^k (2k + 1)^3 D_k \equiv 2 \cdot (2^a)^2 \pmod{(2^a)^3}.$$ -/
theorem guo_zeng_conjecture {a : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ Finset.range (2 ^ a),
        (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) ^ 3 * (Nat.centralDelannoyNumber k : ℤ) ≡
      2 * (2 ^ a : ℤ) ^ 2 [ZMOD (2 ^ a : ℤ) ^ 3] := by
  have h := (sum_neg_one_pow_odd_pow_mul_delannoy_modEq 1 ha).2; rwa [rhoTildeCoeff_one] at h

/-- Explicit $v = 0$ supercongruence:
$\sum_{k=0}^{2^a - 1} (2k + 1) D_k \equiv 2^a \pmod{(2^a)^3}$ for all $a \ge 1$. -/
theorem sum_odd_mul_delannoy_modEq {a : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ Finset.range (2 ^ a), (2 * (k : ℤ) + 1) * (Nat.centralDelannoyNumber k : ℤ) ≡
      (2 ^ a : ℤ) [ZMOD (2 ^ a : ℤ) ^ 3] := by
  simpa [rhoCoeff_zero] using (sum_odd_pow_mul_delannoy_modEq 0 ha).2

/-- Explicit $v = 1$ supercongruence:
$\sum_{k=0}^{2^a - 1} (2k + 1)^3 D_k \equiv 5 \cdot 2^a \pmod{(2^a)^3}$ for all $a \ge 1$. -/
theorem sum_odd_cube_mul_delannoy_modEq {a : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ Finset.range (2 ^ a), (2 * (k : ℤ) + 1) ^ 3 * (Nat.centralDelannoyNumber k : ℤ) ≡
      5 * (2 ^ a : ℤ) [ZMOD (2 ^ a : ℤ) ^ 3] := by
  have h := (sum_odd_pow_mul_delannoy_modEq 1 ha).2; rwa [rhoCoeff_one] at h

/-- Explicit $v = 2$ supercongruence:
$\sum_{k=0}^{2^a - 1} (2k + 1)^5 D_k \equiv 105 \cdot 2^a \pmod{(2^a)^3}$ for all $a \ge 1$. -/
theorem sum_odd_fifth_mul_delannoy_modEq {a : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ Finset.range (2 ^ a), (2 * (k : ℤ) + 1) ^ 5 * (Nat.centralDelannoyNumber k : ℤ) ≡
      105 * (2 ^ a : ℤ) [ZMOD (2 ^ a : ℤ) ^ 3] := by
  have h := (sum_odd_pow_mul_delannoy_modEq 2 ha).2; rwa [rhoCoeff_two] at h

/-- Explicit $v = 0$ alternating supercongruence:
$\sum_{k=0}^{2^a - 1} (-1)^k (2k + 1) D_k \equiv 0 \pmod{(2^a)^3}$ for all $a \ge 1$. -/
theorem sum_neg_one_pow_odd_mul_delannoy_modEq {a : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ Finset.range (2 ^ a),
        (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) * (Nat.centralDelannoyNumber k : ℤ) ≡
      0 [ZMOD (2 ^ a : ℤ) ^ 3] := by
  simpa [rhoTildeCoeff_zero] using (sum_neg_one_pow_odd_pow_mul_delannoy_modEq 0 ha).2

/-- Explicit $v = 2$ alternating supercongruence:
$\sum_{k=0}^{2^a - 1} (-1)^k (2k + 1)^5 D_k \equiv -12 \cdot (2^a)^2 \pmod{(2^a)^3}$
for all $a \ge 1$. -/
theorem sum_neg_one_pow_odd_fifth_mul_delannoy_modEq {a : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ Finset.range (2 ^ a),
        (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) ^ 5 * (Nat.centralDelannoyNumber k : ℤ) ≡
      -12 * (2 ^ a : ℤ) ^ 2 [ZMOD (2 ^ a : ℤ) ^ 3] := by
  have h := (sum_neg_one_pow_odd_pow_mul_delannoy_modEq 2 ha).2; rwa [rhoTildeCoeff_two] at h

end Papers.arxiv_2505_05728

end
