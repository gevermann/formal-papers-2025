module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wang, Yingrui Zhang, "Hankel
   determinants for convolution powers of Motzkin numbers", arXiv:2502.21050,
   https://arxiv.org/abs/2502.21050. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.IntervalCases
public import Papers.arxiv_2502_21050.Theorem1
public import Papers.arxiv_2502_21050.Theorem2
public import Papers.arxiv_2502_21050.Theorem4
public import Papers.arxiv_2502_21050.Theorem5
public import Papers.arxiv_2502_21050.Theorem6

/-!
# Conjectures 3, 7, 8 and Refutation of Theorem 9

This module formalizes Conjectures 7 and 8, extends the analysis of Conjecture 3 to $r = 9$, and
provides a complete formal refutation of **Theorem 9** (`main.tex:193, 334-336`) of Ying Wang and
Yingrui Zhang, *"Hankel determinants for convolution powers of Motzkin numbers"*
(`arXiv:2502.21050v1`), strictly under standard Lean axioms.

All three conjectures and Theorem 9 are scoped to $r \ge 3$, matching `main.tex:193`
(*"When computing the $H_n(F(x, r))$ for $r \ge 3$, they exhibit distinct patterns."*).

## Summary of results

1. **Conjecture 3 at $r = 9$ (`main.tex:193, 215-222`)**:
   Using the Chebyshev–Motzkin identity $F(x, 9) Q_9(x) = 1 + x^{18} F(x, 9)^2$ and an exact
   integer triangular elimination $E_9 H_9(F(x, 9)) = U_9$, we prove
   $H_9(F(x, 9)) = +256$ (`hankelDet_motzkinPowSeries_nine_nine`), whereas Conjecture 3 predicts
   $H_9(F(x, 9)) = (-1)^1 (1 + 1)^8 = -256$. This refutes both `Conjecture3SignCorrected 9` and
   `Conjecture3ConstantAlpha 9`.
2. **Conjecture 7 (`main.tex:193, 317-326`)**:
   We formalize both the literal constant-$(\alpha, \beta, \gamma)$ reading (`Conjecture7Literal`)
   and the sign-relaxed $n$-dependent reading (`Conjecture7SignRelaxed`) for $r \ge 3$ with
   $r \equiv 1, 2 \pmod 3$. Both fail at every tested $r \in \{4, 5, 7\}$: Equation 1 fails at
   $r = 4, 7$ because $H_0(F(x, r)) = 1 \neq -1 = H_r(F(x, r))$, and Equation 3 fails at
   $r = 4, 5, 7$ because $H_{3rn+2r-1}(F(x, r)) + H_{3rn+2r+2}(F(x, r)) = 0 \neq
   \pm ((2r)(n+1))^{r-2}$. We also prove the sharp repaired identities for $r = 4, 5, 7$.
3. **Conjecture 8 (`main.tex:193, 328-331`)**:
   We formalize the unique minimal signed quasi-polynomial period (`HasSignedQuasiPolyPeriod`,
   `IsMinimalHankelShiftPeriod`, `isMinimalHankelShiftPeriod_unique`, `Conjecture8`) and prove
   it for all $3 \le r \le 7$ (`conjecture8_le_seven`), yielding minimal periods $3, 12, 15, 6, 21$
   (plus `isMinimalHankelShiftPeriod_one` with period $1$ and `isMinimalHankelShiftPeriod_two`
   with period $6$).
4. **Refutation of Theorem 9 (`main.tex:193, 334-336`)**:
   Theorem 9 asserts *"The above Conjectures hold for $r \le 27$"* (under the standing scope
   $3 \le r \le 27$). Under both literal and sign-relaxed readings, Theorem 9 is irreparably false
   (`not_theorem9Literal`, `not_theorem9SignRelaxed`), independently refuted by Conjecture 3 at
   $r = 9 \in [3, 27]$ (`not_theorem9_conj3_only`) and by Conjecture 7 at
   $r \in \{4, 5, 7\} \subseteq [3, 27]$ (`not_theorem9_conj7_only`), with public non-vacuity
   witness `theorem9_hypotheses_nonvacuous`.
-/

public section

namespace Papers.arxiv_2502_21050

open Matrix PowerSeries
open scoped BigOperators

/-! ### 1. Exact Evaluation $H_9(F(x, 9)) = 256$ and Refutation of Conjecture 3 at $r = 9$ -/

/-- Explicit degree-$9$ Chebyshev–Motzkin polynomial $Q_9(x)$ (`motzkinHullPoly ℤ 9`). -/
private theorem motzkinHullPoly_nine :
    motzkinHullPoly ℤ 9 =
      1 - 9 * X + 27 * X ^ 2 - 21 * X ^ 3 - 36 * X ^ 4 + 54 * X ^ 5 + 9 * X ^ 6 - 27 * X ^ 7 +
        2 * X ^ 9 := by
  have h2 : motzkinHullPoly ℤ 2 = 1 - 2 * X - X ^ 2 := by
    rw [motzkinHullPoly_add_two, motzkinHullPoly_one, motzkinHullPoly_zero]; ring
  have h3 : motzkinHullPoly ℤ 3 = 1 - 3 * X + 2 * X ^ 3 := by
    rw [motzkinHullPoly_add_two, h2, motzkinHullPoly_one]; ring
  have h4 : motzkinHullPoly ℤ 4 = 1 - 4 * X + 2 * X ^ 2 + 4 * X ^ 3 - X ^ 4 := by
    rw [motzkinHullPoly_add_two, h3, h2]; ring
  have h5 : motzkinHullPoly ℤ 5 = 1 - 5 * X + 5 * X ^ 2 + 5 * X ^ 3 - 5 * X ^ 4 - X ^ 5 := by
    rw [motzkinHullPoly_add_two, h4, h3]; ring
  have h6 : motzkinHullPoly ℤ 6 =
      1 - 6 * X + 9 * X ^ 2 + 4 * X ^ 3 - 12 * X ^ 4 + 2 * X ^ 6 := by
    rw [motzkinHullPoly_add_two, h5, h4]; ring
  have h7 : motzkinHullPoly ℤ 7 =
      1 - 7 * X + 14 * X ^ 2 - 21 * X ^ 4 + 7 * X ^ 5 + 7 * X ^ 6 - X ^ 7 := by
    rw [motzkinHullPoly_add_two, h6, h5]; ring
  have h8 : motzkinHullPoly ℤ 8 =
      1 - 8 * X + 20 * X ^ 2 - 8 * X ^ 3 - 30 * X ^ 4 + 24 * X ^ 5 + 12 * X ^ 6 - 8 * X ^ 7 -
        X ^ 8 := by
    rw [motzkinHullPoly_add_two, h7, h6]; ring
  rw [motzkinHullPoly_add_two, h8, h7]
  ring

private def q9Coeff : ℕ → ℤ
  | 0 => 1
  | 1 => -9
  | 2 => 27
  | 3 => -21
  | 4 => -36
  | 5 => 54
  | 6 => 9
  | 7 => -27
  | 8 => 0
  | 9 => 2
  | _ => 0

private lemma coeff_ofNat_mul_X_pow (k c m : ℕ) [c.AtLeastTwo] :
    PowerSeries.coeff k ((OfNat.ofNat c : ℤ⟦X⟧) * (X : ℤ⟦X⟧) ^ m) =
      if k = m then (c : ℤ) else 0 := by
  have hc : (OfNat.ofNat c : ℤ⟦X⟧) = PowerSeries.C (c : ℤ) := by
    rw [map_natCast]
    exact (Nat.cast_ofNat (R := ℤ⟦X⟧) (n := c)).symm
  rw [hc, PowerSeries.coeff_C_mul_X_pow]

private lemma coeff_motzkinHullPoly_nine (k : ℕ) :
    PowerSeries.coeff k (motzkinHullPoly ℤ 9) = q9Coeff k := by
  rw [motzkinHullPoly_nine]
  simp only [map_add, map_sub, PowerSeries.coeff_one]
  rw [show (9 : ℤ⟦X⟧) * X = (9 : ℤ⟦X⟧) * X ^ 1 by rw [pow_one]]
  rw [coeff_ofNat_mul_X_pow k 9 1, coeff_ofNat_mul_X_pow k 27 2,
    coeff_ofNat_mul_X_pow k 21 3, coeff_ofNat_mul_X_pow k 36 4,
    coeff_ofNat_mul_X_pow k 54 5, coeff_ofNat_mul_X_pow k 9 6,
    coeff_ofNat_mul_X_pow k 27 7, coeff_ofNat_mul_X_pow k 2 9]
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | k + 10 => simp [q9Coeff]

private def c9Table : Fin 17 → ℤ :=
  ![1, 9, 54, 264, 1143, 4563, 17199, 62127, 217242, 740554, 2473704, 8127972, 26347110,
    84448350, 268127145, 844521291, 2641866894]

private lemma c9Table_rec :
    ∀ k : Fin 17,
      c9Table k =
        (if k.1 = 0 then 1 else 0) -
          ∑ i : Fin k.1, c9Table ⟨i.1, by omega⟩ * q9Coeff (k.1 - i.1) := by
  decide

private lemma coeff_motzkinPowSeries_nine_lt_17 :
    ∀ k : ℕ, (hk : k < 17) →
      PowerSeries.coeff k (motzkinPowSeries ℤ 9) = c9Table ⟨k, hk⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have hmul := congrArg (PowerSeries.coeff k) (motzkinPowSeries_mul_motzkinHullPoly ℤ 9)
    have hX18 : PowerSeries.coeff k
        (PowerSeries.X ^ 18 * (motzkinPowSeries ℤ 9) ^ 2) = 0 := by
      have hnot : ¬ 18 ≤ k := by omega
      simp [PowerSeries.coeff_X_pow_mul', hnot]
    rw [map_add, PowerSeries.coeff_one, hX18, add_zero, PowerSeries.coeff_mul] at hmul
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (motzkinPowSeries ℤ 9) *
        PowerSeries.coeff j (motzkinHullPoly ℤ 9))] at hmul
    rw [Finset.sum_range_succ, Nat.sub_self, coeff_motzkinHullPoly_nine 0] at hmul
    have hq0 : q9Coeff 0 = 1 := rfl
    rw [hq0, mul_one] at hmul
    have hsum :
        ∑ i ∈ Finset.range k,
            PowerSeries.coeff i (motzkinPowSeries ℤ 9) *
              PowerSeries.coeff (k - i) (motzkinHullPoly ℤ 9) =
          ∑ i : Fin k, c9Table ⟨i.1, by omega⟩ * q9Coeff (k - i.1) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦
        PowerSeries.coeff i (motzkinPowSeries ℤ 9) *
          PowerSeries.coeff (k - i) (motzkinHullPoly ℤ 9))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ih i.1 i.2 (by omega), coeff_motzkinHullPoly_nine]
    rw [hsum] at hmul
    have hrec := c9Table_rec ⟨k, hk⟩
    dsimp only at hrec
    omega

private def h9Mat : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i j ↦ c9Table ⟨i.1 + j.1, by omega⟩

private def e9Mat : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of ![
    ![1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-9, 1, 0, 0, 0, 0, 0, 0, 0],
    ![180, -74, 9, 0, 0, 0, 0, 0, 0],
    ![-3621, 3807, -1335, 157, 0, 0, 0, 0, 0],
    ![-27621, 15642, 2295, -2868, 455, 0, 0, 0, 0],
    ![1007397, -700659, -624861, 766455, -262193, 29889, 0, 0, 0],
    ![-120722451, 120276090, 48995859, -113793052, 58901175, -13036572, 1081206, 0, 0],
    ![-1383396399, 465800687, 3186464148, -2135100816, -1309873131, 1673180577, -559613817,
      62389119, 0],
    ![322047, -418022, -637389, 1209924, -172917, -682452, 504594, -139728, 13959]
  ]

private lemma e9Mat_lower : e9Mat.IsLowerTriangular := by
  intro i j hij
  have hlt : i.1 < j.1 := hij
  fin_cases i <;> fin_cases j <;> first | (simp only at hlt; omega) | decide

private lemma e9Mat_mul_h9Mat_upper : (e9Mat * h9Mat).IsUpperTriangular := by
  intro i j hij
  have hlt : j.1 < i.1 := hij
  exact (show ∀ a b : Fin 9, b.1 < a.1 → (e9Mat * h9Mat) a b = 0 by decide) i j hlt

private lemma det_e9Mat : e9Mat.det = 18094081863079019533159233810 := by
  rw [Matrix.det_of_isLowerTriangular e9Mat e9Mat_lower]
  decide

private lemma det_e9Mat_mul_h9Mat :
    (e9Mat * h9Mat).det = 4632084956948229000488763855360 := by
  rw [Matrix.det_of_isUpperTriangular e9Mat_mul_h9Mat_upper]
  decide

/-- Exact integer evaluation $H_9(F(x, 9)) = 256$. -/
theorem hankelDet_motzkinPowSeries_nine_nine :
    hankelDet 9 (motzkinPowSeries ℤ 9) = 256 := by
  have hmat : seriesHankelMatrix 9 (motzkinPowSeries ℤ 9) = h9Mat := by
    ext i j
    simp only [seriesHankelMatrix_apply, h9Mat, Matrix.of_apply]
    exact coeff_motzkinPowSeries_nine_lt_17 (i.1 + j.1) (by omega)
  rw [hankelDet_def, hmat]
  have hmul := Matrix.det_mul e9Mat h9Mat
  rw [det_e9Mat, det_e9Mat_mul_h9Mat] at hmul
  omega

/-- Exact rational evaluation $H_9(F(x, 9)) = 256$. -/
theorem hankelDet_motzkinPowSeries_nine_nine_rat :
    hankelDet 9 (motzkinPowSeries ℚ 9) = 256 := by
  have hmap := map_hankelDet_motzkinPowSeries (Int.castRingHom ℚ) 9 9
  rw [hankelDet_motzkinPowSeries_nine_nine] at hmap
  simpa using hmap.symm

/-- **Refutation of Conjecture 3 at $r = 9$** (`main.tex:193, 215-222`): even under the
sign-relaxed formulation `Conjecture3SignCorrected`, the first equation predicts
$H_9(F(x, 9)) = (-1)^1 (1 + 1)^8 = -256$, whereas $H_9(F(x, 9)) = +256$. -/
theorem not_conjecture3SignCorrected_nine : ¬ Conjecture3SignCorrected 9 := by
  intro h
  rw [conjecture3SignCorrected_def] at h
  have h1 := (h (by decide) (by decide)).1 1
  have hval := h1.1
  rw [mul_one, hankelDet_motzkinPowSeries_nine_nine_rat] at hval
  norm_num at hval

/-- Refutation of the literal constant-$\alpha$ Conjecture 3 at $r = 9$. -/
theorem not_conjecture3ConstantAlpha_nine : ¬ Conjecture3ConstantAlpha 9 := by
  intro h
  rw [conjecture3ConstantAlpha_def] at h
  obtain ⟨_, _, hfirst, _⟩ := h (by decide) (by decide)
  have hval := (hfirst 1).1
  rw [mul_one, hankelDet_motzkinPowSeries_nine_nine_rat] at hval
  norm_num at hval

/-! ### 2. Conjecture 7 (`main.tex:193, 317-326`): Formalization, Refutations, and Repairs -/

/-- Literal constant-$(\alpha, \beta, \gamma)$ formulation of **Conjecture 7**
(`main.tex:193, 317-326`) for $r \ge 3$ with $r \equiv 1 \text{ or } 2 \pmod 3$. We require
$n \ge 1$ in the fourth identity so that $3rn - 1 \ge 0$ avoids natural-number truncation at
$n = 0$. -/
def Conjecture7Literal (r : ℕ) : Prop :=
  3 ≤ r → (r % 3 = 1 ∨ r % 3 = 2) →
    ∃ α β γ : ℚ, |α| = 1 ∧ |β| = 1 ∧ |γ| = 1 ∧
      (∀ n : ℕ,
        let F := motzkinPowSeries ℚ r
        hankelDet (3 * r * n) F = α ∧
        hankelDet (3 * r * n + 1) F = α ∧
        hankelDet (3 * r * n + r) F = α ∧
        hankelDet (3 * r * n + r + 1) F = α) ∧
      (∀ n : ℕ,
        let F := motzkinPowSeries ℚ r
        hankelDet (3 * r * n + 2 * r) F = 0 ∧
        hankelDet (3 * r * n + 2 * r + 1) F = 0) ∧
      (∀ n : ℕ,
        let F := motzkinPowSeries ℚ r
        hankelDet (3 * r * n + 2 * r - 1) F + hankelDet (3 * r * n + 2 * r + 2) F =
          β * ((2 * (r : ℚ)) * ((n : ℚ) + 1)) ^ (r - 2)) ∧
      (∀ n : ℕ, 1 ≤ n →
        let F := motzkinPowSeries ℚ r
        hankelDet (3 * r * n + 2) F + hankelDet (3 * r * n - 1) F =
          (1 / 2 : ℚ) * γ * (r : ℚ) * ((r : ℚ) - 3))

/-- Definitional expansion of `Conjecture7Literal`. -/
theorem conjecture7Literal_def (r : ℕ) :
    Conjecture7Literal r ↔
      (3 ≤ r → (r % 3 = 1 ∨ r % 3 = 2) →
        ∃ α β γ : ℚ, |α| = 1 ∧ |β| = 1 ∧ |γ| = 1 ∧
          (∀ n : ℕ,
            let F := motzkinPowSeries ℚ r
            hankelDet (3 * r * n) F = α ∧
            hankelDet (3 * r * n + 1) F = α ∧
            hankelDet (3 * r * n + r) F = α ∧
            hankelDet (3 * r * n + r + 1) F = α) ∧
          (∀ n : ℕ,
            let F := motzkinPowSeries ℚ r
            hankelDet (3 * r * n + 2 * r) F = 0 ∧
            hankelDet (3 * r * n + 2 * r + 1) F = 0) ∧
          (∀ n : ℕ,
            let F := motzkinPowSeries ℚ r
            hankelDet (3 * r * n + 2 * r - 1) F + hankelDet (3 * r * n + 2 * r + 2) F =
              β * ((2 * (r : ℚ)) * ((n : ℚ) + 1)) ^ (r - 2)) ∧
          (∀ n : ℕ, 1 ≤ n →
            let F := motzkinPowSeries ℚ r
            hankelDet (3 * r * n + 2) F + hankelDet (3 * r * n - 1) F =
              (1 / 2 : ℚ) * γ * (r : ℚ) * ((r : ℚ) - 3))) := by
  rfl

/-- Sign-relaxed formulation of **Conjecture 7** (`main.tex:193, 317-326`) for $r \ge 3$ with
$r \equiv 1 \text{ or } 2 \pmod 3$, allowing the unit signs
$\alpha_n, \beta_n, \gamma_n \in \{\pm 1\}$ to depend on $n$. Even under this relaxation,
Conjecture 7 fails at every $r \in \{4, 5, 7\}$. -/
def Conjecture7SignRelaxed (r : ℕ) : Prop :=
  3 ≤ r → (r % 3 = 1 ∨ r % 3 = 2) →
    (∀ n : ℕ, ∃ α : ℚ, |α| = 1 ∧
      let F := motzkinPowSeries ℚ r
      hankelDet (3 * r * n) F = α ∧
      hankelDet (3 * r * n + 1) F = α ∧
      hankelDet (3 * r * n + r) F = α ∧
      hankelDet (3 * r * n + r + 1) F = α) ∧
    (∀ n : ℕ,
      let F := motzkinPowSeries ℚ r
      hankelDet (3 * r * n + 2 * r) F = 0 ∧
      hankelDet (3 * r * n + 2 * r + 1) F = 0) ∧
    (∀ n : ℕ, ∃ β : ℚ, |β| = 1 ∧
      let F := motzkinPowSeries ℚ r
      hankelDet (3 * r * n + 2 * r - 1) F + hankelDet (3 * r * n + 2 * r + 2) F =
        β * ((2 * (r : ℚ)) * ((n : ℚ) + 1)) ^ (r - 2)) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ γ : ℚ, |γ| = 1 ∧
      let F := motzkinPowSeries ℚ r
      hankelDet (3 * r * n + 2) F + hankelDet (3 * r * n - 1) F =
        (1 / 2 : ℚ) * γ * (r : ℚ) * ((r : ℚ) - 3))

/-- Definitional expansion of `Conjecture7SignRelaxed`. -/
theorem conjecture7SignRelaxed_def (r : ℕ) :
    Conjecture7SignRelaxed r ↔
      (3 ≤ r → (r % 3 = 1 ∨ r % 3 = 2) →
        (∀ n : ℕ, ∃ α : ℚ, |α| = 1 ∧
          let F := motzkinPowSeries ℚ r
          hankelDet (3 * r * n) F = α ∧
          hankelDet (3 * r * n + 1) F = α ∧
          hankelDet (3 * r * n + r) F = α ∧
          hankelDet (3 * r * n + r + 1) F = α) ∧
        (∀ n : ℕ,
          let F := motzkinPowSeries ℚ r
          hankelDet (3 * r * n + 2 * r) F = 0 ∧
          hankelDet (3 * r * n + 2 * r + 1) F = 0) ∧
        (∀ n : ℕ, ∃ β : ℚ, |β| = 1 ∧
          let F := motzkinPowSeries ℚ r
          hankelDet (3 * r * n + 2 * r - 1) F + hankelDet (3 * r * n + 2 * r + 2) F =
            β * ((2 * (r : ℚ)) * ((n : ℚ) + 1)) ^ (r - 2)) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ γ : ℚ, |γ| = 1 ∧
          let F := motzkinPowSeries ℚ r
          hankelDet (3 * r * n + 2) F + hankelDet (3 * r * n - 1) F =
            (1 / 2 : ℚ) * γ * (r : ℚ) * ((r : ℚ) - 3))) := by
  rfl

/-- The literal Conjecture 7 implies the sign-relaxed Conjecture 7. -/
theorem conjecture7SignRelaxed_of_literal {r : ℕ} (h : Conjecture7Literal r) :
    Conjecture7SignRelaxed r := by
  intro hr3 hr
  obtain ⟨α, β, γ, hα, hβ, hγ, h1, h2, h3, h4⟩ := h hr3 hr
  exact ⟨fun n ↦ ⟨α, hα, h1 n⟩, h2, fun n ↦ ⟨β, hβ, h3 n⟩, fun n hn ↦ ⟨γ, hγ, h4 n hn⟩⟩

/-- **Refutation of Conjecture 7 at $r = 4$**: at $n = 0$, both Equation 1 fails
($H_0(F(x, 4)) = 1 \neq -1 = H_4(F(x, 4))$) and Equation 3 fails
($H_7(F(x, 4)) + H_{10}(F(x, 4)) = 64 + (-64) = 0 \neq \pm 64$). -/
theorem not_conjecture7SignRelaxed_four : ¬ Conjecture7SignRelaxed 4 := by
  intro h
  obtain ⟨α, _, h0, _, h4, _⟩ := (h (by decide) (Or.inl rfl)).1 0
  have ht0 := (theorem4_rat 0).1
  have ht4 := (theorem4_rat 0).2.2.2.2.1
  simp only [Nat.mul_zero, zero_add] at h0 h4 ht0 ht4
  linarith

/-- **Refutation of Conjecture 7 at $r = 5$**: at $n = 0$, Equation 3 fails because
$H_9(F(x, 5)) + H_{12}(F(x, 5)) = -1000 + 1000 = 0 \neq \pm 1000$. -/
theorem not_conjecture7SignRelaxed_five : ¬ Conjecture7SignRelaxed 5 := by
  intro h
  obtain ⟨β, hβ, heq⟩ := (h (by decide) (Or.inr rfl)).2.2.1 0
  have ht9 := (theorem5_rat 0).2.2.2.2.2.2.2.2.2.1
  have ht12 := (theorem5_rat 0).2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [Nat.mul_zero, zero_add, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd,
    Nat.cast_zero] at heq ht9 ht12
  rw [ht9, ht12] at heq
  norm_num at heq
  have hβ0 : β = 0 := by linarith
  rw [hβ0, abs_zero] at hβ
  norm_num at hβ

/-- **Refutation of Conjecture 7 at $r = 7$**: at $n = 0$, both Equation 1 fails
($H_0(F(x, 7)) = 1 \neq -1 = H_7(F(x, 7))$) and Equation 3 fails
($H_{13}(F(x, 7)) + H_{16}(F(x, 7)) = 537824 + (-537824) = 0 \neq \pm 537824$). -/
theorem not_conjecture7SignRelaxed_seven : ¬ Conjecture7SignRelaxed 7 := by
  intro h
  obtain ⟨α, _, h0, _, h7, _⟩ := (h (by decide) (Or.inl rfl)).1 0
  have ht7 := (theorem6_rat 0).2.2.2.2.2.2.2.1
  simp only [Nat.mul_zero, zero_add] at h0 h7 ht7
  rw [hankelDet_zero] at h0
  norm_num at ht7
  linarith

/-- Sharp repaired Conjecture 7 identities for $r = 4$ (from `theorem4_rat`):
* $H_{12n+8} = H_{12n+9} = 0$,
* $H_{12n+7} + H_{12n+10} = 0$ and $|H_{12n+7}| = |H_{12n+10}| = (8(n+1))^2$,
* $H_{12n+2} + H_{12n-1} = -2 = -\frac{1}{2} \cdot 4 (4 - 3)$ for all $n \ge 1$. -/
theorem conjecture7_repaired_four :
    (∀ n : ℕ,
      hankelDet (12 * n + 8) (motzkinPowSeries ℚ 4) = 0 ∧
      hankelDet (12 * n + 9) (motzkinPowSeries ℚ 4) = 0) ∧
    (∀ n : ℕ,
      hankelDet (12 * n + 7) (motzkinPowSeries ℚ 4) +
        hankelDet (12 * n + 10) (motzkinPowSeries ℚ 4) = 0 ∧
      |hankelDet (12 * n + 7) (motzkinPowSeries ℚ 4)| = (8 * ((n : ℚ) + 1)) ^ 2 ∧
      |hankelDet (12 * n + 10) (motzkinPowSeries ℚ 4)| = (8 * ((n : ℚ) + 1)) ^ 2) ∧
    (∀ n : ℕ, 1 ≤ n →
      hankelDet (12 * n + 2) (motzkinPowSeries ℚ 4) +
        hankelDet (12 * n - 1) (motzkinPowSeries ℚ 4) = -2) := by
  refine ⟨fun n ↦ ⟨(theorem4_rat n).2.2.2.2.2.2.2.2.1, (theorem4_rat n).2.2.2.2.2.2.2.2.2.1⟩,
    ?_, ?_⟩
  · intro n
    have h7 := (theorem4_rat n).2.2.2.2.2.2.2.1
    have h10 := (theorem4_rat n).2.2.2.2.2.2.2.2.2.2.1
    have hpos : (0 : ℚ) ≤ 64 * ((n : ℚ) + 1) ^ 2 := by positivity
    refine ⟨by rw [h7, h10]; ring, ?_, ?_⟩
    · rw [h7, abs_of_nonneg hpos]; ring
    · rw [h10, show -64 * ((n : ℚ) + 1) ^ 2 = -(64 * ((n : ℚ) + 1) ^ 2) by ring,
        abs_neg, abs_of_nonneg hpos]; ring
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hidx : 12 * (m + 1) - 1 = 12 * m + 11 := by omega
    rw [hidx, (theorem4_rat (m + 1)).2.2.1, (theorem4_rat m).2.2.2.2.2.2.2.2.2.2.2]
    push_cast
    ring

/-- Sharp repaired Conjecture 7 identities for $r = 5$ (from `theorem5_rat`):
* $H_{15n+10} = H_{15n+11} = 0$,
* $H_{15n+9} + H_{15n+12} = 0$ and $|H_{15n+9}| = |H_{15n+12}| = (10(n+1))^3$,
* $H_{15n+2} + H_{15n-1} = -5 = -\frac{1}{2} \cdot 5 (5 - 3)$ for all $n \ge 1$. -/
theorem conjecture7_repaired_five :
    (∀ n : ℕ,
      hankelDet (15 * n + 10) (motzkinPowSeries ℚ 5) = 0 ∧
      hankelDet (15 * n + 11) (motzkinPowSeries ℚ 5) = 0) ∧
    (∀ n : ℕ,
      hankelDet (15 * n + 9) (motzkinPowSeries ℚ 5) +
        hankelDet (15 * n + 12) (motzkinPowSeries ℚ 5) = 0 ∧
      |hankelDet (15 * n + 9) (motzkinPowSeries ℚ 5)| = (10 * ((n : ℚ) + 1)) ^ 3 ∧
      |hankelDet (15 * n + 12) (motzkinPowSeries ℚ 5)| = (10 * ((n : ℚ) + 1)) ^ 3) ∧
    (∀ n : ℕ, 1 ≤ n →
      hankelDet (15 * n + 2) (motzkinPowSeries ℚ 5) +
        hankelDet (15 * n - 1) (motzkinPowSeries ℚ 5) = -5) := by
  refine ⟨fun n ↦ ⟨(theorem5_rat n).2.2.2.2.2.2.2.2.2.2.1,
    (theorem5_rat n).2.2.2.2.2.2.2.2.2.2.2.1⟩, ?_, ?_⟩
  · intro n
    have h9 := (theorem5_rat n).2.2.2.2.2.2.2.2.2.1
    have h12 := (theorem5_rat n).2.2.2.2.2.2.2.2.2.2.2.2.1
    have hpos : (0 : ℚ) ≤ 1000 * ((n : ℚ) + 1) ^ 3 := by positivity
    refine ⟨by rw [h9, h12]; ring, ?_, ?_⟩
    · rw [h9, show -1000 * ((n : ℚ) + 1) ^ 3 = -(1000 * ((n : ℚ) + 1) ^ 3) by ring,
        abs_neg, abs_of_nonneg hpos]; ring
    · rw [h12, abs_of_nonneg hpos]; ring
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hidx : 15 * (m + 1) - 1 = 15 * m + 14 := by omega
    rw [hidx, (theorem5_rat (m + 1)).2.2.1, (theorem5_rat m).2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    push_cast
    ring

/-- Sharp repaired Conjecture 7 identities for $r = 7$ (from `theorem6_rat`):
* $H_{21n+14} = H_{21n+15} = 0$,
* $H_{21n+13} + H_{21n+16} = 0$ and $|H_{21n+13}| = |H_{21n+16}| = (14(n+1))^5$,
* $H_{21n+2} + H_{21n-1} = (-1)^{n+1} \cdot 14 = (-1)^{n+1} \cdot \frac{1}{2} \cdot 7 (7 - 3)$
  for all $n \ge 1$. -/
theorem conjecture7_repaired_seven :
    (∀ n : ℕ,
      hankelDet (21 * n + 14) (motzkinPowSeries ℚ 7) = 0 ∧
      hankelDet (21 * n + 15) (motzkinPowSeries ℚ 7) = 0) ∧
    (∀ n : ℕ,
      hankelDet (21 * n + 13) (motzkinPowSeries ℚ 7) +
        hankelDet (21 * n + 16) (motzkinPowSeries ℚ 7) = 0 ∧
      |hankelDet (21 * n + 13) (motzkinPowSeries ℚ 7)| = (14 * ((n : ℚ) + 1)) ^ 5 ∧
      |hankelDet (21 * n + 16) (motzkinPowSeries ℚ 7)| = (14 * ((n : ℚ) + 1)) ^ 5) ∧
    (∀ n : ℕ, 1 ≤ n →
      hankelDet (21 * n + 2) (motzkinPowSeries ℚ 7) +
        hankelDet (21 * n - 1) (motzkinPowSeries ℚ 7) = (-1 : ℚ) ^ (n + 1) * 14) := by
  refine ⟨fun n ↦ ⟨(theorem6_rat n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (theorem6_rat n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩, ?_,
    fun _ hn ↦ hankelDet_motzkinPowSeries_seven_add_two_add_sub_one hn⟩
  intro n
  have h13 := (theorem6_rat n).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h16 := (theorem6_rat n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpos : (0 : ℚ) ≤ 537824 * ((n : ℚ) + 1) ^ 5 := by positivity
  refine ⟨by rw [h13, h16, pow_succ]; ring, ?_, ?_⟩
  · rw [h13, mul_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg hpos]; ring
  · rw [h16, mul_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg hpos]; ring

/-! ### 3. Conjecture 8 (`main.tex:193, 328-331`): Minimal Signed Quasi-Polynomial Period -/

/-- A Motzkin convolution power $F(x, r)$ has signed quasi-polynomial period $P > 0$ if there
exist a global sign $s \in \{1, -1\}$ and polynomials $Q_0, \dots, Q_{P-1} \in \mathbb{Q}[X]$
such that $H_{Pn + j}(F(x, r)) = s^n Q_j(n)$ for every $n \in \mathbb{N}$ and $0 \le j < P$. -/
def HasSignedQuasiPolyPeriod (r P : ℕ) : Prop :=
  0 < P ∧ ∃ s : ℚ, (s = 1 ∨ s = -1) ∧
    ∃ Q : Fin P → Polynomial ℚ,
      ∀ (n : ℕ) (j : Fin P),
        hankelDet (P * n + j.1) (motzkinPowSeries ℚ r) = s ^ n * (Q j).eval (n : ℚ)

/-- Definitional expansion of `HasSignedQuasiPolyPeriod`. -/
theorem hasSignedQuasiPolyPeriod_def (r P : ℕ) :
    HasSignedQuasiPolyPeriod r P ↔
      0 < P ∧ ∃ s : ℚ, (s = 1 ∨ s = -1) ∧
        ∃ Q : Fin P → Polynomial ℚ,
          ∀ (n : ℕ) (j : Fin P),
            hankelDet (P * n + j.1) (motzkinPowSeries ℚ r) = s ^ n * (Q j).eval (n : ℚ) := by
  rfl

/-- $P > 0$ is the minimal shifted period of $H_n(F(x, r))$ (`main.tex:328-331`) if $P$ is a
signed quasi-polynomial period and no strictly smaller positive integer $P' < P$ is one. -/
def IsMinimalHankelShiftPeriod (r P : ℕ) : Prop :=
  HasSignedQuasiPolyPeriod r P ∧
    ∀ P' : ℕ, 0 < P' → P' < P → ¬ HasSignedQuasiPolyPeriod r P'

/-- Definitional expansion of `IsMinimalHankelShiftPeriod`. -/
theorem isMinimalHankelShiftPeriod_def (r P : ℕ) :
    IsMinimalHankelShiftPeriod r P ↔
      HasSignedQuasiPolyPeriod r P ∧
        ∀ P' : ℕ, 0 < P' → P' < P → ¬ HasSignedQuasiPolyPeriod r P' := by
  rfl

/-- The minimal shifted period `IsMinimalHankelShiftPeriod r P` is unique whenever it exists. -/
theorem isMinimalHankelShiftPeriod_unique {r P₁ P₂ : ℕ}
    (h₁ : IsMinimalHankelShiftPeriod r P₁) (h₂ : IsMinimalHankelShiftPeriod r P₂) :
    P₁ = P₂ := by
  rcases lt_trichotomy P₁ P₂ with hlt | rfl | hgt
  · exact (h₂.2 P₁ h₁.1.1 hlt h₁.1).elim
  · rfl
  · exact (h₁.2 P₂ h₂.1.1 hgt h₂.1).elim

/-- **Conjecture 8** (`main.tex:193, 328-331`): for $r \ge 3$, the minimal shifted period of
$H_n(F(x, r))$ is $r$ when $r \equiv 0 \pmod 3$, and $3r$ when $r \equiv 1 \text{ or } 2 \pmod 3$.
-/
def Conjecture8 (r : ℕ) : Prop :=
  3 ≤ r → IsMinimalHankelShiftPeriod r (if r % 3 = 0 then r else 3 * r)

/-- Definitional expansion of `Conjecture8`. -/
theorem conjecture8_def (r : ℕ) :
    Conjecture8 r ↔ (3 ≤ r → IsMinimalHankelShiftPeriod r (if r % 3 = 0 then r else 3 * r)) := by
  rfl

private lemma poly_eq_of_eq_on_nat_mul {p q : Polynomial ℚ} {M : ℕ} (hM : 0 < M)
    (h : ∀ m : ℕ, p.eval ((M * m : ℕ) : ℚ) = q.eval ((M * m : ℕ) : ℚ)) :
    p = q := by
  by_contra hne
  have hf : p - q ≠ 0 := sub_ne_zero.mpr hne
  let g : ℕ → ℚ := fun m ↦ ((M * m : ℕ) : ℚ)
  have hginj : Function.Injective g := by
    intro a b hab
    have hnat : M * a = M * b := Nat.cast_injective hab
    exact mul_left_cancel₀ hM.ne' hnat
  let S : Finset ℚ := (Finset.range ((p - q).natDegree + 1)).image g
  have hcard : S.card = (p - q).natDegree + 1 := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_range]
  have hsub : S.val ⊆ (p - q).roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    obtain ⟨m, _, rfl⟩ := hx
    rw [Polynomial.mem_roots hf, Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
    exact h m
  have hle : S.card ≤ (p - q).natDegree :=
    Polynomial.card_le_degree_of_subset_roots hsub
  omega

private lemma s_pow_even_eq_one {s : ℚ} (hs : s = 1 ∨ s = -1) (k : ℕ) :
    s ^ (2 * k) = 1 := by
  rw [pow_mul]
  rcases hs with rfl | rfl <;> norm_num

private lemma abs_s_pow {s : ℚ} (hs : s = 1 ∨ s = -1) (n : ℕ) :
    |s ^ n| = 1 := by
  rw [abs_pow]
  rcases hs with rfl | rfl <;> norm_num

private lemma hasSignedQuasiPolyPeriod_const_one_abs {r P' P : ℕ} (hP : 0 < P)
    (hH : ∀ m : ℕ, hankelDet (2 * P * m) (motzkinPowSeries ℚ r) = 1)
    (h : HasSignedQuasiPolyPeriod r P') :
    ∀ n : ℕ, |hankelDet (P' * n) (motzkinPowSeries ℚ r)| = 1 := by
  obtain ⟨hP', s, hs, Q, hQ⟩ := h
  let Q₀ : Polynomial ℚ := Q ⟨0, hP'⟩
  have hQ0 : Q₀ = 1 := by
    refine poly_eq_of_eq_on_nat_mul (M := 2 * P) (by omega) fun m ↦ ?_
    have hev := hQ (2 * P * m) ⟨0, hP'⟩
    simp only [add_zero] at hev
    have hidx : P' * (2 * P * m) = 2 * P * (P' * m) := by ring
    have hs1 : s ^ (2 * P * m) = 1 := by
      rw [show 2 * P * m = 2 * (P * m) by ring]
      exact s_pow_even_eq_one hs (P * m)
    rw [hidx, hH (P' * m), hs1, one_mul] at hev
    rw [← hev, Polynomial.eval_one]
  intro n
  have hev := hQ n ⟨0, hP'⟩
  simp only [add_zero] at hev
  rw [hev]
  change |s ^ n * Q₀.eval (n : ℚ)| = 1
  rw [hQ0, Polynomial.eval_one, mul_one, abs_s_pow hs]

private lemma hasSignedQuasiPolyPeriod_pow_abs {r P' P k : ℕ} (hP : 0 < P)
    (hH : ∀ m : ℕ, hankelDet (2 * P * m) (motzkinPowSeries ℚ r) = ((2 * m : ℚ) + 1) ^ k)
    (h : HasSignedQuasiPolyPeriod r P') :
    ∀ n : ℕ,
      |hankelDet (P' * n) (motzkinPowSeries ℚ r)| =
        ((P' : ℚ) / (P : ℚ) * (n : ℚ) + 1) ^ k := by
  obtain ⟨hP', s, hs, Q, hQ⟩ := h
  let Q₀ : Polynomial ℚ := Q ⟨0, hP'⟩
  let target : Polynomial ℚ := (Polynomial.C ((P' : ℚ) / (P : ℚ)) * Polynomial.X + 1) ^ k
  have hP0 : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have hQ0 : Q₀ = target := by
    refine poly_eq_of_eq_on_nat_mul (M := 2 * P) (by omega) fun m ↦ ?_
    have hev := hQ (2 * P * m) ⟨0, hP'⟩
    simp only [add_zero] at hev
    have hidx : P' * (2 * P * m) = 2 * P * (P' * m) := by ring
    have hs1 : s ^ (2 * P * m) = 1 := by
      rw [show 2 * P * m = 2 * (P * m) by ring]
      exact s_pow_even_eq_one hs (P * m)
    rw [hidx, hH (P' * m), hs1, one_mul] at hev
    rw [← hev]
    simp only [target, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    push_cast
    congr 1
    field_simp [hP0]
  intro n
  have hev := hQ n ⟨0, hP'⟩
  simp only [add_zero] at hev
  rw [hev]
  change |s ^ n * Q₀.eval (n : ℚ)| = _
  rw [hQ0, abs_mul, abs_s_pow hs, one_mul]
  simp only [target, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  have hbase : (0 : ℚ) ≤ (P' : ℚ) / (P : ℚ) * (n : ℚ) + 1 :=
    add_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) zero_le_one
  exact abs_of_nonneg (pow_nonneg hbase k)

/-- For $r = 1$, the minimal shifted period of $H_n(F(x, 1)) = 1$ is $1$. -/
theorem isMinimalHankelShiftPeriod_one : IsMinimalHankelShiftPeriod 1 1 := by
  refine ⟨⟨by decide, 1, Or.inl rfl, fun _ ↦ 1, ?_⟩, fun P' h1 h2 ↦ by omega⟩
  intro n j
  simp

/-- For $r = 2$, the minimal shifted period of $H_n(F(x, 2))$ is $6$. -/
theorem isMinimalHankelShiftPeriod_two : IsMinimalHankelShiftPeriod 2 6 := by
  refine ⟨⟨by decide, -1, Or.inr rfl, fun j ↦ Polynomial.C (hankelF2Value ℚ j.1), ?_⟩, ?_⟩
  · intro n j
    induction n with
    | zero =>
      simpa using theorem1_part1 ℚ j.1
    | succ k ih =>
      have hidx : 6 * (k + 1) + j.1 = (6 * k + j.1) + 6 := by omega
      rw [hidx, hankelDet_motzkinPowSeries_two_add_six, ih, pow_succ]
      simp only [Polynomial.eval_C]
      ring
  · intro P' hP'1 hP'6 h
    have hH : ∀ m : ℕ, hankelDet (2 * 6 * m) (motzkinPowSeries ℚ 2) = 1 := by
      intro m
      rw [theorem1_part1, hankelF2Value_def]
      have hm : (2 * 6 * m) % 12 = 0 := by omega
      simp [hm]
    have habs := hasSignedQuasiPolyPeriod_const_one_abs (P := 6) (by decide) hH h
    have h4 : hankelDet 4 (motzkinPowSeries ℚ 2) = 0 := by
      rw [theorem1_part1, hankelF2Value_def]; norm_num
    have h5 : hankelDet 5 (motzkinPowSeries ℚ 2) = 0 := by
      rw [theorem1_part1, hankelF2Value_def]; norm_num
    interval_cases P'
    · have := habs 4; rw [one_mul, h4] at this; norm_num at this
    · have := habs 2; rw [show 2 * 2 = 4 from rfl, h4] at this; norm_num at this
    · obtain ⟨_, s, hs, Q, hQ⟩ := h
      have hQ0 : Q ⟨0, by decide⟩ = 1 := by
        refine poly_eq_of_eq_on_nat_mul (M := 12) (by decide) fun m ↦ ?_
        have hev := hQ (12 * m) ⟨0, by decide⟩
        simp only [add_zero] at hev
        have hidx : 3 * (12 * m) = 2 * 6 * (3 * m) := by ring
        have hs1 : s ^ (12 * m) = 1 := by
          rw [show 12 * m = 2 * (6 * m) by ring]
          exact s_pow_even_eq_one hs (6 * m)
        rw [hidx, hH (3 * m), hs1, one_mul] at hev
        rw [← hev, Polynomial.eval_one]
      have h6 : hankelDet 6 (motzkinPowSeries ℚ 2) = -1 := by
        rw [theorem1_part1, hankelF2Value_def]; norm_num
      have hev2 := hQ 2 ⟨0, by decide⟩
      simp only [add_zero, hQ0, Polynomial.eval_one, mul_one] at hev2
      rw [show 3 * 2 = 6 from rfl, h6] at hev2
      rcases hs with rfl | rfl <;> norm_num at hev2
    · have := habs 1; rw [mul_one, h4] at this; norm_num at this
    · have := habs 1; rw [mul_one, h5] at this; norm_num at this

/-- Conjecture 8 holds for $r = 3$: the minimal shifted period of $H_n(F(x, 3))$ is $3$. -/
theorem conjecture8_three : Conjecture8 3 := by
  intro _
  change IsMinimalHankelShiftPeriod 3 3
  refine ⟨⟨by decide, -1, Or.inr rfl, ![(Polynomial.X + 1) ^ 2, (Polynomial.X + 1) ^ 2, 0],
    ?_⟩, ?_⟩
  · intro n j
    fin_cases j
    · simpa using (theorem1_part2_rat n).1
    · simpa using (theorem1_part2_rat n).2.1
    · simpa using (theorem1_part2_rat n).2.2
  · intro P' hP'1 hP'3 h
    have hH : ∀ m : ℕ, hankelDet (2 * 3 * m) (motzkinPowSeries ℚ 3) = ((2 * m : ℚ) + 1) ^ 2 := by
      intro m
      have ht := (theorem1_part2_rat (2 * m)).1
      rw [show 3 * (2 * m) = 2 * 3 * m by ring] at ht
      rw [ht, pow_mul]
      push_cast
      norm_num
    have habs := hasSignedQuasiPolyPeriod_pow_abs (P := 3) (k := 2) (by decide) hH h 1
    interval_cases P'
    · have h1 := (theorem1_part2_rat 0).2.1
      simp only [Nat.mul_zero, zero_add, Nat.cast_zero] at h1
      rw [mul_one, h1] at habs
      norm_num at habs
    · have h2 := (theorem1_part2_rat 0).2.2
      simp only [Nat.mul_zero, zero_add] at h2
      rw [mul_one, h2] at habs
      norm_num at habs

private noncomputable def qPoly4 : Fin 12 → Polynomial ℚ :=
  let X : Polynomial ℚ := Polynomial.X
  ![1, 1, 2 * (2 * X + 1) * (8 * X - 1), -2 * (8 * X + 9) * (2 * X + 1), -1, -1,
    4 * (X + 1) * (8 * X + 5), 64 * (X + 1) ^ 2, 0, 0, -64 * (X + 1) ^ 2,
    -4 * (X + 1) * (8 * X + 11)]

/-- Conjecture 8 holds for $r = 4$: the minimal shifted period of $H_n(F(x, 4))$ is $12$. -/
theorem conjecture8_four : Conjecture8 4 := by
  intro _
  change IsMinimalHankelShiftPeriod 4 12
  refine ⟨⟨by decide, 1, Or.inl rfl, qPoly4, ?_⟩, ?_⟩
  · intro n j
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := theorem4_rat n
    fin_cases j <;> simp [qPoly4, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  · intro P' hP'1 hP'12 h
    have hH : ∀ m : ℕ, hankelDet (2 * 12 * m) (motzkinPowSeries ℚ 4) = 1 := by
      intro m
      have ht := (theorem4_rat (2 * m)).1
      rwa [show 12 * (2 * m) = 2 * 12 * m by ring] at ht
    have habs := hasSignedQuasiPolyPeriod_const_one_abs (P := 12) (by decide) hH h
    obtain ⟨_, _, h2, h3, _, _, h6, h7, h8, h9, h10, h11⟩ := theorem4_rat 0
    simp only [Nat.mul_zero, zero_add, Nat.cast_zero] at h2 h3 h6 h7 h8 h9 h10 h11
    interval_cases P'
    · have := habs 2; rw [one_mul, h2] at this; norm_num at this
    · have := habs 1; rw [mul_one, h2] at this; norm_num at this
    · have := habs 1; rw [mul_one, h3] at this; norm_num at this
    · have := habs 2; rw [show 4 * 2 = 8 from rfl, h8] at this; norm_num at this
    · have := habs 2; rw [show 5 * 2 = 10 from rfl, h10] at this; norm_num at this
    · have := habs 1; rw [mul_one, h6] at this; norm_num at this
    · have := habs 1; rw [mul_one, h7] at this; norm_num at this
    · have := habs 1; rw [mul_one, h8] at this; norm_num at this
    · have := habs 1; rw [mul_one, h9] at this; norm_num at this
    · have := habs 1; rw [mul_one, h10] at this; norm_num at this
    · have := habs 1; rw [mul_one, h11] at this; norm_num at this

private noncomputable def qPoly5 : Fin 15 → Polynomial ℚ :=
  let X : Polynomial ℚ := Polynomial.X
  ![1, 1, 5 * (2 * X + 1) * (50 * X ^ 2 + 15 * X - 1),
    25 * (25 * X ^ 2 + 25 * X - 2) * (2 * X + 1) ^ 2,
    -5 * (50 * X ^ 2 + 85 * X + 34) * (2 * X + 1), 1, 1,
    5 * (X + 1) * (100 * X ^ 2 + 120 * X + 33),
    25 * (X + 1) ^ 2 * (100 * X ^ 2 + 100 * X + 17),
    -1000 * (X + 1) ^ 3, 0, 0, 1000 * (X + 1) ^ 3,
    25 * (X + 1) ^ 2 * (100 * X ^ 2 + 300 * X + 217),
    -5 * (X + 1) * (100 * X ^ 2 + 280 * X + 193)]

/-- Conjecture 8 holds for $r = 5$: the minimal shifted period of $H_n(F(x, 5))$ is $15$. -/
theorem conjecture8_five : Conjecture8 5 := by
  intro _
  change IsMinimalHankelShiftPeriod 5 15
  refine ⟨⟨by decide, 1, Or.inl rfl, qPoly5, ?_⟩, ?_⟩
  · intro n j
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := theorem5_rat n
    fin_cases j <;>
      simp [qPoly5, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
  · intro P' hP'1 hP'15 h
    have hH : ∀ m : ℕ, hankelDet (2 * 15 * m) (motzkinPowSeries ℚ 5) = 1 := by
      intro m
      have ht := (theorem5_rat (2 * m)).1
      rwa [show 15 * (2 * m) = 2 * 15 * m by ring] at ht
    have habs := hasSignedQuasiPolyPeriod_const_one_abs (P := 15) (by decide) hH h
    obtain ⟨_, _, h2, h3, h4, _, _, h7, h8, h9, h10, h11, h12, h13, h14⟩ := theorem5_rat 0
    simp only [Nat.mul_zero, zero_add, Nat.cast_zero] at h2 h3 h4 h7 h8 h9 h10 h11 h12 h13 h14
    interval_cases P'
    · have := habs 2; rw [one_mul, h2] at this; norm_num at this
    · have := habs 1; rw [mul_one, h2] at this; norm_num at this
    · have := habs 1; rw [mul_one, h3] at this; norm_num at this
    · have := habs 1; rw [mul_one, h4] at this; norm_num at this
    · have := habs 2; rw [show 5 * 2 = 10 from rfl, h10] at this; norm_num at this
    · have := habs 2; rw [show 6 * 2 = 12 from rfl, h12] at this; norm_num at this
    · have := habs 1; rw [mul_one, h7] at this; norm_num at this
    · have := habs 1; rw [mul_one, h8] at this; norm_num at this
    · have := habs 1; rw [mul_one, h9] at this; norm_num at this
    · have := habs 1; rw [mul_one, h10] at this; norm_num at this
    · have := habs 1; rw [mul_one, h11] at this; norm_num at this
    · have := habs 1; rw [mul_one, h12] at this; norm_num at this
    · have := habs 1; rw [mul_one, h13] at this; norm_num at this
    · have := habs 1; rw [mul_one, h14] at this; norm_num at this

private noncomputable def qPoly6 : Fin 6 → Polynomial ℚ :=
  let X : Polynomial ℚ := Polynomial.X
  ![(X + 1) ^ 5, (X + 1) ^ 5,
    Polynomial.C (1 / 10 : ℚ) * (4 * X + 5) * (2 * X + 3) * (4 * X - 3) * (X + 2) * (X + 1) ^ 4,
    Polynomial.C (1 / 45 : ℚ) * (144 * X ^ 2 + 72 * X - 155) * (X + 2) ^ 2 * (2 * X + 3) ^ 2 *
      (X + 1) ^ 3,
    -Polynomial.C (1 / 45 : ℚ) * (X + 2) ^ 3 * (2 * X + 3) ^ 2 *
      (144 * X ^ 2 + 792 * X + 925) * (X + 1) ^ 2,
    Polynomial.C (1 / 10 : ℚ) * (4 * X + 15) * (4 * X + 7) * (X + 2) ^ 4 * (2 * X + 3) *
      (X + 1)]

/-- Conjecture 8 holds for $r = 6$: the minimal shifted period of $H_n(F(x, 6))$ is $6$. -/
theorem conjecture8_six : Conjecture8 6 := by
  intro _
  change IsMinimalHankelShiftPeriod 6 6
  refine ⟨⟨by decide, -1, Or.inr rfl, qPoly6, ?_⟩, ?_⟩
  · intro n j
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := theorem2_rat n
    fin_cases j
    · simpa [qPoly6] using h0
    · simpa [qPoly6] using h1
    · simpa [qPoly6, mul_assoc] using h2
    · simpa [qPoly6, mul_assoc] using h3
    · rw [h4]
      simp [qPoly6, pow_succ]
      ring
    · simpa [qPoly6, mul_assoc] using h5
  · intro P' hP'1 hP'6 h
    have hH : ∀ m : ℕ, hankelDet (2 * 6 * m) (motzkinPowSeries ℚ 6) = ((2 * m : ℚ) + 1) ^ 5 := by
      intro m
      have ht := (theorem2_rat (2 * m)).1
      rw [show 6 * (2 * m) = 2 * 6 * m by ring] at ht
      rw [ht, pow_mul]
      push_cast
      norm_num
    have habs := hasSignedQuasiPolyPeriod_pow_abs (P := 6) (k := 5) (by decide) hH h 1
    obtain ⟨_, h1, h2, h3, h4, h5⟩ := theorem2_rat 0
    simp only [Nat.mul_zero, zero_add, Nat.cast_zero] at h1 h2 h3 h4 h5
    interval_cases P'
    · rw [mul_one, h1] at habs; norm_num at habs
    · rw [mul_one, h2] at habs; norm_num at habs
    · rw [mul_one, h3] at habs; norm_num at habs
    · rw [mul_one, h4] at habs; norm_num at habs
    · rw [mul_one, h5] at habs; norm_num at habs

private noncomputable def qPoly7 : Fin 21 → Polynomial ℚ :=
  let X : Polynomial ℚ := Polynomial.X
  ![1, 1,
    -Polynomial.C (7 / 30 : ℚ) * (2 * X + 1) *
      (374556 * X ^ 4 + 385532 * X ^ 3 + 127449 * X ^ 2 + 13363 * X + 60),
    Polynomial.C (49 / 180 : ℚ) *
      (29647548 * X ^ 6 + 54252996 * X ^ 5 + 27993259 * X ^ 4 + 2344748 * X ^ 3 -
        1393217 * X ^ 2 - 227934 * X - 1080) * (2 * X + 1) ^ 2,
    -Polynomial.C (343 / 180 : ℚ) * (2 * X + 1) ^ 3 *
      (4235364 * X ^ 6 + 12706092 * X ^ 5 + 12161065 * X ^ 4 + 3145310 * X ^ 3 -
        906059 * X ^ 2 - 361032 * X + 3420),
    -Polynomial.C (49 / 180 : ℚ) *
      (29647548 * X ^ 6 + 123632292 * X ^ 5 + 201441499 * X ^ 4 + 160049288 * X ^ 3 +
        61715353 * X ^ 2 + 9000600 * X - 123300) * (2 * X + 1) ^ 2,
    -Polynomial.C (7 / 30 : ℚ) *
      (374556 * X ^ 4 + 1112692 * X ^ 3 + 1218189 * X ^ 2 + 583163 * X + 103170) * (2 * X + 1),
    -1, -1,
    Polynomial.C (7 / 30 : ℚ) * (X + 1) *
      (749112 * X ^ 4 + 1850828 * X ^ 3 + 1698242 * X ^ 2 + 686273 * X + 103230),
    -Polynomial.C (49 / 180 : ℚ) * (X + 1) ^ 2 *
      (118590192 * X ^ 6 + 375938976 * X ^ 5 + 459474568 * X ^ 4 + 261223312 * X ^ 3 +
        59779951 * X ^ 2 - 1682814 * X - 1959840),
    Polynomial.C (343 / 90 : ℚ) * (X + 1) ^ 3 *
      (16941456 * X ^ 6 + 84707280 * X ^ 5 + 148881208 * X ^ 4 + 115228792 * X ^ 3 +
        34672057 * X ^ 2 - 1047963 * X - 1697400),
    Polynomial.C (2401 / 15 : ℚ) * (X + 1) ^ 4 *
      (115248 * X ^ 4 + 460992 * X ^ 3 + 587608 * X ^ 2 + 288512 * X + 43695),
    537824 * (X + 1) ^ 5, 0, 0, -537824 * (X + 1) ^ 5,
    Polynomial.C (2401 / 15 : ℚ) * (X + 1) ^ 4 *
      (115248 * X ^ 4 + 460992 * X ^ 3 + 587608 * X ^ 2 + 217952 * X - 26865),
    -Polynomial.C (343 / 90 : ℚ) * (X + 1) ^ 3 *
      (16941456 * X ^ 6 + 118590192 * X ^ 5 + 318295768 * X ^ 4 + 398162632 * X ^ 3 +
        205815337 * X ^ 2 - 2633505 * X - 27024030),
    -Polynomial.C (49 / 180 : ℚ) * (X + 1) ^ 2 *
      (118590192 * X ^ 6 + 1047143328 * X ^ 5 + 3815496328 * X ^ 4 + 7351444912 * X ^ 3 +
        7906357711 * X ^ 2 + 4503507834 * X + 1062057240),
    -Polynomial.C (7 / 30 : ℚ) * (X + 1) *
      (749112 * X ^ 4 + 4142068 * X ^ 3 + 8571962 * X ^ 2 + 7868343 * X + 2702820)]

/-- Conjecture 8 holds for $r = 7$: the minimal shifted period of $H_n(F(x, 7))$ is $21$. -/
theorem conjecture8_seven : Conjecture8 7 := by
  intro _
  change IsMinimalHankelShiftPeriod 7 21
  refine ⟨⟨by decide, -1, Or.inr rfl, qPoly7, ?_⟩, ?_⟩
  · intro n j
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20⟩ := theorem6_rat n
    fin_cases j <;>
      simp only [qPoly7, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, pow_succ,
        Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_zero, Polynomial.eval_ofNat, add_zero, h0, h1, h2, h3, h4, h5, h6, h7,
        h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20] <;>
      ring
  · intro P' hP'1 hP'21 h
    have hH : ∀ m : ℕ, hankelDet (2 * 21 * m) (motzkinPowSeries ℚ 7) = 1 := by
      intro m
      have ht := (theorem6_rat (2 * m)).1
      rw [show 21 * (2 * m) = 2 * 21 * m by ring] at ht
      rw [ht, pow_mul]
      norm_num
    have habs := hasSignedQuasiPolyPeriod_const_one_abs (P := 21) (by decide) hH h
    obtain ⟨_, _, h2, h3, h4, h5, h6, _, _, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20⟩ := theorem6_rat 0
    simp only [Nat.mul_zero, zero_add, Nat.cast_zero] at h2 h3 h4 h5 h6 h9 h10 h11 h12 h13
    simp only [Nat.mul_zero, zero_add, Nat.cast_zero] at h14 h15 h16 h17 h18 h19 h20
    interval_cases P'
    · have := habs 2; rw [one_mul, h2] at this; norm_num at this
    · have := habs 1; rw [mul_one, h2] at this; norm_num at this
    · have := habs 1; rw [mul_one, h3] at this; norm_num at this
    · have := habs 1; rw [mul_one, h4] at this; norm_num at this
    · have := habs 1; rw [mul_one, h5] at this; norm_num at this
    · have := habs 1; rw [mul_one, h6] at this; norm_num at this
    · have := habs 2; rw [show 7 * 2 = 14 from rfl, h14] at this; norm_num at this
    · have := habs 2; rw [show 8 * 2 = 16 from rfl, h16] at this; norm_num at this
    · have := habs 1; rw [mul_one, h9] at this; norm_num at this
    · have := habs 1; rw [mul_one, h10] at this; norm_num at this
    · have := habs 1; rw [mul_one, h11] at this; norm_num at this
    · have := habs 1; rw [mul_one, h12] at this; norm_num at this
    · have := habs 1; rw [mul_one, h13] at this; norm_num at this
    · have := habs 1; rw [mul_one, h14] at this; norm_num at this
    · have := habs 1; rw [mul_one, h15] at this; norm_num at this
    · have := habs 1; rw [mul_one, h16] at this; norm_num at this
    · have := habs 1; rw [mul_one, h17] at this; norm_num at this
    · have := habs 1; rw [mul_one, h18] at this; norm_num at this
    · have := habs 1; rw [mul_one, h19] at this; norm_num at this
    · have := habs 1; rw [mul_one, h20] at this; norm_num at this

/-- Conjecture 8 holds for all $3 \le r \le 7$. -/
theorem conjecture8_le_seven : ∀ r : ℕ, 3 ≤ r → r ≤ 7 → Conjecture8 r := by
  intro r h3 h7
  have hr : r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact conjecture8_three
  · exact conjecture8_four
  · exact conjecture8_five
  · exact conjecture8_six
  · exact conjecture8_seven

/-! ### 4. Refutation of Theorem 9 (`main.tex:193, 334-336`) and Non-Vacuity Witness -/

/-- Literal formulation of **Theorem 9** (`main.tex:193, 334-336`, *"The above Conjectures hold
for $r \le 27$"* under the standing $r \ge 3$ scope): Conjectures 3, 7, and 8 hold for every
$3 \le r \le 27$. -/
def Theorem9Literal : Prop :=
  ∀ r : ℕ, 3 ≤ r → r ≤ 27 →
    Conjecture3ConstantAlpha r ∧ Conjecture7Literal r ∧ Conjecture8 r

/-- Definitional expansion of `Theorem9Literal`. -/
theorem theorem9Literal_def :
    Theorem9Literal ↔
      ∀ r : ℕ, 3 ≤ r → r ≤ 27 →
        Conjecture3ConstantAlpha r ∧ Conjecture7Literal r ∧ Conjecture8 r := by
  rfl

/-- Sign-relaxed formulation of **Theorem 9** (`main.tex:193, 334-336`), allowing $n$-dependent
unit signs in Conjectures 3 and 7 for every $3 \le r \le 27$. -/
def Theorem9SignRelaxed : Prop :=
  ∀ r : ℕ, 3 ≤ r → r ≤ 27 →
    Conjecture3SignCorrected r ∧ Conjecture7SignRelaxed r ∧ Conjecture8 r

/-- Definitional expansion of `Theorem9SignRelaxed`. -/
theorem theorem9SignRelaxed_def :
    Theorem9SignRelaxed ↔
      ∀ r : ℕ, 3 ≤ r → r ≤ 27 →
        Conjecture3SignCorrected r ∧ Conjecture7SignRelaxed r ∧ Conjecture8 r := by
  rfl

/-- Even restricted solely to Conjecture 3 (with $n$-dependent $\alpha_n$), Theorem 9 is false
for $3 \le r \le 27$, refuted at $r = 9$ where $H_9(F(x, 9)) = 256 \neq -256$. -/
theorem not_theorem9_conj3_only :
    ¬ (∀ r : ℕ, 3 ≤ r → r ≤ 27 → Conjecture3SignCorrected r) := by
  intro h
  exact not_conjecture3SignCorrected_nine (h 9 (by decide) (by decide))

/-- Even restricted solely to Conjecture 7 (with $n$-dependent unit signs), Theorem 9 is false
for $3 \le r \le 27$, refuted at $r = 4$ (and also at $r = 5, 7$). -/
theorem not_theorem9_conj7_only :
    ¬ (∀ r : ℕ, 3 ≤ r → r ≤ 27 → Conjecture7SignRelaxed r) := by
  intro h
  exact not_conjecture7SignRelaxed_four (h 4 (by decide) (by decide))

/-- **Disproof of Theorem 9 (sign-relaxed reading)** (`main.tex:193, 334-336`,
`arXiv:2502.21050v1`), under standard Lean axioms. -/
theorem not_theorem9SignRelaxed : ¬ Theorem9SignRelaxed := by
  intro h
  exact not_conjecture3SignCorrected_nine (h 9 (by decide) (by decide)).1

/-- **Disproof of Theorem 9 (literal compiled reading)** (`main.tex:193, 334-336`,
`arXiv:2502.21050v1`), under standard Lean axioms. -/
theorem not_theorem9Literal : ¬ Theorem9Literal := by
  intro h
  exact not_conjecture3ConstantAlpha_nine (h 9 (by decide) (by decide)).1

/-- Public non-vacuity witness for the Theorem 9 refutations: the standing hypotheses
$3 \le r \le 27$ are jointly inhabited by genuine non-degenerate Motzkin convolution powers in
both congruence classes ($r = 9$ with $r \equiv 0 \pmod 3$ and $H_9(F(x, 9)) = 256 \neq 0$, and
$r = 4$ with $r \equiv 1 \pmod 3$ and $H_7(F(x, 4)) = 64 \neq 0$). -/
theorem theorem9_hypotheses_nonvacuous :
    (∃ r : ℕ, 3 ≤ r ∧ r ≤ 27 ∧ r % 3 = 0 ∧ hankelDet 9 (motzkinPowSeries ℚ r) ≠ 0) ∧
    (∃ r : ℕ, 3 ≤ r ∧ r ≤ 27 ∧ (r % 3 = 1 ∨ r % 3 = 2) ∧
      hankelDet 7 (motzkinPowSeries ℚ r) ≠ 0) := by
  refine ⟨⟨9, by decide, by decide, by decide, ?_⟩,
    ⟨4, by decide, by decide, Or.inl rfl, ?_⟩⟩
  · rw [hankelDet_motzkinPowSeries_nine_nine_rat]
    norm_num
  · have h7 := (theorem4_rat 0).2.2.2.2.2.2.2.1
    simp only [Nat.mul_zero, zero_add, Nat.cast_zero] at h7
    rw [h7]
    norm_num

end Papers.arxiv_2502_21050

end
