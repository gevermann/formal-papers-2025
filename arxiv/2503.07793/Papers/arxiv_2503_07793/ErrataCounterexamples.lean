module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Nguyen Cung, Son Duong Hong, "On the
   largest prime divisor of polynomial and related problem", arXiv:2503.07793,
   https://arxiv.org/abs/2503.07793. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Init
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2503_07793.DivisibilityLemmas
public import Papers.arxiv_2503_07793.Preliminaries

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Counterexamples for Source Formula Discrepancies

Counterexamples under standard Lean axioms on canonical types (`ℤ[X]`, `ℚ[X]`, `ℝ`,
`Polynomial.Chebyshev.T`, `invCyclotomicPoly`, `cubicSchinzel*`) verifying all five formula
discrepancies in Cung and Duong Hong (`arXiv:2503.07793v1`, `main.tex` lines 77, 167–176,
184–185, 235, 256, 262–266, 279–280, 335). All results use only standard Lean axioms.
-/

open scoped BigOperators Polynomial
open Polynomial

namespace Papers.arxiv_2503_07793

private lemma intPoly_eq_of_eval_eq {P Q : ℤ[X]} (h : ∀ x : ℤ, P.eval x = Q.eval x) :
    P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  convert (Set.infinite_univ : (Set.univ : Set ℤ).Infinite) using 1
  ext x
  simp [h x]

private lemma poly_not_dvd_of_eval {P Q : ℤ[X]} (x : ℤ) (h : ¬ P.eval x ∣ Q.eval x) :
    ¬ P ∣ Q := by
  rintro ⟨S, hS⟩
  exact h ⟨S.eval x, by simpa [eval_mul] using congr_arg (Polynomial.eval x) hS⟩

public section

/-! ### 1. Chebyshev Recurrence Missing Factor of `2` -/

/-- `T_{n+1}(x) = x T_n(x) - T_{n-1}(x)` (`main.tex` line 77) fails at `n = 1, x = 1`. -/
theorem chebyshev_paper_recurrence_eval_ne :
    (Polynomial.Chebyshev.T ℤ 2).eval 1 = 1 ∧
      1 * (Polynomial.Chebyshev.T ℤ 1).eval 1 - (Polynomial.Chebyshev.T ℤ 0).eval 1 = 0 ∧
      (Polynomial.Chebyshev.T ℤ 2).eval 1 ≠
        1 * (Polynomial.Chebyshev.T ℤ 1).eval 1 - (Polynomial.Chebyshev.T ℤ 0).eval 1 := by
  simp only [Polynomial.Chebyshev.T_two, Polynomial.Chebyshev.T_one, Polynomial.Chebyshev.T_zero]
  norm_num

/-- As polynomials in `ℤ[X]`, `T ℤ 2 ≠ X * T ℤ 1 - T ℤ 0`. -/
theorem chebyshev_paper_recurrence_poly_ne :
    Polynomial.Chebyshev.T ℤ 2 ≠
      X * Polynomial.Chebyshev.T ℤ 1 - Polynomial.Chebyshev.T ℤ 0 := by
  intro h
  have hev := congr_arg (Polynomial.eval 1) h
  simp only [eval_sub, eval_mul, eval_X] at hev
  exact chebyshev_paper_recurrence_eval_ne.2.2 hev

/-! ### 2. Cubic Factor `R(x)` Missing `2a`-Scaling -/

/-- For `P = X ^ 3 + X ^ 2 + X + 1` and `k = 1`, the unscaled cubic `R_paper` (`main.tex` lines
167–176) evaluates at `1` to `11 ∤ 820 = P(Q(1))` and fails to divide `P.comp Q` in `ℤ[X]`,
whereas `cubicSchinzelFactor 1 1 1 1 1 ∣ P.comp Q`. -/
theorem cubic_paper_factor_not_dvd :
    let P : ℤ[X] := X ^ 3 + X ^ 2 + X + 1
    let Q : ℤ[X] := cubicSchinzelInner 1 1 1 1 1
    let R_paper : ℤ[X] :=
      C (cubicSchinzelLeadCoeff 1 1 1 1 1) * X ^ 3 +
        C (cubicSchinzelLinCoeff 1 1 1 1) * X ^ 2 + C (3 * 1 + 2 * 1 * 1) * X - 1
    Q = 26 * X ^ 2 - 19 * X + 2 ∧ R_paper = 26 * X ^ 3 - 19 * X ^ 2 + 5 * X - 1 ∧
      R_paper.eval 1 = 11 ∧ (P.comp Q).eval 1 = 820 ∧ ¬ (11 : ℤ) ∣ 820 ∧
      ¬ R_paper ∣ P.comp Q ∧ cubicSchinzelFactor 1 1 1 1 1 ∣ P.comp Q := by
  intro P Q R_paper
  have hQ : Q = 26 * X ^ 2 - 19 * X + 2 := intPoly_eq_of_eval_eq fun x ↦ by
    simp only [Q, cubicSchinzelInner_eval, cubicSchinzelLeadCoeff_def, cubicSchinzelLinCoeff_def,
      eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]; ring
  have hR : R_paper = 26 * X ^ 3 - 19 * X ^ 2 + 5 * X - 1 := intPoly_eq_of_eval_eq fun x ↦ by
    simp only [R_paper, cubicSchinzelLeadCoeff_def, cubicSchinzelLinCoeff_def, eval_sub, eval_add,
      eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_ofNat]; ring
  have hReval : R_paper.eval 1 = 11 := by
    rw [hR]; norm_num [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
  have hPQeval : (P.comp Q).eval 1 = 820 := by
    rw [eval_comp, hQ]; dsimp [P]
    norm_num [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
  have h11 : ¬ (11 : ℤ) ∣ 820 := by norm_num
  have hnotdvd : ¬ R_paper ∣ P.comp Q :=
    poly_not_dvd_of_eval 1 (by rw [hReval, hPQeval]; exact h11)
  have hdvd : cubicSchinzelFactor 1 1 1 1 1 ∣ P.comp Q :=
    ⟨cubicSchinzelCofactor 1 1 1 1 1, by simpa [P, Q] using cubic_comp_schinzel_eq_mul 1 1 1 1 1⟩
  exact ⟨hQ, hR, hReval, hPQeval, h11, hnotdvd, hdvd⟩

/-- Even over `ℚ[X]` (up to any rational scalar `r` in `τ`), `R_paper` does not divide
`(X ^ 3 + X ^ 2 + X + 1).comp (cubicSchinzelInner 1 1 1 1 1)`. -/
theorem cubic_paper_factor_not_dvd_rat :
    ¬ Polynomial.map (Int.castRingHom ℚ) (26 * X ^ 3 - 19 * X ^ 2 + 5 * X - 1) ∣
      Polynomial.map (Int.castRingHom ℚ)
        ((X ^ 3 + X ^ 2 + X + 1).comp (cubicSchinzelInner 1 1 1 1 1)) := by
  set R_paper : ℤ[X] := 26 * X ^ 3 - 19 * X ^ 2 + 5 * X - 1
  set A : ℤ[X] := 676 * X ^ 3 - 988 * X ^ 2 + 413 * X - 12
  set B : ℤ[X] := -312 * X ^ 2 + 150 * X + 3
  have hrem : (X ^ 3 + X ^ 2 + X + 1).comp (cubicSchinzelInner 1 1 1 1 1) =
      R_paper * A + B := intPoly_eq_of_eval_eq fun x ↦ by
    simp only [eval_comp, cubicSchinzelInner_eval, cubicSchinzelLeadCoeff_def,
      cubicSchinzelLinCoeff_def, R_paper, A, B, eval_add, eval_sub, eval_mul, eval_neg, eval_pow,
      eval_X, eval_ofNat, eval_one]; ring
  rintro hdvd
  have hrem_q := congr_arg (Polynomial.map (Int.castRingHom ℚ)) hrem
  rw [Polynomial.map_add, Polynomial.map_mul] at hrem_q
  have hdvd_B : Polynomial.map (Int.castRingHom ℚ) R_paper ∣
      Polynomial.map (Int.castRingHom ℚ) B := by
    have hsub := dvd_sub hdvd (dvd_mul_right (Polynomial.map (Int.castRingHom ℚ) R_paper)
      (Polynomial.map (Int.castRingHom ℚ) A))
    rwa [hrem_q, add_sub_cancel_left] at hsub
  have hB_ne : Polynomial.map (Int.castRingHom ℚ) B ≠ 0 := fun h0 ↦ by
    have hc := congr_arg (fun F : ℚ[X] ↦ F.coeff 0) h0; simp [B] at hc
  have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd_B hB_ne
  have hR_deg : (Polynomial.map (Int.castRingHom ℚ) R_paper).natDegree = 3 := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    dsimp [R_paper]; compute_degree!
  have hB_deg : (Polynomial.map (Int.castRingHom ℚ) B).natDegree ≤ 2 :=
    le_trans Polynomial.natDegree_map_le (by dsimp [B]; compute_degree!)
  omega

/-! ### 3. Discriminant Formula and Derivative Sign in $\Delta'_{A'(l)}$ -/

/-- Line 184 of `main.tex` drops `a_r ^ 6` (`16384 ≠ 256` at `a_r = 2, b_r = 1, c_r = 0`). -/
theorem cubic_discriminant_dropped_lead_pow_ne :
    (∀ a_r b_r c_r : ℤ,
      64 * a_r ^ 6 * b_r ^ 2 - 192 * a_r ^ 6 * (4 * a_r * c_r - b_r ^ 2) =
        256 * a_r ^ 6 * (b_r ^ 2 - 3 * a_r * c_r)) ∧
      (64 : ℤ) * 2 ^ 6 * (4 * 1 ^ 2 - 12 * 2 * 0) = 16384 ∧
      (256 : ℤ) * (1 ^ 2 - 3 * 2 * 0) = 256 ∧
      (64 : ℤ) * 2 ^ 6 * (4 * 1 ^ 2 - 12 * 2 * 0) ≠ 256 * (1 ^ 2 - 3 * 2 * 0) :=
  ⟨fun _ _ _ ↦ by ring, by norm_num, by norm_num, by norm_num⟩

/-- For `R = cubicSchinzelFactor a b c d k`, `b_R ^ 2 - 3 * a_R * c_R` is quadratic in `k` with
leading coefficient `-256 * a ^ 6 * (3 * a * c - b ^ 2)`. -/
theorem cubicSchinzelFactor_discriminant_quad_eq (a b c d k : ℤ) :
    let R := cubicSchinzelFactor a b c d k
    R.coeff 2 ^ 2 - 3 * R.coeff 3 * R.coeff 1 =
      (-256 * a ^ 6 * (3 * a * c - b ^ 2)) * k ^ 2 +
        (2304 * a ^ 7 * d - 1024 * a ^ 6 * b * c + 256 * a ^ 5 * b ^ 3) * k +
        (384 * a ^ 6 * b * d + 256 * a ^ 6 * c ^ 2 - 320 * a ^ 5 * b ^ 2 * c +
          64 * a ^ 4 * b ^ 4) := by
  simp only [cubicSchinzelFactor_coeff_three, cubicSchinzelFactor_coeff_two,
    cubicSchinzelFactor_coeff_one]
  rw [cubicSchinzelLeadCoeff_def, cubicSchinzelLinCoeff_def]; ring

/-- For `P = X ^ 3 + 3 * X ^ 2 + X + 1`, `b_R ^ 2 - 3 * a_R * c_R = 1536 * k ^ 2 + 6144 * k + 3712
> 0` for all `k : ℕ`, refuting `main.tex` line 185. -/
theorem cubicSchinzelFactor_discriminant_pos_counterexample (k : ℕ) :
    let R := cubicSchinzelFactor 1 3 1 1 (k : ℤ)
    R.coeff 2 ^ 2 - 3 * R.coeff 3 * R.coeff 1 = 1536 * (k : ℤ) ^ 2 + 6144 * (k : ℤ) + 3712 ∧
      0 < R.coeff 2 ^ 2 - 3 * R.coeff 3 * R.coeff 1 := by
  have heq := cubicSchinzelFactor_discriminant_quad_eq 1 3 1 1 (k : ℤ)
  have hsim : (cubicSchinzelFactor 1 3 1 1 (k : ℤ)).coeff 2 ^ 2 -
      3 * (cubicSchinzelFactor 1 3 1 1 (k : ℤ)).coeff 3 *
        (cubicSchinzelFactor 1 3 1 1 (k : ℤ)).coeff 1 =
      1536 * (k : ℤ) ^ 2 + 6144 * (k : ℤ) + 3712 := by rw [heq]; ring
  exact ⟨hsim, by rw [hsim]; positivity⟩

/-- For `P = X ^ 3 + 3 * X ^ 2 + X + 1`, `A'(0) < 0` at `k = 2` in `ℤ`, and for all `k : ℕ`,
`a_R ≠ 0` and `A'(-b_R / (6 * a_R)) < 0` in `ℝ`. -/
theorem cubicSchinzelFactor_deriv_neg_counterexample :
    (let R := cubicSchinzelFactor 1 3 1 1 2
     let a_R := R.coeff 3; let b_R := R.coeff 2; let c_R := R.coeff 1
     0 < a_R ∧ 48 * a_R ^ 4 * 0 ^ 2 + 16 * a_R ^ 3 * b_R * 0 +
       4 * a_R ^ 2 * (4 * a_R * c_R - b_R ^ 2) < 0) ∧
      ∀ k : ℕ,
        let R := cubicSchinzelFactor 1 3 1 1 (k : ℤ)
        let a_R := R.coeff 3; let b_R := R.coeff 2; let c_R := R.coeff 1
        let l₀ : ℝ := -(b_R : ℝ) / (6 * (a_R : ℝ))
        a_R ≠ 0 ∧ 48 * (a_R : ℝ) ^ 4 * l₀ ^ 2 + 16 * (a_R : ℝ) ^ 3 * (b_R : ℝ) * l₀ +
          4 * (a_R : ℝ) ^ 2 * (4 * (a_R : ℝ) * (c_R : ℝ) - (b_R : ℝ) ^ 2) < 0 := by
  constructor
  · simp only [cubicSchinzelFactor_coeff_three, cubicSchinzelFactor_coeff_two,
      cubicSchinzelFactor_coeff_one, cubicSchinzelLeadCoeff_def, cubicSchinzelLinCoeff_def]
    norm_num
  · intro k
    have har_ne : (cubicSchinzelFactor 1 3 1 1 (k : ℤ)).coeff 3 ≠ 0 := by
      rw [cubicSchinzelFactor_coeff_three, cubicSchinzelLeadCoeff_def]
      rcases k with _ | _ | k
      · norm_num
      · norm_num
      · have hk2 : (2 : ℤ) ≤ ((k + 2 : ℕ) : ℤ) := by omega
        nlinarith
    refine ⟨har_ne, ?_⟩
    set R := cubicSchinzelFactor 1 3 1 1 (k : ℤ)
    set a_R : ℤ := R.coeff 3; set b_R : ℤ := R.coeff 2; set c_R : ℤ := R.coeff 1
    have har_r : (a_R : ℝ) ≠ 0 := Int.cast_ne_zero.mpr har_ne
    have hdisc_pos : (0 : ℝ) < (b_R : ℝ) ^ 2 - 3 * (a_R : ℝ) * (c_R : ℝ) := by
      exact_mod_cast (cubicSchinzelFactor_discriminant_pos_counterexample k).2
    have hid :
        48 * (a_R : ℝ) ^ 4 * (-(b_R : ℝ) / (6 * (a_R : ℝ))) ^ 2 +
            16 * (a_R : ℝ) ^ 3 * (b_R : ℝ) * (-(b_R : ℝ) / (6 * (a_R : ℝ))) +
            4 * (a_R : ℝ) ^ 2 * (4 * (a_R : ℝ) * (c_R : ℝ) - (b_R : ℝ) ^ 2) =
          -(16 / 3 : ℝ) * (a_R : ℝ) ^ 2 * ((b_R : ℝ) ^ 2 - 3 * (a_R : ℝ) * (c_R : ℝ)) := by
      field_simp [har_r]; ring
    rw [hid]
    have ha2_pos : (0 : ℝ) < (a_R : ℝ) ^ 2 := sq_pos_of_ne_zero har_r
    nlinarith

/-! ### 4. Quartic Case 1 and Case 2 Formula/Substitution Errors -/

/-- Line 235 of `main.tex` sets `p = e P(2k) + f` instead of `e Q(2l) + f` (`16 ∤ 69` for
`a = b = c = d = k = l = e = f = 1`). -/
theorem quartic_case1_wrong_mod_counterexample :
    let P : ℤ[X] := X ^ 3 + X ^ 2 + X + 1
    let Q : ℤ[X] := cubicSchinzelInner 1 1 1 1 1
    let R := cubicSchinzelFactor 1 1 1 1 1
    let A := cubicSchinzelLeadCoeff (R.coeff 3) (R.coeff 2) (R.coeff 1) (R.coeff 0) 1
    let B := -cubicSchinzelLinCoeff (R.coeff 3) (R.coeff 2) (R.coeff 1) 1
    let g : ℤ[X] := C A * X ^ 2 - C B * X + C (2 * 1)
    g.eval 0 = 2 ∧ 1 * Q.eval (g.eval 0) + 1 = 69 ∧ 1 * P.eval (2 * 1) + 1 = 16 ∧
      1 * Q.eval (g.eval 0) + 1 ≠ 1 * P.eval (2 * 1) + 1 ∧
      ¬ (1 * P.eval (2 * 1) + 1) ∣ (1 * Q.eval (g.eval 0) + 1) := by
  intro P Q R A B g
  have hg0 : g.eval 0 = 2 := by simp [g]
  have hQ2 : Q.eval 2 = 68 := by
    rw [show Q = cubicSchinzelInner 1 1 1 1 1 from rfl, cubicSchinzelInner_eval,
      cubicSchinzelLeadCoeff_def, cubicSchinzelLinCoeff_def]; norm_num
  have hP2 : P.eval (2 * 1) = 15 := by
    dsimp [P]; norm_num [eval_add, eval_pow, eval_X, eval_one]
  rw [hg0, hQ2, hP2]; norm_num

/-- Line 256 of `main.tex`: for `P₁ = X ^ 2 + X + 2` (`c₁ = 2`) and any `m ≥ 1`, the shifted
polynomial `P₃(x) = P₁((x + m) c₁) / c₁` has constant term `2 * m ^ 2 + m + 1 > 1`. -/
theorem quartic_case2_shift_const_term_gt_one {m : ℕ} (hm : 1 ≤ m) :
    let P₁ : ℤ[X] := X ^ 2 + X + 2
    let c₁ : ℤ := P₁.coeff 0
    let P₃ : ℤ[X] :=
      2 * X ^ 2 + C (4 * (m : ℤ) + 1) * X + C (2 * (m : ℤ) ^ 2 + (m : ℤ) + 1)
    P₁.comp (C c₁ * (X + C (m : ℤ))) = C c₁ * P₃ ∧
      P₃.coeff 0 = 2 * (m : ℤ) ^ 2 + (m : ℤ) + 1 ∧ 1 < P₃.coeff 0 := by
  intro P₁ c₁ P₃
  have hc₁ : c₁ = 2 := by dsimp [c₁, P₁]; norm_num
  have hcomp : P₁.comp (C c₁ * (X + C (m : ℤ))) = C c₁ * P₃ := intPoly_eq_of_eval_eq fun x ↦ by
    rw [hc₁]; simp [P₁, P₃]; ring
  have hcoeff0 : P₃.coeff 0 = 2 * (m : ℤ) ^ 2 + (m : ℤ) + 1 := by
    dsimp [P₃]; simp only [coeff_C_zero]; norm_num
  have hm1 : (1 : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hm
  exact ⟨hcomp, hcoeff0, by rw [hcoeff0]; nlinarith⟩

/-- Lines 262–266 of `main.tex` fail at `a = 2, b = 1, d = 1, e = 1, f = 2, l = 1, v = 9`. -/
theorem quartic_case2_eq_3_6_counterexample :
    let a : ℤ := 2; let b : ℤ := 1; let d : ℤ := 1; let e : ℤ := 1
    let f : ℤ := 2; let l : ℤ := 1
    let R : ℤ[X] := C a * X ^ 2 + C b * X + 1
    let Q : ℤ[X] := C d * X ^ 2 + C e * X + C f
    let v : ℤ := l * Q.eval f + 1
    v = 9 ∧ 0 + f + l * f * Q.eval (0 + f) = 18 ∧ 0 + v * R.eval 0 = 9 ∧
      0 + f + l * f * Q.eval (0 + f) ≠ 0 + v * R.eval 0 ∧
      a * l * f * 1 ^ 2 + (2 * a * l * f + l * f * b + 1) * 1 + l * f * Q.eval f + f ≠
        1 + f + l * f * Q.eval (1 + f) ∧
      d * v * 2 ^ 2 + (e * v + 1) * 2 + v * f ≠ 2 + v * R.eval 2 ∧
      d * v * 2 ^ 2 + (e * v + 1) * 2 + v * f ≠ 2 + v * f * R.eval 2 := by
  intro a b d e f l R Q v
  have hv : v = 9 := by
    dsimp [v, Q, l, d, e, f]; norm_num [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  simp only [hv]; dsimp [R, Q, a, b, d, e, f, l]
  norm_num [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one]

/-- Lines 279–280 of `main.tex`: `Q₂` fails to divide `Q(x + f + l f Q(x + f))`, `R₂ = x + v R`
fails to divide `R(x + v R)`, and the repaired `R₂` can satisfy `coeff 0 < leadingCoeff`. -/
theorem quartic_case2_Q2_R2_counterexamples :
    (let Q : ℤ[X] := X ^ 2 + X + 2
     let Q₂_paper : ℤ[X] := C 4 * X ^ 2 + C 19 * X + C 22
     Q₂_paper.eval 0 = 22 ∧ (Q.comp (X + C 2 + C 2 * Q.comp (X + C 2))).eval 0 = 344 ∧
       ¬ (22 : ℤ) ∣ 344 ∧ ¬ Q₂_paper ∣ Q.comp (X + C 2 + C 2 * Q.comp (X + C 2))) ∧
      (let R : ℤ[X] := X ^ 2 + X + 1
       let R₂_paper : ℤ[X] := X + C 2 * R
       R₂_paper.eval 1 = 7 ∧ (R.comp (X + C 2 * R)).eval 1 = 57 ∧
         ¬ (7 : ℤ) ∣ 57 ∧ ¬ R₂_paper ∣ R.comp (X + C 2 * R)) ∧
      (let R : ℤ[X] := C 2 * X ^ 2 + X + 1
       let R₂_rep : ℤ[X] := C 36 * X ^ 2 + C 30 * X + C 22
       R.comp (X + C (3 * 1) * R) = R * R₂_rep ∧ R₂_rep.natDegree = 2 ∧
         R₂_rep.coeff 0 = 22 ∧ R₂_rep.leadingCoeff = 36 ∧
           R₂_rep.coeff 0 < R₂_rep.leadingCoeff) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Q Q₂_paper
    have hQ2_0 : Q₂_paper.eval 0 = 22 := by
      dsimp [Q₂_paper]; norm_num [eval_add, eval_mul, eval_pow, eval_C, eval_X]
    have hQc_0 : (Q.comp (X + C 2 + C 2 * Q.comp (X + C 2))).eval 0 = 344 := by
      dsimp [Q]; norm_num [eval_comp, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]
    exact ⟨hQ2_0, hQc_0, by norm_num,
      poly_not_dvd_of_eval 0 (by rw [hQ2_0, hQc_0]; norm_num)⟩
  · intro R R₂_paper
    have hR2_1 : R₂_paper.eval 1 = 7 := by
      dsimp [R₂_paper, R]; norm_num [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one]
    have hRc_1 : (R.comp (X + C 2 * R)).eval 1 = 57 := by
      dsimp [R]; norm_num [eval_comp, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one,
        eval_ofNat]
    exact ⟨hR2_1, hRc_1, by norm_num,
      poly_not_dvd_of_eval 1 (by rw [hR2_1, hRc_1]; norm_num)⟩
  · intro R R₂_rep
    have hfact : R.comp (X + C (3 * 1) * R) = R * R₂_rep := intPoly_eq_of_eval_eq fun x ↦ by
      simp [R, R₂_rep]; ring
    have hdeg : R₂_rep.natDegree = 2 := by dsimp [R₂_rep]; compute_degree!
    have h0 : R₂_rep.coeff 0 = 22 := by
      dsimp [R₂_rep]; simp only [coeff_C_zero]; norm_num
    have hlc : R₂_rep.leadingCoeff = 36 := by
      rw [Polynomial.leadingCoeff, hdeg]; dsimp [R₂_rep]
      simp only [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
    exact ⟨hfact, hdeg, h0, hlc, by omega⟩

/-! ### 5. Theorem 3.9 Display Missing Factor `2` in $\psi_{4d}(m)$ -/

private lemma invCyclotomicPoly_eval_two_eq_complex {k : ℕ} (hk : 3 ≤ k) :
    (((invCyclotomicPoly k).eval 2 : ℤ) : ℂ) = (Polynomial.cyclotomic k ℂ).eval 1 := by
  have h := invCyclotomicPoly_eval_complex hk (z := (1 : ℂ)) one_ne_zero
  have h1 : (1 : ℂ) + (1 : ℂ)⁻¹ = Int.castRingHom ℂ 2 := by norm_num
  have h2 : (1 : ℂ) ^ (k.totient / 2) = 1 := one_pow _
  rw [h1, h2, mul_one, Polynomial.eval_map_apply, Int.coe_castRingHom] at h
  simpa using h

/-- Line 335 of `main.tex` omits the factor `2` in `ψ_{4d}(2m)`: at `P₁ = 6, m = 2`,
`∏_{d ∣ 6, Odd (6 / d)} ψ_{4d}(2) = 2 ≠ 2702 = 2 * T₂(T₃(2)) = ∏_{d ∣ 6, Odd (6 / d)} ψ_{4d}(4)`. -/
theorem chebyshev_prod_missing_two_counterexample :
    let S := (6 : ℕ).divisors.filter (fun d ↦ Odd (6 / d))
    S = {2, 6} ∧
      (∏ d ∈ S, (invCyclotomicPoly (4 * d)).eval 2) = 2 ∧
      2 * (Polynomial.Chebyshev.T ℤ 2).eval ((Polynomial.Chebyshev.T ℤ 3).eval 2) = 2702 ∧
      (∏ d ∈ S, (invCyclotomicPoly (4 * d)).eval 2) ≠
        2 * (Polynomial.Chebyshev.T ℤ 2).eval ((Polynomial.Chebyshev.T ℤ 3).eval 2) ∧
      (∏ d ∈ S, (invCyclotomicPoly (4 * d)).eval (2 * 2)) =
        2 * (Polynomial.Chebyshev.T ℤ 2).eval ((Polynomial.Chebyshev.T ℤ 3).eval 2) := by
  intro S
  have hS : S = {2, 6} := by decide
  have h8 : (invCyclotomicPoly 8).eval 2 = 2 := by
    apply Int.cast_injective (α := ℂ)
    rw [invCyclotomicPoly_eval_two_eq_complex (k := 8) (by decide)]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    simpa using Polynomial.eval_one_cyclotomic_prime_pow 2 (p := 2) (R := ℂ)
  have h24 : (invCyclotomicPoly 24).eval 2 = 1 := by
    apply Int.cast_injective (α := ℂ)
    rw [invCyclotomicPoly_eval_two_eq_complex (k := 24) (by decide)]
    have hne : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ 24 := fun {p} hp k hk ↦ by
      have hp2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
        (Nat.prime_two.dvd_of_dvd_pow (hk ▸ by norm_num : 2 ∣ p ^ k))
      have hp3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
        (Nat.prime_three.dvd_of_dvd_pow (hk ▸ by norm_num : 3 ∣ p ^ k))
      omega
    rw [Polynomial.eval_one_cyclotomic_not_prime_pow hne]; norm_num
  have hprod2 : (∏ d ∈ S, (invCyclotomicPoly (4 * d)).eval 2) = 2 := by
    rw [hS, Finset.prod_pair (by decide), show 4 * 2 = 8 by norm_num,
      show 4 * 6 = 24 by norm_num, h8, h24]; norm_num
  have hT3 : Polynomial.Chebyshev.T ℤ 3 = 4 * X ^ 3 - 3 * X := by
    rw [show (3 : ℤ) = 1 + 2 by norm_num, Polynomial.Chebyshev.T_add_two,
      show (1 : ℤ) + 1 = 2 by norm_num, Polynomial.Chebyshev.T_two, Polynomial.Chebyshev.T_one]
    ring
  have hT_val :
      2 * (Polynomial.Chebyshev.T ℤ 2).eval ((Polynomial.Chebyshev.T ℤ 3).eval 2) = 2702 := by
    rw [hT3, Polynomial.Chebyshev.T_two]
    norm_num [eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
  have hprod4 :
      (∏ d ∈ S, (invCyclotomicPoly (4 * d)).eval (2 * 2)) =
        2 * (Polynomial.Chebyshev.T ℤ 2).eval ((Polynomial.Chebyshev.T ℤ 3).eval 2) := by
    have hcomp :
        (Polynomial.Chebyshev.T ℤ 2).eval ((Polynomial.Chebyshev.T ℤ 3).eval 2) =
          (Polynomial.Chebyshev.T ℤ 6).eval 2 := by
      rw [← Polynomial.eval_comp, ← Polynomial.Chebyshev.T_mul]; norm_num
    have hfac := congr_arg (Polynomial.eval 2)
      (two_mul_chebyshevT_eq_prod_invCyclotomicPoly (n := 6) (by decide))
    simp only [eval_mul, eval_ofNat, eval_prod, eval_comp, eval_X] at hfac
    rw [hcomp]; exact hfac.symm
  exact ⟨hS, hprod2, hT_val, by rw [hprod2, hT_val]; norm_num, hprod4⟩

end

end Papers.arxiv_2503_07793
