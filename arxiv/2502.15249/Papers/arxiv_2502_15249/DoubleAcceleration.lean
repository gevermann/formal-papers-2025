module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Three-parameter
   generalizations of formulas due to Guillera", arXiv:2502.15249,
   https://arxiv.org/abs/2502.15249, DOI: https://doi.org/10.1007/s11139-026-01417-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15249.WilfTelescoping

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Double Acceleration and Repaired Theorem 2

Formalizes Subsection 3.1 (`\label{theoremdouble}`, `main.tex:606-656`) of Campbell
(`arXiv:2502.15249`), including Case 1 errata refutations (`main.tex:624, 643`), parameter
non-vacuity, and the repaired double-acceleration series identity.

## Main declarations

* `Papers.arxiv_2502_15249.not_summable_thm2TermLiteral`,
  `Papers.arxiv_2502_15249.not_hasSum_thm2TermLiteral`,
  `Papers.arxiv_2502_15249.theoremDouble_hypotheses_nonvacuous`,
  `Papers.arxiv_2502_15249.r4Literal_ne_double_step`: Case 1 refutations and non-vacuity.
* `Papers.arxiv_2502_15249.f_double_step`, `Papers.arxiv_2502_15249.r₄_eq_thm2Term_neg_one`,
  `Papers.arxiv_2502_15249.r₂_mul_thm2Term`, `Papers.arxiv_2502_15249.summable_thm2Term`,
  `Papers.arxiv_2502_15249.hasSum_thm2Term`, `Papers.arxiv_2502_15249.theoremDouble`:
  repaired double-step recursion, summability, and Theorem 2.

## Source correspondence

* `main.tex` (`arXiv:2502.15249`), Subsection 3.1 (`L606-656`).

## Formalization Notes

* `main.tex:624`: `thm2TermLiteral` diverges at `(1 / 2, 0, 3 / 2)` (repaired to `thm2Term`).
* `main.tex:643`: `r₄Literal` `+` sign repaired to `-` (`r₄`).
-/

public section

namespace Papers.arxiv_2502_15249

open Asymptotics Filter
open scoped Topology

/-! ### Gamma, Factorial, and Algebraic Helpers -/

private lemma gamma_add_nat_ne_zero {x : ℝ} (hx : Real.Gamma x ≠ 0) (k : ℕ) :
    Real.Gamma (x + (k : ℝ)) ≠ 0 := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have hxk : x + (k : ℝ) ≠ 0 :=
      fun h0 ↦ hx ((by linarith : x = -(k : ℝ)) ▸ Real.Gamma_neg_nat_eq_zero k)
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hxk]; exact mul_ne_zero hxk ih

private lemma gamma_shift_nat_ne_zero {x : ℝ} (y : ℝ) (hx : Real.Gamma x ≠ 0) (k : ℕ)
    (h : y = x + (k : ℝ)) : Real.Gamma y ≠ 0 := h ▸ gamma_add_nat_ne_zero hx k

private lemma gamma_ratio_isEquivalent (s₁ s₂ : ℝ) :
    (fun k : ℕ ↦ Real.Gamma ((k : ℝ) + 1 + s₁) / Real.Gamma ((k : ℝ) + 1 + s₂)) ~[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (s₁ - s₂) := by
  refine ((Real.isEquivalent_Gamma_natCast_add_one_add s₁).div
    (Real.isEquivalent_Gamma_natCast_add_one_add s₂)).congr_right ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfac : ((Nat.factorial k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [Pi.div_apply, mul_div_mul_right _ _ hfac, ← Real.rpow_sub hk_pos]

private lemma choose_two_mul_ge (m : ℕ) :
    2 ^ (2 * m) ≤ (2 * m + 1) * Nat.choose (2 * m) m := by
  calc 2 ^ (2 * m) = ∑ j ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) j :=
        (Nat.sum_range_choose _).symm
    _ ≤ ∑ _j ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) m := Finset.sum_le_sum fun j _ ↦ by
        simpa [Nat.mul_div_right m zero_lt_two] using Nat.choose_le_middle j (2 * m)
    _ = (2 * m + 1) * Nat.choose (2 * m) m := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private lemma factorial_sq_div_two_mul_factorial (m : ℕ) :
    ((Nat.factorial m : ℝ) * (Nat.factorial m : ℝ)) / (Nat.factorial (2 * m) : ℝ) ≤
      (2 * (m : ℝ) + 1) / (4 : ℝ) ^ m := by
  have hch_r : (Nat.choose (2 * m) m : ℝ) * (Nat.factorial m : ℝ) * (Nat.factorial m : ℝ) =
      (Nat.factorial (2 * m) : ℝ) := by exact_mod_cast
    (by simpa [show 2 * m - m = m by omega] using
      Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega) :
      Nat.choose (2 * m) m * Nat.factorial m * Nat.factorial m = Nat.factorial (2 * m))
  have hch_pos : (0 : ℝ) < (Nat.choose (2 * m) m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have heq : ((Nat.factorial m : ℝ) * (Nat.factorial m : ℝ)) /
      (Nat.factorial (2 * m) : ℝ) = ((Nat.choose (2 * m) m : ℝ))⁻¹ := by
    rw [div_eq_iff (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne', ← hch_r, mul_assoc,
      inv_mul_cancel_left₀ hch_pos.ne']
  rw [heq, inv_eq_one_div, div_le_div_iff₀ hch_pos (by positivity)]
  have h4 : (4 : ℝ) ^ m = ((2 ^ (2 * m) : ℕ) : ℝ) := by push_cast; rw [pow_mul]; norm_num
  linarith [show (4 : ℝ) ^ m ≤ (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) by
    rw [h4]; exact_mod_cast choose_two_mul_ge m]

/-! ### Case 1 Errata Refutations (`main.tex:624, 643`) -/

private lemma q1_literal_eval_alg (kr : ℝ) :
    -10 * (1 / 2 : ℝ) ^ 2 + 8 * (1 / 2) * 0 + 22 * (1 / 2) * kr + 14 * (1 / 2) * (3 / 2) +
        28 * (1 / 2) - 2 * 0 ^ 2 - 10 * 0 * kr - 6 * 0 * (3 / 2) - 12 * 0 - 13 * kr ^ 2 -
        16 * kr * (3 / 2) - 32 * kr - 5 * (3 / 2) ^ 2 - 20 * (3 / 2) - 20 =
      -(13 * kr ^ 2 + 45 * kr + 157 / 4) := by ring

private lemma s2_literal_eval_alg (kr : ℝ) :
    (-2 * (1 / 2 : ℝ) + kr + 3 / 2 + 2) ^ 5 * (2 * 0 + 3 * kr + 3 / 2 + 4) /
        (-(1 / 2) + 0 + 2 * kr + 3 / 2 + 3) ^ 4 =
      ((kr + 5 / 2) ^ 5 * (3 * kr + 11 / 2)) / (16 * (kr + 2) ^ 4) := by ring

private lemma neg_q1_add_s2_literal_bounds (k : ℕ) :
    (49 / 4 : ℝ) * (k : ℝ) ^ 2 + 42 * (k : ℝ) + 145 / 4 ≤
        -(q₁ (1 / 2) 0 (3 / 2) (k : ℤ) + s₂ (1 / 2) 0 (3 / 2) (k : ℤ)) ∧
      -(q₁ (1 / 2) 0 (3 / 2) (k : ℤ) + s₂ (1 / 2) 0 (3 / 2) (k : ℤ)) ≤
        13 * (k : ℝ) ^ 2 + 45 * (k : ℝ) + 157 / 4 := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hs2_eval : s₂ (1 / 2) 0 (3 / 2) (k : ℤ) =
      (((k : ℝ) + 5 / 2) ^ 5 * (3 * (k : ℝ) + 11 / 2)) / (16 * ((k : ℝ) + 2) ^ 4) := by
    rw [s₂_def]; exact_mod_cast s2_literal_eval_alg (k : ℝ)
  have hq1_eval : q₁ (1 / 2) 0 (3 / 2) (k : ℤ) =
      -(13 * (k : ℝ) ^ 2 + 45 * (k : ℝ) + 157 / 4) := by
    rw [q₁_def]; exact_mod_cast q1_literal_eval_alg (k : ℝ)
  have hs2_pos : 0 < s₂ (1 / 2) 0 (3 / 2) (k : ℤ) := by rw [hs2_eval]; positivity
  have hs2_le : s₂ (1 / 2) 0 (3 / 2) (k : ℤ) ≤ (3 / 4 : ℝ) * ((k : ℝ) + 2) ^ 2 := by
    rw [hs2_eval, div_le_iff₀ (by positivity)]
    have hpow4 : ((k : ℝ) + 5 / 2) ^ 4 ≤ (625 / 256 : ℝ) * ((k : ℝ) + 2) ^ 4 := by
      nlinarith [pow_le_pow_left₀ (by positivity)
        (by linarith : 4 * ((k : ℝ) + 5 / 2) ≤ 5 * ((k : ℝ) + 2)) 4]
    have hmul := mul_le_mul (mul_le_mul (by linarith : (k : ℝ) + 5 / 2 ≤ 5 / 4 * ((k : ℝ) + 2))
      hpow4 (by positivity) (by positivity))
      (by linarith : 3 * (k : ℝ) + 11 / 2 ≤ 3 * ((k : ℝ) + 2)) (by positivity) (by positivity)
    rw [← pow_succ'] at hmul
    nlinarith [show (0 : ℝ) ≤ ((k : ℝ) + 2) ^ 4 * ((k : ℝ) + 2) ^ 2 by positivity]
  rw [hq1_eval]
  constructor <;> linarith [show ((k : ℝ) + 2) ^ 2 = (k : ℝ) ^ 2 + 4 * k + 4 by ring]

private lemma literal_poch_pos (k : ℕ) :
    0 < pochhammer (5 / 2) (k : ℝ) ∧ 0 < pochhammer 2 (k : ℝ) ∧ 0 < pochhammer 3 (k : ℝ) ∧
      0 < pochhammer (1 / 2) ((k : ℝ) + 1) ∧ 0 < pochhammer ((k : ℝ) + 3) ((k : ℝ) + 1) :=
  ⟨pochhammer_pos (by norm_num) (by positivity), pochhammer_pos (by norm_num) (by positivity),
    pochhammer_pos (by norm_num) (by positivity), pochhammer_pos (by norm_num) (by positivity),
    pochhammer_pos (by positivity) (by positivity)⟩

private lemma thm2TermLiteral_abs_eq (k : ℕ) :
    |thm2TermLiteral (1 / 2) 0 (3 / 2) (k : ℤ)| = (243 / 4096 : ℝ) * (1 / 4 : ℝ) ^ k *
      (-(q₁ (1 / 2) 0 (3 / 2) (k : ℤ) + s₂ (1 / 2) 0 (3 / 2) (k : ℤ)) / (2 * ((k : ℝ) + 2))) *
      ((pochhammer (5 / 2) (k : ℝ)) ^ 5 /
        (pochhammer 2 (k : ℝ) * (pochhammer 3 (k : ℝ)) ^ 4)) *
      ((pochhammer (1 / 2) ((k : ℝ) + 1)) ^ 4 / pochhammer ((k : ℝ) + 3) ((k : ℝ) + 1)) := by
  have hnum_neg : 0 < -(q₁ (1 / 2) 0 (3 / 2) (k : ℤ) + s₂ (1 / 2) 0 (3 / 2) (k : ℤ)) := by
    have h0 : (0 : ℝ) < 49 / 4 * (k : ℝ) ^ 2 + 42 * (k : ℝ) + 145 / 4 := by positivity
    linarith [(neg_q1_add_s2_literal_bounds k).1]
  obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := literal_poch_pos k
  rw [thm2TermLiteral_eq, show s₁ (1 / 2) (3 / 2) = -243 / 4096 by rw [s₁_def]; norm_num,
    show q₂ (1 / 2) (3 / 2) (k : ℤ) = -(2 * ((k : ℝ) + 2)) by rw [q₂_def]; simp; ring,
    show (3 / 2 : ℝ) - 2 * (1 / 2) + 2 = 5 / 2 by norm_num,
    show (3 / 2 : ℝ) - 2 * (1 / 2) + 3 / 2 = 2 by norm_num,
    show (3 / 2 : ℝ) - 1 / 2 + 2 = 3 by norm_num,
    show ((k : ℤ) : ℝ) + 0 + 1 = (k : ℝ) + 1 by simp,
    show (3 / 2 : ℝ) + ((k : ℤ) : ℝ) - 1 / 2 + 2 = (k : ℝ) + 3 by simp; ring]
  simp only [Int.cast_natCast, zpow_natCast, abs_mul, abs_pow]
  rw [show |(-243 / 4096 : ℝ)| = 243 / 4096 by norm_num,
    show |(-1 / 4 : ℝ)| = 1 / 4 by norm_num, abs_div, abs_of_neg (neg_pos.mp hnum_neg),
    show |-(2 * ((k : ℝ) + 2))| = 2 * ((k : ℝ) + 2) by rw [abs_neg, abs_of_pos (by positivity)],
    abs_of_pos (by positivity), abs_of_pos (by positivity)]

private lemma literal_rat_poly_step (kr : ℝ) (hk0 : 0 ≤ kr) :
    (1 / 2 : ℝ) * (13 * kr ^ 2 + 45 * kr + 157 / 4) * (2 * (kr + 3)) ≤
      (49 / 4 * (kr + 1) ^ 2 + 42 * (kr + 1) + 145 / 4) * (2 * (kr + 2)) := by
  nlinarith [show (49 / 4 * (kr + 1) ^ 2 + 42 * (kr + 1) + 145 / 4) * (2 * (kr + 2)) -
        (1 / 2 : ℝ) * (13 * kr ^ 2 + 45 * kr + 157 / 4) * (2 * (kr + 3)) =
      23 / 2 * kr ^ 3 + 98 * kr ^ 2 + (1091 / 4) * kr + 977 / 4 by ring,
    show (0 : ℝ) ≤ 23 / 2 * kr ^ 3 + 98 * kr ^ 2 + (1091 / 4) * kr + 977 / 4 by positivity]

private lemma literal_bracket_step_alg (kr p1 p2 p3 p4 p5 : ℝ)
    (hp2 : p2 ≠ 0) (hp3 : p3 ≠ 0) (hp5 : p5 ≠ 0) (hk2 : kr + 2 ≠ 0) (hk3 : kr + 3 ≠ 0) :
    (1 / 4 : ℝ) *
        ((((kr + 5 / 2) * p1) ^ 5 / (((kr + 2) * p2) * ((kr + 3) * p3) ^ 4)) *
          (((kr + 3 / 2) * p4) ^ 4 /
            ((2 * (kr + 5 / 2)) * (2 * (kr + 2)) / (kr + 3) * p5))) =
      (((kr + 5 / 2) ^ 4 * (kr + 3 / 2) ^ 4) / (16 * (kr + 2) ^ 2 * (kr + 3) ^ 3)) *
        ((p1 ^ 5 / (p2 * p3 ^ 4)) * (p4 ^ 4 / p5)) := by
  field_simp; ring

private lemma literal_combine_alg (B q R0 R1 T0a T0b T1a T1b : ℝ)
    (h : (B * q * ((1 / 2 : ℝ) * R0)) * (4 * (T0a * T0b)) ≤
      (B * q * R1) * ((1 / 4 : ℝ) * (T1a * T1b))) :
    2 * (B * q * R0 * T0a * T0b) ≤ B * ((1 / 4 : ℝ) * q) * R1 * T1a * T1b := by
  linarith [show 2 * (B * q * R0 * T0a * T0b) =
      (B * q * ((1 / 2 : ℝ) * R0)) * (4 * (T0a * T0b)) by ring,
    show B * ((1 / 4 : ℝ) * q) * R1 * T1a * T1b = (B * q * R1) * ((1 / 4 : ℝ) * (T1a * T1b)) by
      ring]

private lemma thm2TermLiteral_ratio_ge_two (k : ℕ) (hk : 3 ≤ k) :
    2 * |thm2TermLiteral (1 / 2) 0 (3 / 2) (k : ℤ)| ≤
      |thm2TermLiteral (1 / 2) 0 (3 / 2) ((k + 1 : ℕ) : ℤ)| := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := literal_poch_pos k
  have hadd : ∀ x : ℝ, 0 < x →
      pochhammer x ((k + 1 : ℕ) : ℝ) = ((k : ℝ) + x) * pochhammer x (k : ℝ) := fun x hx ↦ by
    rw [Nat.cast_succ, pochhammer_add_one_right _ _ (by positivity)]; ring_nf
  have hs4 : pochhammer (1 / 2) (((k + 1 : ℕ) : ℝ) + 1) =
      ((k : ℝ) + 3 / 2) * pochhammer (1 / 2) ((k : ℝ) + 1) := by
    rw [Nat.cast_succ, show (k : ℝ) + 1 + 1 = ((k : ℝ) + 1) + 1 by ring,
      pochhammer_add_one_right _ _ (by positivity)]; ring_nf
  have hs5 : pochhammer (((k + 1 : ℕ) : ℝ) + 3) (((k + 1 : ℕ) : ℝ) + 1) =
      (2 * ((k : ℝ) + 5 / 2)) * (2 * ((k : ℝ) + 2)) / ((k : ℝ) + 3) *
        pochhammer ((k : ℝ) + 3) ((k : ℝ) + 1) := by
    have hl := pochhammer_add_one_left ((k : ℝ) + 3) ((k : ℝ) + 1)
    have hr := pochhammer_add_one_right ((k : ℝ) + 3) ((k : ℝ) + 1) (by positivity)
    rw [show (k : ℝ) + 3 + 1 = (k : ℝ) + 4 by ring] at hl
    rw [show (k : ℝ) + 3 + ((k : ℝ) + 1) = 2 * ((k : ℝ) + 2) by ring] at hr
    rw [Nat.cast_succ, show (k : ℝ) + 1 + 3 = (k : ℝ) + 4 by ring,
      pochhammer_add_one_right _ _ (by positivity),
      show pochhammer ((k : ℝ) + 4) ((k : ℝ) + 1) =
        (2 * ((k : ℝ) + 2)) / ((k : ℝ) + 3) * pochhammer ((k : ℝ) + 3) ((k : ℝ) + 1) by
        rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm]; exact hl.symm.trans hr]
    ring
  have hrat : (1 / 2 : ℝ) * (-(q₁ (1 / 2) 0 (3 / 2) (k : ℤ) + s₂ (1 / 2) 0 (3 / 2) (k : ℤ)) /
        (2 * ((k : ℝ) + 2))) ≤
      -(q₁ (1 / 2) 0 (3 / 2) ((k + 1 : ℕ) : ℤ) +
        s₂ (1 / 2) 0 (3 / 2) ((k + 1 : ℕ) : ℤ)) / (2 * (((k + 1 : ℕ) : ℝ) + 2)) := by
    have hb0 := (neg_q1_add_s2_literal_bounds k).2
    have hb1 := (neg_q1_add_s2_literal_bounds (k + 1)).1
    simp only [Nat.cast_add, Nat.cast_one] at hb1 ⊢
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hb0 (by positivity : 0 ≤ 2 * ((k : ℝ) + 3)),
      mul_le_mul_of_nonneg_right hb1 (by positivity : 0 ≤ 2 * ((k : ℝ) + 2)),
      literal_rat_poly_step (k : ℝ) (Nat.cast_nonneg k)]
  have hbr_ge : (4 : ℝ) ≤ (((k : ℝ) + 5 / 2) ^ 4 * ((k : ℝ) + 3 / 2) ^ 4) /
      (16 * ((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 3) ^ 3) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 81 * ((k : ℝ) + 2) ^ 2 ≤ 100 * ((k : ℝ) + 3 / 2) ^ 2 := by nlinarith
    have h2 : 1331 * ((k : ℝ) + 3) ^ 3 ≤ 1728 * ((k : ℝ) + 5 / 2) ^ 3 := by
      nlinarith [pow_le_pow_left₀ (by positivity)
        (by linarith : 11 * ((k : ℝ) + 3) ≤ 12 * ((k : ℝ) + 5 / 2)) 3]
    nlinarith [mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity))
      (by nlinarith : (891 / 8 : ℝ) ≤ ((k : ℝ) + 5 / 2) * ((k : ℝ) + 3 / 2) ^ 2)
      (by positivity) (by positivity)]
  have hstep := mul_le_mul_of_nonneg_right hbr_ge (by positivity : 0 ≤
    (pochhammer (5 / 2) (k : ℝ) ^ 5 / (pochhammer 2 (k : ℝ) * pochhammer 3 (k : ℝ) ^ 4)) *
      (pochhammer (1 / 2) ((k : ℝ) + 1) ^ 4 / pochhammer ((k : ℝ) + 3) ((k : ℝ) + 1)))
  rw [← literal_bracket_step_alg _ _ _ _ _ _ hp2.ne' hp3.ne' hp5.ne'
    (by positivity) (by positivity), ← hadd (5 / 2) (by norm_num),
    ← hadd 2 (by norm_num), ← hadd 3 (by norm_num), ← hs4, ← hs5] at hstep
  have hrat_nn : 0 ≤ -(q₁ (1 / 2) 0 (3 / 2) (k : ℤ) + s₂ (1 / 2) 0 (3 / 2) (k : ℤ)) /
      (2 * ((k : ℝ) + 2)) :=
    div_nonneg ((by positivity : (0 : ℝ) ≤ 49 / 4 * (k : ℝ) ^ 2 + 42 * (k : ℝ) + 145 / 4).trans
      (neg_q1_add_s2_literal_bounds k).1) (by positivity)
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hrat
      (by positivity : 0 ≤ (243 / 4096 : ℝ) * (1 / 4 : ℝ) ^ k)) hstep (by positivity)
    (mul_nonneg (by positivity) (by linarith [hrat_nn]))
  rw [thm2TermLiteral_abs_eq k, thm2TermLiteral_abs_eq (k + 1), pow_succ' (1 / 4 : ℝ) k]
  exact literal_combine_alg _ _ _ _ _ _ _ _ hprod

/-- Case 1 erratum refutation (`main.tex:624`): the literal printed Theorem 2 series with a
single denominator parameter `n + j - a + 2` in the second hypergeometric bracket diverges at
`(a, b, n) = (1 / 2, 0, 3 / 2)`. -/
theorem not_summable_thm2TermLiteral :
    ¬ Summable (fun k : ℕ ↦ thm2TermLiteral (1 / 2) 0 (3 / 2) ((k : ℤ) - 1)) := by
  intro hsum
  have ht0 : Tendsto (fun m : ℕ ↦ |thm2TermLiteral (1 / 2) 0 (3 / 2) (m : ℤ)|) atTop (𝓝 0) := by
    have ht := hsum.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
    simp only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at ht
    simpa only [abs_zero] using ht.abs
  have h3_pos : 0 < |thm2TermLiteral (1 / 2) 0 (3 / 2) ((3 : ℕ) : ℤ)| := by
    rw [thm2TermLiteral_abs_eq 3]
    have hq : 0 < -(q₁ (1 / 2) 0 (3 / 2) ((3 : ℕ) : ℤ) +
        s₂ (1 / 2) 0 (3 / 2) ((3 : ℕ) : ℤ)) := by
      have hb := (neg_q1_add_s2_literal_bounds 3).1; norm_num at hb; linarith
    obtain ⟨h1, h2, h3, h4, h5⟩ := literal_poch_pos 3; positivity
  have hge : ∀ d : ℕ, |thm2TermLiteral (1 / 2) 0 (3 / 2) ((3 : ℕ) : ℤ)| ≤
      |thm2TermLiteral (1 / 2) 0 (3 / 2) ((d + 3 : ℕ) : ℤ)| := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      linarith [thm2TermLiteral_ratio_ge_two (d + 3) (by omega),
        abs_nonneg (thm2TermLiteral (1 / 2) 0 (3 / 2) ((d + 3 : ℕ) : ℤ))]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht0 _ h3_pos
  have hlt := hN (N + 3) (by omega); rw [Real.dist_eq, sub_zero, abs_abs] at hlt
  exact (hlt.trans_le (hge N)).false

/-- Case 1 erratum refutation (`main.tex:624`): the literal printed Theorem 2 series has no
`HasSum` limit at `(a, b, n) = (1 / 2, 0, 3 / 2)`. -/
theorem not_hasSum_thm2TermLiteral (y : ℝ) :
    ¬ HasSum (fun k : ℕ ↦ thm2TermLiteral (1 / 2) 0 (3 / 2) ((k : ℤ) - 1)) y :=
  fun hy ↦ not_summable_thm2TermLiteral hy.summable

/-- Joint non-vacuity of the Theorem 2 parameter and Gamma non-vanishing hypotheses at
`(a, b, n) = (1 / 2, 0, 3 / 2)`. -/
theorem theoremDouble_hypotheses_nonvacuous :
    ∃ a b n : ℝ, a < (2 * n + 1) / 4 ∧ Real.Gamma a ≠ 0 ∧ Real.Gamma (a + b) ≠ 0 ∧
      Real.Gamma (1 + n - a) ≠ 0 ∧ Real.Gamma (1 + n - a + b) ≠ 0 :=
  ⟨1 / 2, 0, 3 / 2, by norm_num,
    (Real.Gamma_pos_of_pos (by norm_num)).ne', (Real.Gamma_pos_of_pos (by norm_num)).ne',
    (Real.Gamma_pos_of_pos (by norm_num)).ne', (Real.Gamma_pos_of_pos (by norm_num)).ne'⟩

/-! ### Repaired Double-Step Identity and Termwise Matching -/

/-- Repaired double-step recursion (`main.tex:643-647`):
`f(a, b, n) = r₄(a, b, n) + r₂(a, n) * f(a, b + 1, n + 1)`. -/
theorem f_double_step {a b n : ℝ} (ha : a < (2 * n + 1) / 4)
    (hGab : Real.Gamma (a + b) ≠ 0) (hGna : Real.Gamma (1 + n - a) ≠ 0) :
    f a b n = r₄ a b n + r₂ a n * f a (b + 1) (n + 1) := by
  have hb := f_b_succ (a := a) (b := b) (n := n + 1) (by linarith)
  rw [r₄_def, f_add_one_eq_r₁_add_r₂_mul ha hGab hGna,
    show f a b (n + 1) = f a (b + 1) (n + 1) - r₃ a b (n + 1) by
      linarith [r₃_eq_neg_F_zero a b (n + 1)]]
  ring

/-- Case 1 erratum refutation (`main.tex:643`): the literal printed `+` sign in `r₄Literal`
falsifies the double-step identity at `(a, b, n) = (1 / 2, 1, 3 / 2)`. -/
theorem r4Literal_ne_double_step :
    f (1 / 2) 1 (3 / 2) ≠
      r₄Literal (1 / 2) 1 (3 / 2) + r₂ (1 / 2) (3 / 2) * f (1 / 2) 2 (5 / 2) := by
  have hstep := f_double_step (a := 1 / 2) (b := 1) (n := 3 / 2)
    (by norm_num) (Real.Gamma_pos_of_pos (by norm_num)).ne'
    (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [show (1 : ℝ) + 1 = 2 by norm_num, show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] at hstep
  intro heq
  have hdiff : r₂ (1 / 2) (3 / 2) * r₃ (1 / 2) 1 (5 / 2) = 0 := by
    rw [hstep, r₄_def, r₄Literal_def] at heq; linarith
  refine mul_ne_zero (by rw [r₂_def, p₁_def, p₂_def]; norm_num) (by
    rw [r₃_def, hypergeomBracket_four_four,
      pochhammer_one (by norm_num) (Real.Gamma_pos_of_pos (by norm_num)).ne',
      show (5 / 2 : ℝ) - 1 / 2 + 1 = 3 by norm_num,
      pochhammer_one (by norm_num) (Real.Gamma_pos_of_pos (by norm_num)).ne']; norm_num) hdiff

private lemma q1_neg_one_alg (a b n : ℝ) :
    -10 * a ^ 2 + 8 * a * b + 22 * a * (-1 : ℝ) + 14 * a * n + 28 * a - 2 * b ^ 2 -
        10 * b * (-1 : ℝ) - 6 * b * n - 12 * b - 13 * (-1 : ℝ) ^ 2 - 16 * (-1 : ℝ) * n -
        32 * (-1 : ℝ) - 5 * n ^ 2 - 20 * n - 20 =
      -(10 * a ^ 2 - 8 * a * b - 14 * a * n - 6 * a + 2 * b ^ 2 + 6 * b * n + 2 * b +
        5 * n ^ 2 + 4 * n + 1) := by ring

private lemma s2_neg_one_alg (a b n : ℝ) :
    (-2 * a + (-1 : ℝ) + n + 2) ^ 5 * (2 * b + 3 * (-1 : ℝ) + n + 4) /
        (-a + b + 2 * (-1 : ℝ) + n + 3) ^ 4 =
      (-2 * a + n + 1) ^ 5 * (n + 1 + 2 * b) / (1 + n - a + b) ^ 4 := by ring

private lemma r4_neg_one_alg (u v w vb Q₀ L A P₁ : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hvb : vb ≠ 0) (hP₁ : P₁ ≠ 0) :
    -(A ^ 4 / P₁ ^ 4 * (v ^ 4 * Q₀)) / (2 * w * v ^ 4) -
        u ^ 5 / (2 * w * v ^ 4) * (-(A ^ 4 / (vb * P₁ / v) ^ 4) * L) =
      u ^ 5 / (4 * w * v ^ 4) * (-4) * ((-Q₀ + u ^ 5 * L / vb ^ 4) / w) *
        ((u⁻¹) ^ 5 / ((-w / 2)⁻¹ * (v⁻¹) ^ 4)) * (A ^ 4 / P₁ ^ 4) := by
  field_simp; ring

/-- Base-term matching: `r₄ a b n = thm2Term a b n (-1)` for `a < (2 * n + 1) / 4`,
`Γ(1 + n - a) ≠ 0`, and `Γ(1 + n - a + b) ≠ 0`. -/
theorem r₄_eq_thm2Term_neg_one {a b n : ℝ} (ha : a < (2 * n + 1) / 4)
    (hGna : Real.Gamma (1 + n - a) ≠ 0) (hGnab : Real.Gamma (1 + n - a + b) ≠ 0) :
    r₄ a b n = thm2Term a b n (-1) := by
  have hv_ne : 1 + n - a ≠ 0 := fun h0 ↦ hGna (by rw [h0, Real.Gamma_zero])
  have hvb_ne : 1 + n - a + b ≠ 0 := fun h0 ↦ hGnab (by rw [h0, Real.Gamma_zero])
  have hP₁_ne : pochhammer (1 + n - a) b ≠ 0 :=
    pochhammer_ne_zero hGna (by simpa [add_assoc] using hGnab)
  have hpoch_shift : pochhammer (n - a + 2) b =
      (1 + n - a + b) * pochhammer (1 + n - a) b / (1 + n - a) := by
    have h1 := pochhammer_add_one_right (1 + n - a) b hvb_ne
    have h2 := pochhammer_add_one_left (1 + n - a) b
    rw [show 1 + n - a + 1 = n - a + 2 by ring] at h2; rw [eq_div_iff hv_ne]; linarith
  have hp_neg1_a : pochhammer (n - 2 * a + 2) (-1) = (-2 * a + n + 1)⁻¹ := by
    rw [pochhammer_neg_one (Real.Gamma_pos_of_pos (by linarith)).ne',
      show n - 2 * a + 2 - 1 = -2 * a + n + 1 by ring]
  have hp_neg1_b : pochhammer (n - 2 * a + 3 / 2) (-1) = (-(4 * a - 2 * n - 1) / 2)⁻¹ := by
    rw [pochhammer_neg_one (Real.Gamma_pos_of_pos (by linarith)).ne',
      show n - 2 * a + 3 / 2 - 1 = -(4 * a - 2 * n - 1) / 2 by ring]
  have hp_neg1_c : pochhammer (n - a + 2) (-1) = (1 + n - a)⁻¹ := by
    rw [pochhammer_neg_one (gamma_shift_nat_ne_zero (n - a + 2) hGna 1 (by push_cast; ring)),
      show n - a + 2 - 1 = 1 + n - a by ring]
  rw [r₄_def, r₁_def, G_eq, r₂_def, p₁_def, p₂_def, r₃_def, hypergeomBracket_four_four,
    thm2Term_eq, s₁_def, q₁_def, q₂_def, s₂_def]
  simp only [Nat.cast_zero, zero_add, Int.reduceNeg, Int.cast_neg, Int.cast_one]
  rw [q1_neg_one_alg, s2_neg_one_alg, hp_neg1_a, hp_neg1_b, hp_neg1_c,
    show n + 1 - a + 1 = n - a + 2 by ring, hpoch_shift,
    show (a - n - 1 : ℝ) ^ 4 = (1 + n - a) ^ 4 by ring,
    show -(2 * a - n - 1) ^ 5 = (-2 * a + n + 1) ^ 5 by ring,
    show (-1 / 4 : ℝ) ^ (-1 : ℤ) = -4 by norm_num, show (-1 : ℝ) + b + 1 = b by ring,
    show 4 * a - 2 * (-1 : ℝ) - 2 * n - 3 = 4 * a - 2 * n - 1 by ring,
    show n + (-1 : ℝ) - a + 2 = 1 + n - a by ring, show (-a + n + 1 : ℝ) = 1 + n - a by ring]
  simp only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero]
  exact r4_neg_one_alg _ _ _ _ _ _ _ _ (by linarith) hv_ne (by linarith) hvb_ne hP₁_ne

private lemma q1_shift_alg (a b n jr : ℝ) :
    -10 * a ^ 2 + 8 * a * (b + 1) + 22 * a * jr + 14 * a * (n + 1) + 28 * a -
        2 * (b + 1) ^ 2 - 10 * (b + 1) * jr - 6 * (b + 1) * (n + 1) - 12 * (b + 1) -
        13 * jr ^ 2 - 16 * jr * (n + 1) - 32 * jr - 5 * (n + 1) ^ 2 - 20 * (n + 1) - 20 =
      -10 * a ^ 2 + 8 * a * b + 22 * a * (jr + 1) + 14 * a * n + 28 * a - 2 * b ^ 2 -
        10 * b * (jr + 1) - 6 * b * n - 12 * b - 13 * (jr + 1) ^ 2 - 16 * (jr + 1) * n -
        32 * (jr + 1) - 5 * n ^ 2 - 20 * n - 20 := by ring

private lemma s2_shift_alg (a b n jr : ℝ) :
    (-2 * a + jr + (n + 1) + 2) ^ 5 * (2 * (b + 1) + 3 * jr + (n + 1) + 4) /
        (-a + (b + 1) + 2 * jr + (n + 1) + 3) ^ 4 =
      (-2 * a + (jr + 1) + n + 2) ^ 5 * (2 * b + 3 * (jr + 1) + n + 4) /
        (-a + b + 2 * (jr + 1) + n + 3) ^ 4 := by ring

private lemma r2_mul_thm2Term_alg (u₁ u₂ v₁ v₂ w₁ w₂ pow4 rat P₁ P₂ P₃ B : ℝ)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hP₂ : P₂ ≠ 0) (hP₃ : P₃ ≠ 0) :
    (u₁ ^ 5 / (2 * w₁ * v₁ ^ 4)) *
        ((u₂ ^ 5 / (4 * w₂ * v₂ ^ 4)) * pow4 * rat * (P₁ ^ 5 / (P₂ * P₃ ^ 4)) * B) =
      (u₁ ^ 5 / (4 * w₁ * v₁ ^ 4)) * (pow4 * (-1 / 4)) * rat *
        ((u₂ * P₁) ^ 5 / ((-w₂ / 2 * P₂) * (v₂ * P₃) ^ 4)) * B := by
  field_simp; ring

/-- Shift matching: `r₂ a n * thm2Term a (b + 1) (n + 1) j = thm2Term a b n (j + 1)`
for `-1 ≤ j` whenever `a < (2 * n + 1) / 4` and `Γ(1 + n - a) ≠ 0`. -/
theorem r₂_mul_thm2Term {a b n : ℝ} (ha : a < (2 * n + 1) / 4)
    (hGna : Real.Gamma (1 + n - a) ≠ 0) (j : ℤ) (hj : -1 ≤ j) :
    r₂ a n * thm2Term a (b + 1) (n + 1) j = thm2Term a b n (j + 1) := by
  have hv₁_ne : 1 + n - a ≠ 0 := fun h0 ↦ hGna (by rw [h0, Real.Gamma_zero])
  have hv₂_ne : n - a + 2 ≠ 0 := fun h0 ↦
    gamma_shift_nat_ne_zero (n - a + 2) hGna 1 (by push_cast; ring) (by rw [h0, Real.Gamma_zero])
  have hP₂_ne : pochhammer (n - 2 * a + 5 / 2) (j : ℝ) ≠ 0 := (pochhammer_pos (by linarith)
    (by linarith [(by exact_mod_cast hj : (-1 : ℝ) ≤ j)])).ne'
  rw [r₂_def, p₁_def, p₂_def, thm2Term_eq, thm2Term_eq, s₁_def, s₁_def,
    show q₁ a (b + 1) (n + 1) j = q₁ a b n (j + 1) by
      rw [q₁_def, q₁_def, Int.cast_add, Int.cast_one]; exact q1_shift_alg a b n (j : ℝ),
    show q₂ a (n + 1) j = q₂ a n (j + 1) by rw [q₂_def, q₂_def, Int.cast_add, Int.cast_one]; ring,
    show s₂ a (b + 1) (n + 1) j = s₂ a b n (j + 1) by
      rw [s₂_def, s₂_def, Int.cast_add, Int.cast_one]; exact s2_shift_alg a b n (j : ℝ),
    zpow_add₀ (by norm_num : (-1 / 4 : ℝ) ≠ 0) j 1, zpow_one, Int.cast_add, Int.cast_one,
    show pochhammer (n - 2 * a + 2) ((j : ℝ) + 1) =
      (-2 * a + n + 2) * pochhammer (n - 2 * a + 3) (j : ℝ) by
      rw [pochhammer_add_one_left, show n - 2 * a + 2 + 1 = n - 2 * a + 3 by ring,
        show n - 2 * a + 2 = -2 * a + n + 2 by ring],
    show pochhammer (n - 2 * a + 3 / 2) ((j : ℝ) + 1) =
      (-(4 * a - 2 * n - 3) / 2) * pochhammer (n - 2 * a + 5 / 2) (j : ℝ) by
      rw [pochhammer_add_one_left, show n - 2 * a + 3 / 2 + 1 = n - 2 * a + 5 / 2 by ring,
        show n - 2 * a + 3 / 2 = -(4 * a - 2 * n - 3) / 2 by ring],
    show pochhammer (n - a + 2) ((j : ℝ) + 1) = (n - a + 2) * pochhammer (n - a + 3) (j : ℝ) by
      rw [pochhammer_add_one_left, show n - a + 2 + 1 = n - a + 3 by ring],
    show (n + 1 - 2 * a + 2 : ℝ) = n - 2 * a + 3 by ring,
    show (n + 1 - 2 * a + 3 / 2 : ℝ) = n - 2 * a + 5 / 2 by ring,
    show (n + 1 + (j : ℝ) - a + 2 : ℝ) = n + ((j : ℝ) + 1) - a + 2 by ring,
    show (j : ℝ) + (b + 1) + 1 = (j : ℝ) + 1 + b + 1 by ring,
    show (-2 * a + (n + 1) + 1 : ℝ) = -2 * a + n + 2 by ring,
    show 4 * a - 2 * (n + 1) - 1 = 4 * a - 2 * n - 3 by ring,
    show (-a + (n + 1) + 1 : ℝ) = n - a + 2 by ring,
    show -(2 * a - n - 1) ^ 5 = (-2 * a + n + 1) ^ 5 by ring,
    show 2 * (4 * a - 2 * n - 1) * (a - n - 1) ^ 4 =
      2 * (4 * a - 2 * n - 1) * (1 + n - a) ^ 4 by ring,
    show (n + 1 - a + 2 : ℝ) = n - a + 3 by ring, show (-a + n + 1 : ℝ) = 1 + n - a by ring]
  by_cases hP₃ : pochhammer (n - a + 3) (j : ℝ) = 0
  · simp [hP₃]
  · exact r2_mul_thm2Term_alg _ _ _ _ _ _ _ _ _ _ _ _
      hv₁_ne hv₂_ne (by linarith) (by linarith) hP₂_ne hP₃

/-! ### Convergence of the Repaired Series (`summable_thm2Term`) -/

private lemma gamma_double_ratio_isEquivalent (s₁ s₂ s₃ : ℝ) :
    (fun m : ℕ ↦ Real.Gamma ((m : ℝ) + 1 + s₁) * Real.Gamma ((m : ℝ) + 1 + s₂) /
        Real.Gamma (2 * (m : ℝ) + 1 + s₃)) ~[atTop]
      fun m : ℕ ↦ (2 : ℝ) ^ (-s₃) * (m : ℝ) ^ (s₁ + s₂ - s₃) *
        (((Nat.factorial m : ℝ) * (Nat.factorial m : ℝ)) / (Nat.factorial (2 * m) : ℝ)) := by
  have h3 := (Real.isEquivalent_Gamma_natCast_add_one_add s₃).comp_tendsto
    (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩ :
      Tendsto (fun m ↦ 2 * m) atTop atTop)
  refine ((((Real.isEquivalent_Gamma_natCast_add_one_add s₁).mul
    (Real.isEquivalent_Gamma_natCast_add_one_add s₂)).div h3).congr_left
      (Eventually.of_forall fun m ↦ ?_)).congr_right ?_
  · simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
    rw [Real.mul_rpow (by norm_num) hm_pos.le, Real.rpow_sub hm_pos, Real.rpow_add hm_pos,
      Real.rpow_neg (by norm_num)]
    field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) s₃).ne',
      (Real.rpow_pos_of_pos hm_pos s₃).ne',
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))]

private lemma gamma_double_ratio_isBigO (s₁ s₂ s₃ : ℝ) (hs : s₁ + s₂ - s₃ = -1) :
    (fun m : ℕ ↦ Real.Gamma ((m : ℝ) + 1 + s₁) * Real.Gamma ((m : ℝ) + 1 + s₂) /
        Real.Gamma (2 * (m : ℝ) + 1 + s₃)) =O[atTop]
      fun m : ℕ ↦ (2 * (m : ℝ) + 1) * (1 / 4 : ℝ) ^ m := by
  refine (gamma_double_ratio_isEquivalent s₁ s₂ s₃).isBigO.trans
    (isBigO_iff.mpr ⟨(2 : ℝ) ^ (-s₃), ?_⟩)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hm_inv : (m : ℝ) ^ (s₁ + s₂ - s₃) ≤ 1 := by
    rw [hs, Real.rpow_neg_one]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hm)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc (2 : ℝ) ^ (-s₃) * (m : ℝ) ^ (s₁ + s₂ - s₃) *
        (((Nat.factorial m : ℝ) * (Nat.factorial m : ℝ)) / (Nat.factorial (2 * m) : ℝ))
      ≤ (2 : ℝ) ^ (-s₃) * 1 * ((2 * (m : ℝ) + 1) / (4 : ℝ) ^ m) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hm_inv (Real.rpow_pos_of_pos (by norm_num) _).le)
          (factorial_sq_div_two_mul_factorial m) (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (-s₃) * ((2 * (m : ℝ) + 1) * (1 / 4 : ℝ) ^ m) := by
        rw [mul_one, one_div, inv_pow, div_eq_mul_inv]

private lemma thm2Term_nat_alg (s p4 q g1 g2 g3 gm1 gmh gm2 gma g2m ga : ℝ)
    (hg1 : g1 ≠ 0) (hg2 : g2 ≠ 0) (hg3 : g3 ≠ 0)
    (hgmh : gmh ≠ 0) (hgm2 : gm2 ≠ 0) (hg2m : g2m ≠ 0) :
    s * p4 * q * ((gm1 / g1) ^ 5 / (gmh / g2 * (gm2 / g3) ^ 4)) *
        ((gma / ga) ^ 4 / (g2m / gm2) ^ 4) =
      s * (g2 * g3 ^ 4 / g1 ^ 5) * (ga⁻¹) ^ 4 * p4 * q * (gm1 / gmh) *
        (gm1 * gma / g2m) ^ 4 := by
  field_simp

private lemma thm2Term_nat_eq {a b n : ℝ} (ha : a < (2 * n + 1) / 4)
    (hGna : Real.Gamma (1 + n - a) ≠ 0) (hGnab : Real.Gamma (1 + n - a + b) ≠ 0) (m : ℕ) :
    thm2Term a b n (m : ℤ) =
      s₁ a n * (Real.Gamma (n - 2 * a + 3 / 2) * (Real.Gamma (n - a + 2)) ^ 4 /
          (Real.Gamma (n - 2 * a + 2)) ^ 5) * ((Real.Gamma a)⁻¹) ^ 4 * (-1 / 4 : ℝ) ^ m *
        ((q₁ a b n (m : ℤ) + s₂ a b n (m : ℤ)) / q₂ a n (m : ℤ)) *
        (Real.Gamma ((m : ℝ) + 1 + (n - 2 * a + 1)) /
          Real.Gamma ((m : ℝ) + 1 + (n - 2 * a + 1 / 2))) *
        (Real.Gamma ((m : ℝ) + 1 + (n - 2 * a + 1)) * Real.Gamma ((m : ℝ) + 1 + (a + b)) /
          Real.Gamma (2 * (m : ℝ) + 1 + (n - a + b + 2))) ^ 4 := by
  rw [thm2Term_eq]
  simp only [pochhammer_def, Int.cast_natCast, zpow_natCast]
  rw [show n - 2 * a + 2 + (m : ℝ) = (m : ℝ) + 1 + (n - 2 * a + 1) by ring,
    show n - 2 * a + 3 / 2 + (m : ℝ) = (m : ℝ) + 1 + (n - 2 * a + 1 / 2) by ring,
    show n - a + 2 + (m : ℝ) = (m : ℝ) + 1 + (n - a + 1) by ring,
    show a + ((m : ℝ) + b + 1) = (m : ℝ) + 1 + (a + b) by ring,
    show n + (m : ℝ) - a + 2 = (m : ℝ) + 1 + (n - a + 1) by ring,
    show (m : ℝ) + 1 + (n - a + 1) + ((m : ℝ) + b + 1) =
      2 * (m : ℝ) + 1 + (n - a + b + 2) by ring]
  exact thm2Term_nat_alg _ _ _ _ _ _ _ _ _ _ _ _
    (Real.Gamma_pos_of_pos (by linarith)).ne' (Real.Gamma_pos_of_pos (by linarith)).ne'
    (gamma_shift_nat_ne_zero (n - a + 2) hGna 1 (by push_cast; ring))
    (Real.Gamma_pos_of_pos (by positivity [show 0 < n - 2 * a + 1 / 2 by linarith])).ne'
    (gamma_shift_nat_ne_zero ((m : ℝ) + 1 + (n - a + 1)) hGna (m + 1) (by push_cast; ring))
    (gamma_shift_nat_ne_zero (2 * (m : ℝ) + 1 + (n - a + b + 2)) hGnab (2 * m + 2)
      (by push_cast; ring))

private lemma q1_quad_form_alg (a b n mr : ℝ) :
    -10 * a ^ 2 + 8 * a * b + 22 * a * mr + 14 * a * n + 28 * a - 2 * b ^ 2 -
        10 * b * mr - 6 * b * n - 12 * b - 13 * mr ^ 2 - 16 * mr * n - 32 * mr -
        5 * n ^ 2 - 20 * n - 20 =
      (-13) * mr ^ 2 + (22 * a - 10 * b - 16 * n - 32) * mr +
        (-10 * a ^ 2 + 8 * a * b + 14 * a * n + 28 * a - 2 * b ^ 2 - 6 * b * n - 12 * b -
          5 * n ^ 2 - 20 * n - 20) := by ring

private lemma quad_abs_le (A B C x : ℝ) (hx : 1 ≤ x) :
    |A * x ^ 2 + B * x + C| ≤ (|A| + |B| + |C|) * x ^ 2 := by
  have h1 : 1 ≤ x ^ 2 := by nlinarith
  have hx2 : x ≤ x ^ 2 := by nlinarith
  calc |A * x ^ 2 + B * x + C|
      ≤ |A * x ^ 2| + |B * x| + |C| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |A| * x ^ 2 + |B| * x + |C| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_nonneg (by linarith : 0 ≤ x)]
    _ ≤ |A| * x ^ 2 + |B| * x ^ 2 + |C| * x ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hx2 (abs_nonneg B),
          le_mul_of_one_le_right (abs_nonneg C) h1]
    _ = (|A| + |B| + |C|) * x ^ 2 := by ring

private lemma lin_abs_le {c : ℝ} (hc : 0 ≤ c) {C x : ℝ} (hx : |C| ≤ x) :
    |c * x + C| ≤ (c + 1) * x := by
  calc |c * x + C| ≤ |c * x| + |C| := abs_add_le _ _
    _ = c * x + |C| := by rw [abs_of_nonneg (mul_nonneg hc ((abs_nonneg C).trans hx))]
    _ ≤ c * x + x := add_le_add le_rfl hx
    _ = (c + 1) * x := by ring

private lemma q1_bound (a b n : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
    |q₁ a b n (m : ℤ)| ≤ C * (m : ℝ) ^ 2 := by
  refine ⟨13 + |22 * a - 10 * b - 16 * n - 32| +
    |-10 * a ^ 2 + 8 * a * b + 14 * a * n + 28 * a - 2 * b ^ 2 - 6 * b * n - 12 * b -
      5 * n ^ 2 - 20 * n - 20|, by positivity, fun m hm ↦ ?_⟩
  rw [q₁_def, Int.cast_natCast, q1_quad_form_alg]
  simpa only [abs_neg, show |(13 : ℝ)| = 13 by norm_num] using
    quad_abs_le (-13) _ _ (m : ℝ) (by exact_mod_cast hm)

private lemma rat_thm2_isBigO (a b n : ℝ) :
    (fun m : ℕ ↦ (q₁ a b n (m : ℤ) + s₂ a b n (m : ℤ)) / q₂ a n (m : ℤ)) =O[atTop]
      fun m : ℕ ↦ (m : ℝ) ^ 2 := by
  obtain ⟨C₁, _, hq1_le⟩ := q1_bound a b n
  obtain ⟨M, hM⟩ := exists_nat_ge
    (max 1 (max (4 * a - 2 * n - 3)
      (max (a - b - n - 3) (max |-2 * a + n + 2| |2 * b + n + 4|))))
  simp only [max_le_iff] at hM; obtain ⟨hM1, hM2, hM3, hM4, hM5⟩ := hM
  refine isBigO_iff.mpr ⟨C₁ + 128, eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩⟩
  have hmM : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hq2_ge : (1 : ℝ) ≤ |q₂ a n (m : ℤ)| := by
    rw [q₂_def, Int.cast_natCast, abs_of_nonpos (by linarith)]; linarith
  have hs2_le : |s₂ a b n (m : ℤ)| ≤ 128 * (m : ℝ) ^ 2 := by
    rw [s₂_def, Int.cast_natCast, abs_div, abs_mul, abs_pow, abs_pow]
    have hnum1 : |-2 * a + (m : ℝ) + n + 2| ≤ 2 * (m : ℝ) := by
      simpa [show (1 + 1 : ℝ) = 2 by norm_num, add_assoc, add_comm, add_left_comm] using
        lin_abs_le (by norm_num : (0 : ℝ) ≤ 1) (by linarith : |-2 * a + n + 2| ≤ (m : ℝ))
    have hnum2 : |2 * b + 3 * (m : ℝ) + n + 4| ≤ 4 * (m : ℝ) := by
      simpa [show (3 + 1 : ℝ) = 4 by norm_num, add_assoc, add_comm, add_left_comm] using
        lin_abs_le (by norm_num : (0 : ℝ) ≤ 3) (by linarith : |2 * b + n + 4| ≤ (m : ℝ))
    have hden : (m : ℝ) ^ 4 ≤ |-a + b + 2 * (m : ℝ) + n + 3| ^ 4 :=
      pow_le_pow_left₀ (by positivity)
        ((by linarith : (m : ℝ) ≤ -a + b + 2 * (m : ℝ) + n + 3).trans (le_abs_self _)) 4
    rw [div_le_iff₀ (lt_of_lt_of_le (pow_pos (by linarith : (0 : ℝ) < m) 4) hden)]
    linarith [mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hnum1 5) hnum2
        (abs_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_left hden (by positivity : (0 : ℝ) ≤ 128 * (m : ℝ) ^ 2),
      show (2 * (m : ℝ)) ^ 5 * (4 * (m : ℝ)) = 128 * (m : ℝ) ^ 2 * (m : ℝ) ^ 4 by ring]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_div]
  linarith [hq1_le m (Nat.one_le_cast.mp (hM1.trans hmM)),
    div_le_self (abs_nonneg (q₁ a b n (m : ℤ) + s₂ a b n (m : ℤ))) hq2_ge,
    abs_add_le (q₁ a b n (m : ℤ)) (s₂ a b n (m : ℤ))]

private lemma summable_nat_pow_mul_inv_1024 :
    Summable (fun m : ℕ ↦ (m : ℝ) ^ 7 * (1 / 1024 : ℝ) ^ m) := by
  rw [← summable_nat_add_iff 1]
  have hstep : ∀ d : ℕ, ((d + 2 : ℕ) : ℝ) ^ 7 * (1 / 1024 : ℝ) ^ (d + 2) ≤
      (1 / 2 : ℝ) * (((d + 1 : ℕ) : ℝ) ^ 7 * (1 / 1024 : ℝ) ^ (d + 1)) := fun d ↦ by
    have hpow7 : ((d + 2 : ℕ) : ℝ) ^ 7 ≤ 128 * ((d + 1 : ℕ) : ℝ) ^ 7 := by
      have hp := pow_le_pow_left₀ (by positivity)
        (by push_cast; linarith : ((d + 2 : ℕ) : ℝ) ≤ 2 * ((d + 1 : ℕ) : ℝ)) 7
      linarith [show (2 * ((d + 1 : ℕ) : ℝ)) ^ 7 = 128 * ((d + 1 : ℕ) : ℝ) ^ 7 by ring]
    rw [pow_succ (1 / 1024 : ℝ) (d + 1)]
    linarith [mul_le_mul_of_nonneg_right hpow7
        (by positivity : 0 ≤ (1 / 1024 : ℝ) ^ (d + 1) * (1 / 1024)),
      (by positivity : 0 ≤ ((d + 1 : ℕ) : ℝ) ^ 7 * (1 / 1024 : ℝ) ^ (d + 1)),
      show 128 * ((d + 1 : ℕ) : ℝ) ^ 7 * ((1 / 1024 : ℝ) ^ (d + 1) * (1 / 1024)) =
        (1 / 8 : ℝ) * (((d + 1 : ℕ) : ℝ) ^ 7 * (1 / 1024 : ℝ) ^ (d + 1)) by ring]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun d ↦ ?_)
    (summable_geometric_two.mul_right ((1 : ℝ) / 1024))
  simpa using le_geom (u := fun k ↦ ((k + 1 : ℕ) : ℝ) ^ 7 * (1 / 1024 : ℝ) ^ (k + 1))
    (c := 1 / 2) (by norm_num) d fun k _ ↦ hstep k

/-- Absolute summability of the repaired Theorem 2 series for `a < (2 * n + 1) / 4`,
`Γ(1 + n - a) ≠ 0`, and `Γ(1 + n - a + b) ≠ 0`. -/
theorem summable_thm2Term {a b n : ℝ} (ha : a < (2 * n + 1) / 4)
    (hGna : Real.Gamma (1 + n - a) ≠ 0) (hGnab : Real.Gamma (1 + n - a + b) ≠ 0) :
    Summable (fun k : ℕ ↦ thm2Term a b n ((k : ℤ) - 1)) := by
  rw [← summable_nat_add_iff 1, show (fun m : ℕ ↦ thm2Term a b n (((m + 1 : ℕ) : ℤ) - 1)) =
    fun m : ℕ ↦ thm2Term a b n (m : ℤ) by ext m; simp]
  have hpow4 : (fun m : ℕ ↦ (-1 / 4 : ℝ) ^ m) =O[atTop] fun m : ℕ ↦ (1 / 4 : ℝ) ^ m := by
    refine isBigO_iff.mpr ⟨1, Eventually.of_forall fun m ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg (by positivity)]; norm_num
  have hg1 : (fun m : ℕ ↦ Real.Gamma ((m : ℝ) + 1 + (n - 2 * a + 1)) /
      Real.Gamma ((m : ℝ) + 1 + (n - 2 * a + 1 / 2))) =O[atTop] fun m : ℕ ↦ (m : ℝ) := by
    refine (gamma_ratio_isEquivalent (n - 2 * a + 1) (n - 2 * a + 1 / 2)).isBigO.trans
      (isBigO_iff.mpr ⟨1, ?_⟩)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    rw [show n - 2 * a + 1 - (n - 2 * a + 1 / 2) = (1 / 2 : ℝ) by ring,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hg2 : (fun m : ℕ ↦ (Real.Gamma ((m : ℝ) + 1 + (n - 2 * a + 1)) *
      Real.Gamma ((m : ℝ) + 1 + (a + b)) /
        Real.Gamma (2 * (m : ℝ) + 1 + (n - a + b + 2))) ^ 4) =O[atTop]
      fun m : ℕ ↦ (m : ℝ) ^ 4 * (1 / 256 : ℝ) ^ m := by
    refine ((gamma_double_ratio_isBigO (n - 2 * a + 1) (a + b) (n - a + b + 2)
      (by ring)).pow 4).trans (isBigO_iff.mpr ⟨81, ?_⟩)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hp := pow_le_pow_left₀ (by positivity)
      (by linarith [(by exact_mod_cast hm : (1 : ℝ) ≤ m)] : 2 * (m : ℝ) + 1 ≤ 3 * (m : ℝ)) 4
    have hpow256 : ((1 / 4 : ℝ) ^ m) ^ 4 = (1 / 256 : ℝ) ^ m := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_pow,
      hpow256]
    nlinarith [show (3 * (m : ℝ)) ^ 4 = 81 * (m : ℝ) ^ 4 by ring,
      show (0 : ℝ) ≤ (1 / 256 : ℝ) ^ m by positivity]
  have hprod : (fun m : ℕ ↦ thm2Term a b n (m : ℤ)) =O[atTop]
      fun m : ℕ ↦ (m : ℝ) ^ 7 * (1 / 1024 : ℝ) ^ m := by
    refine ((((hpow4.const_mul_left _).mul (rat_thm2_isBigO a b n)).mul hg1).mul hg2).congr'
      (Eventually.of_forall fun m ↦ (thm2Term_nat_eq ha hGna hGnab m).symm)
      (Eventually.of_forall fun m ↦ ?_)
    have h1024 : (1 / 4 : ℝ) ^ m * (1 / 256 : ℝ) ^ m = (1 / 1024 : ℝ) ^ m := by
      rw [← mul_pow]; norm_num
    dsimp only; rw [← h1024]; ring
  exact summable_of_isBigO_nat summable_nat_pow_mul_inv_1024 hprod

/-! ### Remainder Vanishing and Full Proof of Theorem 2 (`hasSum_thm2Term`, `theoremDouble`) -/

private lemma prod_r2_mul_thm2Term {a b n : ℝ} (ha : a < (2 * n + 1) / 4)
    (hGna : Real.Gamma (1 + n - a) ≠ 0) (d : ℕ) (j : ℤ) (hj : -1 ≤ j) :
    (∏ i ∈ Finset.range d, r₂ a (n + (i : ℝ))) * thm2Term a (b + (d : ℝ)) (n + (d : ℝ)) j =
      thm2Term a b n (j + (d : ℤ)) := by
  induction d generalizing j with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, mul_assoc, Nat.cast_succ,
      show b + ((d : ℝ) + 1) = (b + (d : ℝ)) + 1 by ring,
      show n + ((d : ℝ) + 1) = (n + (d : ℝ)) + 1 by ring,
      r₂_mul_thm2Term (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
        (gamma_shift_nat_ne_zero (1 + (n + (d : ℝ)) - a) hGna d (by ring)) j hj,
      ih (j + 1) (by omega), Int.natCast_succ, show j + 1 + (d : ℤ) = j + ((d : ℤ) + 1) by ring]

private lemma f_eq_partial_sum_add_rem {a b n : ℝ} (ha : a < (2 * n + 1) / 4)
    (hGab : Real.Gamma (a + b) ≠ 0) (hGna : Real.Gamma (1 + n - a) ≠ 0)
    (hGnab : Real.Gamma (1 + n - a + b) ≠ 0) (m : ℕ) :
    f a b n = (∑ k ∈ Finset.range m, thm2Term a b n ((k : ℤ) - 1)) +
      (∏ i ∈ Finset.range m, r₂ a (n + (i : ℝ))) * f a (b + (m : ℝ)) (n + (m : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ham : a < (2 * (n + (m : ℝ)) + 1) / 4 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hGnam := gamma_shift_nat_ne_zero (1 + (n + (m : ℝ)) - a) hGna m (by ring)
    have hterm : (∏ i ∈ Finset.range m, r₂ a (n + (i : ℝ))) * r₄ a (b + (m : ℝ)) (n + (m : ℝ)) =
        thm2Term a b n ((m : ℤ) - 1) := by
      rw [r₄_eq_thm2Term_neg_one ham hGnam (gamma_shift_nat_ne_zero
          (1 + (n + (m : ℝ)) - a + (b + (m : ℝ))) hGnab (2 * m) (by push_cast; ring)),
        prod_r2_mul_thm2Term ha hGna m (-1) le_rfl]
      simp [sub_eq_add_neg, add_comm]
    have hGabm := gamma_shift_nat_ne_zero (a + (b + (m : ℝ))) hGab m (by ring)
    rw [ih, f_double_step ham hGabm hGnam,
      mul_add, ← add_assoc, hterm, Finset.sum_range_succ, Finset.prod_range_succ, mul_assoc,
      Nat.cast_succ, show b + ((m : ℝ) + 1) = (b + (m : ℝ)) + 1 by ring,
      show n + ((m : ℝ) + 1) = (n + (m : ℝ)) + 1 by ring]

private lemma r2_abs_le_half_of_large {a n : ℝ} {i : ℕ}
    (hi1 : 0 < 1 + n + (i : ℝ) - a)
    (hi2 : (4 / 5 : ℝ) * (n + (i : ℝ) - 2 * a + 1) ≤ n + (i : ℝ) - 2 * a + 1 / 2)
    (hi3 : (9 / 10 : ℝ) * (n + (i : ℝ) - 2 * a + 1) ≤ 1 + n + (i : ℝ) - a) :
    |r₂ a (n + (i : ℝ))| ≤ 1 / 2 := by
  have hu_pos : 0 < n + (i : ℝ) - 2 * a + 1 := by linarith
  have hw_pos : 0 < n + (i : ℝ) - 2 * a + 1 / 2 := by linarith
  have hr2_eq : r₂ a (n + (i : ℝ)) = (n + (i : ℝ) - 2 * a + 1) ^ 5 /
      (-(4 * (n + (i : ℝ) - 2 * a + 1 / 2) * (1 + n + (i : ℝ) - a) ^ 4)) := by
    rw [r₂_def, p₁_def, p₂_def]; ring_nf
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ 4))
    (pow_le_pow_left₀ (by positivity) hi3 4) (by positivity) (by positivity)
  rw [hr2_eq, abs_div, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity),
    div_le_iff₀ (by positivity)]
  linarith [show 4 * ((4 / 5 : ℝ) * (n + (i : ℝ) - 2 * a + 1)) *
      ((9 / 10 : ℝ) * (n + (i : ℝ) - 2 * a + 1)) ^ 4 =
      (104976 / 50000 : ℝ) * (n + (i : ℝ) - 2 * a + 1) ^ 5 by ring,
    show (2 : ℝ) * (n + (i : ℝ) - 2 * a + 1) ^ 5 ≤
      (104976 / 50000 : ℝ) * (n + (i : ℝ) - 2 * a + 1) ^ 5 by nlinarith [pow_pos hu_pos 5]]

private lemma gamma_ratio_step_alg (a1 a2 b1 b2 g1 g2 g3 : ℝ)
    (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0) (hg3 : g3 ≠ 0) :
    (a1 * g1) * (a2 * g2) / (b2 * (b1 * g3)) = (a1 * a2 / (b1 * b2)) * (g1 * g2 / g3) := by
  field_simp

private lemma gamma_ratio_shifted_step {a b n : ℝ} (ha : a < (2 * n + 1) / 4) {M₀ : ℕ}
    (h1 : 0 < a + b + (M₀ : ℝ)) (h2 : 0 < 1 + n - a + (M₀ : ℝ))
    (h4 : 0 ≤ 1 + b + (M₀ : ℝ)) {m : ℕ} (hm : M₀ ≤ m) (k : ℕ) :
    Real.Gamma (a + b + (k : ℝ) + ((m + 1 : ℕ) : ℝ)) *
        Real.Gamma (1 + n - a + ((m + 1 : ℕ) : ℝ)) /
        Real.Gamma (1 + n - a + b + (k : ℝ) + 2 * ((m + 1 : ℕ) : ℝ)) ≤
      Real.Gamma (a + b + (k : ℝ) + (m : ℝ)) * Real.Gamma (1 + n - a + (m : ℝ)) /
        Real.Gamma (1 + n - a + b + (k : ℝ) + 2 * (m : ℝ)) := by
  have hmM : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have ha1 : 0 < a + b + (k : ℝ) + (m : ℝ) := by linarith
  have ha2 : 0 < 1 + n - a + (m : ℝ) := by linarith
  have ha3 : 0 < 1 + n - a + b + (k : ℝ) + 2 * (m : ℝ) := by linarith
  have ha3' : 0 < 1 + n - a + b + (k : ℝ) + 2 * (m : ℝ) + 1 := by linarith
  rw [Nat.cast_succ, ← add_assoc (a + b + (k : ℝ)), Real.Gamma_add_one ha1.ne',
    ← add_assoc (1 + n - a), Real.Gamma_add_one ha2.ne',
    show 1 + n - a + b + (k : ℝ) + 2 * ((m : ℝ) + 1) =
      (1 + n - a + b + (k : ℝ) + 2 * (m : ℝ) + 1) + 1 by ring,
    Real.Gamma_add_one ha3'.ne', Real.Gamma_add_one ha3.ne',
    gamma_ratio_step_alg _ _ _ _ _ _ _ ha3.ne' ha3'.ne' (Real.Gamma_pos_of_pos ha3).ne']
  exact mul_le_of_le_one_left (div_pos (mul_pos (Real.Gamma_pos_of_pos ha1)
    (Real.Gamma_pos_of_pos ha2)) (Real.Gamma_pos_of_pos ha3)).le
    ((div_le_one (mul_pos ha3 ha3')).mpr (mul_le_mul
      (by linarith : a + b + (k : ℝ) + (m : ℝ) ≤ 1 + n - a + b + (k : ℝ) + 2 * (m : ℝ))
      (by linarith : 1 + n - a + (m : ℝ) ≤ 1 + n - a + b + (k : ℝ) + 2 * (m : ℝ) + 1)
      ha2.le ha3.le))

private lemma F_shifted_eq {a b n : ℝ} {M₀ : ℕ}
    (h2 : 0 < 1 + n - a + (M₀ : ℝ)) (h3 : 0 < 1 + n - a + b + 2 * (M₀ : ℝ))
    {m : ℕ} (hm : M₀ ≤ m) (k : ℕ) :
    F a (b + (m : ℝ)) (n + (m : ℝ)) k = ((Real.Gamma a)⁻¹) ^ 4 *
      (Real.Gamma (a + b + (k : ℝ) + (m : ℝ)) * Real.Gamma (1 + n - a + (m : ℝ)) /
        Real.Gamma (1 + n - a + b + (k : ℝ) + 2 * (m : ℝ))) ^ 4 *
      (n + 3 * (m : ℝ) + 2 * (k : ℝ) + 2 * b) := by
  have hGd1 : Real.Gamma (1 + n - a + (m : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos
    (by linarith [(by exact_mod_cast hm : (M₀ : ℝ) ≤ m)])).ne'
  have hGd2 : Real.Gamma (1 + n - a + b + (k : ℝ) + 2 * (m : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos
    (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), (by exact_mod_cast hm : (M₀ : ℝ) ≤ m)])).ne'
  rw [F_eq, pochhammer_def, pochhammer_def,
    show a + ((k : ℝ) + (b + (m : ℝ))) = a + b + (k : ℝ) + (m : ℝ) by ring,
    show 1 + (n + (m : ℝ)) - a = 1 + n - a + (m : ℝ) by ring,
    show 1 + n - a + (m : ℝ) + ((k : ℝ) + (b + (m : ℝ))) =
      1 + n - a + b + (k : ℝ) + 2 * (m : ℝ) by ring,
    show n + (m : ℝ) + 2 * (k : ℝ) + 2 * (b + (m : ℝ)) =
      n + 3 * (m : ℝ) + 2 * (k : ℝ) + 2 * b by ring]
  field_simp

private lemma F_shifted_abs_le {a b n : ℝ} (ha : a < (2 * n + 1) / 4) {M₀ : ℕ}
    (h1 : 0 < a + b + (M₀ : ℝ)) (h2 : 0 < 1 + n - a + (M₀ : ℝ))
    (h3 : 0 < 1 + n - a + b + 2 * (M₀ : ℝ)) (h4 : 0 ≤ 1 + b + (M₀ : ℝ))
    (h5 : 1 ≤ n + 3 * (M₀ : ℝ) + 2 * b) {m : ℕ} (hm : M₀ ≤ m) (k : ℕ) :
    |F a (b + (m : ℝ)) (n + (m : ℝ)) k| ≤
      (3 * (m : ℝ) + 1) * |F a (b + (M₀ : ℝ)) (n + (M₀ : ℝ)) k| := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hmono : Real.Gamma (a + b + (k : ℝ) + (m : ℝ)) * Real.Gamma (1 + n - a + (m : ℝ)) /
        Real.Gamma (1 + n - a + b + (k : ℝ) + 2 * (m : ℝ)) ≤
      Real.Gamma (a + b + (k : ℝ) + (M₀ : ℝ)) * Real.Gamma (1 + n - a + (M₀ : ℝ)) /
        Real.Gamma (1 + n - a + b + (k : ℝ) + 2 * (M₀ : ℝ)) := by
    induction hm with
    | refl => exact le_rfl
    | @step m' hm' ih => exact (gamma_ratio_shifted_step ha h1 h2 h4 hm' k).trans ih
  have hmM : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ (M₀ : ℝ) := Nat.cast_nonneg M₀
  have hR4_le := pow_le_pow_left₀ (div_nonneg
    (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos (by linarith)).le)
    (Real.Gamma_pos_of_pos (by linarith)).le) hmono 4
  have hlin_nn : 0 ≤ n + 3 * (m : ℝ) + 2 * (k : ℝ) + 2 * b := by linarith
  rw [F_shifted_eq h2 h3 hm k, F_shifted_eq h2 h3 le_rfl k,
    abs_of_nonneg (mul_nonneg (by positivity) hlin_nn),
    abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
  exact (mul_le_mul
    (mul_le_mul_of_nonneg_left hR4_le (by positivity : 0 ≤ ((Real.Gamma a)⁻¹) ^ 4))
    (by nlinarith : n + 3 * (m : ℝ) + 2 * (k : ℝ) + 2 * b ≤
      (3 * (m : ℝ) + 1) * (n + 3 * (M₀ : ℝ) + 2 * (k : ℝ) + 2 * b))
    hlin_nn (by positivity)).trans_eq (by ring)

private lemma tendsto_three_mul_add_one_mul_half_pow :
    Tendsto (fun m : ℕ ↦ (3 * (m : ℝ) + 1) * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
  have hstep : ∀ d : ℕ, (3 * ((d + 3 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (d + 3) ≤
      (3 / 4 : ℝ) * ((3 * ((d + 2 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (d + 2)) := fun d ↦ by
    rw [pow_succ (1 / 2 : ℝ) (d + 2)]
    nlinarith [show 3 * ((d + 3 : ℕ) : ℝ) + 1 ≤ (3 / 2 : ℝ) * (3 * ((d + 2 : ℕ) : ℝ) + 1) by
      push_cast; linarith, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (d + 2) by positivity]
  rw [← tendsto_add_atTop_iff_nat 2]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (3 / 4 : ℝ) < 1)).mul_const ((3 * ((2 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ 2))
    (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun d ↦ ?_)
  simpa using le_geom (u := fun k ↦ (3 * ((k + 2 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (k + 2))
    (c := 3 / 4) (by norm_num) d fun k _ ↦ hstep k

private lemma tendsto_rem_zero {a b n : ℝ} (ha : a < (2 * n + 1) / 4) :
    Tendsto (fun m : ℕ ↦
      (∏ i ∈ Finset.range m, r₂ a (n + (i : ℝ))) * f a (b + (m : ℝ)) (n + (m : ℝ)))
      atTop (𝓝 0) := by
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge
    (max (-(a + b) + 1) (max (-(1 + n - a) + 1)
      (max (-(1 + n - a + b) + 1) (max (-(1 + b))
        (max (1 - n - 2 * b) (max (3 / 2 + 2 * a - n) (-n - 8 * a - 1)))))))
  simp only [max_le_iff] at hM₀; obtain ⟨hM1, hM2, hM3, hM4, hM5, hM6, hM7⟩ := hM₀
  have hm0 : (0 : ℝ) ≤ (M₀ : ℝ) := Nat.cast_nonneg M₀
  have hprod_bound : ∀ d : ℕ, |∏ i ∈ Finset.range (M₀ + d), r₂ a (n + (i : ℝ))| ≤
      |∏ i ∈ Finset.range M₀, r₂ a (n + (i : ℝ))| * (1 / 2 : ℝ) ^ d := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have hr2 : |r₂ a (n + ((M₀ + d : ℕ) : ℝ))| ≤ 1 / 2 :=
        r2_abs_le_half_of_large (i := M₀ + d) (by push_cast; linarith)
          (by push_cast; linarith) (by push_cast; linarith)
      rw [← add_assoc, Finset.prod_range_succ, abs_mul, pow_succ]
      exact (mul_le_mul ih hr2 (abs_nonneg _) (by positivity)).trans_eq (mul_assoc _ _ _)
  have hf_bound : ∀ m : ℕ, M₀ ≤ m → |f a (b + (m : ℝ)) (n + (m : ℝ))| ≤
      (3 * (m : ℝ) + 1) * (∑' k : ℕ, |F a (b + (M₀ : ℝ)) (n + (M₀ : ℝ)) k|) := fun m hm ↦ by
    have hsumm := summable_F (a := a) (b := b + (m : ℝ)) (n := n + (m : ℝ))
      (by linarith [(by exact_mod_cast hm : (M₀ : ℝ) ≤ m)])
    rw [f_def]
    calc |∑' k : ℕ, F a (b + (m : ℝ)) (n + (m : ℝ)) k|
        ≤ ∑' k : ℕ, |F a (b + (m : ℝ)) (n + (m : ℝ)) k| := norm_tsum_le_tsum_norm hsumm.norm
      _ ≤ ∑' k : ℕ, (3 * (m : ℝ) + 1) * |F a (b + (M₀ : ℝ)) (n + (M₀ : ℝ)) k| :=
          hsumm.abs.tsum_le_tsum (F_shifted_abs_le ha (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith) hm)
            ((summable_F (a := a) (b := b + (M₀ : ℝ)) (n := n + (M₀ : ℝ))
              (by linarith)).abs.mul_left _)
      _ = (3 * (m : ℝ) + 1) * (∑' k : ℕ, |F a (b + (M₀ : ℝ)) (n + (M₀ : ℝ)) k|) := tsum_mul_left
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by
      simpa only [mul_zero] using tendsto_three_mul_add_one_mul_half_pow.const_mul
        (|∏ i ∈ Finset.range M₀, r₂ a (n + (i : ℝ))| * (2 : ℝ) ^ M₀ *
          (∑' k : ℕ, |F a (b + (M₀ : ℝ)) (n + (M₀ : ℝ)) k|)))
    (Eventually.of_forall fun _ ↦ abs_nonneg _) (eventually_atTop.mpr ⟨M₀, fun m hm ↦ ?_⟩)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  simp only [Function.comp_apply, abs_mul]
  refine (mul_le_mul (hprod_bound d) (hf_bound (M₀ + d) (Nat.le_add_right M₀ d))
    (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [show (1 / 2 : ℝ) ^ d = (2 : ℝ) ^ M₀ * (1 / 2 : ℝ) ^ (M₀ + d) by
    rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num]
  ring

/-- `HasSum` statement of repaired Theorem 2 (`\label{theoremdouble}`, `main.tex:606-656`). -/
theorem hasSum_thm2Term {a b n : ℝ} (ha : a < (2 * n + 1) / 4)
    (hGab : Real.Gamma (a + b) ≠ 0) (hGna : Real.Gamma (1 + n - a) ≠ 0)
    (hGnab : Real.Gamma (1 + n - a + b) ≠ 0) :
    HasSum (fun k : ℕ ↦ thm2Term a b n ((k : ℤ) - 1)) (f a b n) := by
  have hsum := summable_thm2Term ha hGna hGnab
  have hrem := (tendsto_rem_zero (b := b) ha).const_sub (f a b n)
  rw [sub_zero] at hrem
  have hlim2 : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m, thm2Term a b n ((k : ℤ) - 1)) atTop
      (𝓝 (f a b n)) := hrem.congr fun m ↦ by
    linarith [f_eq_partial_sum_add_rem ha hGab hGna hGnab m]
  rw [← tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat hlim2]; exact hsum.hasSum

/-- Repaired Theorem 2 (`\label{theoremdouble}`, `main.tex:606-656`):
for `a < (2 * n + 1) / 4`, `Γ(a + b) ≠ 0`, `Γ(1 + n - a) ≠ 0`, and `Γ(1 + n - a + b) ≠ 0`,
`f(a, b, n) = ∑_{j = -1}^∞ thm2Term(a, b, n, j)`. -/
theorem theoremDouble {a b n : ℝ} (ha : a < (2 * n + 1) / 4)
    (hGab : Real.Gamma (a + b) ≠ 0) (hGna : Real.Gamma (1 + n - a) ≠ 0)
    (hGnab : Real.Gamma (1 + n - a + b) ≠ 0) :
    f a b n = ∑' k : ℕ, thm2Term a b n ((k : ℤ) - 1) :=
  (hasSum_thm2Term ha hGab hGna hGnab).tsum_eq.symm

end Papers.arxiv_2502_15249
