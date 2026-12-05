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

public import Papers.arxiv_2507_18434.BoundExpressions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radical Conjugation, Previous-Guess Positivity, and Asymptotic Expansions

This module formalizes the radical-conjugation identities, positivity and adequacy of the previous
eigenvector parameter choice, and the asymptotic expansions of the univariate degree-`3` bound and
`prevOptY` (together with `suboptY`). All declarations are proved from standard Lean axioms.

## Source correspondence

- Section 11: `sub_sqrt_eq_sq_sub_div`, `sqrt_sub_eq_sub_sq_div`,
  `add_sqrt_div_sub_eq_conj`, `sub_sqrt_div_sub_eq_conj`, and scaling/limit helpers
  (`tendsto_div_n_zero`, `two_pow_eq_inv_half`, `three_halves_pow_eq`,
  `tendsto_polyEval_mul_pow_zero`).
- Section 13, Proposition 13.1: `prevOptA_pos`, `prevOptDisc_pos`, `prevD_prevOptY_pos`,
  `prevN_prevOptY_pos`, `prevMultBound_pos`, `isEquivalent_prevOptY`, and `isEquivalent_suboptY`.
-/

namespace Papers.arxiv_2507_18434

open Asymptotics Filter

public section

noncomputable section

/-! ### Radical conjugation identities -/

/-- Radical conjugation identity rewriting `c - √b` as `(c^2 - b) / (c + √b)`. -/
theorem sub_sqrt_eq_sq_sub_div {c b : ℝ} (hb : 0 ≤ b) (hsum : c + Real.sqrt b ≠ 0) :
    c - Real.sqrt b = (c ^ 2 - b) / (c + Real.sqrt b) := by
  rw [eq_div_iff hsum]
  have hsq : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb
  linear_combination -hsq

/-- Radical conjugation identity rewriting `√b - c` as `(b - c^2) / (√b + c)`. -/
theorem sqrt_sub_eq_sub_sq_div {c b : ℝ} (hb : 0 ≤ b) (hsum : Real.sqrt b + c ≠ 0) :
    Real.sqrt b - c = (b - c ^ 2) / (Real.sqrt b + c) := by
  rw [eq_div_iff hsum]
  have hsq : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb
  linear_combination hsq

/-- Sequence-level radical conjugation identity rewriting `(p n + √(q n)) / s n - approx n`
with radical-free numerator `q n - (s n * approx n - p n)^2`. -/
theorem add_sqrt_div_sub_eq_conj {α : Type*} (p q s approx : α → ℝ) (n : α)
    (hq : 0 ≤ q n) (hs : s n ≠ 0)
    (hsum : Real.sqrt (q n) + (s n * approx n - p n) ≠ 0) :
    (p n + Real.sqrt (q n)) / s n - approx n =
      (q n - (s n * approx n - p n) ^ 2) /
        (s n * (Real.sqrt (q n) + (s n * approx n - p n))) := by
  have h1 : (p n + Real.sqrt (q n)) / s n - approx n =
      (Real.sqrt (q n) - (s n * approx n - p n)) / s n := by
    field_simp [hs]
    ring
  rw [h1, sqrt_sub_eq_sub_sq_div hq hsum, div_div]
  congr 1
  ring

/-- Sequence-level radical conjugation identity rewriting `(p n - √(q n)) / s n - approx n`
with radical-free numerator `(p n - s n * approx n)^2 - q n`. -/
theorem sub_sqrt_div_sub_eq_conj {α : Type*} (p q s approx : α → ℝ) (n : α)
    (hq : 0 ≤ q n) (hs : s n ≠ 0)
    (hsum : (p n - s n * approx n) + Real.sqrt (q n) ≠ 0) :
    (p n - Real.sqrt (q n)) / s n - approx n =
      ((p n - s n * approx n) ^ 2 - q n) /
        (s n * ((p n - s n * approx n) + Real.sqrt (q n))) := by
  have h1 : (p n - Real.sqrt (q n)) / s n - approx n =
      ((p n - s n * approx n) - Real.sqrt (q n)) / s n := by
    field_simp [hs]
    ring
  rw [h1, sub_sqrt_eq_sq_sub_div hq hsum, div_div]
  congr 1
  ring

/-! ### Positivity and adequacy of the parameter sequences -/

private theorem four_mul_pred_four_pow_gt :
    ∀ {n : ℕ}, 3 ≤ n → (6 : ℝ) * (n : ℝ) * (3 : ℝ) ^ n < 4 * ((n : ℝ) - 1) * (4 : ℝ) ^ n
  | 0, hn | 1, hn | 2, hn => by omega
  | 3, _ => by norm_num
  | n + 4, _ => by
    have ih := four_mul_pred_four_pow_gt (n := n + 3) (by omega)
    have hpos : (0 : ℝ) < (3 : ℝ) ^ (n + 3) := by positivity
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast at ih ⊢
    have hstep :
        (4 : ℝ) * ((n : ℝ) + 3 + 1 - 1) * (4 : ℝ) ^ (n + 4) =
          4 * (((n : ℝ) + 3) / ((n : ℝ) + 2)) *
            (4 * ((n : ℝ) + 3 - 1) * (4 : ℝ) ^ (n + 3)) := by
      have hden : ((n : ℝ) + 2) ≠ 0 := by linarith
      rw [pow_succ]
      field_simp [hden]
      ring
    have hge1 : (1 : ℝ) ≤ ((n : ℝ) + 3) / ((n : ℝ) + 2) := by
      rw [one_le_div (by linarith)]
      linarith
    have hpos_rhs : (0 : ℝ) < 4 * ((n : ℝ) + 3 - 1) * (4 : ℝ) ^ (n + 3) :=
      mul_pos (by linarith) (by positivity)
    have h1 :
        4 * (6 * ((n : ℝ) + 3) * (3 : ℝ) ^ (n + 3)) <
          4 * ((n : ℝ) + 3 + 1 - 1) * (4 : ℝ) ^ (n + 4) := by
      rw [hstep]
      nlinarith
    have h2 :
        (6 : ℝ) * ((n : ℝ) + 3 + 1) * (3 : ℝ) ^ (n + 4) ≤
          4 * (6 * ((n : ℝ) + 3) * (3 : ℝ) ^ (n + 3)) := by
      rw [pow_succ (3 : ℝ) (n + 3)]
      nlinarith
    linarith

private theorem eight_mul_eight_pow_gt_eighteen_mul_six_pow :
    ∀ {n : ℕ}, 3 ≤ n → (18 : ℝ) * (6 : ℝ) ^ n < 8 * (8 : ℝ) ^ n
  | 0, hn | 1, hn | 2, hn => by omega
  | 3, _ => by norm_num
  | n + 4, _ => by
    have ih := eight_mul_eight_pow_gt_eighteen_mul_six_pow (n := n + 3) (by omega)
    have hpos : (0 : ℝ) < (6 : ℝ) ^ (n + 3) := by positivity
    rw [pow_succ (6 : ℝ) (n + 3), pow_succ (8 : ℝ) (n + 3)]
    linarith

/-- Power expansion of `prevD n 0`. -/
theorem prevD0_eq_pow (n : ℕ) :
    prevD n 0 = 4 * ((2 : ℝ) ^ n) ^ 2 - 6 * (3 : ℝ) ^ n - 4 * (2 : ℝ) ^ n + (n : ℝ) + 10 := by
  rw [prevD_apply]
  have h2a : (2 : ℝ) ^ (2 + n) = 4 * (2 : ℝ) ^ n := by rw [pow_add]; norm_num
  have h2b : (2 : ℝ) ^ (2 + 2 * n) = 4 * ((2 : ℝ) ^ n) ^ 2 := by
    rw [pow_add, mul_comm 2 n, pow_mul]; norm_num
  have h3 : (3 : ℝ) ^ (1 + n) = 3 * (3 : ℝ) ^ n := by rw [pow_add]; norm_num
  rw [h2a, h2b, h3]
  ring

/-- Power expansion of `prevD1 n`. -/
theorem prevD1_eq_pow (n : ℕ) :
    prevD1 n = -4 * (2 : ℝ) ^ n + 2 * (n : ℝ) + 8 := by
  rw [prevD1_apply]
  have h2 : (2 : ℝ) ^ (2 + n) = 4 * (2 : ℝ) ^ n := by rw [pow_add]; norm_num
  rw [h2]
  ring

/-- Power expansion of `prevN n 0`. -/
theorem prevN0_eq_pow (n : ℕ) :
    prevN n 0 =
      8 * ((2 : ℝ) ^ n) ^ 3 - 18 * ((2 : ℝ) ^ n * (3 : ℝ) ^ n) + 4 * ((2 : ℝ) ^ n) ^ 2 +
        8 * (3 : ℝ) ^ n + 8 * (2 : ℝ) ^ n - (n : ℝ) - 10 := by
  rw [prevN_apply]
  have h23 : (2 : ℝ) ^ (3 + n) = 8 * (2 : ℝ) ^ n := by rw [pow_add]; norm_num
  have h2_32 : (2 : ℝ) ^ (3 + 2 * n) = 8 * ((2 : ℝ) ^ n) ^ 2 := by
    rw [pow_add, mul_comm 2 n, pow_mul]; norm_num
  have h2_42 : (2 : ℝ) ^ (4 + 2 * n) = 16 * ((2 : ℝ) ^ n) ^ 2 := by
    rw [pow_add, mul_comm 2 n, pow_mul]; norm_num
  have h2_43 : (2 : ℝ) ^ (4 + 3 * n) = 16 * ((2 : ℝ) ^ n) ^ 3 := by
    rw [pow_add, mul_comm 3 n, pow_mul]; norm_num
  have h2_53 : (2 : ℝ) ^ (5 + 3 * n) = 32 * ((2 : ℝ) ^ n) ^ 3 := by
    rw [pow_add, mul_comm 3 n, pow_mul]; norm_num
  have h21 : (2 : ℝ) ^ (1 + n) = 2 * (2 : ℝ) ^ n := by rw [pow_add]; norm_num
  have h31 : (3 : ℝ) ^ (1 + n) = 3 * (3 : ℝ) ^ n := by rw [pow_add]; norm_num
  have h32 : (3 : ℝ) ^ (2 + n) = 9 * (3 : ℝ) ^ n := by rw [pow_add]; norm_num
  have h33 : (3 : ℝ) ^ (3 + n) = 27 * (3 : ℝ) ^ n := by rw [pow_add]; norm_num
  have h41 : (4 : ℝ) ^ (1 + n) = 4 * ((2 : ℝ) ^ n) ^ 2 := by
    rw [pow_add, show (4 : ℝ) ^ n = ((2 : ℝ) ^ 2) ^ n by norm_num, ← pow_mul, mul_comm 2 n,
      pow_mul]
    norm_num
  have h42 : (4 : ℝ) ^ (2 + n) = 16 * ((2 : ℝ) ^ n) ^ 2 := by
    rw [pow_add, show (4 : ℝ) ^ n = ((2 : ℝ) ^ 2) ^ n by norm_num, ← pow_mul, mul_comm 2 n,
      pow_mul]
    norm_num
  have h62 : (6 : ℝ) ^ (2 + n) = 36 * ((2 : ℝ) ^ n * (3 : ℝ) ^ n) := by
    rw [pow_add, show (6 : ℝ) ^ n = (2 * 3 : ℝ) ^ n by norm_num, mul_pow]; norm_num
  have h81 : (8 : ℝ) ^ (1 + n) = 8 * ((2 : ℝ) ^ n) ^ 3 := by
    rw [pow_add, show (8 : ℝ) ^ n = ((2 : ℝ) ^ 3) ^ n by norm_num, ← pow_mul, mul_comm 3 n,
      pow_mul]
    norm_num
  rw [h23, h2_32, h2_42, h2_43, h2_53, h21, h31, h32, h33, h41, h42, h62, h81]
  ring

/-- Power expansion of `prevN1 n`. -/
theorem prevN1_eq_pow (n : ℕ) :
    prevN1 n =
      -8 * ((2 : ℝ) ^ n) ^ 2 + 12 * (3 : ℝ) ^ n + 4 * (2 : ℝ) ^ n - 2 * (n : ℝ) - 8 := by
  rw [prevN1_apply]
  have h22 : (2 : ℝ) ^ (2 + n) = 4 * (2 : ℝ) ^ n := by rw [pow_add]; norm_num
  have h23 : (2 : ℝ) ^ (3 + n) = 8 * (2 : ℝ) ^ n := by rw [pow_add]; norm_num
  have h2_32 : (2 : ℝ) ^ (3 + 2 * n) = 8 * ((2 : ℝ) ^ n) ^ 2 := by
    rw [pow_add, mul_comm 2 n, pow_mul]; norm_num
  have h2_42 : (2 : ℝ) ^ (4 + 2 * n) = 16 * ((2 : ℝ) ^ n) ^ 2 := by
    rw [pow_add, mul_comm 2 n, pow_mul]; norm_num
  have h31 : (3 : ℝ) ^ (1 + n) = 3 * (3 : ℝ) ^ n := by rw [pow_add]; norm_num
  rw [h22, h23, h2_32, h2_42, h31]
  ring

/-- Power expansion of `prevN2 n`. -/
theorem prevN2_eq_pow (n : ℕ) :
    prevN2 n = 2 * (2 : ℝ) ^ n - (n : ℝ) - 2 := by
  rw [prevN2_apply]
  have h21 : (2 : ℝ) ^ (1 + n) = 2 * (2 : ℝ) ^ n := by rw [pow_add]; norm_num
  rw [h21]
  ring

/-- Strict positivity of the quadratic coefficient `prevOptA n` for `2 ≤ n`. -/
theorem prevOptA_pos {n : ℕ} (hn : 2 ≤ n) : 0 < prevOptA n := by
  have hclosed :
      prevOptA n =
        2 * (4 * ((n : ℝ) - 1) * (4 : ℝ) ^ n - 6 * (n : ℝ) * (3 : ℝ) ^ n) +
          4 * ((n : ℝ) + 6) * (2 : ℝ) ^ n - 4 * (n : ℝ) - 16 := by
    rw [prevOptA_apply, prevN2_eq_pow, prevD1_eq_pow, prevN1_eq_pow]
    have h4 : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 n, pow_mul]
    rw [h4]
    ring
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [hclosed]; norm_num
  · rw [hclosed]
    have hmain := four_mul_pred_four_pow_gt hn3
    have hpow2 : (8 : ℝ) ≤ (2 : ℝ) ^ n := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn3
    have hn0 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    nlinarith

private theorem prevDetD_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < 4 * prevD n 0 * (n : ℝ) - (prevD1 n) ^ 2 := by
  have hclosed :
      4 * prevD n 0 * (n : ℝ) - (prevD1 n) ^ 2 =
        4 * (4 * ((n : ℝ) - 1) * (4 : ℝ) ^ n - 6 * (n : ℝ) * (3 : ℝ) ^ n) +
          64 * (2 : ℝ) ^ n + 8 * (n : ℝ) - 64 := by
    rw [prevD0_eq_pow, prevD1_eq_pow]
    have h4 : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 n, pow_mul]
    rw [h4]
    ring
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [hclosed]; norm_num
  · rw [hclosed]
    have hmain := four_mul_pred_four_pow_gt hn3
    have hpow2 : (8 : ℝ) ≤ (2 : ℝ) ^ n := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn3
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith

/-- Strict positivity of `prevD n y` for `2 ≤ n` and every `y : ℝ`. -/
theorem prevD_pos {n : ℕ} (hn : 2 ≤ n) (y : ℝ) : 0 < prevD n y := by
  have hdet : 0 < 4 * prevD n 0 * (n : ℝ) - (prevD1 n) ^ 2 := prevDetD_pos hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hid :
      4 * (n : ℝ) * prevD n y =
        (2 * (n : ℝ) * y + prevD1 n) ^ 2 + (4 * prevD n 0 * (n : ℝ) - (prevD1 n) ^ 2) := by
    rw [prevD_eq_quad]
    ring
  have hpos : 0 < 4 * (n : ℝ) * prevD n y := by
    rw [hid]
    nlinarith [sq_nonneg (2 * (n : ℝ) * y + prevD1 n)]
  exact pos_of_mul_pos_right hpos (by positivity)

/-- Strict positivity of the denominator `prevD n (prevOptY n)` for `2 ≤ n`. -/
theorem prevD_prevOptY_pos {n : ℕ} (hn : 2 ≤ n) : 0 < prevD n (prevOptY n) :=
  prevD_pos hn (prevOptY n)

/-- Strict positivity of the optimization discriminant `b^2 - 4 a c` for `2 ≤ n`. -/
theorem prevOptDisc_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < (prevOptB n) ^ 2 - 4 * prevOptA n * prevOptC n := by
  have ha : 0 < prevOptA n := prevOptA_pos hn
  have hdet : 0 < 4 * prevD n 0 * (n : ℝ) - (prevD1 n) ^ 2 := prevDetD_pos hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hid :
      (n : ℝ) ^ 2 * ((prevOptB n) ^ 2 - 4 * prevOptA n * prevOptC n) =
        (2 * prevD n 0 * (n : ℝ) * prevN2 n - (prevD1 n) ^ 2 * prevN2 n +
            prevD1 n * (n : ℝ) * prevN1 n - 2 * (n : ℝ) ^ 2 * prevN n 0) ^ 2 +
          (4 * prevD n 0 * (n : ℝ) - (prevD1 n) ^ 2) * (prevOptA n) ^ 2 := by
    rw [prevOptA_apply, prevOptB_apply, prevOptC_apply]
    ring
  have hpos : 0 < (n : ℝ) ^ 2 * ((prevOptB n) ^ 2 - 4 * prevOptA n * prevOptC n) := by
    rw [hid]
    positivity
  exact pos_of_mul_pos_right hpos (sq_nonneg _)

private theorem prevOptY_quad_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    prevOptA n * (prevOptY n) ^ 2 + prevOptB n * prevOptY n + prevOptC n = 0 := by
  have ha : prevOptA n ≠ 0 := (prevOptA_pos hn).ne'
  have hdisc : 0 ≤ (prevOptB n) ^ 2 - 4 * prevOptA n * prevOptC n := (prevOptDisc_pos hn).le
  rw [prevOptY_apply]
  set s := Real.sqrt ((prevOptB n) ^ 2 - 4 * prevOptA n * prevOptC n)
  have hsq : s ^ 2 = (prevOptB n) ^ 2 - 4 * prevOptA n * prevOptC n := Real.sq_sqrt hdisc
  have ha2 : 2 * prevOptA n ≠ 0 := mul_ne_zero two_ne_zero ha
  field_simp [ha2]
  linear_combination hsq

/-- Quadratic root identity for cross-multiplication against `prevOptY n`. -/
theorem prevN_prevOptY_mul_prevD_sub {n : ℕ} (hn : 2 ≤ n) (ya : ℝ) :
    prevN n (prevOptY n) * prevD n ya - prevN n ya * prevD n (prevOptY n) =
      (prevOptY n - ya) ^ 2 *
        (Real.sqrt ((prevOptB n) ^ 2 - 4 * prevOptA n * prevOptC n) / 2) := by
  set y := prevOptY n
  have hquad : prevOptA n * y ^ 2 + prevOptB n * y + prevOptC n = 0 := prevOptY_quad_eq_zero hn
  have ha : prevOptA n ≠ 0 := (prevOptA_pos hn).ne'
  have hlin :
      prevOptA n * y + prevOptB n / 2 =
        -(Real.sqrt ((prevOptB n) ^ 2 - 4 * prevOptA n * prevOptC n) / 2) := by
    dsimp [y]
    rw [prevOptY_apply]
    set s := Real.sqrt ((prevOptB n) ^ 2 - 4 * prevOptA n * prevOptC n)
    field_simp [ha]
    ring
  have halg :
      prevN n y * prevD n ya - prevN n ya * prevD n y =
        (y - ya) * ((prevOptA n * y ^ 2 + prevOptB n * y + prevOptC n) -
          (y - ya) * (prevOptA n * y + prevOptB n / 2)) := by
    rw [prevD_eq_quad n y, prevD_eq_quad n ya, prevN_eq_quad n y, prevN_eq_quad n ya,
      prevOptA_apply, prevOptB_apply, prevOptC_apply]
    ring
  rw [halg, hquad, hlin]
  ring

private theorem prevN0_pos {n : ℕ} (hn : 2 ≤ n) : 0 < prevN n 0 := by
  rw [prevN0_eq_pow]
  rcases eq_or_lt_of_le hn with rfl | hn3
  · norm_num
  · have h86 : (18 : ℝ) * ((2 : ℝ) ^ n * (3 : ℝ) ^ n) < 8 * ((2 : ℝ) ^ n) ^ 3 := by
      have h1 := eight_mul_eight_pow_gt_eighteen_mul_six_pow hn3
      have h6 : (6 : ℝ) ^ n = (2 : ℝ) ^ n * (3 : ℝ) ^ n := by
        rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]
      have h8 : (8 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 3 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul, mul_comm 3 n, pow_mul]
      rwa [h6, h8] at h1
    have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ n := by
      have hnat : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
      exact_mod_cast hnat
    have hpow2 : (8 : ℝ) ≤ (2 : ℝ) ^ n := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn3
    have hpow3 : (27 : ℝ) ≤ (3 : ℝ) ^ n := by
      calc (27 : ℝ) = (3 : ℝ) ^ 3 := by norm_num
        _ ≤ (3 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn3
    nlinarith

/-- Strict positivity of the numerator `prevN n (prevOptY n)` for `2 ≤ n`. -/
theorem prevN_prevOptY_pos {n : ℕ} (hn : 2 ≤ n) : 0 < prevN n (prevOptY n) := by
  have hsub := prevN_prevOptY_mul_prevD_sub hn 0
  have hd0 : 0 < prevD n 0 := prevD_pos hn 0
  have hdy : 0 < prevD n (prevOptY n) := prevD_prevOptY_pos hn
  have hn0 : 0 < prevN n 0 := prevN0_pos hn
  have hnn :
      0 ≤ (prevOptY n - 0) ^ 2 *
        (Real.sqrt ((prevOptB n) ^ 2 - 4 * prevOptA n * prevOptC n) / 2) := by
    positivity
  have hprod : 0 < prevN n (prevOptY n) * prevD n 0 := by linarith [mul_pos hn0 hdy]
  exact pos_of_mul_pos_left hprod hd0.le

/-- Strict positivity of `prevMultBound n` for `2 ≤ n`. -/
theorem prevMultBound_pos {n : ℕ} (hn : 2 ≤ n) : 0 < prevMultBound n := by
  rw [prevMultBound_apply]
  exact div_pos (prevN_prevOptY_pos hn) (prevD_prevOptY_pos hn)


/-! ### Asymptotic approximations and decay helpers -/

/-- Six-term asymptotic approximation to `univariateRelaxationBound n` up to `o((3 / 4)^n)`. -/
def univAsympApprox (n : ℕ) : ℝ :=
  2 * (2 : ℝ) ^ n - (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ n -
    (9 * (2 * (n : ℝ) - 3)) / (8 * ((n : ℝ) - 1)) * (9 / 8 : ℝ) ^ n + 3 -
    (27 * (n : ℝ) * (4 * (n : ℝ) - 7)) / (32 * ((n : ℝ) - 1) ^ 2) * (27 / 32 : ℝ) ^ n +
    3 * (3 / 4 : ℝ) ^ n

/-- Unapplied function equation for `univAsympApprox`. -/
theorem univAsympApprox_def :
    univAsympApprox = fun n : ℕ ↦
      2 * (2 : ℝ) ^ n - (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ n -
        (9 * (2 * (n : ℝ) - 3)) / (8 * ((n : ℝ) - 1)) * (9 / 8 : ℝ) ^ n + 3 -
        (27 * (n : ℝ) * (4 * (n : ℝ) - 7)) / (32 * ((n : ℝ) - 1) ^ 2) * (27 / 32 : ℝ) ^ n +
        3 * (3 / 4 : ℝ) ^ n := by rfl

/-- Evaluation formula for `univAsympApprox`. -/
theorem univAsympApprox_apply (n : ℕ) :
    univAsympApprox n =
      2 * (2 : ℝ) ^ n - (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ n -
        (9 * (2 * (n : ℝ) - 3)) / (8 * ((n : ℝ) - 1)) * (9 / 8 : ℝ) ^ n + 3 -
        (27 * (n : ℝ) * (4 * (n : ℝ) - 7)) / (32 * ((n : ℝ) - 1) ^ 2) * (27 / 32 : ℝ) ^ n +
        3 * (3 / 4 : ℝ) ^ n := by rfl

/-- Two-term asymptotic approximation to `prevOptY n` accurate to `-1 + o(1)`. -/
def prevYApprox (n : ℕ) : ℝ :=
  (3 / (2 * ((n : ℝ) - 1))) * (3 / 2 : ℝ) ^ n -
    (9 * ((n : ℝ) - 3)) / (8 * ((n : ℝ) - 1) ^ 2) * (9 / 8 : ℝ) ^ n

/-- Unapplied function equation for `prevYApprox`. -/
theorem prevYApprox_def :
    prevYApprox = fun n : ℕ ↦
      (3 / (2 * ((n : ℝ) - 1))) * (3 / 2 : ℝ) ^ n -
        (9 * ((n : ℝ) - 3)) / (8 * ((n : ℝ) - 1) ^ 2) * (9 / 8 : ℝ) ^ n := by rfl

/-- Evaluation formula for `prevYApprox`. -/
theorem prevYApprox_apply (n : ℕ) :
    prevYApprox n =
      (3 / (2 * ((n : ℝ) - 1))) * (3 / 2 : ℝ) ^ n -
        (9 * ((n : ℝ) - 3)) / (8 * ((n : ℝ) - 1) ^ 2) * (9 / 8 : ℝ) ^ n := by rfl

/-- Three-term asymptotic approximation to `univariateRelaxationBound (2 * m)` up to
`o((9 / 8)^m)`. -/
def evenUnivApprox (m : ℕ) : ℝ :=
  2 * (4 : ℝ) ^ m - (3 / 2 : ℝ) * (9 / 4 : ℝ) ^ m -
    (9 * (4 * (m : ℝ) - 3)) / (8 * (2 * (m : ℝ) - 1)) * (81 / 64 : ℝ) ^ m

/-- Unapplied function equation for `evenUnivApprox`. -/
theorem evenUnivApprox_def :
    evenUnivApprox = fun m : ℕ ↦
      2 * (4 : ℝ) ^ m - (3 / 2 : ℝ) * (9 / 4 : ℝ) ^ m -
        (9 * (4 * (m : ℝ) - 3)) / (8 * (2 * (m : ℝ) - 1)) * (81 / 64 : ℝ) ^ m := by rfl

/-- Evaluation formula for `evenUnivApprox`. -/
theorem evenUnivApprox_apply (m : ℕ) :
    evenUnivApprox m =
      2 * (4 : ℝ) ^ m - (3 / 2 : ℝ) * (9 / 4 : ℝ) ^ m -
        (9 * (4 * (m : ℝ) - 3)) / (8 * (2 * (m : ℝ) - 1)) * (81 / 64 : ℝ) ^ m := by rfl

/-- Asymptotic approximation `-prevYApprox (2 * m)` to `suboptY m`. -/
def subYApprox (m : ℕ) : ℝ := -prevYApprox (2 * m)

/-- Unapplied function equation for `subYApprox`. -/
theorem subYApprox_def : subYApprox = fun m : ℕ ↦ -prevYApprox (2 * m) := by rfl

/-- Evaluation formula for `subYApprox`. -/
@[simp]
theorem subYApprox_apply (m : ℕ) : subYApprox m = -prevYApprox (2 * m) := by rfl

/-- Multivariate monomial evaluator `∑ (c, d, ds, du) ∈ ts, c * x^d * s^ds * u^du`. -/
def polyEval (x s u : ℝ) (ts : List (ℝ × ℕ × ℕ × ℕ)) : ℝ :=
  (ts.map fun t ↦ t.1 * x ^ t.2.1 * s ^ t.2.2.1 * u ^ t.2.2.2).sum

/-- Unapplied function equation for `polyEval`. -/
theorem polyEval_def :
    polyEval = fun x s u ts ↦
      (ts.map fun t ↦ t.1 * x ^ t.2.1 * s ^ t.2.2.1 * u ^ t.2.2.2).sum := by rfl

/-- Evaluation formula for `polyEval`. -/
theorem polyEval_apply (x s u : ℝ) (ts : List (ℝ × ℕ × ℕ × ℕ)) :
    polyEval x s u ts =
      (ts.map fun t ↦ t.1 * x ^ t.2.1 * s ^ t.2.2.1 * u ^ t.2.2.2).sum := by rfl

private def maxDeg : List (ℝ × ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | t :: ts => max t.2.1 (maxDeg ts)

private theorem abs_polyEval_le (k : ℕ) (ts : List (ℝ × ℕ × ℕ × ℕ)) :
    |polyEval (k : ℝ) ((3 / 4 : ℝ) ^ k) ((1 / 2 : ℝ) ^ k) ts| ≤
      (ts.map fun t ↦ |t.1|).sum * ((k : ℝ) + 1) ^ (maxDeg ts) := by
  rw [polyEval_apply]
  have hx : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hs0 : 0 ≤ (3 / 4 : ℝ) ^ k := by positivity
  have hs1 : (3 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hu0 : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  have hu1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hxp : 1 ≤ (k : ℝ) + 1 := by linarith
  induction ts with
  | nil => simp [maxDeg]
  | cons a ts ih =>
    simp only [List.map_cons, List.sum_cons, maxDeg]
    have haD : a.2.1 ≤ max a.2.1 (maxDeg ts) := le_max_left _ _
    have hD : maxDeg ts ≤ max a.2.1 (maxDeg ts) := le_max_right _ _
    have h1 : |a.1 * (k : ℝ) ^ a.2.1 * ((3 / 4 : ℝ) ^ k) ^ a.2.2.1 *
        ((1 / 2 : ℝ) ^ k) ^ a.2.2.2| ≤ |a.1| * ((k : ℝ) + 1) ^ max a.2.1 (maxDeg ts) := by
      rw [abs_mul, abs_mul, abs_mul]
      have hxa : |(k : ℝ) ^ a.2.1| ≤ ((k : ℝ) + 1) ^ max a.2.1 (maxDeg ts) := by
        rw [abs_of_nonneg (pow_nonneg hx _)]
        exact (pow_le_pow_left₀ hx (by linarith) a.2.1).trans (pow_le_pow_right₀ hxp haD)
      have hsa : |((3 / 4 : ℝ) ^ k) ^ a.2.2.1| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg hs0 _)]; exact pow_le_one₀ hs0 hs1
      have hua : |((1 / 2 : ℝ) ^ k) ^ a.2.2.2| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg hu0 _)]; exact pow_le_one₀ hu0 hu1
      calc |a.1| * |(k : ℝ) ^ a.2.1| * |((3 / 4 : ℝ) ^ k) ^ a.2.2.1| *
              |((1 / 2 : ℝ) ^ k) ^ a.2.2.2|
          ≤ |a.1| * ((k : ℝ) + 1) ^ max a.2.1 (maxDeg ts) * 1 * 1 :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hxa (abs_nonneg _))
              hsa (abs_nonneg _) (by positivity)) hua (abs_nonneg _) (by positivity)
        _ = |a.1| * ((k : ℝ) + 1) ^ max a.2.1 (maxDeg ts) := by ring
    have hpow : ((k : ℝ) + 1) ^ maxDeg ts ≤ ((k : ℝ) + 1) ^ max a.2.1 (maxDeg ts) :=
      pow_le_pow_right₀ hxp hD
    have hsum_nn : 0 ≤ (ts.map fun t ↦ |t.1|).sum := List.sum_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact abs_nonneg _
    have h2 : |(ts.map fun t ↦ t.1 * (k : ℝ) ^ t.2.1 * ((3 / 4 : ℝ) ^ k) ^ t.2.2.1 *
        ((1 / 2 : ℝ) ^ k) ^ t.2.2.2).sum| ≤
        (ts.map fun t ↦ |t.1|).sum * ((k : ℝ) + 1) ^ max a.2.1 (maxDeg ts) :=
      ih.trans (mul_le_mul_of_nonneg_left hpow hsum_nn)
    exact (abs_add_le _ _).trans (by linarith)

/-- Polynomial growth `C * (n + 1)^D` times exponential decay `r^n` with `0 ≤ r < 1` tends
to `0`. -/
theorem tendsto_poly_mul_pow_zero (C : ℝ) (D : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ C * ((n : ℝ) + 1) ^ D * r ^ n) atTop (nhds 0) := by
  have hdec : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ D * r ^ n) atTop (nhds 0) := by
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [zero_pow (by omega), mul_zero]
    · have hlim := tendsto_pow_const_div_const_pow_of_one_lt D (one_lt_one_div hr_pos hr1)
      have hshift : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ D / (1 / r) ^ (n + 1))
          atTop (nhds 0) := by
        simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
          hlim.comp (tendsto_add_atTop_nat 1)
      have heq : (fun n : ℕ ↦ ((n : ℝ) + 1) ^ D * r ^ n) =
          fun n : ℕ ↦ (1 / r) * (((n : ℝ) + 1) ^ D / (1 / r) ^ (n + 1)) := by
        funext n; rw [pow_succ, one_div, inv_pow, div_eq_mul_inv]; field_simp [hr_pos.ne']
      rw [heq]; simpa using hshift.const_mul (1 / r)
  simpa [mul_assoc] using hdec.const_mul C

/-- Product of `polyEval k (3/4)^k (1/2)^k ts` and `r^k` with `0 ≤ r < 1` tends to `0`. -/
theorem tendsto_polyEval_mul_pow_zero (ts : List (ℝ × ℕ × ℕ × ℕ)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦
        polyEval (n : ℝ) ((3 / 4 : ℝ) ^ n) ((1 / 2 : ℝ) ^ n) ts * r ^ n) atTop (nhds 0) := by
  refine squeeze_zero_norm ?_
    (tendsto_poly_mul_pow_zero (ts.map fun t ↦ |t.1|).sum (maxDeg ts) hr0 hr1)
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0 n)]
  exact mul_le_mul_of_nonneg_right (abs_polyEval_le n ts) (pow_nonneg hr0 n)

/-- Dividing a null sequence by `(a * n + b)^d` with `0 < a` preserves convergence to `0`. -/
theorem tendsto_div_linear_pow_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (nhds 0))
    (a b : ℝ) (ha : 0 < a) (d : ℕ) :
    Tendsto (fun n : ℕ ↦ f n / (a * (n : ℝ) + b) ^ d) atTop (nhds 0) := by
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ a * (n : ℝ) + b :=
    tendsto_atTop.mp ((tendsto_natCast_atTop_atTop (R := ℝ).const_mul_atTop ha).atTop_add
      (tendsto_const_nhds (x := b))) 1
  refine squeeze_zero_norm' ?_ (by simpa using hf.norm)
  filter_upwards [hev] with n hn
  have hden : 1 ≤ (a * (n : ℝ) + b) ^ d := one_le_pow₀ hn
  have hden0 : 0 ≤ (a * (n : ℝ) + b) ^ d := by linarith
  simp only [Real.norm_eq_abs, abs_div, abs_of_nonneg hden0]
  exact div_le_self (abs_nonneg _) hden

/-- Product of `n^k` and `r^n` with `0 ≤ r < 1` tends to `0`. -/
theorem tendsto_nat_mul_decay_zero (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * r ^ n) atTop (nhds 0) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [zero_pow (by omega), mul_zero]
  · have heq : (fun n : ℕ ↦ (n : ℝ) ^ k * r ^ n) = fun n : ℕ ↦ (n : ℝ) ^ k / (1 / r) ^ n := by
      funext n; rw [one_div, inv_pow, div_eq_mul_inv, inv_inv]
    rw [heq]; exact tendsto_pow_const_div_const_pow_of_one_lt k (one_lt_one_div hr_pos hr1)

/-- Dividing a null sequence by `(n : ℝ)` preserves convergence to `0`. -/
theorem tendsto_div_n_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ f n / (n : ℝ)) atTop (nhds 0) := by
  simpa [one_mul, add_zero, pow_one] using tendsto_div_linear_pow_zero hf 1 0 one_pos 1

/-- Dividing a scaled null sequence `c * f n` by `(n : ℝ)` preserves convergence to `0`. -/
theorem tendsto_mul_div_n_zero (c : ℝ) {f : ℕ → ℝ} (hf : Tendsto f atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ c * f n / (n : ℝ)) atTop (nhds 0) := by
  have h := hf.const_mul c
  rw [mul_zero] at h
  exact tendsto_div_n_zero h

/-- Linear combination `(a * n + b) * r^n` tends to `0` for `0 ≤ r < 1`. -/
theorem tendsto_linear_decay_zero (a b : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ (a * (n : ℝ) + b) * r ^ n) atTop (nhds 0) := by
  have h := ((tendsto_nat_mul_decay_zero 1 hr0 hr1).const_mul a).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul b)
  rw [mul_zero, mul_zero, add_zero] at h
  exact h.congr fun n ↦ by rw [pow_one]; ring

/-- Quadratic combination `(a * n^2 + b * n + c) * r^n` tends to `0` for `0 ≤ r < 1`. -/
theorem tendsto_quad_decay_zero (a b c : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ (a * (n : ℝ) ^ 2 + b * (n : ℝ) + c) * r ^ n) atTop (nhds 0) := by
  have h := ((tendsto_nat_mul_decay_zero 2 hr0 hr1).const_mul a).add
    (tendsto_linear_decay_zero b c hr0 hr1)
  rw [mul_zero, add_zero] at h
  exact h.congr fun n ↦ by ring

/-- The ratio `(a * n + b) / (c * n + d)` tends to `a / c` when `c ≠ 0`. -/
theorem tendsto_linear_div_linear (a b c d : ℝ) (hc : c ≠ 0) :
    Tendsto (fun n : ℕ ↦ (a * (n : ℝ) + b) / (c * (n : ℝ) + d)) atTop (nhds (a / c)) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (nhds 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hnum := (tendsto_const_nhds (x := a)).add (hinv.const_mul b)
  have hden := (tendsto_const_nhds (x := c)).add (hinv.const_mul d)
  rw [mul_zero, add_zero] at hnum hden
  refine (hnum.div hden hc).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Pi.div_apply]; field_simp [hn0]

/-- Rewrite `(2 : ℝ)^n` in terms of `u = (1 / 2 : ℝ)^n`. -/
theorem two_pow_eq_inv_half (n : ℕ) : (2 : ℝ) ^ n = ((1 / 2 : ℝ) ^ n)⁻¹ := by
  rw [← inv_pow]; norm_num

/-- Rewrite `(3 : ℝ)^n` in terms of `s = (3 / 4 : ℝ)^n` and `u = (1 / 2 : ℝ)^n`. -/
theorem three_pow_eq_s_mul_inv_half_sq (n : ℕ) :
    (3 : ℝ) ^ n = (3 / 4 : ℝ) ^ n * (((1 / 2 : ℝ) ^ n)⁻¹) ^ 2 := by
  rw [← inv_pow, show ((1 / 2 : ℝ)⁻¹) = (2 : ℝ) by norm_num, ← pow_mul, mul_comm n 2, pow_mul,
    ← mul_pow]; norm_num

/-- Rewrite `(4 : ℝ)^n` in terms of `u = (1 / 2 : ℝ)^n`. -/
theorem four_pow_eq_inv_half_sq (n : ℕ) : (4 : ℝ) ^ n = (((1 / 2 : ℝ) ^ n)⁻¹) ^ 2 := by
  rw [← inv_pow, show ((1 / 2 : ℝ)⁻¹) = (2 : ℝ) by norm_num, ← pow_mul, mul_comm n 2, pow_mul]
  norm_num

/-- Rewrite `(3 / 2 : ℝ)^n` in terms of `s = (3 / 4 : ℝ)^n` and `u = (1 / 2 : ℝ)^n`. -/
theorem three_halves_pow_eq (n : ℕ) :
    (3 / 2 : ℝ) ^ n = (3 / 4 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n)⁻¹ := by
  rw [← inv_pow, show ((1 / 2 : ℝ)⁻¹) = (2 : ℝ) by norm_num, ← mul_pow]; norm_num

/-- Rewrite `(9 / 8 : ℝ)^n` in terms of `s = (3 / 4 : ℝ)^n` and `u = (1 / 2 : ℝ)^n`. -/
theorem nine_eighths_pow_eq (n : ℕ) :
    (9 / 8 : ℝ) ^ n = ((3 / 4 : ℝ) ^ n) ^ 2 * ((1 / 2 : ℝ) ^ n)⁻¹ := by
  rw [← inv_pow, show ((1 / 2 : ℝ)⁻¹) = (2 : ℝ) by norm_num, ← pow_mul, mul_comm n 2, pow_mul,
    ← mul_pow]; norm_num

/-- Rewrite `(27 / 32 : ℝ)^n` in terms of `s = (3 / 4 : ℝ)^n` and `u = (1 / 2 : ℝ)^n`. -/
theorem twentyseven_thirtytwos_pow_eq (n : ℕ) :
    (27 / 32 : ℝ) ^ n = ((3 / 4 : ℝ) ^ n) ^ 3 * ((1 / 2 : ℝ) ^ n)⁻¹ := by
  rw [← inv_pow, show ((1 / 2 : ℝ)⁻¹) = (2 : ℝ) by norm_num, ← pow_mul, mul_comm n 3, pow_mul,
    ← mul_pow]; norm_num

private def univQP1Terms : List (ℝ × ℕ × ℕ × ℕ) :=
  [(-2187 / 32, 5, 3, 0), (15309 / 64, 4, 3, 0), (-107163 / 512, 3, 3, 0), (-729 / 32, 5, 2, 2),
   (2187 / 64, 4, 2, 2), (45927 / 512, 3, 2, 2), (-35721 / 256, 2, 2, 2), (729 / 16, 5, 2, 1),
   (-2187 / 32, 4, 2, 1), (-45927 / 256, 3, 2, 1), (35721 / 128, 2, 2, 1), (-729 / 16, 5, 2, 0),
   (729 / 4, 4, 2, 0), (-60507 / 256, 3, 2, 0), (25515 / 256, 2, 2, 0), (-243 / 8, 5, 1, 2),
   (2187 / 32, 4, 1, 2), (5103 / 64, 3, 1, 2), (-17739 / 64, 2, 1, 2), (5103 / 32, 1, 1, 2),
   (729 / 4, 5, 1, 1), (-9477 / 16, 4, 1, 1), (12393 / 32, 3, 1, 1), (10935 / 32, 2, 1, 1),
   (-5103 / 16, 1, 1, 1), (-243 / 8, 5, 1, 0), (243 / 4, 4, 1, 0), (243 / 4, 3, 1, 0),
   (-729 / 4, 2, 1, 0), (729 / 8, 1, 1, 0), (81 / 2, 5, 0, 3), (-567 / 8, 4, 0, 3),
   (-243 / 2, 3, 0, 3), (2349 / 8, 2, 0, 3), (-567 / 4, 1, 0, 3), (-891 / 8, 5, 0, 2),
   (3321 / 16, 4, 0, 2), (9963 / 32, 3, 0, 2), (-13527 / 16, 2, 0, 2), (15471 / 32, 1, 0, 2),
   (-729 / 16, 0, 0, 2), (162, 5, 0, 1), (-8505 / 16, 4, 0, 1), (6561 / 16, 3, 0, 1),
   (3483 / 16, 2, 0, 1), (-5589 / 16, 1, 0, 1), (729 / 8, 0, 0, 1), (81 / 2, 5, 0, 0),
   (-2673 / 16, 4, 0, 0), (4131 / 16, 3, 0, 0), (-891 / 4, 2, 0, 0), (2187 / 16, 1, 0, 0),
   (-729 / 16, 0, 0, 0)]

private def univQP2Terms : List (ℝ × ℕ × ℕ × ℕ) :=
  [(297 / 4, 5, 1, 2), (-2403 / 16, 4, 1, 2), (-729 / 4, 3, 1, 2), (9585 / 16, 2, 1, 2),
   (-3375 / 8, 1, 1, 2), (81, 0, 1, 2), (-729 / 4, 5, 1, 1), (7857 / 16, 4, 1, 1),
   (-81 / 2, 3, 1, 1), (-13851 / 16, 2, 1, 1), (6399 / 8, 1, 1, 1), (-405 / 2, 0, 1, 1),
   (27 / 2, 5, 1, 0), (-27 / 2, 4, 1, 0), (-405 / 4, 3, 1, 0), (621 / 2, 2, 1, 0),
   (-1323 / 4, 1, 1, 0), (243 / 2, 0, 1, 0), (-18, 5, 0, 3), (36, 4, 0, 3), (36, 3, 0, 3),
   (-144, 2, 0, 3), (126, 1, 0, 3), (-36, 0, 0, 3), (171 / 2, 5, 0, 2), (-747 / 4, 4, 0, 2),
   (-621 / 4, 3, 0, 2), (2925 / 4, 2, 0, 2), (-2709 / 4, 1, 0, 2), (405 / 2, 0, 0, 2),
   (-135, 5, 0, 1), (1593 / 4, 4, 0, 1), (-729 / 4, 3, 0, 1), (-1971 / 4, 2, 0, 1),
   (2457 / 4, 1, 0, 1), (-405 / 2, 0, 0, 1), (-54, 5, 0, 0), (243, 4, 0, 0), (-405, 3, 0, 0),
   (297, 2, 0, 0), (-81, 1, 0, 0)]

private def univQP3Terms : List (ℝ × ℕ × ℕ × ℕ) :=
  [(-42, 5, 1, 2), (84, 4, 1, 2), (84, 3, 1, 2), (-336, 2, 1, 2), (294, 1, 1, 2),
   (-84, 0, 1, 2), (75, 5, 1, 1), (-150, 4, 1, 1), (-150, 3, 1, 1), (600, 2, 1, 1),
   (-525, 1, 1, 1), (150, 0, 1, 1), (21, 5, 1, 0), (-78, 4, 1, 0), (102, 3, 1, 0),
   (-48, 2, 1, 0), (-3, 1, 1, 0), (6, 0, 1, 0), (-24, 5, 0, 2), (48, 4, 0, 2), (48, 3, 0, 2),
   (-192, 2, 0, 2), (168, 1, 0, 2), (-48, 0, 0, 2), (12, 5, 0, 1), (-24, 4, 0, 1),
   (-24, 3, 0, 1), (96, 2, 0, 1), (-84, 1, 0, 1), (24, 0, 0, 1), (12, 5, 0, 0), (-60, 4, 0, 0),
   (120, 3, 0, 0), (-120, 2, 0, 0), (60, 1, 0, 0), (-12, 0, 0, 0)]

private def prevQQ1Terms : List (ℝ × ℕ × ℕ × ℕ) :=
  [(-243 / 16, 3, 2, 0), (729 / 8, 2, 2, 0), (-2187 / 16, 1, 2, 0), (-81 / 16, 3, 1, 2),
   (81 / 8, 2, 1, 2), (1215 / 16, 1, 1, 2), (-729 / 4, 0, 1, 2), (81 / 16, 3, 1, 1),
   (-2187 / 16, 1, 1, 1), (2187 / 8, 0, 1, 1), (405 / 8, 3, 1, 0), (-1863 / 8, 2, 1, 0),
   (2187 / 8, 1, 1, 0), (-729 / 8, 0, 1, 0), (27 / 2, 3, 0, 2), (-351 / 2, 1, 0, 2),
   (162, 0, 0, 2), (9 / 2, 4, 0, 1), (-63, 3, 0, 1), (279 / 2, 2, 0, 1), (81, 1, 0, 1),
   (-162, 0, 0, 1), (-81 / 2, 4, 0, 0), (351 / 2, 3, 0, 0), (-459 / 2, 2, 0, 0),
   (189 / 2, 1, 0, 0)]

private def prevQQ2Terms : List (ℝ × ℕ × ℕ × ℕ) :=
  [(9 / 2, 4, 1, 2), (45 / 2, 3, 1, 2), (-387 / 2, 2, 1, 2), (603 / 2, 1, 1, 2),
   (-135, 0, 1, 2), (9 / 2, 4, 1, 1), (-189 / 2, 3, 1, 1), (657 / 2, 2, 1, 1),
   (-783 / 2, 1, 1, 1), (153, 0, 1, 1), (12, 4, 1, 0), (9, 3, 1, 0), (-144, 2, 1, 0),
   (213, 1, 1, 0), (-90, 0, 1, 0), (-6, 4, 0, 2), (-42, 3, 0, 2), (162, 2, 0, 2),
   (-174, 1, 0, 2), (60, 0, 0, 2), (8, 5, 0, 1), (66, 4, 0, 1), (-266, 3, 0, 1), (322, 2, 0, 1),
   (-150, 1, 0, 1), (20, 0, 0, 1), (36, 5, 0, 0), (-64, 4, 0, 0), (-176, 3, 0, 0),
   (552, 2, 0, 0), (-500, 1, 0, 0), (152, 0, 0, 0)]

private def prevQQ3Terms : List (ℝ × ℕ × ℕ × ℕ) :=
  [(-8, 5, 0, 1), (80, 3, 0, 1), (-160, 2, 0, 1), (120, 1, 0, 1), (-32, 0, 0, 1),
   (-24, 5, 0, 0), (-32, 4, 0, 0), (368, 3, 0, 0), (-672, 2, 0, 0), (488, 1, 0, 0),
   (-128, 0, 0, 0)]

/-! ### Step A: Univariate relaxation bound expansion -/

private theorem univL1_mul_u (n : ℕ) :
    univL1 n * (1 / 2 : ℝ) ^ n = 2 - ((n : ℝ) + 2) * (1 / 2 : ℝ) ^ n := by
  rw [univL1_apply, univEulerianCoeff1_apply, pow_succ', two_pow_eq_inv_half]
  set u := (1 / 2 : ℝ) ^ n; have hu : u ≠ 0 := by positivity
  field_simp [hu]

private theorem univL2_mul_u2 (n : ℕ) :
    univL2 n * ((1 / 2 : ℝ) ^ n) ^ 2 =
      ((n : ℝ) + 2) * ((1 / 2 : ℝ) ^ n) ^ 2 - 6 * (3 / 4 : ℝ) ^ n + 4 := by
  rw [univL2_apply, univEulerianCoeff1_apply, univEulerianCoeff2_apply, pow_succ' (2 : ℝ),
    pow_succ' (3 : ℝ), two_pow_eq_inv_half, three_pow_eq_s_mul_inv_half_sq]
  set u := (1 / 2 : ℝ) ^ n; have hu : u ≠ 0 := by positivity
  field_simp [hu]; ring

private theorem univL3_mul_u3 (n : ℕ) :
    univL3 n * ((1 / 2 : ℝ) ^ n) ^ 3 =
      -((n : ℝ) + 2) * ((1 / 2 : ℝ) ^ n) ^ 3 + 12 * (1 / 2 : ℝ) ^ n - 18 * (3 / 4 : ℝ) ^ n + 8 := by
  rw [univL3_apply, univEulerianCoeff1_apply, univEulerianCoeff2_apply, univEulerianCoeff3_apply,
    pow_succ' (2 : ℝ), pow_succ' (3 : ℝ), pow_succ' (4 : ℝ), two_pow_eq_inv_half,
    three_pow_eq_s_mul_inv_half_sq, four_pow_eq_inv_half_sq]
  set u := (1 / 2 : ℝ) ^ n; have hu : u ≠ 0 := by positivity
  field_simp [hu]; ring

private theorem tendsto_univL1_u :
    Tendsto (fun n : ℕ ↦ univL1 n * (1 / 2 : ℝ) ^ n) atTop (nhds 2) := by
  simp_rw [univL1_mul_u]
  have h := (tendsto_const_nhds (x := (2 : ℝ))).sub
    (tendsto_linear_decay_zero 1 2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  rw [sub_zero] at h
  exact h.congr fun n ↦ by ring

private theorem tendsto_univL2_u2 :
    Tendsto (fun n : ℕ ↦ univL2 n * ((1 / 2 : ℝ) ^ n) ^ 2) atTop (nhds 4) := by
  simp_rw [univL2_mul_u2]
  have h1 := tendsto_linear_decay_zero 1 2 (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  have hs := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num)).const_mul 6
  have h := (h1.sub hs).add (tendsto_const_nhds (x := (4 : ℝ)))
  rw [show (0 : ℝ) - 6 * 0 + 4 = 4 by norm_num] at h
  refine h.congr fun n ↦ ?_
  rw [show ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n by
    rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num]; ring

private theorem tendsto_univL3_u3 :
    Tendsto (fun n : ℕ ↦ univL3 n * ((1 / 2 : ℝ) ^ n) ^ 3) atTop (nhds 8) := by
  simp_rw [univL3_mul_u3]
  have h1 := tendsto_linear_decay_zero (-1) (-2) (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)
  have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).const_mul 12
  have h3 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num)).const_mul 18
  have h := ((h1.add h2).sub h3).add (tendsto_const_nhds (x := (8 : ℝ)))
  rw [show (0 : ℝ) + 12 * 0 - 18 * 0 + 8 = 8 by norm_num] at h
  refine h.congr fun n ↦ ?_
  rw [show ((1 / 2 : ℝ) ^ n) ^ 3 = (1 / 8 : ℝ) ^ n by
    rw [← pow_mul, mul_comm n 3, pow_mul]; norm_num]; ring

private theorem univ_quad_identity (n : ℕ) (hn : 2 ≤ n) :
    let d0 := univL0 n * univL2 n - (univL1 n) ^ 2
    let d1 := univL1 n * univL3 n - (univL2 n) ^ 2
    let p := univL0 n * univL3 n - univL1 n * univL2 n
    let u := (1 / 2 : ℝ) ^ n
    let s := (3 / 4 : ℝ) ^ n
    (d0 * (univAsympApprox n) ^ 2 - p * univAsympApprox n + d1) * u ^ 4 * ((n : ℝ) - 1) ^ 4 =
      s ^ 4 * polyEval (n : ℝ) s u univQP1Terms +
        s ^ 2 * u * polyEval (n : ℝ) s u univQP2Terms +
        u ^ 2 * polyEval (n : ℝ) s u univQP3Terms := by
  intro d0 d1 p u s
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  have hu : u ≠ 0 := by dsimp [u]; positivity
  have happr :
      univAsympApprox n * u * ((n : ℝ) - 1) ^ 2 =
        2 * ((n : ℝ) - 1) ^ 2 - (3 / 2 : ℝ) * ((n : ℝ) - 1) ^ 2 * s -
          (9 / 8 : ℝ) * (2 * (n : ℝ) - 3) * ((n : ℝ) - 1) * s ^ 2 +
          3 * ((n : ℝ) - 1) ^ 2 * u -
          (27 / 32 : ℝ) * (n : ℝ) * (4 * (n : ℝ) - 7) * s ^ 3 +
          3 * ((n : ℝ) - 1) ^ 2 * s * u := by
    rw [univAsympApprox_apply, two_pow_eq_inv_half, three_halves_pow_eq, nine_eighths_pow_eq,
      twentyseven_thirtytwos_pow_eq]
    change (2 * u⁻¹ - (3 / 2 : ℝ) * (s * u⁻¹) -
      (9 * (2 * (n : ℝ) - 3)) / (8 * ((n : ℝ) - 1)) * (s ^ 2 * u⁻¹) + 3 -
      (27 * (n : ℝ) * (4 * (n : ℝ) - 7)) / (32 * ((n : ℝ) - 1) ^ 2) * (s ^ 3 * u⁻¹) +
      3 * s) * u * ((n : ℝ) - 1) ^ 2 = _
    field_simp [hu, hn1]
  have hsplit :
      (d0 * (univAsympApprox n) ^ 2 - p * univAsympApprox n + d1) * u ^ 4 * ((n : ℝ) - 1) ^ 4 =
        (d0 * u ^ 2) * (univAsympApprox n * u * ((n : ℝ) - 1) ^ 2) ^ 2 -
          (p * u ^ 3) * ((n : ℝ) - 1) ^ 2 * (univAsympApprox n * u * ((n : ℝ) - 1) ^ 2) +
          (d1 * u ^ 4) * ((n : ℝ) - 1) ^ 4 := by ring
  have hd0u : d0 * u ^ 2 = (univL0 n) * (univL2 n * u ^ 2) - (univL1 n * u) ^ 2 := by
    dsimp [d0]; ring
  have hd1u : d1 * u ^ 4 = (univL1 n * u) * (univL3 n * u ^ 3) - (univL2 n * u ^ 2) ^ 2 := by
    dsimp [d1]; ring
  have hpu : p * u ^ 3 = (univL0 n) * (univL3 n * u ^ 3) - (univL1 n * u) * (univL2 n * u ^ 2) := by
    dsimp [p]; ring
  rw [hsplit, hd0u, hd1u, hpu, happr, univL0_apply, univL1_mul_u, univL2_mul_u2, univL3_mul_u3]
  dsimp [polyEval, univQP1Terms, univQP2Terms, univQP3Terms]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

private theorem tendsto_univ_d0_scaled :
    Tendsto (fun n : ℕ ↦ (univL0 n * univL2 n - (univL1 n) ^ 2) * ((1 / 2 : ℝ) ^ n) ^ 2 / (n : ℝ))
      atTop (nhds 4) := by
  have hsub := tendsto_univL2_u2.sub
    ((tendsto_univL1_u.pow 2).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [univL0_apply]; field_simp [hn0]

private theorem tendsto_univ_p_scaled :
    Tendsto (fun n : ℕ ↦ (univL0 n * univL3 n - univL1 n * univL2 n) * ((1 / 2 : ℝ) ^ n) ^ 3 /
      (n : ℝ)) atTop (nhds 8) := by
  have hsub := tendsto_univL3_u3.sub
    ((tendsto_univL1_u.mul tendsto_univL2_u2).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [univL0_apply]; field_simp [hn0]

private theorem tendsto_univ_d1_div_n_zero :
    Tendsto (fun n : ℕ ↦ (univL1 n * univL3 n - (univL2 n) ^ 2) * ((1 / 2 : ℝ) ^ n) ^ 4 / (n : ℝ))
      atTop (nhds 0) := by
  have hnum := (tendsto_univL1_u.mul tendsto_univL3_u3).sub (tendsto_univL2_u2.pow 2)
  rw [show (2 : ℝ) * 8 - 4 ^ 2 = 0 by norm_num] at hnum
  exact (hnum.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).congr fun n ↦ by ring

private theorem tendsto_univ_den_scaled :
    Tendsto (fun n : ℕ ↦
      (Real.sqrt ((univL0 n * univL3 n - univL1 n * univL2 n) ^ 2 -
        4 * (univL0 n * univL2 n - (univL1 n) ^ 2) * (univL1 n * univL3 n - (univL2 n) ^ 2)) +
        (2 * (univL0 n * univL2 n - (univL1 n) ^ 2) * univAsympApprox n -
          (univL0 n * univL3 n - univL1 n * univL2 n))) * ((1 / 2 : ℝ) ^ n) ^ 3 / (n : ℝ))
      atTop (nhds 16) := by
  have hd0 := tendsto_univ_d0_scaled
  have hp := tendsto_univ_p_scaled
  have hd1 := tendsto_univ_d1_div_n_zero
  have hdisc :
      Tendsto (fun n : ℕ ↦
        ((univL0 n * univL3 n - univL1 n * univL2 n) ^ 2 -
          4 * (univL0 n * univL2 n - (univL1 n) ^ 2) * (univL1 n * univL3 n - (univL2 n) ^ 2)) *
          ((1 / 2 : ℝ) ^ n) ^ 6 / (n : ℝ) ^ 2) atTop (nhds 64) := by
    have h := (hp.pow 2).sub ((hd0.const_mul 4).mul hd1)
    rw [show (8 : ℝ) ^ 2 - 4 * 4 * 0 = 64 by norm_num] at h
    exact h.congr fun n ↦ by ring
  have hsqrt :
      Tendsto (fun n : ℕ ↦
        Real.sqrt ((univL0 n * univL3 n - univL1 n * univL2 n) ^ 2 -
          4 * (univL0 n * univL2 n - (univL1 n) ^ 2) * (univL1 n * univL3 n - (univL2 n) ^ 2)) *
          ((1 / 2 : ℝ) ^ n) ^ 3 / (n : ℝ)) atTop (nhds 8) := by
    have hsr := hdisc.sqrt
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hsr
    refine hsr.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hdn : 0 ≤ (univL0 n * univL3 n - univL1 n * univL2 n) ^ 2 -
        4 * (univL0 n * univL2 n - (univL1 n) ^ 2) * (univL1 n * univL3 n - (univL2 n) ^ 2) :=
      (univDisc_pos hn).le
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hu0 : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ n) ^ 3 := by positivity
    have heq : ((univL0 n * univL3 n - univL1 n * univL2 n) ^ 2 -
          4 * (univL0 n * univL2 n - (univL1 n) ^ 2) * (univL1 n * univL3 n - (univL2 n) ^ 2)) *
          ((1 / 2 : ℝ) ^ n) ^ 6 / (n : ℝ) ^ 2 =
        ((univL0 n * univL3 n - univL1 n * univL2 n) ^ 2 -
          4 * (univL0 n * univL2 n - (univL1 n) ^ 2) * (univL1 n * univL3 n - (univL2 n) ^ 2)) *
          (((1 / 2 : ℝ) ^ n) ^ 3) ^ 2 / (n : ℝ) ^ 2 := by ring
    rw [heq, Real.sqrt_div (by positivity), Real.sqrt_mul hdn, Real.sqrt_sq hu0,
      Real.sqrt_sq hn0]
  have huA : Tendsto (fun n : ℕ ↦ univAsympApprox n * (1 / 2 : ℝ) ^ n) atTop (nhds 2) := by
    have hs := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)
    have hu := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hs2_rat :
        Tendsto (fun n : ℕ ↦ (9 * (2 * (n : ℝ) - 3)) / (8 * ((n : ℝ) - 1)) * ((3 / 4 : ℝ) ^ n) ^ 2)
          atTop (nhds 0) := by
      have hnum := tendsto_linear_decay_zero 18 (-27) (by norm_num : (0 : ℝ) ≤ 9 / 16) (by norm_num)
      refine (tendsto_div_linear_pow_zero hnum 8 (-8) (by norm_num) 1).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      rw [show ((3 / 4 : ℝ) ^ n) ^ 2 = (9 / 16 : ℝ) ^ n by
        rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num, pow_one]; ring
    have hs3_rat :
        Tendsto (fun n : ℕ ↦
          (27 * (n : ℝ) * (4 * (n : ℝ) - 7)) / (32 * ((n : ℝ) - 1) ^ 2) * ((3 / 4 : ℝ) ^ n) ^ 3)
          atTop (nhds 0) := by
      have hnum := tendsto_quad_decay_zero 108 (-189) 0 (by norm_num : (0 : ℝ) ≤ 27 / 64)
        (by norm_num)
      have hdiv := (tendsto_div_linear_pow_zero hnum 1 (-1) one_pos 2).div_const 32
      rw [zero_div] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn1 : ((n : ℝ) - 1) ≠ 0 := by
        have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
      rw [show ((3 / 4 : ℝ) ^ n) ^ 3 = (27 / 64 : ℝ) ^ n by
        rw [← pow_mul, mul_comm n 3, pow_mul]; norm_num,
        show (1 * (n : ℝ) + (-1 : ℝ)) = (n : ℝ) - 1 by ring]
      field_simp [hn1]; ring
    have hlim :=
      (((((tendsto_const_nhds (x := (2 : ℝ))).sub (hs.const_mul (3 / 2))).sub hs2_rat).add
        (hu.const_mul 3)).sub hs3_rat).add ((hs.mul hu).const_mul 3)
    rw [show (2 : ℝ) - 3 / 2 * 0 - 0 + 3 * 0 - 0 + 3 * (0 * 0) = 2 by norm_num] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : ((n : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
    have hu_ne : (1 / 2 : ℝ) ^ n ≠ 0 := by positivity
    rw [univAsympApprox_apply, two_pow_eq_inv_half, three_halves_pow_eq, nine_eighths_pow_eq,
      twentyseven_thirtytwos_pow_eq]
    field_simp [hu_ne, hn1]
  have hsum := hsqrt.add (((hd0.const_mul 2).mul huA).sub hp)
  rw [show (8 : ℝ) + (2 * 4 * 2 - 8) = 16 by norm_num] at hsum
  exact hsum.congr fun n ↦ by ring

/-- Asymptotic expansion `univariateRelaxationBound n - univAsympApprox n = o((3 / 4)^n)`. -/
theorem univariateRelaxationBound_sub_approx_isLittleO :
    (fun n ↦ univariateRelaxationBound n - univAsympApprox n) =o[atTop]
      (fun n : ℕ ↦ (3 / 4 : ℝ) ^ n) := by
  rw [isLittleO_atTop_iff_tendsto_div_zero (Eventually.of_forall fun n ↦ by positivity)]
  have hden := tendsto_univ_den_scaled
  have hden_ev : ∀ᶠ n in atTop,
      0 < (Real.sqrt ((univL0 n * univL3 n - univL1 n * univL2 n) ^ 2 -
        4 * (univL0 n * univL2 n - (univL1 n) ^ 2) * (univL1 n * univL3 n - (univL2 n) ^ 2)) +
        (2 * (univL0 n * univL2 n - (univL1 n) ^ 2) * univAsympApprox n -
          (univL0 n * univL3 n - univL1 n * univL2 n))) * ((1 / 2 : ℝ) ^ n) ^ 3 / (n : ℝ) :=
    hden.eventually (lt_mem_nhds (by norm_num))
  have hrem :
      Tendsto (fun n : ℕ ↦
        ((univL0 n * univL2 n - (univL1 n) ^ 2) * (univAsympApprox n) ^ 2 -
          (univL0 n * univL3 n - univL1 n * univL2 n) * univAsympApprox n +
          (univL1 n * univL3 n - (univL2 n) ^ 2)) * ((1 / 2 : ℝ) ^ n) ^ 4 * ((n : ℝ) - 1) ^ 4 /
          ((n : ℝ) * ((n : ℝ) - 1) ^ 4 * (1 / 2 : ℝ) ^ n * (3 / 4 : ℝ) ^ n)) atTop (nhds 0) := by
    have hp1 := tendsto_div_n_zero (tendsto_div_linear_pow_zero
      (tendsto_polyEval_mul_pow_zero univQP1Terms (by norm_num : (0 : ℝ) ≤ 27 / 32)
        (by norm_num)) 1 (-1) one_pos 4)
    have hp2 := tendsto_div_n_zero (tendsto_div_linear_pow_zero
      (tendsto_polyEval_mul_pow_zero univQP2Terms (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num)) 1 (-1) one_pos 4)
    have hp3 := tendsto_div_n_zero (tendsto_div_linear_pow_zero
      (tendsto_polyEval_mul_pow_zero univQP3Terms (by norm_num : (0 : ℝ) ≤ 2 / 3)
        (by norm_num)) 1 (-1) one_pos 4)
    have hsum := (hp1.add hp2).add hp3
    rw [add_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [univ_quad_identity n hn]
    have hs_ne : (3 / 4 : ℝ) ^ n ≠ 0 := by positivity
    have hu_ne : (1 / 2 : ℝ) ^ n ≠ 0 := by positivity
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : ((n : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
    have h27 : ((3 / 4 : ℝ) ^ n) ^ 4 / ((1 / 2 : ℝ) ^ n * (3 / 4 : ℝ) ^ n) =
        (27 / 32 : ℝ) ^ n := by
      rw [show ((3 / 4 : ℝ) ^ n) ^ 4 = ((3 / 4 : ℝ) ^ n) ^ 3 * (3 / 4 : ℝ) ^ n by ring,
        ← pow_mul, mul_comm n 3, pow_mul]
      field_simp [hs_ne, hu_ne]
      rw [← mul_pow]; norm_num
    have h34 : ((3 / 4 : ℝ) ^ n) ^ 2 * (1 / 2 : ℝ) ^ n /
        ((1 / 2 : ℝ) ^ n * (3 / 4 : ℝ) ^ n) = (3 / 4 : ℝ) ^ n := by
      field_simp [hs_ne, hu_ne]
    have h23 : ((1 / 2 : ℝ) ^ n) ^ 2 / ((1 / 2 : ℝ) ^ n * (3 / 4 : ℝ) ^ n) =
        (2 / 3 : ℝ) ^ n := by
      rw [sq]; field_simp [hs_ne, hu_ne]; rw [← mul_pow]; norm_num
    rw [show (1 * (n : ℝ) + (-1 : ℝ)) = (n : ℝ) - 1 by ring, ← h27, ← h34, ← h23]
    field_simp [hs_ne, hu_ne, hn_ne, hn1]
  have hfull := (hrem.const_mul (-2)).div hden (by norm_num)
  rw [show -2 * 0 / (16 : ℝ) = 0 by norm_num] at hfull
  refine hfull.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hden_ev] with n hn hpos
  rw [Pi.div_apply]
  set d0 := univL0 n * univL2 n - (univL1 n) ^ 2
  set d1 := univL1 n * univL3 n - (univL2 n) ^ 2
  set p := univL0 n * univL3 n - univL1 n * univL2 n
  have hd0_pos : 0 < d0 := univDet0_pos hn
  have hdisc_pos : 0 < p ^ 2 - 4 * d0 * d1 := univDisc_pos hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  have hs_ne : (3 / 4 : ℝ) ^ n ≠ 0 := by positivity
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  have hsum_ne : Real.sqrt (p ^ 2 - 4 * d0 * d1) + (2 * d0 * univAsympApprox n - p) ≠ 0 := by
    intro h0
    change 0 < (Real.sqrt (p ^ 2 - 4 * d0 * d1) + (2 * d0 * univAsympApprox n - p)) *
      ((1 / 2 : ℝ) ^ n) ^ 3 / (n : ℝ) at hpos
    rw [h0, zero_mul, zero_div] at hpos; exact lt_irrefl _ hpos
  rw [univariateRelaxationBound_apply]
  have hconj := add_sqrt_div_sub_eq_conj (fun _ : ℕ ↦ p) (fun _ : ℕ ↦ p ^ 2 - 4 * d0 * d1)
    (fun _ : ℕ ↦ 2 * d0) univAsympApprox n hdisc_pos.le (mul_ne_zero two_ne_zero hd0_pos.ne')
    hsum_ne
  rw [hconj]
  have hfac :
      p ^ 2 - 4 * d0 * d1 - (2 * d0 * univAsympApprox n - p) ^ 2 =
        -4 * d0 * (d0 * (univAsympApprox n) ^ 2 - p * univAsympApprox n + d1) := by ring
  rw [hfac]
  field_simp [hd0_pos.ne', hsum_ne, hn_pos.ne', hu_pos.ne', hs_ne, hn1]; ring

/-- Even-degree specialization:
`univariateRelaxationBound (2 * m) - evenUnivApprox m = o((9 / 8)^m)`. -/
theorem univariateRelaxationBound_even_sub_approx_isLittleO :
    (fun m ↦ univariateRelaxationBound (2 * m) - evenUnivApprox m) =o[atTop]
      (fun m : ℕ ↦ (9 / 8 : ℝ) ^ m) := by
  have hmain : (fun m : ℕ ↦ univariateRelaxationBound (2 * m) - univAsympApprox (2 * m)) =o[atTop]
      (fun m : ℕ ↦ (9 / 8 : ℝ) ^ m) := by
    have hcomp := univariateRelaxationBound_sub_approx_isLittleO.comp_tendsto
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩ :
        Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop)
    have h916 : (fun m : ℕ ↦ (3 / 4 : ℝ) ^ (2 * m)) =o[atTop] (fun m : ℕ ↦ (9 / 8 : ℝ) ^ m) := by
      rw [isLittleO_atTop_iff_tendsto_div_zero (Eventually.of_forall fun m ↦ by positivity)]
      have heq (m : ℕ) : (3 / 4 : ℝ) ^ (2 * m) / (9 / 8 : ℝ) ^ m = (1 / 2 : ℝ) ^ m := by
        rw [pow_mul, ← div_pow]; norm_num
      simp_rw [heq]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact hcomp.trans h916
  have hdiff : (fun m : ℕ ↦ univAsympApprox (2 * m) - evenUnivApprox m) =o[atTop]
      (fun m : ℕ ↦ (9 / 8 : ℝ) ^ m) := by
    rw [isLittleO_atTop_iff_tendsto_div_zero (Eventually.of_forall fun m ↦ by positivity)]
    have h89 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 8 / 9) (by norm_num)
    have h27 : Tendsto (fun m : ℕ ↦
        (27 * (2 * (m : ℝ)) * (4 * (2 * (m : ℝ)) - 7)) / (32 * (2 * (m : ℝ) - 1) ^ 2) *
          (729 / 1024 : ℝ) ^ m) atTop (nhds 0) := by
      have hnum := tendsto_quad_decay_zero 432 (-378) 0 (by norm_num : (0 : ℝ) ≤ 729 / 1024)
        (by norm_num)
      have hdiv := (tendsto_div_linear_pow_zero hnum 2 (-1) (by norm_num) 2).div_const 32
      rw [zero_div] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm1 : (2 * (m : ℝ) - 1) ≠ 0 := by
        have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm; linarith
      rw [show (2 * (m : ℝ) + (-1 : ℝ)) = 2 * (m : ℝ) - 1 by ring]
      field_simp [hm1]; ring
    have h916 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 16)
      (by norm_num)
    have hbr := (((tendsto_const_nhds (x := (3 : ℝ))).sub h27).add (h916.const_mul 3)).mul h89
    rw [show (3 - 0 + 3 * 0) * (0 : ℝ) = 0 by norm_num] at hbr
    refine hbr.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [univAsympApprox_apply, evenUnivApprox_apply]; push_cast
    have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
    have h94 : (9 / 4 : ℝ) ^ m = (3 / 2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
    have h81 : (81 / 64 : ℝ) ^ m = (9 / 8 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
    have h729 : (729 / 1024 : ℝ) ^ m = (27 / 32 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
    have h916' : (9 / 16 : ℝ) ^ m = (3 / 4 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
    have h89' : (8 / 9 : ℝ) ^ m = ((9 / 8 : ℝ) ^ m)⁻¹ := by rw [← inv_pow]; norm_num
    rw [h4, h94, h81, h729, h916', h89']; ring
  simpa using hmain.add hdiff

/-! ### Step B: Asymptotic expansion of `prevOptY` and `suboptY` -/

private theorem prevOptA_mul_u2 (n : ℕ) :
    prevOptA n * ((1 / 2 : ℝ) ^ n) ^ 2 =
      -12 * (n : ℝ) * (3 / 4 : ℝ) ^ n - 4 * (n : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 2 +
        4 * (n : ℝ) * (1 / 2 : ℝ) ^ n + 8 * (n : ℝ) - 16 * ((1 / 2 : ℝ) ^ n) ^ 2 +
        24 * (1 / 2 : ℝ) ^ n - 8 := by
  rw [prevOptA_apply, prevN2_eq_pow, prevD1_eq_pow, prevN1_eq_pow, two_pow_eq_inv_half,
    three_pow_eq_s_mul_inv_half_sq]
  set u := (1 / 2 : ℝ) ^ n; have hu : u ≠ 0 := by positivity
  field_simp [hu]; ring

private theorem prevOptB_mul_u3 (n : ℕ) :
    prevOptB n * ((1 / 2 : ℝ) ^ n) ^ 3 =
      -4 * (n : ℝ) * (3 / 4 : ℝ) ^ n * (1 / 2 : ℝ) ^ n + 36 * (n : ℝ) * (3 / 4 : ℝ) ^ n -
        4 * (n : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 3 - 4 * (n : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 2 -
        16 * (n : ℝ) * (1 / 2 : ℝ) ^ n - 16 * (n : ℝ) +
        24 * (3 / 4 : ℝ) ^ n * (1 / 2 : ℝ) ^ n - 24 * (3 / 4 : ℝ) ^ n -
        40 * ((1 / 2 : ℝ) ^ n) ^ 3 + 56 * ((1 / 2 : ℝ) ^ n) ^ 2 - 32 * (1 / 2 : ℝ) ^ n + 16 := by
  rw [prevOptB_apply, prevN2_eq_pow, prevD0_eq_pow, prevN0_eq_pow, two_pow_eq_inv_half,
    three_pow_eq_s_mul_inv_half_sq]
  set u := (1 / 2 : ℝ) ^ n; have hu : u ≠ 0 := by positivity
  field_simp [hu]; ring

private theorem prevOptC_mul_u4 (n : ℕ) :
    prevOptC n * ((1 / 2 : ℝ) ^ n) ^ 4 =
      8 * (n : ℝ) * (3 / 4 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n) ^ 2 +
        36 * (n : ℝ) * (3 / 4 : ℝ) ^ n * (1 / 2 : ℝ) ^ n -
        8 * (n : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 3 - 24 * (n : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 2 -
        16 * (n : ℝ) * (1 / 2 : ℝ) ^ n - 72 * ((3 / 4 : ℝ) ^ n) ^ 2 +
        104 * (3 / 4 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n) ^ 2 +
        104 * (3 / 4 : ℝ) ^ n * (1 / 2 : ℝ) ^ n + 24 * (3 / 4 : ℝ) ^ n -
        32 * ((1 / 2 : ℝ) ^ n) ^ 3 - 128 * ((1 / 2 : ℝ) ^ n) ^ 2 := by
  rw [prevOptC_apply, prevN1_eq_pow, prevD0_eq_pow, prevN0_eq_pow, prevD1_eq_pow,
    two_pow_eq_inv_half, three_pow_eq_s_mul_inv_half_sq]
  set u := (1 / 2 : ℝ) ^ n; have hu : u ≠ 0 := by positivity
  field_simp [hu]; ring

private theorem prev_quad_identity (n : ℕ) (hn : 2 ≤ n) :
    let u := (1 / 2 : ℝ) ^ n
    let s := (3 / 4 : ℝ) ^ n
    (prevOptA n * (prevYApprox n) ^ 2 + prevOptB n * prevYApprox n + prevOptC n) *
        u ^ 4 * ((n : ℝ) - 1) ^ 4 =
      -16 * (n : ℝ) * ((n : ℝ) - 1) ^ 4 * u +
        s ^ 3 * polyEval (n : ℝ) s u prevQQ1Terms +
        s * u * polyEval (n : ℝ) s u prevQQ2Terms +
        u ^ 2 * polyEval (n : ℝ) s u prevQQ3Terms := by
  intro u s
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  have hu : u ≠ 0 := by dsimp [u]; positivity
  have happr :
      prevYApprox n * u * ((n : ℝ) - 1) ^ 2 =
        (3 / 2 : ℝ) * ((n : ℝ) - 1) * s - (9 / 8 : ℝ) * ((n : ℝ) - 3) * s ^ 2 := by
    rw [prevYApprox_apply, three_halves_pow_eq, nine_eighths_pow_eq]
    change ((3 / (2 * ((n : ℝ) - 1))) * (s * u⁻¹) -
      (9 * ((n : ℝ) - 3)) / (8 * ((n : ℝ) - 1) ^ 2) * (s ^ 2 * u⁻¹)) * u * ((n : ℝ) - 1) ^ 2 = _
    field_simp [hu, hn1]
  have hsplit :
      (prevOptA n * (prevYApprox n) ^ 2 + prevOptB n * prevYApprox n + prevOptC n) *
          u ^ 4 * ((n : ℝ) - 1) ^ 4 =
        (prevOptA n * u ^ 2) * (prevYApprox n * u * ((n : ℝ) - 1) ^ 2) ^ 2 +
          (prevOptB n * u ^ 3) * ((n : ℝ) - 1) ^ 2 * (prevYApprox n * u * ((n : ℝ) - 1) ^ 2) +
          (prevOptC n * u ^ 4) * ((n : ℝ) - 1) ^ 4 := by ring
  rw [hsplit, happr, prevOptA_mul_u2, prevOptB_mul_u3, prevOptC_mul_u4]
  dsimp [polyEval, prevQQ1Terms, prevQQ2Terms, prevQQ3Terms]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

private theorem tendsto_prevOptA_scaled :
    Tendsto (fun n : ℕ ↦ prevOptA n * ((1 / 2 : ℝ) ^ n) ^ 2 / (n : ℝ)) atTop (nhds 8) := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num)).const_mul (-12)).add
    (tendsto_const_nhds (x := (8 : ℝ)))
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  have h8 := (tendsto_const_nhds (x := (8 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have h_rest := ((h2.const_mul (-4)).add (h1.const_mul 4)).sub
    (((tendsto_mul_div_n_zero 16 h2).sub (tendsto_mul_div_n_zero 24 h1)).add h8)
  have htot := h.add h_rest
  rw [show (-12 : ℝ) * 0 + 8 + ((-4 * 0 + 4 * 0) - (0 - 0 + 0)) = 8 by norm_num] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [prevOptA_mul_u2, show ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n by
    rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num]
  field_simp [hn0]; ring

private theorem tendsto_prevOptB_scaled :
    Tendsto (fun n : ℕ ↦ prevOptB n * ((1 / 2 : ℝ) ^ n) ^ 3 / (n : ℝ))
      atTop (nhds (-16)) := by
  have hs := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)
  have hu := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hsu := hs.mul hu
  rw [mul_zero] at hsu
  have hu2 : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n) ^ 2) atTop (nhds 0) := by
    simpa using hu.pow 2
  have hu3 : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n) ^ 3) atTop (nhds 0) := by
    simpa using hu.pow 3
  have h0 := ((((hsu.const_mul (-4)).add (hs.const_mul 36)).sub (hu3.const_mul 4)).sub
    (hu2.const_mul 4)).sub (hu.const_mul 16)
  have hdiv := (((((tendsto_mul_div_n_zero 24 hsu).sub
    (tendsto_mul_div_n_zero 24 hs)).sub (tendsto_mul_div_n_zero 40 hu3)).add
    (tendsto_mul_div_n_zero 56 hu2)).sub (tendsto_mul_div_n_zero 32 hu)).add
    ((tendsto_const_nhds (x := (16 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hlim := (h0.sub (tendsto_const_nhds (x := (16 : ℝ)))).add hdiv
  rw [show (-4 * 0 + 36 * 0 - 4 * 0 - 4 * 0 - 16 * 0 - (16 : ℝ)) +
    (0 - 0 - 0 + 0 - 0 + 0) = -16 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [prevOptB_mul_u3]; field_simp [hn0]; ring

private theorem tendsto_prevOptC_scaled :
    Tendsto (fun n : ℕ ↦ prevOptC n * ((1 / 2 : ℝ) ^ n) ^ 4 / (n : ℝ)) atTop (nhds 0) := by
  have hs := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)
  have hu := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hu2 : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n) ^ 2) atTop (nhds 0) := by
    simpa using hu.pow 2
  have hu3 : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n) ^ 3) atTop (nhds 0) := by
    simpa using hu.pow 3
  have hs2 : Tendsto (fun n : ℕ ↦ ((3 / 4 : ℝ) ^ n) ^ 2) atTop (nhds 0) := by
    simpa using hs.pow 2
  have hsu := hs.mul hu
  rw [mul_zero] at hsu
  have hsu2 := hs.mul hu2
  rw [mul_zero] at hsu2
  have h0 := (((hsu2.const_mul 8).add (hsu.const_mul 36)).sub (hu3.const_mul 8)).sub
    ((hu2.const_mul 24).add (hu.const_mul 16))
  have hdiv := (((((tendsto_mul_div_n_zero (-72) hs2).add
    (tendsto_mul_div_n_zero 104 hsu2)).add (tendsto_mul_div_n_zero 104 hsu)).add
    (tendsto_mul_div_n_zero 24 hs)).sub (tendsto_mul_div_n_zero 32 hu3)).sub
    (tendsto_mul_div_n_zero 128 hu2)
  have hlim := h0.add hdiv
  rw [show (8 * 0 + 36 * 0 - 8 * 0 - (24 * 0 + 16 * 0)) +
    ((0 : ℝ) + 0 + 0 + 0 - 0 - 0) = 0 by norm_num] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [prevOptC_mul_u4]; field_simp [hn0]; ring

/-- Scaled discriminant square-root limit `√(prevOptB^2 - 4 * prevOptA * prevOptC) * u^3 / n → 16`.
-/
theorem tendsto_prevOptDisc_scaled_sqrt :
    Tendsto (fun n : ℕ ↦
      Real.sqrt ((prevOptB n) ^ 2 - 4 * prevOptA n * prevOptC n) * ((1 / 2 : ℝ) ^ n) ^ 3 /
        (n : ℝ)) atTop (nhds 16) := by
  have hdisc :
      Tendsto (fun n : ℕ ↦
        ((prevOptB n) ^ 2 - 4 * prevOptA n * prevOptC n) * (((1 / 2 : ℝ) ^ n) ^ 6) / (n : ℝ) ^ 2)
        atTop (nhds 256) := by
    have h := (tendsto_prevOptB_scaled.pow 2).sub
      ((tendsto_prevOptA_scaled.const_mul 4).mul tendsto_prevOptC_scaled)
    rw [show (-16 : ℝ) ^ 2 - 4 * 8 * 0 = 256 by norm_num] at h
    exact h.congr fun n ↦ by ring
  have hsr := hdisc.sqrt
  rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hsr
  refine hsr.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hdn : 0 ≤ (prevOptB n) ^ 2 - 4 * prevOptA n * prevOptC n := (prevOptDisc_pos hn).le
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hu0 : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ n) ^ 3 := by positivity
  have heq : ((prevOptB n) ^ 2 - 4 * prevOptA n * prevOptC n) * (((1 / 2 : ℝ) ^ n) ^ 6) /
      (n : ℝ) ^ 2 =
      ((prevOptB n) ^ 2 - 4 * prevOptA n * prevOptC n) * (((1 / 2 : ℝ) ^ n) ^ 3) ^ 2 /
        (n : ℝ) ^ 2 := by ring
  rw [heq, Real.sqrt_div (by positivity), Real.sqrt_mul hdn, Real.sqrt_sq hu0,
    Real.sqrt_sq hn0]

/-- Scaled limit `prevYApprox n * (1 / 2)^n → 0`. -/
theorem tendsto_prevYApprox_mul_u :
    Tendsto (fun n : ℕ ↦ prevYApprox n * (1 / 2 : ℝ) ^ n) atTop (nhds 0) := by
  have hs := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)
  have h1 : Tendsto (fun n : ℕ ↦ (3 / 2 : ℝ) * (3 / 4 : ℝ) ^ n / ((n : ℝ) - 1)) atTop (nhds 0) := by
    have h := hs.const_mul (3 / 2); rw [mul_zero] at h
    refine (tendsto_div_linear_pow_zero h 1 (-1) one_pos 1).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn; rw [pow_one]; ring
  have h2 : Tendsto (fun n : ℕ ↦
      (9 * ((n : ℝ) - 3)) / (8 * ((n : ℝ) - 1) ^ 2) * ((3 / 4 : ℝ) ^ n) ^ 2) atTop (nhds 0) := by
    have hnum := tendsto_linear_decay_zero 9 (-27) (by norm_num : (0 : ℝ) ≤ 9 / 16) (by norm_num)
    have hdiv := (tendsto_div_linear_pow_zero hnum 1 (-1) one_pos 2).div_const 8
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : ((n : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
    rw [show ((3 / 4 : ℝ) ^ n) ^ 2 = (9 / 16 : ℝ) ^ n by
      rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num,
      show (1 * (n : ℝ) + (-1 : ℝ)) = (n : ℝ) - 1 by ring]
    field_simp [hn1]; ring
  have hlim := h1.sub h2
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  have hu : (1 / 2 : ℝ) ^ n ≠ 0 := by positivity
  rw [prevYApprox_apply, three_halves_pow_eq, nine_eighths_pow_eq]
  field_simp [hu, hn1]

/-- First-order difference limit `prevOptY n - prevYApprox n → -1` as `n → ∞`. -/
theorem prevOptY_sub_approx_tendsto :
    Tendsto (fun n : ℕ ↦ prevOptY n - prevYApprox n) atTop (nhds (-1)) := by
  have hA := tendsto_prevOptA_scaled
  have hB := tendsto_prevOptB_scaled
  have hsqrt := tendsto_prevOptDisc_scaled_sqrt
  have hyA_u := tendsto_prevYApprox_mul_u
  have hden := (hB.neg.sub ((hA.const_mul 2).mul hyA_u)).add hsqrt
  rw [show -(-16 : ℝ) - 2 * 8 * 0 + 16 = 32 by norm_num] at hden
  have hden_ev : ∀ᶠ n in atTop,
      0 < ((-prevOptB n - 2 * prevOptA n * prevYApprox n) +
        Real.sqrt ((prevOptB n) ^ 2 - 4 * prevOptA n * prevOptC n)) *
        ((1 / 2 : ℝ) ^ n) ^ 3 / (n : ℝ) :=
    (hden.congr fun n ↦ by ring).eventually (lt_mem_nhds (by norm_num))
  have hnum :
      Tendsto (fun n : ℕ ↦
        (prevOptA n * (prevYApprox n) ^ 2 + prevOptB n * prevYApprox n + prevOptC n) *
          ((1 / 2 : ℝ) ^ n) ^ 4 * ((n : ℝ) - 1) ^ 4 /
          ((1 / 2 : ℝ) ^ n * (n : ℝ) * ((n : ℝ) - 1) ^ 4)) atTop (nhds (-16)) := by
    have hq1 := tendsto_div_n_zero (tendsto_div_linear_pow_zero
      (tendsto_polyEval_mul_pow_zero prevQQ1Terms (by norm_num : (0 : ℝ) ≤ 27 / 32)
        (by norm_num)) 1 (-1) one_pos 4)
    have hq2 := tendsto_div_n_zero (tendsto_div_linear_pow_zero
      (tendsto_polyEval_mul_pow_zero prevQQ2Terms (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num)) 1 (-1) one_pos 4)
    have hq3 := tendsto_div_n_zero (tendsto_div_linear_pow_zero
      (tendsto_polyEval_mul_pow_zero prevQQ3Terms (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)) 1 (-1) one_pos 4)
    have hlim := (((tendsto_const_nhds (x := (-16 : ℝ))).add hq1).add hq2).add hq3
    rw [show (-16 : ℝ) + 0 + 0 + 0 = -16 by norm_num] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [prev_quad_identity n hn]
    have hu_ne : (1 / 2 : ℝ) ^ n ≠ 0 := by positivity
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : ((n : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
    have h27 : ((3 / 4 : ℝ) ^ n) ^ 3 / (1 / 2 : ℝ) ^ n = (27 / 32 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm n 3, pow_mul, ← div_pow]; norm_num
    rw [show (1 * (n : ℝ) + (-1 : ℝ)) = (n : ℝ) - 1 by ring, ← h27]
    field_simp [hu_ne, hn_ne, hn1]
  have hfull := ((hA.const_mul 4).mul hnum).div ((hA.const_mul 2).mul hden) (by norm_num)
  rw [show (4 * 8 * (-16 : ℝ)) / (2 * 8 * 32) = -1 by norm_num] at hfull
  refine hfull.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hden_ev] with n hn hpos
  rw [Pi.div_apply]
  have ha_pos : 0 < prevOptA n := prevOptA_pos hn
  have hdisc_pos : 0 < (prevOptB n) ^ 2 - 4 * prevOptA n * prevOptC n := prevOptDisc_pos hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  have hsum_ne :
      (-prevOptB n - 2 * prevOptA n * prevYApprox n) +
        Real.sqrt ((prevOptB n) ^ 2 - 4 * prevOptA n * prevOptC n) ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_div] at hpos; exact lt_irrefl _ hpos
  rw [prevOptY_apply]
  have hconj := sub_sqrt_div_sub_eq_conj (fun _ : ℕ ↦ -prevOptB n)
    (fun _ : ℕ ↦ (prevOptB n) ^ 2 - 4 * prevOptA n * prevOptC n) (fun _ : ℕ ↦ 2 * prevOptA n)
    prevYApprox n hdisc_pos.le (mul_ne_zero two_ne_zero ha_pos.ne') hsum_ne
  rw [hconj]
  have hfac :
      (-prevOptB n - 2 * prevOptA n * prevYApprox n) ^ 2 -
          ((prevOptB n) ^ 2 - 4 * prevOptA n * prevOptC n) =
        4 * prevOptA n *
          (prevOptA n * (prevYApprox n) ^ 2 + prevOptB n * prevYApprox n + prevOptC n) := by ring
  rw [hfac]
  field_simp [ha_pos.ne', hsum_ne, hn_pos.ne', hu_pos.ne', hn1]

private theorem prevYApprox_isEquivalent :
    prevYApprox ~[atTop] fun n : ℕ ↦ (3 : ℝ) ^ (n + 1) / ((2 : ℝ) ^ (n + 1) * (n : ℝ)) := by
  rw [isEquivalent_atTop_iff_tendsto_div_one ?_]
  · have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (nhds 1) := by
      have h := tendsto_linear_div_linear 1 0 1 (-1) one_ne_zero
      rw [div_one] at h
      exact h.congr fun n ↦ by ring
    have h2 :
        Tendsto (fun n : ℕ ↦
          (3 / 4 : ℝ) * ((n : ℝ) * ((n : ℝ) - 3) / ((n : ℝ) - 1) ^ 2) * (3 / 4 : ℝ) ^ n)
          atTop (nhds 0) := by
      have hnum := (tendsto_quad_decay_zero 1 (-3) 0 (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num)).const_mul (3 / 4)
      rw [mul_zero] at hnum
      refine (tendsto_div_linear_pow_zero hnum 1 (-1) one_pos 2).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn; ring
    have hsub := hn.sub h2
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : ((n : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    have h3n : (3 : ℝ) ^ n ≠ 0 := by positivity
    rw [prevYApprox_apply, pow_succ (3 : ℝ) n, pow_succ (2 : ℝ) n,
      show (3 / 2 : ℝ) ^ n = (3 : ℝ) ^ n / (2 : ℝ) ^ n by rw [div_pow],
      show (9 / 8 : ℝ) ^ n = ((3 : ℝ) ^ n) ^ 2 / ((2 : ℝ) ^ n) ^ 3 by
        rw [div_pow, show (9 : ℝ) = 3 ^ 2 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num,
          ← pow_mul, ← pow_mul, mul_comm 2 n, mul_comm 3 n, pow_mul, pow_mul],
      show (3 / 4 : ℝ) ^ n = (3 : ℝ) ^ n / ((2 : ℝ) ^ n) ^ 2 by
        rw [div_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 n, pow_mul]]
    field_simp [hn0, hn1, h2n, h3n]; ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); positivity

/-- Proposition 13.1 (asymptotics of `prevOptY`):
`prevOptY n ~ 3^(n + 1) / (2^(n + 1) * n)` as `n → ∞`. -/
theorem isEquivalent_prevOptY :
    Asymptotics.IsEquivalent Filter.atTop prevOptY
      (fun n ↦ (3 : ℝ) ^ (n + 1) / ((2 : ℝ) ^ (n + 1) * (n : ℝ))) := by
  have hlo : (fun n : ℕ ↦ prevOptY n - prevYApprox n) =o[atTop]
      (fun n : ℕ ↦ (3 : ℝ) ^ (n + 1) / ((2 : ℝ) ^ (n + 1) * (n : ℝ))) := by
    rw [isLittleO_atTop_iff_tendsto_div_zero ?_]
    · have h1 := tendsto_nat_mul_decay_zero 1 (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
      have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 / 3 : ℝ) ^ (n + 1)) atTop (nhds 0) := by
        have h := h1.const_mul (2 / 3 : ℝ); rw [mul_zero] at h
        exact h.congr fun n ↦ by rw [pow_one, pow_succ]; ring
      have hprod := prevOptY_sub_approx_tendsto.mul hinv
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have h3n : (3 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      have h2n : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [div_pow]; field_simp [h3n, h2n, hn0]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); positivity
  exact (prevYApprox_isEquivalent.add_isLittleO hlo).congr_left (Eventually.of_forall fun n ↦ by
    dsimp [Pi.add_apply]; ring)

/-- Proposition 13.1 (asymptotics of `suboptY`):
`suboptY m ~ -3^(2m + 1) / (2^(2m + 1) * (2m))` as `m → ∞`. -/
theorem isEquivalent_suboptY :
    Asymptotics.IsEquivalent Filter.atTop suboptY
      (fun m ↦ -(3 : ℝ) ^ (2 * m + 1) / ((2 : ℝ) ^ (2 * m + 1) * (2 * (m : ℝ)))) := by
  have heven : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  exact (((isEquivalent_prevOptY.comp_tendsto heven).neg).congr_left
    (Eventually.of_forall fun m ↦ by
      dsimp [Function.comp_def]; rw [suboptY_eq_neg_prevOptY])).congr_right
    (Eventually.of_forall fun m ↦ by dsimp [Function.comp_def]; push_cast; ring)

end

end

end Papers.arxiv_2507_18434
