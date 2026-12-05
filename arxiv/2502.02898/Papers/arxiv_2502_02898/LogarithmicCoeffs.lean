module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanju Mandal, Molla Basir Ahamed, "Results
   on Logarithmic Coefficients for the Class of Bounded Turning Functions", arXiv:2502.02898v1,
   https://arxiv.org/abs/2502.02898v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02898.Defs
public import Papers.arxiv_2502_02898.LogarithmicFormulas
import PaperLib.Analysis.UnivalentFunctions.CaratheodoryCoeff
import PaperLib.Analysis.UnivalentFunctions.CaratheodoryInequalities

/-!
# Sharp Logarithmic Coefficient Bounds, Fourth-Order Expansion Counterexample, and Zalcman
Functional

This module proves sharp upper bounds for the first four logarithmic coefficients
$\gamma_1, \gamma_2, \gamma_3, \gamma_4$ of functions in the bounded turning class
$\mathcal{BT}_{\mathfrak{B}}$ associated with the bean-shaped domain, proves the sharp
generalized Zalcman bound $|a_2 a_3 - a_4| \le 1/8$, and records a verified counterexample to
the fourth-coefficient expansion and fourth-order Carathéodory auxiliary inequality stated in the
source preprint. All results are proved under standard Lean axioms.

## Source correspondence

Corresponds to Theorem 3.1, Theorem 5.1, and the fourth-order expansion discrepancy on equations
`(2.14)`, `(2.16)`, `(2.23)`, and `(3.10)` in `arXiv:2502.02898v1`:

- `norm_logCoeff_one_le`, `norm_logCoeff_two_le`, `norm_logCoeff_three_le`,
  `norm_logCoeff_four_le`, `theorem_3_1`: sharp upper bounds of Theorem 3.1.
- `norm_logCoeff_one_beanExtremal_one` through `norm_logCoeff_four_beanExtremal_four`,
  `theorem_3_1_sharp`: sharpness for the extremal functions $f_1, f_2, f_3, f_4$.
- `fourth_coeff_expansion_counterexample`, `lemmaE_hypothesis_fails_for_true_gamma4`:
  verified counterexample to `(2.14)`, `(2.16)`, `(2.23)`, `(3.10)` and the Lemma E hypothesis.
- `norm_zalcman_two_three_le`, `norm_zalcman_two_three_beanExtremal_three`: Theorem 5.1.
-/

public section

namespace Papers.arxiv_2502_02898

open Complex Metric Set

/-! ### Taylor-Coefficient and Rotation Helpers -/

private lemma taylorCoeffZero_two_eq (p : ℂ → ℂ) :
    taylorCoeffZero p 2 = iteratedDeriv 2 p 0 / 2 := by
  rw [taylorCoeffZero_def]
  norm_num [Nat.factorial]

private lemma taylorCoeffZero_three_eq (p : ℂ → ℂ) :
    taylorCoeffZero p 3 = iteratedDeriv 3 p 0 / 6 := by
  rw [taylorCoeffZero_def]
  norm_num [Nat.factorial]

private lemma taylorCoeffZero_comp_mul {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    {u : ℂ} (hu : ‖u‖ ≤ 1) (k : ℕ) :
    taylorCoeffZero (fun z ↦ p (u * z)) k = u ^ k * taylorCoeffZero p k := by
  have hp_diff : DifferentiableOn ℂ p (ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
  have hsum : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (u ^ n * taylorCoeffZero p n) * z ^ n) (p (u * z)) := by
    intro z hz
    have huz : u * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff] at hz ⊢
      calc
        ‖u * z‖ = ‖u‖ * ‖z‖ := norm_mul u z
        _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg z)
        _ < 1 := by linarith
    exact (hasSum_taylorCoeffZero_mul_pow hp_diff huz).congr_fun fun n ↦ by
      rw [mul_pow]; ring
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum k

private lemma exists_unit_rotation_nonneg (p : ℂ → ℂ) (hp : IsNormalizedCaratheodory p) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      IsNormalizedCaratheodory (fun z ↦ p (u * z)) ∧
      (deriv (fun z ↦ p (u * z)) 0).im = 0 ∧
      0 ≤ (deriv (fun z ↦ p (u * z)) 0).re := by
  set u : ℂ := if deriv p 0 = 0 then 1 else ((‖deriv p 0‖ : ℝ) : ℂ) / deriv p 0
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  refine ⟨u, hu, hp.comp_mul hu.le, ?_, ?_⟩
  · rw [hp.deriv_comp_mul_zero u]
    dsimp only [u]
    split_ifs with h0
    · simp [h0]
    · rw [div_mul_cancel₀ _ h0, Complex.ofReal_im]
  · rw [hp.deriv_comp_mul_zero u]
    dsimp only [u]
    split_ifs with h0
    · simp [h0]
    · rw [div_mul_cancel₀ _ h0, Complex.ofReal_re]
      exact norm_nonneg _

/-! ### Polynomial Positivity Lemmas for the Fourth Logarithmic Coefficient -/

private lemma poly_P1_a_nonneg {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ 4608 * x ^ 4 * y ^ 3 - 5536 * x ^ 4 * y ^ 2 + 1360 * x ^ 4 * y - 503 * x ^ 4 -
      9216 * x ^ 3 * y ^ 3 - 3744 * x ^ 3 * y ^ 2 + 9216 * x ^ 3 * y + 3744 * x ^ 3 -
      9216 * x ^ 2 * y ^ 3 + 7328 * x ^ 2 * y ^ 2 + 3248 * x ^ 2 * y +
      9216 * x * y ^ 3 + 3744 * x * y ^ 2 - 9216 * x * y - 3744 * x +
      4608 * y ^ 3 - 1792 * y ^ 2 - 4608 * y + 4608 := by
  have hx1' : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hy1' : 0 ≤ 1 - y := sub_nonneg.mpr hy1
  have h :
      4608 * x ^ 4 * y ^ 3 - 5536 * x ^ 4 * y ^ 2 + 1360 * x ^ 4 * y - 503 * x ^ 4 -
        9216 * x ^ 3 * y ^ 3 - 3744 * x ^ 3 * y ^ 2 + 9216 * x ^ 3 * y + 3744 * x ^ 3 -
        9216 * x ^ 2 * y ^ 3 + 7328 * x ^ 2 * y ^ 2 + 3248 * x ^ 2 * y +
        9216 * x * y ^ 3 + 3744 * x * y ^ 2 - 9216 * x * y - 3744 * x +
        4608 * y ^ 3 - 1792 * y ^ 2 - 4608 * y + 4608 =
      7757 / 30 +
        4608 * x ^ 2 * (1 - x) ^ 2 * y ^ 3 +
        9340199 / 4320 * (x + y - 1) ^ 2 +
        7010519 / 2160 * (2 * x - 1) ^ 2 * y * (1 - y) +
        149435 / 96 * (2 * y - 1) ^ 2 * y +
        35903 / 1080 * (2 * y - 1) ^ 2 * x * (1 - x) +
        1181353 / 4320 * (x - 2 * y + 1) ^ 2 +
        2457277 / 4320 * (x - 2 * y + 1) ^ 2 * y +
        101203 / 864 * (2 * x - y) ^ 2 +
        1 / 4 * (2 * x - y) ^ 2 * x +
        3311 / 3 * (2 * x - y) ^ 2 * x * (1 - x) +
        44723 / 4320 * (x - 2 * y) ^ 2 * y +
        793 / 3 * (x - 2 * y) ^ 2 * x * (1 - x) +
        13049 / 8 * (x ^ 2 + y - 1) ^ 2 * (1 - y) +
        20359 / 72 * (3 * x ^ 2 - 1) ^ 2 * (1 - y) +
        5536 / 9 * (3 * x ^ 2 - 1) ^ 2 * y * (1 - y) +
        936 * (2 * x * y - x) ^ 2 * (1 - x) +
        1152 * (2 * x * y - x) ^ 2 * (1 - y) +
        2304 * (2 * x * y - y) ^ 2 * (1 - y) := by ring
  rw [h]
  positivity

private lemma poly_P1_b_nonneg {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ 4608 * x ^ 4 * y ^ 3 + 5536 * x ^ 4 * y ^ 2 + 1360 * x ^ 4 * y - 503 * x ^ 4 -
      9216 * x ^ 3 * y ^ 3 - 3744 * x ^ 3 * y ^ 2 + 9216 * x ^ 3 * y + 3744 * x ^ 3 -
      9216 * x ^ 2 * y ^ 3 - 7328 * x ^ 2 * y ^ 2 + 3248 * x ^ 2 * y +
      9216 * x * y ^ 3 + 3744 * x * y ^ 2 - 9216 * x * y - 3744 * x +
      4608 * y ^ 3 + 1792 * y ^ 2 - 4608 * y + 4608 := by
  have hx1' : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hy1' : 0 ≤ 1 - y := sub_nonneg.mpr hy1
  have h :
      4608 * x ^ 4 * y ^ 3 + 5536 * x ^ 4 * y ^ 2 + 1360 * x ^ 4 * y - 503 * x ^ 4 -
        9216 * x ^ 3 * y ^ 3 - 3744 * x ^ 3 * y ^ 2 + 9216 * x ^ 3 * y + 3744 * x ^ 3 -
        9216 * x ^ 2 * y ^ 3 - 7328 * x ^ 2 * y ^ 2 + 3248 * x ^ 2 * y +
        9216 * x * y ^ 3 + 3744 * x * y ^ 2 - 9216 * x * y - 3744 * x +
        4608 * y ^ 3 + 1792 * y ^ 2 - 4608 * y + 4608 =
      11236480 / 28567 * (1 - x) ^ 3 +
        3744 / 11 * (1 - x) ^ 4 * (1 - y) ^ 3 +
        58176 / 11 * x ^ 2 * (1 - x) ^ 2 * y ^ 3 +
        159151 / 212 * (2 * x - 1) ^ 2 +
        1545381 / 2597 * (2 * x - 1) ^ 2 * x * (1 - x) +
        83483712 / 28567 * (2 * x - 1) ^ 2 * y * (1 - y) +
        13355806 / 28567 * (2 * y - 1) ^ 2 * y +
        478595 / 2597 * (x - 2 * y + 1) ^ 2 +
        35323514 / 28567 * (x - 2 * y + 1) ^ 2 * y +
        2172852 / 2597 * (x - 2 * y + 1) ^ 2 * x * (1 - x) +
        5049998 / 28567 * (x - 2 * y) ^ 2 * y +
        44991844 / 28567 * (x - 2 * y) ^ 2 * x * (1 - x) +
        56894556 / 28567 * (x ^ 2 - y) ^ 2 * y +
        74356724 / 28567 * (x ^ 2 + y - 1) ^ 2 * (1 - y) +
        38440887 / 114268 * (2 * x ^ 2 - 1) ^ 2 +
        9498088 / 28567 * (3 * x ^ 2 - 1) ^ 2 * y +
        1152 * (2 * x * y - x) ^ 2 * (1 - y) +
        21600 / 11 * (2 * x * y - y) ^ 2 * (1 - y) +
        11480 / 11 * (2 * x ^ 2 * y - x) ^ 2 +
        936 / 11 * (2 * x ^ 2 * y - x) ^ 2 * (1 - y) := by ring
  rw [h]
  positivity

private lemma quad_nonneg_of_umax {A B C u umax : ℝ} (hA : 0 < A) (hu : u ≤ umax)
    (h1 : 0 ≤ -(2 * A * umax + B)) (h2 : 0 ≤ A * umax ^ 2 + B * umax + C) :
    0 ≤ A * u ^ 2 + B * u + C := by
  have hdiff : 0 ≤ umax - u := sub_nonneg.mpr hu
  have hid : A * u ^ 2 + B * u + C =
      (A * umax ^ 2 + B * umax + C) + (umax - u) * (-(2 * A * umax + B) + A * (umax - u)) := by
    ring
  rw [hid]
  positivity

private lemma poly_R1_nonneg {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hcond : x * (13 + 32 * y) ≤ 32 * (1 - y)) :
    0 ≤ 18432 * x ^ 4 * y ^ 3 + 5632 * x ^ 4 * y ^ 2 + 11729 * x ^ 4 * y + 515 * x ^ 4 -
      18432 * x ^ 2 * y ^ 3 - 11264 * x ^ 2 * y ^ 2 - 11729 * x ^ 2 * y +
      7695 * x ^ 2 + 5632 * y ^ 2 := by
  set u : ℝ := x ^ 2
  set A : ℝ := 18432 * y ^ 3 + 5632 * y ^ 2 + 11729 * y + 515
  set B : ℝ := -18432 * y ^ 3 - 11264 * y ^ 2 - 11729 * y + 7695
  set C : ℝ := 5632 * y ^ 2
  have hgoal :
      18432 * x ^ 4 * y ^ 3 + 5632 * x ^ 4 * y ^ 2 + 11729 * x ^ 4 * y + 515 * x ^ 4 -
        18432 * x ^ 2 * y ^ 3 - 11264 * x ^ 2 * y ^ 2 - 11729 * x ^ 2 * y +
        7695 * x ^ 2 + 5632 * y ^ 2 = A * u ^ 2 + B * u + C := by
    dsimp only [u, A, B, C]; ring
  rw [hgoal]
  have hA : 0 < A := by dsimp only [A]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hu0 : 0 ≤ u := sq_nonneg x
  by_cases hy310 : y ≤ 3 / 10
  · have h1 : 0 ≤ 3 / 10 - y := sub_nonneg.mpr hy310
    have hB : 0 ≤ B := by
      have hid : B =
          285000 * (3 / 10 - y) ^ 3 +
          6522100 / 9 * y * (3 / 10 - y) ^ 2 +
          5011280 / 9 * y ^ 2 * (3 / 10 - y) +
          888292 / 9 * y ^ 3 := by dsimp only [B]; ring
      rw [hid]; positivity
    positivity
  · by_cases hy35 : y ≤ 3 / 5
    · have h1 : 0 ≤ y - 3 / 10 := by linarith
      have h2 : 0 ≤ 3 / 5 - y := sub_nonneg.mpr hy35
      have hD : 0 ≤ 4 * A * C - B ^ 2 := by
        have hid : 4 * A * C - B ^ 2 =
            345952931056 / 81 * (3 / 5 - y) ^ 6 +
            9871746433472 / 81 * (y - 3 / 10) * (3 / 5 - y) ^ 5 +
            44448686060960 / 81 * (y - 3 / 10) ^ 2 * (3 / 5 - y) ^ 4 +
            84740407117760 / 81 * (y - 3 / 10) ^ 3 * (3 / 5 - y) ^ 3 +
            80255352857840 / 81 * (y - 3 / 10) ^ 4 * (3 / 5 - y) ^ 2 +
            36636101053952 / 81 * (y - 3 / 10) ^ 5 * (3 / 5 - y) +
            6170743926784 / 81 * (y - 3 / 10) ^ 6 := by dsimp only [A, B, C]; ring
        rw [hid]; positivity
      have h4 : 0 ≤ 4 * A * (A * u ^ 2 + B * u + C) := by
        have hid : 4 * A * (A * u ^ 2 + B * u + C) =
            (2 * A * u + B) ^ 2 + (4 * A * C - B ^ 2) := by ring
        rw [hid]; positivity
      nlinarith
    · have h1 : 0 ≤ y - 3 / 5 := by linarith
      have h2 : 0 ≤ 1 - y := sub_nonneg.mpr hy1
      have hd : 0 < 13 + 32 * y := by linarith
      set umax : ℝ := (32 * (1 - y) / (13 + 32 * y)) ^ 2
      have hu_le : u ≤ umax := by
        have hx_le : x ≤ 32 * (1 - y) / (13 + 32 * y) :=
          (le_div_iff₀ hd).mpr hcond
        exact pow_le_pow_left₀ hx0 hx_le 2
      have hN1 : 0 ≤ -(2 * A * umax + B) * (13 + 32 * y) ^ 2 := by
        have hid : -(2 * A * umax + B) * (13 + 32 * y) ^ 2 =
            1252672157 / 4 * (1 - y) ^ 5 +
            69840752365 / 16 * (y - 3 / 5) * (1 - y) ^ 4 +
            67882704875 / 4 * (y - 3 / 5) ^ 2 * (1 - y) ^ 3 +
            229619781375 / 8 * (y - 3 / 5) ^ 3 * (1 - y) ^ 2 +
            44945578125 / 2 * (y - 3 / 5) ^ 4 * (1 - y) +
            106723828125 / 16 * (y - 3 / 5) ^ 5 := by
          dsimp only [A, B, umax]; field_simp [hd.ne']; ring
        rw [hid]; positivity
      have hN2 : 0 ≤ (A * umax ^ 2 + B * umax + C) * (13 + 32 * y) ^ 4 := by
        have hid : (A * umax ^ 2 + B * umax + C) * (13 + 32 * y) ^ 4 =
            314994887960 * (1 - y) ^ 6 +
            2810479178800 * (y - 3 / 5) * (1 - y) ^ 5 +
            12107950241000 * (y - 3 / 5) ^ 2 * (1 - y) ^ 4 +
            28386187380000 * (y - 3 / 5) ^ 3 * (1 - y) ^ 3 +
            35985272625000 * (y - 3 / 5) ^ 4 * (1 - y) ^ 2 +
            22904268750000 * (y - 3 / 5) ^ 5 * (1 - y) +
            5638359375000 * (y - 3 / 5) ^ 6 := by
          dsimp only [A, B, C, umax]; field_simp [hd.ne']; ring
        rw [hid]; positivity
      exact quad_nonneg_of_umax hA hu_le
        (nonneg_of_mul_nonneg_left hN1 (pow_pos hd 2))
        (nonneg_of_mul_nonneg_left hN2 (pow_pos hd 4))

private lemma poly_R2_nonneg {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hcond : x * (13 + 32 * y) ≤ 32 * (1 - y)) :
    0 ≤ 18432 * x ^ 4 * y ^ 3 + 27776 * x ^ 4 * y ^ 2 + 11729 * x ^ 4 * y + 515 * x ^ 4 -
      18432 * x ^ 2 * y ^ 3 - 40576 * x ^ 2 * y ^ 2 - 11729 * x ^ 2 * y +
      7695 * x ^ 2 + 12800 * y ^ 2 := by
  set u : ℝ := x ^ 2
  set A : ℝ := 18432 * y ^ 3 + 27776 * y ^ 2 + 11729 * y + 515
  set B : ℝ := -18432 * y ^ 3 - 40576 * y ^ 2 - 11729 * y + 7695
  set C : ℝ := 12800 * y ^ 2
  have hgoal :
      18432 * x ^ 4 * y ^ 3 + 27776 * x ^ 4 * y ^ 2 + 11729 * x ^ 4 * y + 515 * x ^ 4 -
        18432 * x ^ 2 * y ^ 3 - 40576 * x ^ 2 * y ^ 2 - 11729 * x ^ 2 * y +
        7695 * x ^ 2 + 12800 * y ^ 2 = A * u ^ 2 + B * u + C := by
    dsimp only [u, A, B, C]; ring
  rw [hgoal]
  have hA : 0 < A := by dsimp only [A]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hu0 : 0 ≤ u := sq_nonneg x
  by_cases hy310 : y ≤ 3 / 10
  · have h1 : 0 ≤ 3 / 10 - y := sub_nonneg.mpr hy310
    have hB : 0 ≤ B := by
      have hid : B =
          285000 * (3 / 10 - y) ^ 3 +
          6522100 / 9 * y * (3 / 10 - y) ^ 2 +
          4131920 / 9 * y ^ 2 * (3 / 10 - y) +
          8932 / 9 * y ^ 3 := by dsimp only [B]; ring
      rw [hid]; positivity
    positivity
  · by_cases hy35 : y ≤ 3 / 5
    · have h1 : 0 ≤ y - 3 / 10 := by linarith
      have h2 : 0 ≤ 3 / 5 - y := sub_nonneg.mpr hy35
      have hD : 0 ≤ 4 * A * C - B ^ 2 := by
        have hid : 4 * A * C - B ^ 2 =
            1199965555792 / 27 * (3 / 5 - y) ^ 6 +
            11332829766464 / 27 * (y - 3 / 10) * (3 / 5 - y) ^ 5 +
            38356180183520 / 27 * (y - 3 / 10) ^ 2 * (3 / 5 - y) ^ 4 +
            62559778944320 / 27 * (y - 3 / 10) ^ 3 * (3 / 5 - y) ^ 3 +
            52288044518480 / 27 * (y - 3 / 10) ^ 4 * (3 / 5 - y) ^ 2 +
            20752393009664 / 27 * (y - 3 / 10) ^ 5 * (3 / 5 - y) +
            2791638519808 / 27 * (y - 3 / 10) ^ 6 := by dsimp only [A, B, C]; ring
        rw [hid]; positivity
      have h4 : 0 ≤ 4 * A * (A * u ^ 2 + B * u + C) := by
        have hid : 4 * A * (A * u ^ 2 + B * u + C) =
            (2 * A * u + B) ^ 2 + (4 * A * C - B ^ 2) := by ring
        rw [hid]; positivity
      nlinarith
    · have h1 : 0 ≤ y - 3 / 5 := by linarith
      have h2 : 0 ≤ 1 - y := sub_nonneg.mpr hy1
      have hd : 0 < 13 + 32 * y := by linarith
      set umax : ℝ := (32 * (1 - y) / (13 + 32 * y)) ^ 2
      have hu_le : u ≤ umax := by
        have hx_le : x ≤ 32 * (1 - y) / (13 + 32 * y) :=
          (le_div_iff₀ hd).mpr hcond
        exact pow_le_pow_left₀ hx0 hx_le 2
      have hN1 : 0 ≤ -(2 * A * umax + B) * (13 + 32 * y) ^ 2 := by
        have hid : -(2 * A * umax + B) * (13 + 32 * y) ^ 2 =
            4506131117 / 4 * (1 - y) ^ 5 +
            174016265005 / 16 * (y - 3 / 5) * (1 - y) ^ 4 +
            147876080075 / 4 * (y - 3 / 5) ^ 2 * (1 - y) ^ 3 +
            466036893375 / 8 * (y - 3 / 5) ^ 3 * (1 - y) ^ 2 +
            87041503125 / 2 * (y - 3 / 5) ^ 4 * (1 - y) +
            199468828125 / 16 * (y - 3 / 5) ^ 5 := by
          dsimp only [A, B, umax]; field_simp [hd.ne']; ring
        rw [hid]; positivity
      have hN2 : 0 ≤ (A * umax ^ 2 + B * umax + C) * (13 + 32 * y) ^ 4 := by
        have hid : (A * umax ^ 2 + B * umax + C) * (13 + 32 * y) ^ 4 =
            606869866760 * (1 - y) ^ 6 +
            6346171363600 * (y - 3 / 5) * (1 - y) ^ 5 +
            28543053227000 * (y - 3 / 5) ^ 2 * (1 - y) ^ 4 +
            66505101660000 * (y - 3 / 5) ^ 3 * (1 - y) ^ 3 +
            82887694875000 * (y - 3 / 5) ^ 4 * (1 - y) ^ 2 +
            52055156250000 * (y - 3 / 5) ^ 5 * (1 - y) +
            12814453125000 * (y - 3 / 5) ^ 6 := by
          dsimp only [A, B, C, umax]; field_simp [hd.ne']; ring
        rw [hid]; positivity
      exact quad_nonneg_of_umax hA hu_le
        (nonneg_of_mul_nonneg_left hN1 (pow_pos hd 2))
        (nonneg_of_mul_nonneg_left hN2 (pow_pos hd 4))

private lemma fourth_logCoeff_real_bound {x y s : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hs1 : s ≤ 1) :
    503 / 2304 * x ^ 4 + 85 / 144 * x ^ 2 * (1 - x ^ 2) * y +
      1 / 72 * (1 - x ^ 2) * |56 - 173 * x ^ 2| * y ^ 2 +
      2 * x ^ 2 * (1 - x ^ 2) * y ^ 3 +
      (1 - x ^ 2) * (1 - y ^ 2) *
        (x * (13 / 8 + 4 * y) * s + 2 * y * s ^ 2 + 2 * (1 - s ^ 2)) ≤ 2 := by
  have hr1 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hr2 : 0 ≤ 1 - y ^ 2 := by nlinarith
  suffices hP : 0 ≤ 2304 * (2 - (503 / 2304 * x ^ 4 + 85 / 144 * x ^ 2 * (1 - x ^ 2) * y +
      1 / 72 * (1 - x ^ 2) * |56 - 173 * x ^ 2| * y ^ 2 +
      2 * x ^ 2 * (1 - x ^ 2) * y ^ 3 +
      (1 - x ^ 2) * (1 - y ^ 2) *
        (x * (13 / 8 + 4 * y) * s + 2 * y * s ^ 2 + 2 * (1 - s ^ 2)))) by linarith
  by_cases habs : 0 ≤ 56 - 173 * x ^ 2
  · rw [abs_of_nonneg habs]
    by_cases hcond : 32 * (1 - y) ≤ x * (13 + 32 * y)
    · have hP1 := poly_P1_a_nonneg hx0 hx1 hy0 hy1
      have hdiff : 0 ≤ 288 * (1 - x ^ 2) * (1 - y ^ 2) * (1 - s) *
          (x * (13 + 32 * y) - 16 * (1 - y) * (1 + s)) := by
        have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
        have hlin : 0 ≤ x * (13 + 32 * y) - 16 * (1 - y) * (1 + s) := by nlinarith
        positivity
      linarith
    · push Not at hcond
      have hR := poly_R1_nonneg hx0 hy0 hy1 hcond.le
      have hsq : 0 ≤ 4608 * (1 - x ^ 2) * (1 + y) *
          ((1 - y) * s - x * (13 + 32 * y) / 32) ^ 2 := by positivity
      linarith
  · rw [abs_of_neg (lt_of_not_ge habs)]
    by_cases hcond : 32 * (1 - y) ≤ x * (13 + 32 * y)
    · have hP1 := poly_P1_b_nonneg hx0 hx1 hy0 hy1
      have hdiff : 0 ≤ 288 * (1 - x ^ 2) * (1 - y ^ 2) * (1 - s) *
          (x * (13 + 32 * y) - 16 * (1 - y) * (1 + s)) := by
        have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
        have hlin : 0 ≤ x * (13 + 32 * y) - 16 * (1 - y) * (1 + s) := by nlinarith
        positivity
      linarith
    · push Not at hcond
      have hR := poly_R2_nonneg hx0 hy0 hy1 hcond.le
      have hsq : 0 ≤ 4608 * (1 - x ^ 2) * (1 + y) *
          ((1 - y) * s - x * (13 + 32 * y) / 32) ^ 2 := by positivity
      linarith

/-! ### Sharp Bounds on the First Four Logarithmic Coefficients (Theorem 3.1) -/

/-- Sharp bound $|\gamma_1| \le 1/8$ for every function $f \in \mathcal{BT}_{\mathfrak{B}}$. -/
theorem norm_logCoeff_one_le {f : ℂ → ℂ} (hf : IsBeanBoundedTurning f) :
    ‖logCoeff f 1‖ ≤ 1 / 8 := by
  obtain ⟨p, hp, ha2, -, -, -⟩ := hf.exists_isNormalizedCaratheodory_coeffs
  obtain ⟨t₁, _, ht₁, -, hc1, -⟩ := hp.exists_coeff_one_two_repr
  rw [logCoeff_one_eq hf.isNormalizedAnalytic, ha2, taylorCoeffZero_one, hc1]
  have h : 2 * t₁ / 8 / 2 = t₁ / 8 := by ring
  rw [h, norm_div, Complex.norm_ofNat]
  linarith

/-- Sharp bound $|\gamma_2| \le 1/12$ for every function $f \in \mathcal{BT}_{\mathfrak{B}}$. -/
theorem norm_logCoeff_two_le {f : ℂ → ℂ} (hf : IsBeanBoundedTurning f) :
    ‖logCoeff f 2‖ ≤ 1 / 12 := by
  obtain ⟨p, hp, ha2, ha3, -, -⟩ := hf.exists_isNormalizedCaratheodory_coeffs
  have hg2 : logCoeff f 2 =
      (iteratedDeriv 2 p 0 / 2 - (23 / 32 : ℂ) * (deriv p 0) ^ 2) / 24 := by
    rw [logCoeff_two_eq hf.isNormalizedAnalytic, ha2, ha3, taylorCoeffZero_one,
      taylorCoeffZero_two_eq]
    ring
  rw [hg2, norm_div, Complex.norm_ofNat]
  have hfs := hp.norm_feketeSzego_le (23 / 32 : ℂ)
  have hmax : max (1 : ℝ) ‖2 * (23 / 32 : ℂ) - 1‖ = 1 := by
    have h1 : (2 * (23 / 32 : ℂ) - 1) = ((7 / 16 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  rw [hmax, mul_one] at hfs
  linarith

/-- Sharp bound $|\gamma_3| \le 1/16$ for every function $f \in \mathcal{BT}_{\mathfrak{B}}$. -/
theorem norm_logCoeff_three_le {f : ℂ → ℂ} (hf : IsBeanBoundedTurning f) :
    ‖logCoeff f 3‖ ≤ 1 / 16 := by
  obtain ⟨p, hp, ha2, ha3, ha4, -⟩ := hf.exists_isNormalizedCaratheodory_coeffs
  have hg3 : logCoeff f 3 =
      (iteratedDeriv 3 p 0 / 6 -
        2 * ((17 / 24 : ℝ) : ℂ) * deriv p 0 * (iteratedDeriv 2 p 0 / 2) +
        ((7 / 16 : ℝ) : ℂ) * (deriv p 0) ^ 3) / 32 := by
    rw [logCoeff_three_eq hf.isNormalizedAnalytic, ha2, ha3, ha4, taylorCoeffZero_one,
      taylorCoeffZero_two_eq, taylorCoeffZero_three_eq]
    push_cast
    ring
  rw [hg3, norm_div, Complex.norm_ofNat]
  have hali := hp.norm_third_coeff_sub_le (B := 17 / 24) (D := 7 / 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Sharp bound $|\gamma_4| \le 1/20$ for every function $f \in \mathcal{BT}_{\mathfrak{B}}$,
proved via fourth-order Carathéodory–Schur parameterization. -/
theorem norm_logCoeff_four_le {f : ℂ → ℂ} (hf : IsBeanBoundedTurning f) :
    ‖logCoeff f 4‖ ≤ 1 / 20 := by
  obtain ⟨p, hp, ha2, ha3, ha4, ha5⟩ := hf.exists_isNormalizedCaratheodory_coeffs
  have hfunc : -40 * logCoeff f 4 =
      8281 / 36864 * taylorCoeffZero p 1 ^ 4 -
        1471 / 1152 * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 2 +
        45 / 32 * taylorCoeffZero p 1 * taylorCoeffZero p 3 +
        25 / 36 * taylorCoeffZero p 2 ^ 2 -
        taylorCoeffZero p 4 := by
    rw [logCoeff_four_eq hf.isNormalizedAnalytic, ha2, ha3, ha4, ha5]
    ring
  obtain ⟨u, hu, hq, hq_im, hq_re⟩ := exists_unit_rotation_nonneg p hp
  set q : ℂ → ℂ := fun z ↦ p (u * z)
  have hrot :
      8281 / 36864 * taylorCoeffZero q 1 ^ 4 -
        1471 / 1152 * taylorCoeffZero q 1 ^ 2 * taylorCoeffZero q 2 +
        45 / 32 * taylorCoeffZero q 1 * taylorCoeffZero q 3 +
        25 / 36 * taylorCoeffZero q 2 ^ 2 -
        taylorCoeffZero q 4 = u ^ 4 * (-40 * logCoeff f 4) := by
    rw [hfunc, taylorCoeffZero_comp_mul hp hu.le 1, taylorCoeffZero_comp_mul hp hu.le 2,
      taylorCoeffZero_comp_mul hp hu.le 3, taylorCoeffZero_comp_mul hp hu.le 4]
    ring
  obtain ⟨x, t₂, t₃, t₄, hx0, hx1, ht₂, ht₃, ht₄, hc1, hc2, hc3, hc4⟩ :=
    exists_coeff_one_to_four_repr_of_nonneg hq hq_im hq_re
  set y : ℝ := ‖t₂‖
  set s : ℝ := ‖t₃‖
  set r₁ : ℝ := 1 - x ^ 2
  set r₂ : ℝ := 1 - y ^ 2
  have hy0 : 0 ≤ y := norm_nonneg t₂
  have hs0 : 0 ≤ s := norm_nonneg t₃
  have hr1 : 0 ≤ r₁ := by dsimp only [r₁]; nlinarith
  have hr2 : 0 ≤ r₂ := by dsimp only [r₂]; nlinarith
  have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith
  have hschur :
      8281 / 36864 * taylorCoeffZero q 1 ^ 4 -
        1471 / 1152 * taylorCoeffZero q 1 ^ 2 * taylorCoeffZero q 2 +
        45 / 32 * taylorCoeffZero q 1 * taylorCoeffZero q 3 +
        25 / 36 * taylorCoeffZero q 2 ^ 2 -
        taylorCoeffZero q 4 =
      (((-503 / 2304 : ℝ) * x ^ 4 : ℝ) : ℂ) +
        (((85 / 144 : ℝ) * x ^ 2 * r₁ : ℝ) : ℂ) * t₂ +
        (((1 / 72 : ℝ) * r₁ * (56 - 173 * x ^ 2) : ℝ) : ℂ) * t₂ ^ 2 -
        ((2 * x ^ 2 * r₁ : ℝ) : ℂ) * t₂ ^ 3 +
        ((r₁ * r₂ * x : ℝ) : ℂ) * ((13 / 8 : ℂ) + 4 * t₂) * t₃ +
        ((2 * r₁ * r₂ : ℝ) : ℂ) * starRingEnd ℂ t₂ * t₃ ^ 2 -
        ((2 * r₁ * r₂ * (1 - s ^ 2) : ℝ) : ℂ) * t₄ := by
    rw [hc1, hc2, hc3, hc4]
    dsimp only [r₁, r₂, y, s]
    push_cast
    ring
  have hnorm_eq : ‖-40 * logCoeff f 4‖ =
      ‖8281 / 36864 * taylorCoeffZero q 1 ^ 4 -
        1471 / 1152 * taylorCoeffZero q 1 ^ 2 * taylorCoeffZero q 2 +
        45 / 32 * taylorCoeffZero q 1 * taylorCoeffZero q 3 +
        25 / 36 * taylorCoeffZero q 2 ^ 2 -
        taylorCoeffZero q 4‖ := by
    rw [hrot, norm_mul (u ^ 4), norm_pow, hu, one_pow, one_mul]
  have htri :
      ‖8281 / 36864 * taylorCoeffZero q 1 ^ 4 -
        1471 / 1152 * taylorCoeffZero q 1 ^ 2 * taylorCoeffZero q 2 +
        45 / 32 * taylorCoeffZero q 1 * taylorCoeffZero q 3 +
        25 / 36 * taylorCoeffZero q 2 ^ 2 -
        taylorCoeffZero q 4‖ ≤
      503 / 2304 * x ^ 4 + 85 / 144 * x ^ 2 * r₁ * y +
        1 / 72 * r₁ * |56 - 173 * x ^ 2| * y ^ 2 +
        2 * x ^ 2 * r₁ * y ^ 3 +
        r₁ * r₂ * (x * (13 / 8 + 4 * y) * s + 2 * y * s ^ 2 + 2 * (1 - s ^ 2)) := by
    rw [hschur]
    have h1 : ‖(((-503 / 2304 : ℝ) * x ^ 4 : ℝ) : ℂ)‖ = 503 / 2304 * x ^ 4 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonpos (by norm_num),
        abs_of_nonneg (by positivity)]
      ring
    have h2 : ‖(((85 / 144 : ℝ) * x ^ 2 * r₁ : ℝ) : ℂ) * t₂‖ = 85 / 144 * x ^ 2 * r₁ * y := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h3 : ‖(((1 / 72 : ℝ) * r₁ * (56 - 173 * x ^ 2) : ℝ) : ℂ) * t₂ ^ 2‖ =
        1 / 72 * r₁ * |56 - 173 * x ^ 2| * y ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity)]
    have h4 : ‖((2 * x ^ 2 * r₁ : ℝ) : ℂ) * t₂ ^ 3‖ = 2 * x ^ 2 * r₁ * y ^ 3 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h5 : ‖((r₁ * r₂ * x : ℝ) : ℂ) * ((13 / 8 : ℂ) + 4 * t₂) * t₃‖ ≤
        r₁ * r₂ * x * (13 / 8 + 4 * y) * s := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hmid : ‖(13 / 8 : ℂ) + 4 * t₂‖ ≤ 13 / 8 + 4 * y := by
        calc
          ‖(13 / 8 : ℂ) + 4 * t₂‖ ≤ ‖(13 / 8 : ℂ)‖ + ‖4 * t₂‖ := norm_add_le _ _
          _ = 13 / 8 + 4 * y := by
            rw [show (13 / 8 : ℂ) = ((13 / 8 : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_of_nonneg (by norm_num), norm_mul,
              Complex.norm_ofNat]
      have hmul : r₁ * r₂ * x * ‖(13 / 8 : ℂ) + 4 * t₂‖ ≤ r₁ * r₂ * x * (13 / 8 + 4 * y) :=
        mul_le_mul_of_nonneg_left hmid (by positivity)
      exact mul_le_mul_of_nonneg_right hmul hs0
    have h6 : ‖((2 * r₁ * r₂ : ℝ) : ℂ) * starRingEnd ℂ t₂ * t₃ ^ 2‖ = 2 * r₁ * r₂ * y * s ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        RCLike.norm_conj]
    have h7 : ‖((2 * r₁ * r₂ * (1 - s ^ 2) : ℝ) : ℂ) * t₄‖ ≤ 2 * r₁ * r₂ * (1 - s ^ 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc
        2 * r₁ * r₂ * (1 - s ^ 2) * ‖t₄‖ ≤ 2 * r₁ * r₂ * (1 - s ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left ht₄ (by positivity)
        _ = 2 * r₁ * r₂ * (1 - s ^ 2) := mul_one _
    have hsub1 := norm_sub_le
      (((((-503 / 2304 : ℝ) * x ^ 4 : ℝ) : ℂ) +
        (((85 / 144 : ℝ) * x ^ 2 * r₁ : ℝ) : ℂ) * t₂ +
        (((1 / 72 : ℝ) * r₁ * (56 - 173 * x ^ 2) : ℝ) : ℂ) * t₂ ^ 2 -
        ((2 * x ^ 2 * r₁ : ℝ) : ℂ) * t₂ ^ 3 +
        ((r₁ * r₂ * x : ℝ) : ℂ) * ((13 / 8 : ℂ) + 4 * t₂) * t₃ +
        ((2 * r₁ * r₂ : ℝ) : ℂ) * starRingEnd ℂ t₂ * t₃ ^ 2))
      (((2 * r₁ * r₂ * (1 - s ^ 2) : ℝ) : ℂ) * t₄)
    have hadd1 := norm_add_le
      (((((-503 / 2304 : ℝ) * x ^ 4 : ℝ) : ℂ) +
        (((85 / 144 : ℝ) * x ^ 2 * r₁ : ℝ) : ℂ) * t₂ +
        (((1 / 72 : ℝ) * r₁ * (56 - 173 * x ^ 2) : ℝ) : ℂ) * t₂ ^ 2 -
        ((2 * x ^ 2 * r₁ : ℝ) : ℂ) * t₂ ^ 3 +
        ((r₁ * r₂ * x : ℝ) : ℂ) * ((13 / 8 : ℂ) + 4 * t₂) * t₃))
      (((2 * r₁ * r₂ : ℝ) : ℂ) * starRingEnd ℂ t₂ * t₃ ^ 2)
    have hadd2 := norm_add_le
      (((((-503 / 2304 : ℝ) * x ^ 4 : ℝ) : ℂ) +
        (((85 / 144 : ℝ) * x ^ 2 * r₁ : ℝ) : ℂ) * t₂ +
        (((1 / 72 : ℝ) * r₁ * (56 - 173 * x ^ 2) : ℝ) : ℂ) * t₂ ^ 2 -
        ((2 * x ^ 2 * r₁ : ℝ) : ℂ) * t₂ ^ 3))
      (((r₁ * r₂ * x : ℝ) : ℂ) * ((13 / 8 : ℂ) + 4 * t₂) * t₃)
    have hsub2 := norm_sub_le
      (((((-503 / 2304 : ℝ) * x ^ 4 : ℝ) : ℂ) +
        (((85 / 144 : ℝ) * x ^ 2 * r₁ : ℝ) : ℂ) * t₂ +
        (((1 / 72 : ℝ) * r₁ * (56 - 173 * x ^ 2) : ℝ) : ℂ) * t₂ ^ 2))
      (((2 * x ^ 2 * r₁ : ℝ) : ℂ) * t₂ ^ 3)
    have hadd3 := norm_add_le
      (((((-503 / 2304 : ℝ) * x ^ 4 : ℝ) : ℂ) +
        (((85 / 144 : ℝ) * x ^ 2 * r₁ : ℝ) : ℂ) * t₂))
      ((((1 / 72 : ℝ) * r₁ * (56 - 173 * x ^ 2) : ℝ) : ℂ) * t₂ ^ 2)
    have hadd4 := norm_add_le
      ((((-503 / 2304 : ℝ) * x ^ 4 : ℝ) : ℂ))
      ((((85 / 144 : ℝ) * x ^ 2 * r₁ : ℝ) : ℂ) * t₂)
    linarith
  have hB : 503 / 2304 * x ^ 4 + 85 / 144 * x ^ 2 * r₁ * y +
      1 / 72 * r₁ * |56 - 173 * x ^ 2| * y ^ 2 +
      2 * x ^ 2 * r₁ * y ^ 3 +
      r₁ * r₂ * (x * (13 / 8 + 4 * y) * s + 2 * y * s ^ 2 + 2 * (1 - s ^ 2)) ≤ 2 :=
    fourth_logCoeff_real_bound hx0 hx1 hy0 ht₂ ht₃
  have h40 : ‖-40 * logCoeff f 4‖ = 40 * ‖logCoeff f 4‖ := by
    rw [norm_mul, norm_neg, Complex.norm_ofNat]
  linarith

/-- Sharpness of $|\gamma_1| \le 1/8$ at the extremal function `beanExtremal 1`. -/
theorem norm_logCoeff_one_beanExtremal_one :
    ‖logCoeff (beanExtremal 1) 1‖ = 1 / 8 := by
  have hf := (isBeanBoundedTurning_beanExtremal le_rfl).isNormalizedAnalytic
  obtain ⟨ha2, -, -, -⟩ := taylorCoeffZero_beanExtremal_one
  rw [logCoeff_one_eq hf, ha2]
  norm_num

/-- Sharpness of $|\gamma_2| \le 1/12$ at the extremal function `beanExtremal 2`. -/
theorem norm_logCoeff_two_beanExtremal_two :
    ‖logCoeff (beanExtremal 2) 2‖ = 1 / 12 := by
  have hf := (isBeanBoundedTurning_beanExtremal (n := 2) (by omega)).isNormalizedAnalytic
  obtain ⟨ha2, ha3, -, -⟩ := taylorCoeffZero_beanExtremal_two
  rw [logCoeff_two_eq hf, ha2, ha3]
  norm_num

/-- Sharpness of $|\gamma_3| \le 1/16$ at the extremal function `beanExtremal 3`. -/
theorem norm_logCoeff_three_beanExtremal_three :
    ‖logCoeff (beanExtremal 3) 3‖ = 1 / 16 := by
  have hf := (isBeanBoundedTurning_beanExtremal (n := 3) (by omega)).isNormalizedAnalytic
  obtain ⟨ha2, ha3, ha4, -⟩ := taylorCoeffZero_beanExtremal_three
  rw [logCoeff_three_eq hf, ha2, ha3, ha4]
  norm_num

/-- Sharpness of $|\gamma_4| \le 1/20$ at the extremal function `beanExtremal 4`. -/
theorem norm_logCoeff_four_beanExtremal_four :
    ‖logCoeff (beanExtremal 4) 4‖ = 1 / 20 := by
  have hf := (isBeanBoundedTurning_beanExtremal (n := 4) (by omega)).isNormalizedAnalytic
  obtain ⟨ha2, ha3, ha4, ha5⟩ := taylorCoeffZero_beanExtremal_four
  rw [logCoeff_four_eq hf, ha2, ha3, ha4, ha5]
  norm_num

/-- Combined upper bounds for the first four logarithmic coefficients of functions in
$\mathcal{BT}_{\mathfrak{B}}$. -/
theorem theorem_3_1 {f : ℂ → ℂ} (hf : IsBeanBoundedTurning f) :
    ‖logCoeff f 1‖ ≤ 1 / 8 ∧ ‖logCoeff f 2‖ ≤ 1 / 12 ∧
      ‖logCoeff f 3‖ ≤ 1 / 16 ∧ ‖logCoeff f 4‖ ≤ 1 / 20 :=
  ⟨norm_logCoeff_one_le hf, norm_logCoeff_two_le hf,
    norm_logCoeff_three_le hf, norm_logCoeff_four_le hf⟩

/-- Combined sharpness statement for the first four logarithmic coefficients at the extremal
functions `beanExtremal 1`, `beanExtremal 2`, `beanExtremal 3`, and `beanExtremal 4`. -/
theorem theorem_3_1_sharp :
    (IsBeanBoundedTurning (beanExtremal 1) ∧ ‖logCoeff (beanExtremal 1) 1‖ = 1 / 8) ∧
      (IsBeanBoundedTurning (beanExtremal 2) ∧ ‖logCoeff (beanExtremal 2) 2‖ = 1 / 12) ∧
      (IsBeanBoundedTurning (beanExtremal 3) ∧ ‖logCoeff (beanExtremal 3) 3‖ = 1 / 16) ∧
      (IsBeanBoundedTurning (beanExtremal 4) ∧ ‖logCoeff (beanExtremal 4) 4‖ = 1 / 20) :=
  ⟨⟨isBeanBoundedTurning_beanExtremal le_rfl, norm_logCoeff_one_beanExtremal_one⟩,
    ⟨isBeanBoundedTurning_beanExtremal (by omega), norm_logCoeff_two_beanExtremal_two⟩,
    ⟨isBeanBoundedTurning_beanExtremal (by omega), norm_logCoeff_three_beanExtremal_three⟩,
    ⟨isBeanBoundedTurning_beanExtremal (by omega), norm_logCoeff_four_beanExtremal_four⟩⟩

/-! ### Verified Counterexample for the Fourth Coefficient Expansion -/

private lemma isNormalizedCaratheodory_one_add_half_id :
    IsNormalizedCaratheodory (fun z : ℂ ↦ 1 + z / 2) := by
  rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
  refine ⟨⟨((differentiable_const (1 : ℂ)).add (differentiable_id.div_const 2)).differentiableOn,
    fun z hz ↦ ?_⟩, by simp⟩
  have hnorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hre : -1 < z.re := by
    have habs : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    linarith [(abs_le.mp habs).1]
  have heq : (1 + z / 2).re = 1 + z.re / 2 := by
    simp [Complex.add_re, Complex.div_ofNat_re]
  linarith

private lemma taylorCoeffZero_one_add_half_id (n : ℕ) :
    taylorCoeffZero (fun z : ℂ ↦ 1 + z / 2) n =
      if n = 0 then (1 : ℂ) else if n = 1 then 1 / 2 else 0 := by
  have hsum : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (if k = 0 then (1 : ℂ) else if k = 1 then 1 / 2 else 0) * z ^ k)
        (1 + z / 2) := by
    intro z _
    have hfin : ∑ k ∈ ({0, 1} : Finset ℕ),
        (if k = 0 then (1 : ℂ) else if k = 1 then 1 / 2 else 0) * z ^ k = 1 + z / 2 := by
      simp [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      ring
    rw [← hfin]
    exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2]
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum n

/-- Counterexample showing that the fourth-coefficient expansion for $a_5$ and $\gamma_4$ stated
in `arXiv:2502.02898v1` fails for the normalized Carathéodory function $p(z) = 1 + z/2$ and its
induced bounded turning function `beanFromCaratheodory p`. -/
theorem fourth_coeff_expansion_counterexample :
    ∃ f : ℂ → ℂ, IsBeanBoundedTurning f ∧
      ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
        EqOn (deriv f) (beanMap ∘ cayleySchwarzMap p) (ball 0 1) ∧
        taylorCoeffZero f 5 ≠
          taylorCoeffZero p 4 / 20 - taylorCoeffZero p 1 * taylorCoeffZero p 3 / 20 -
            taylorCoeffZero p 2 ^ 2 / 32 +
            7 / 160 * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 2 -
            223 / 30720 * taylorCoeffZero p 1 ^ 4 ∧
        logCoeff f 4 ≠
          (-8857 * taylorCoeffZero p 1 ^ 4 +
            43616 * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 2 -
            25600 * taylorCoeffZero p 2 ^ 2 -
            42624 * taylorCoeffZero p 1 * taylorCoeffZero p 3 +
            36864 * taylorCoeffZero p 4) / 1474560 := by
  let p : ℂ → ℂ := fun z ↦ 1 + z / 2
  have hp : IsNormalizedCaratheodory p := isNormalizedCaratheodory_one_add_half_id
  let f : ℂ → ℂ := beanFromCaratheodory p
  have hf : IsBeanBoundedTurning f := isBeanBoundedTurning_beanFromCaratheodory hp
  obtain ⟨ha2, ha3, ha4, ha5⟩ := taylorCoeffZero_beanFromCaratheodory hp
  have hc1 : taylorCoeffZero p 1 = 1 / 2 := by simp [p]
  have hc2 : taylorCoeffZero p 2 = 0 := by simp [p, taylorCoeffZero_one_add_half_id]
  have hc3 : taylorCoeffZero p 3 = 0 := by simp [p, taylorCoeffZero_one_add_half_id]
  have hc4 : taylorCoeffZero p 4 = 0 := by simp [p, taylorCoeffZero_one_add_half_id]
  refine ⟨f, hf, p, hp, deriv_beanFromCaratheodory_eqOn hp, ?_, ?_⟩
  · rw [ha5, hc1, hc2, hc3, hc4]
    norm_num
  · rw [logCoeff_four_eq hf.isNormalizedAnalytic, ha2, ha3, ha4, ha5, hc1, hc2, hc3, hc4]
    norm_num

/-- Verification that the parameter inequality required by the fourth-order Carathéodory
coefficient criterion fails for the true fourth logarithmic coefficient parameters
$(\alpha, \beta, \gamma, \lambda) = (45/64, 1471/1728, 8281/36864, 25/36)$. -/
theorem lemmaE_hypothesis_fails_for_true_gamma4 :
    let γ : ℝ := 8281 / 36864
    let lam : ℝ := 25 / 36
    let α : ℝ := 45 / 64
    let β : ℝ := 1471 / 1728
    4 * α ^ 2 * (1 - α) ^ 2 * lam * (1 - lam) <
      8 * lam * (1 - lam) * ((α * β - 2 * γ) ^ 2 + (α * (lam + α) - β) ^ 2) +
        α * (1 - α) * (β - 2 * lam * α) ^ 2 := by
  norm_num

/-! ### Generalized Zalcman Functional $J_{2,3}$ (Theorem 5.1) -/

/-- Sharp generalized Zalcman bound $|a_2 a_3 - a_4| \le 1/8$ for every function
$f \in \mathcal{BT}_{\mathfrak{B}}$. -/
theorem norm_zalcman_two_three_le {f : ℂ → ℂ} (hf : IsBeanBoundedTurning f) :
    ‖taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4‖ ≤ 1 / 8 := by
  obtain ⟨p, hp, ha2, ha3, ha4, -⟩ := hf.exists_isNormalizedCaratheodory_coeffs
  have hz : -(taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4) =
      (iteratedDeriv 3 p 0 / 6 -
        2 * ((17 / 24 : ℝ) : ℂ) * deriv p 0 * (iteratedDeriv 2 p 0 / 2) +
        ((41 / 96 : ℝ) : ℂ) * (deriv p 0) ^ 3) / 16 := by
    rw [ha2, ha3, ha4, taylorCoeffZero_one, taylorCoeffZero_two_eq, taylorCoeffZero_three_eq]
    push_cast
    ring
  rw [← norm_neg, hz, norm_div, Complex.norm_ofNat]
  have hali := hp.norm_third_coeff_sub_le (B := 17 / 24) (D := 41 / 96)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Sharpness of $|a_2 a_3 - a_4| \le 1/8$ at the extremal function `beanExtremal 3`. -/
theorem norm_zalcman_two_three_beanExtremal_three :
    IsBeanBoundedTurning (beanExtremal 3) ∧
      ‖taylorCoeffZero (beanExtremal 3) 2 * taylorCoeffZero (beanExtremal 3) 3 -
        taylorCoeffZero (beanExtremal 3) 4‖ = 1 / 8 := by
  refine ⟨isBeanBoundedTurning_beanExtremal (by omega), ?_⟩
  obtain ⟨ha2, ha3, ha4, -⟩ := taylorCoeffZero_beanExtremal_three
  rw [ha2, ha3, ha4]
  norm_num

end Papers.arxiv_2502_02898
