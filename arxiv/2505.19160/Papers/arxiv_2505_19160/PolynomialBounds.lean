module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raju Biswas, "On certain subclasses of
   analytic and harmonic mappings", arXiv:2505.19160, https://arxiv.org/abs/2505.19160. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Algebraic and Bernstein Polynomial Bounds for `arXiv:2505.19160`

Exact polynomial inequalities, Bernstein bounds (`quad_39_12_2_pos`, `quad_39_24_8_pos`,
`quad_39_18_7_pos`), Case 4 threshold comparisons (`case4_sixth_lt_threshold`,
`case4_third_lt_threshold`, `case4_half_gt_threshold`), and Hankel-root bounds for Section 5
of Raju Biswas, *"On certain subclasses of analytic and harmonic mappings"*
(`arXiv:2505.19160`), under standard Lean axioms.

## Source correspondence

Corresponds to the polynomial inequalities, sub-case discriminant/critical-point bounds, and
Case 4 comparisons in Section 5 (`Biswas.tex:385–703`) of
`Biswas.tex` (`arXiv:2505.19160`, submitted 2025-05-25):
* Lines 385–400: `subcase31_poly_nonneg`, `subcase31_lower_lt`, `subcase31_upper_pos`.
* Lines 429–570: `subcase331_poly_pos`, `hankelRootT1`, `hankelRootT4`, `phi1Poly`, `phi2Poly`,
  `sharpLowVertex`, `subcase342Vertex`, `phi1Poly_t1_le_four` (Case 4 (IV)).
* Lines 580–635: `xi1`, `xi2`, `subcase3432_convex_coeffs`.
* Lines 661–703: `case4_I_le`, `case4_II_ge`, `case4_V`, `case4_VI_and_max`.
-/

public section

namespace Papers.arxiv_2505_19160

private def bernEval (a b : ℝ) : List ℕ → ℝ
  | [] => 0
  | c :: cs => (c : ℝ) * a ^ cs.length + b * bernEval a b cs

private lemma bernEval_pos_right {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    ∀ {cs : List ℕ} (h : cs ≠ []), 0 < cs.getLast h → 0 < bernEval a b cs
  | [], h, _ => absurd rfl h
  | [c], _, hc => by
      rw [List.getLast_singleton] at hc
      simp only [bernEval, List.length_nil, pow_zero, mul_one, mul_zero, add_zero]
      exact Nat.cast_pos.mpr hc
  | c₀ :: c₁ :: cs, _, hlast => by
      rw [List.getLast_cons (List.cons_ne_nil c₁ cs)] at hlast
      exact add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg c₀) (pow_nonneg ha _))
        (mul_pos hb (bernEval_pos_right ha hb (List.cons_ne_nil c₁ cs) hlast))

private lemma bernEval_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) {c₀ : ℕ}
    {cs : List ℕ} (h0 : 0 < c₀) (hlast : 0 < (c₀ :: cs).getLast (List.cons_ne_nil c₀ cs)) :
    0 < bernEval a b (c₀ :: cs) := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [bernEval, zero_mul, add_zero]
    exact mul_pos (Nat.cast_pos.mpr h0) (pow_pos (by linarith) _)
  · exact bernEval_pos_right ha hb_pos (List.cons_ne_nil c₀ cs) hlast

private lemma pos_of_bern {lo hi M P : ℝ} (S : ℝ) (c₀ : ℕ) (cs : List ℕ)
    (hlo : lo ≤ M) (hM : M ≤ hi)
    (hid : S * P = bernEval (hi - M) (M - lo) (c₀ :: cs) := by
      simp only [bernEval, List.length_cons, List.length_nil, Nat.cast_ofNat]; ring)
    (hhi : lo < hi := by norm_num) (hS : 0 < S := by norm_num) (h0 : 0 < c₀ := by norm_num)
    (hlast : 0 < (c₀ :: cs).getLast (List.cons_ne_nil c₀ cs) := by norm_num) : 0 < P := by
  have hpos := bernEval_pos (sub_nonneg.mpr hM) (sub_nonneg.mpr hlo) (by linarith) h0 hlast
  nlinarith

private lemma sub_pos_of_sq_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : 0 < x ^ 2 - y ^ 2) :
    0 < x - y := by nlinarith
private lemma le_of_sq_sub_nonneg {x y : ℝ} (hy : 0 ≤ y) (h : 0 ≤ y ^ 2 - x ^ 2) : x ≤ y := by
  nlinarith
private lemma add_nonneg_of_sq_sub {x y : ℝ} (hy : 0 ≤ y) (h : 0 ≤ y ^ 2 - x ^ 2) :
    0 ≤ x + y := by nlinarith
private lemma add_pos_of_sq_lt {x y : ℝ} (hy : 0 < y) (h : x ^ 2 - y ^ 2 < 0) : 0 < x + y := by
  nlinarith

/-- Numerical upper bound `1 / log 4 < 361 / 500`. -/
theorem inv_log_four_lt : 1 / Real.log 4 < 361 / 500 := by
  have hlog4 : (1.3862943606 : ℝ) < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith [Real.log_two_gt_d9]
  rw [div_lt_iff₀ (by linarith)]; nlinarith

/-- Positive definite quadratic `39 * M ^ 2 - 12 * M + 2 > 0`. -/
theorem quad_39_12_2_pos (M : ℝ) : 0 < 39 * M ^ 2 - 12 * M + 2 := by
  nlinarith [sq_nonneg (39 * M - 6)]

/-- Positive definite quadratic `39 * M ^ 2 - 24 * M + 8 > 0`. -/
theorem quad_39_24_8_pos (M : ℝ) : 0 < 39 * M ^ 2 - 24 * M + 8 := by
  nlinarith [sq_nonneg (39 * M - 12)]

/-- Positive definite quadratic `39 * M ^ 2 - 18 * M + 7 > 0`. -/
theorem quad_39_18_7_pos (M : ℝ) : 0 < 39 * M ^ 2 - 18 * M + 7 := by
  nlinarith [sq_nonneg (39 * M - 9)]

/-- Nonnegativity of the quadratic comparison polynomial in `t` for `0 ≤ M` and `t ∈ [0, 1]`. -/
theorem subcase31_poly_nonneg {M t : ℝ} (hM : 0 ≤ M) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ 21 * M ^ 2 * t ^ 2 - (213 * M ^ 2 - 72 * M + 12) * t +
      (192 * M ^ 2 - 72 * M + 12) := by
  have hq : 0 < 57 * M ^ 2 - 24 * M + 4 := by nlinarith [sq_nonneg (57 * M - 12)]
  rw [show 21 * M ^ 2 * t ^ 2 - (213 * M ^ 2 - 72 * M + 12) * t +
      (192 * M ^ 2 - 72 * M + 12) =
      3 * (1 - t) * (7 * M ^ 2 * (1 - t) + (57 * M ^ 2 - 24 * M + 4)) by ring]
  exact mul_nonneg (by linarith [ht.2]) (add_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) (pow_nonneg hM 2)) (sub_nonneg.mpr ht.2)) hq.le)

/-- Positivity of the lower-regime impossibility polynomial for `M ∈ (0, 1 / 3]` and
`p₁ ∈ (0, 1)`. -/
theorem subcase31_lower_lt {M p₁ : ℝ} (hM : M ∈ Set.Ioc 0 (1 / 3))
    (hp : p₁ ∈ Set.Ioo 0 1) : 0 < 2 * (2 - 3 * M) * p₁ ^ 2 - 6 * p₁ + 4 := by
  rw [show 2 * (2 - 3 * M) * p₁ ^ 2 - 6 * p₁ + 4 =
      2 * (1 - p₁) * (2 - p₁) + 2 * (1 - 3 * M) * p₁ ^ 2 by ring]
  nlinarith [mul_pos (sub_pos.mpr hp.2) (by linarith [hp.2] : 0 < 2 - p₁), hM.2, sq_nonneg p₁]

/-- Positivity of the upper-regime impossibility polynomial for `1 / 3 < M` and `p₁ ∈ (0, 1)`. -/
theorem subcase31_upper_pos {M p₁ : ℝ} (hM : 1 / 3 < M) (hp : p₁ ∈ Set.Ioo 0 1) :
    0 < 6 * M * p₁ ^ 2 - 6 * p₁ + 4 := by
  rw [show 6 * M * p₁ ^ 2 - 6 * p₁ + 4 =
      2 * (1 - p₁) * (2 - p₁) + 2 * (3 * M - 1) * p₁ ^ 2 by ring]
  nlinarith [mul_pos (sub_pos.mpr hp.2) (by linarith [hp.2] : 0 < 2 - p₁), hM, sq_pos_of_pos hp.1]

/-- Positivity of the quadratic comparison polynomial for `M ∈ (0, 1 / 3]` and `t ∈ (0, 1)`. -/
theorem subcase331_poly_pos {M t : ℝ} (hM : M ∈ Set.Ioc 0 (1 / 3)) (ht : t ∈ Set.Ioo 0 1) :
    0 < (117 * M ^ 3 + 3 * M ^ 2) * t ^ 2 + 6 * (26 * M ^ 2 - 7 * M + 1) * t +
      4 * (1 - 3 * M) := by
  have hq : 0 < 26 * M ^ 2 - 7 * M + 1 := by nlinarith [sq_nonneg (52 * M - 7)]
  have hm3 : 0 < 117 * M ^ 3 + 3 * M ^ 2 := by nlinarith [hM.1, sq_nonneg M]
  nlinarith [ht.1, sq_pos_of_pos ht.1, hM.2]

/-- Positivity of the `Δ₁` polynomial factor on `[0, 361 / 500]`. -/
theorem delta1_pos {M : ℝ} (hM : M ∈ Set.Icc 0 (361 / 500)) :
    0 < 2496 * M ^ 4 - 2172 * M ^ 3 + 899 * M ^ 2 - 186 * M + 19 := by
  by_cases hs : M ≤ 361 / 1000
  · exact pos_of_bern (16983563041 / 32) 593750000000
      [276687500000, 928768093750, 209234514625, 288121838073] hM.1 hs
  · exact pos_of_bern (16983563041 / 32) 288121838073
      [2095740189959, 6588285119752, 10147469517836, 6691520667168] (le_of_not_ge hs) hM.2

/-- Negativity of `117 * M ^ 3 - 153 * M ^ 2 + 48 * M - 8` on `[0, 361 / 500]`. -/
theorem c2_neg {M : ℝ} (hM : M ∈ Set.Icc 0 (361 / 500)) :
    117 * M ^ 3 - 153 * M ^ 2 + 48 * M - 8 < 0 := by
  have hp : 0 < -(117 * M ^ 3 - 153 * M ^ 2 + 48 * M - 8) := by
    by_cases hs : M ≤ 361 / 1000
    · exact pos_of_bern 47045881 8000000000 [6672000000, 9283113000, 5106744923] hM.1 hs
    · exact pos_of_bern 47045881 5106744923 [21357356538, 30820487076, 9065507384]
        (le_of_not_ge hs) hM.2
  linarith

/-- Positivity of `78 * M ^ 2 - 27 * M + 5` on `[0, 361 / 500]`. -/
theorem b_half_pos {M : ℝ} (hM : M ∈ Set.Icc 0 (361 / 500)) :
    0 < 78 * M ^ 2 - 27 * M + 5 := by
  by_cases hs : M ≤ 361 / 1000
  · exact pos_of_bern (130321 / 2) 2500000 [126500, 2709019] hM.1 hs
  · exact pos_of_bern (130321 / 2) 2709019 [10709576, 13083076] (le_of_not_ge hs) hM.2

/-- Positivity of `Ψ₁(M)` on `[0, 1 / 3)`. -/
theorem psi1_pos_on_Ico {M : ℝ} (hM : M ∈ Set.Ico 0 (1 / 3)) :
    0 < 351 * M ^ 4 - 576 * M ^ 3 + 297 * M ^ 2 - 72 * M + 8 := by
  have := c2_neg ⟨hM.1, le_trans hM.2.le (by norm_num)⟩; nlinarith [hM.2]

/-- Negativity of `Ψ₁(M)` on `(1 / 3, 361 / 500]`. -/
theorem psi1_neg_on_Ioc {M : ℝ} (hM : M ∈ Set.Ioc (1 / 3) (361 / 500)) :
    351 * M ^ 4 - 576 * M ^ 3 + 297 * M ^ 2 - 72 * M + 8 < 0 := by
  have := c2_neg ⟨le_trans (by norm_num) hM.1.le, hM.2⟩; nlinarith [hM.1]

/-- Positivity of the `Δ₂` polynomial factor on `[1 / 3, 361 / 500]`. -/
theorem delta2_pos {M : ℝ} (hM : M ∈ Set.Icc (1 / 3) (361 / 500)) :
    0 < 2496 * M ^ 4 - 1236 * M ^ 3 + 299 * M ^ 2 - 42 * M + 3 :=
  pos_of_bern (115524532321 / 48) 765625000000
    [7781156250000, 30332498578125, 53338430293875, 36028738646442] hM.1 hM.2

/-- Positivity of `Ψ₃(M) = 1404 * M ^ 2 - 432 * M - 12` on `(1 / 3, 361 / 500]`. -/
theorem psi3_pos {M : ℝ} (hM : M ∈ Set.Ioc (1 / 3) (361 / 500)) :
    0 < 1404 * M ^ 2 - 432 * M - 12 := by
  rw [show 1404 * M ^ 2 - 432 * M - 12 = 12 * (3 * M - 1) * (39 * M + 1) by ring]
  exact mul_pos (mul_pos (by norm_num) (by linarith [hM.1])) (by linarith [hM.1])

/-- Positivity of `Ψ₄(M)` on `[1 / 3, 361 / 500]`. -/
theorem psi4_pos {M : ℝ} (hM : M ∈ Set.Icc (1 / 3) (361 / 500)) :
    0 < 13689 * M ^ 4 + 18954 * M ^ 3 - 5841 * M ^ 2 + 1008 * M + 30 :=
  pos_of_bern (115524532321 / 81) 36750000000000
    [279632500000000, 828363929750000, 1101359352243000, 535401568455249] hM.1 hM.2

/-- Nonnegativity of `φ₂(M)` on `[1 / 2, 361 / 500]`. -/
theorem phi2_nonneg {M : ℝ} (hM : M ∈ Set.Icc (1 / 2) (361 / 500)) :
    0 ≤ -292032 * M ^ 4 + 331812 * M ^ 3 - 85719 * M ^ 2 + 6354 * M + 225 :=
  (pos_of_bern (151807041 / 16) 20299804687500
    [101559046875000, 177863472984375, 121468159874625, 22093146965418] hM.1 hM.2).le

/-- Positivity of all five convexity-numerator polynomials `Ψ₁` through `Ψ₅` on
`[1 / 3, 361 / 500]`. -/
theorem subcase3432_convex_coeffs {M : ℝ} (hM : M ∈ Set.Icc (1 / 3) (361 / 500)) :
    0 < 3822 * M - 1176 ∧
      0 < 45318 * M ^ 3 - 23772 * M ^ 2 + 4662 * M - 504 ∧
      0 < 189657 * M ^ 5 - 129960 * M ^ 4 + 38178 * M ^ 3 - 6372 * M ^ 2 + 549 * M - 36 ∧
      0 < 369408 * M ^ 6 - 312096 * M ^ 5 + 117762 * M ^ 4 - 25464 * M ^ 3 +
        3148 * M ^ 2 - 216 * M + 2 ∧
      0 < 319488 * M ^ 6 - 337920 * M ^ 5 + 162876 * M ^ 4 - 45456 * M ^ 3 +
        7592 * M ^ 2 - 720 * M + 28 := by
  refine ⟨by linarith [hM.1], ?_, ?_, ?_, ?_⟩
  · exact pos_of_bern (198155287 / 6) 49000000000
      [1004010000000, 3691832098500, 4233488981211] hM.1 hM.2
  · exact pos_of_bern (67350802343143 / 9) 24500000000000000
      [608139000000000000, 4151604586500000000, 12797501770809000000,
        19034105586046222500, 11223852859514274939] hM.1 hM.2
  · exact pos_of_bern (39265517766052369 / 96) 1531250000000000000
      [41325375000000000000, 345147886125000000000, 1404899445765375000000,
        3111579691698176296875, 3640674690223133546250, 1779734395529101765287] hM.1 hM.2
  · exact pos_of_bern (39265517766052369 / 192) 382812500000000000
      [10331343750000000000, 88294440937500000000, 372128640368625000000,
        863103729700571203125, 1072048545406339742250, 568065367949604681141] hM.1 hM.2

/-- Positivity of the numerator polynomial of `Ω₁(y₀)` on `[0, 1 / 6]`. -/
theorem omega1_y0_num_pos {M : ℝ} (hM : M ∈ Set.Icc 0 (1 / 6)) :
    0 < 7488 * M ^ 5 - 6516 * M ^ 4 + 1749 * M ^ 3 + 475 * M ^ 2 - 336 * M + 56 :=
  pos_of_bern (1 / 36) 12096 [48384, 75426, 58683, 23058, 3721] hM.1 hM.2

/-- Root `t₁` of `Ω₁(t) = 0` separating the low-`M` boundary and interior regimes. -/
@[expose] noncomputable def hankelRootT1 (M : ℝ) : ℝ :=
  (78 * M ^ 2 - 27 * M + 5 -
      Real.sqrt (3 * (2496 * M ^ 4 - 2172 * M ^ 3 + 899 * M ^ 2 - 186 * M + 19))) /
    (117 * M ^ 3 - 153 * M ^ 2 + 48 * M - 8)
/-- Defining formula for `hankelRootT1`. -/
theorem hankelRootT1_def (M : ℝ) : hankelRootT1 M = (78 * M ^ 2 - 27 * M + 5 -
    Real.sqrt (3 * (2496 * M ^ 4 - 2172 * M ^ 3 + 899 * M ^ 2 - 186 * M + 19))) /
    (117 * M ^ 3 - 153 * M ^ 2 + 48 * M - 8) := rfl

/-- Root `t₄` of `Ω₂(t) = 0` separating the upper-`M` boundary and interior regimes. -/
@[expose] noncomputable def hankelRootT4 (M : ℝ) : ℝ :=
  (-(78 * M ^ 2 - 21 * M + 3) +
      Real.sqrt (3 * (2496 * M ^ 4 - 1236 * M ^ 3 + 299 * M ^ 2 - 42 * M + 3))) /
    (117 * M ^ 3 + 3 * M ^ 2)
/-- Defining formula for `hankelRootT4`. -/
theorem hankelRootT4_def (M : ℝ) : hankelRootT4 M = (-(78 * M ^ 2 - 21 * M + 3) +
    Real.sqrt (3 * (2496 * M ^ 4 - 1236 * M ^ 3 + 299 * M ^ 2 - 42 * M + 3))) /
    (117 * M ^ 3 + 3 * M ^ 2) := rfl

/-- First factor `ξ₁(x)` of the interior unit-circle bound `ξ(x) = ξ₁(x) * √ξ₂(x)`. -/
@[expose] noncomputable def xi1 (M x : ℝ) : ℝ := (39 * M ^ 2 - 12 * M) * x ^ 2 - 2 * x + 4
/-- Defining formula for `xi1`. -/
theorem xi1_def (M x : ℝ) : xi1 M x = (39 * M ^ 2 - 12 * M) * x ^ 2 - 2 * x + 4 := rfl

/-- Second factor `ξ₂(x)` inside the radical of the interior unit-circle bound. -/
@[expose] noncomputable def xi2 (M x : ℝ) : ℝ :=
  (21 * M ^ 2 * x + 6 * (16 * M ^ 2 - 6 * M + 1)) / ((39 * M ^ 2 - 12 * M + 2) * (2 + x))
/-- Defining formula for `xi2`. -/
theorem xi2_def (M x : ℝ) : xi2 M x =
    (21 * M ^ 2 * x + 6 * (16 * M ^ 2 - 6 * M + 1)) / ((39 * M ^ 2 - 12 * M + 2) * (2 + x)) := rfl

/-- Quadratic polynomial `Φ₁(x)` governing the `0 < M < 1 / 3` boundary branch. -/
@[expose] def phi1Poly (M x : ℝ) : ℝ :=
  -(39 * M ^ 2 - 24 * M + 8) * x ^ 2 + 2 * (1 - 6 * M) * x + 4
/-- Defining formula for `phi1Poly`. -/
theorem phi1Poly_def (M x : ℝ) :
    phi1Poly M x = -(39 * M ^ 2 - 24 * M + 8) * x ^ 2 + 2 * (1 - 6 * M) * x + 4 := rfl

/-- Quadratic polynomial `Φ₂(x)` governing the `1 / 3 < M ≤ 361 / 500` boundary branch. -/
@[expose] def phi2Poly (M x : ℝ) : ℝ := -39 * M ^ 2 * x ^ 2 - 6 * (1 - 2 * M) * x + 4
/-- Defining formula for `phi2Poly`. -/
theorem phi2Poly_def (M x : ℝ) :
    phi2Poly M x = -39 * M ^ 2 * x ^ 2 - 6 * (1 - 2 * M) * x + 4 := rfl

/-- Critical point `y₀ = (1 - 6 * M) / (39 * M ^ 2 - 24 * M + 8)` of `Φ₁(x)`. -/
@[expose] noncomputable def sharpLowVertex (M : ℝ) : ℝ :=
  (1 - 6 * M) / (39 * M ^ 2 - 24 * M + 8)
/-- Defining formula for `sharpLowVertex`. -/
theorem sharpLowVertex_def (M : ℝ) :
    sharpLowVertex M = (1 - 6 * M) / (39 * M ^ 2 - 24 * M + 8) := rfl

/-- Critical point `y₁ = (2 * M - 1) / (13 * M ^ 2)` of `Φ₂(x)`. -/
@[expose] noncomputable def subcase342Vertex (M : ℝ) : ℝ := (2 * M - 1) / (13 * M ^ 2)
/-- Defining formula for `subcase342Vertex`. -/
theorem subcase342Vertex_def (M : ℝ) : subcase342Vertex M = (2 * M - 1) / (13 * M ^ 2) := rfl

private lemma omega1_factor {M : ℝ} (hM : M ∈ Set.Icc 0 (361 / 500)) {t : ℝ} (ht : 0 ≤ t) :
    ∃ a : ℝ, a < 0 ∧ (117 * M ^ 3 - 153 * M ^ 2 + 48 * M - 8) * t ^ 2 +
        (-156 * M ^ 2 + 54 * M - 10) * t + 4 * (1 - 3 * M) = a * (t - hankelRootT1 M) := by
  have hd1 := delta1_pos hM; have hc2 := c2_neg hM; have hb := b_half_pos hM
  set c₂ := 117 * M ^ 3 - 153 * M ^ 2 + 48 * M - 8; set b := 78 * M ^ 2 - 27 * M + 5
  set D := 2496 * M ^ 4 - 2172 * M ^ 3 + 899 * M ^ 2 - 186 * M + 19; set S := Real.sqrt (3 * D)
  have hSsq : S ^ 2 = 3 * D := Real.sq_sqrt (by linarith)
  have ht2 : (b + S) / c₂ < 0 :=
    div_neg_of_pos_of_neg (by linarith [Real.sqrt_nonneg (3 * D)]) hc2
  refine ⟨c₂ * (t - (b + S) / c₂), mul_neg_of_neg_of_pos hc2 (by linarith), ?_⟩
  apply mul_right_cancel₀ hc2.ne
  have hm1 : c₂ * (t - (b + S) / c₂) = c₂ * t - (b + S) := by
    rw [mul_sub, mul_div_cancel₀ _ hc2.ne]
  have hm2 : c₂ * (t - hankelRootT1 M) = c₂ * t - (b - S) := by
    rw [hankelRootT1_def, mul_sub, mul_div_cancel₀ _ hc2.ne]
  rw [show (c₂ * t ^ 2 + (-156 * M ^ 2 + 54 * M - 10) * t + 4 * (1 - 3 * M)) * c₂ =
      (c₂ * t - (b + S)) * (c₂ * t - (b - S)) + (S ^ 2 - 3 * D) by dsimp [b, c₂, D]; ring,
    hSsq, ← hm1, ← hm2]; ring

private lemma omega2_factor {M : ℝ} (hM : M ∈ Set.Icc (1 / 3) (361 / 500)) {t : ℝ} (ht : 0 ≤ t) :
    ∃ a : ℝ, 0 < a ∧ (117 * M ^ 3 + 3 * M ^ 2) * t ^ 2 + 2 * (78 * M ^ 2 - 21 * M + 3) * t +
        4 * (1 - 3 * M) = a * (t - hankelRootT4 M) := by
  have hd2 := delta2_pos hM
  set c₂ := 117 * M ^ 3 + 3 * M ^ 2; set b := 78 * M ^ 2 - 21 * M + 3
  set D := 2496 * M ^ 4 - 1236 * M ^ 3 + 299 * M ^ 2 - 42 * M + 3; set S := Real.sqrt (3 * D)
  have hc2_pos : 0 < c₂ := by dsimp [c₂]; nlinarith [hM.1, sq_nonneg M]
  have hb_pos : 0 < b := by dsimp [b]; nlinarith [sq_nonneg (156 * M - 21)]
  have hSsq : S ^ 2 = 3 * D := Real.sq_sqrt (by linarith)
  have ht3 : (-b - S) / c₂ < 0 :=
    div_neg_of_neg_of_pos (by linarith [Real.sqrt_nonneg (3 * D)]) hc2_pos
  refine ⟨c₂ * (t - (-b - S) / c₂), mul_pos hc2_pos (by linarith), ?_⟩
  apply mul_right_cancel₀ hc2_pos.ne'
  have hm1 : c₂ * (t - (-b - S) / c₂) = c₂ * t + (b + S) := by
    rw [mul_sub, mul_div_cancel₀ _ hc2_pos.ne']; ring
  have hm2 : c₂ * (t - hankelRootT4 M) = c₂ * t + (b - S) := by
    rw [hankelRootT4_def, mul_sub, mul_div_cancel₀ _ hc2_pos.ne']; ring
  rw [show (c₂ * t ^ 2 + 2 * (78 * M ^ 2 - 21 * M + 3) * t + 4 * (1 - 3 * M)) * c₂ =
      (c₂ * t + (b + S)) * (c₂ * t + (b - S)) + (S ^ 2 - 3 * D) by dsimp [b, c₂, D]; ring,
    hSsq, ← hm1, ← hm2]; ring

/-- Root `t₁` lies strictly in `(0, 1)` whenever `M ∈ (0, 1 / 3)`. -/
theorem hankelRootT1_mem_Ioo {M : ℝ} (hM : M ∈ Set.Ioo 0 (1 / 3)) :
    hankelRootT1 M ∈ Set.Ioo 0 1 := by
  have hM01 : M ∈ Set.Icc 0 (361 / 500) := ⟨hM.1.le, le_trans hM.2.le (by norm_num)⟩
  obtain ⟨a₀, ha₀, heq₀⟩ := omega1_factor hM01 (t := 0) le_rfl
  obtain ⟨a₁, ha₁, heq₁⟩ := omega1_factor hM01 (t := 1) zero_le_one
  have hom1 : (117 * M ^ 3 - 153 * M ^ 2 + 48 * M - 8) * 1 ^ 2 +
      (-156 * M ^ 2 + 54 * M - 10) * 1 + 4 * (1 - 3 * M) < 0 := by
    rw [show (117 * M ^ 3 - 153 * M ^ 2 + 48 * M - 8) * 1 ^ 2 + (-156 * M ^ 2 + 54 * M - 10) * 1 +
        4 * (1 - 3 * M) = (3 * M - 7) * (39 * M ^ 2 - 12 * M + 2) by ring]
    exact mul_neg_of_neg_of_pos (by linarith [hM.2]) (quad_39_12_2_pos M)
  exact ⟨by nlinarith [hM.2], by nlinarith⟩

/-- On `t ∈ (0, 1)` for `M ∈ (0, 1 / 3)`, `Ω₁(t) ≥ 0` holds if and only if `t ≤ t₁`. -/
theorem omega1_nonneg_iff_le_hankelRootT1 {M t : ℝ} (hM : M ∈ Set.Ioo 0 (1 / 3))
    (ht : t ∈ Set.Ioo 0 1) :
    0 ≤ (117 * M ^ 3 - 153 * M ^ 2 + 48 * M - 8) * t ^ 2 +
        (-156 * M ^ 2 + 54 * M - 10) * t + 4 * (1 - 3 * M) ↔ t ≤ hankelRootT1 M := by
  obtain ⟨a, ha, heq⟩ := omega1_factor ⟨hM.1.le, le_trans hM.2.le (by norm_num)⟩ ht.1.le; rw [heq]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonneg_of_nonpos_of_nonpos ha.le (sub_nonpos.mpr h)⟩

/-- For `M ∈ (0, 1 / 6)`, the vertex `y₀` satisfies `0 < y₀ < t₁`. -/
theorem sharpLowVertex_lt_hankelRootT1 {M : ℝ} (hM : M ∈ Set.Ioo 0 (1 / 6)) :
    0 < sharpLowVertex M ∧ sharpLowVertex M < hankelRootT1 M := by
  set d := 39 * M ^ 2 - 24 * M + 8; set y := sharpLowVertex M; have hden := quad_39_24_8_pos M
  have hy0_pos : 0 < y := div_pos (by linarith [hM.2]) hden
  obtain ⟨a, ha, heq⟩ := omega1_factor ⟨hM.1.le, le_trans hM.2.le (by norm_num)⟩ hy0_pos.le
  have hcy : d * y = 1 - 6 * M := by
    dsimp [y]; rw [sharpLowVertex_def]; exact mul_div_cancel₀ _ hden.ne'
  have hmul : ((117 * M ^ 3 - 153 * M ^ 2 + 48 * M - 8) * y ^ 2 +
        (-156 * M ^ 2 + 54 * M - 10) * y + 4 * (1 - 3 * M)) * d ^ 2 =
      3 * (7488 * M ^ 5 - 6516 * M ^ 4 + 1749 * M ^ 3 + 475 * M ^ 2 - 336 * M + 56) := by
    rw [show ((117 * M ^ 3 - 153 * M ^ 2 + 48 * M - 8) * y ^ 2 + (-156 * M ^ 2 + 54 * M - 10) *
          y + 4 * (1 - 3 * M)) * d ^ 2 = (117 * M ^ 3 - 153 * M ^ 2 + 48 * M - 8) * (d * y) ^ 2 +
          (-156 * M ^ 2 + 54 * M - 10) * d * (d * y) + 4 * (1 - 3 * M) * d ^ 2 by ring, hcy]
    dsimp [d]; ring
  have hom_pos : 0 < a * (y - hankelRootT1 M) := by
    rw [← heq]; nlinarith [sq_pos_of_pos hden, omega1_y0_num_pos ⟨hM.1.le, hM.2.le⟩]
  exact ⟨hy0_pos, by nlinarith⟩

/-- Global upper bound on `Φ₁(x)` for `M ∈ (0, 1 / 6)`. -/
theorem phi1Poly_le_sharp_low {M x : ℝ} (hM : M ∈ Set.Ioo 0 (1 / 6)) :
    phi1Poly M x ≤ 3 * (64 * M ^ 2 - 36 * M + 11) / (39 * M ^ 2 - 24 * M + 8) := by
  set d := 39 * M ^ 2 - 24 * M + 8
  have hden : 0 < d := by dsimp [d]; nlinarith [hM.2, sq_nonneg M]
  have hnn : 0 ≤ (3 * (64 * M ^ 2 - 36 * M + 11) / d - phi1Poly M x) * d := by
    rw [show (3 * (64 * M ^ 2 - 36 * M + 11) / d - phi1Poly M x) * d = (d * x - (1 - 6 * M)) ^ 2
      by rw [phi1Poly_def, sub_mul, div_mul_cancel₀ _ hden.ne']; dsimp [d]; ring]
    exact sq_nonneg _
  nlinarith

/-- Upper bound `Φ₁(x) ≤ 4` for `1 / 6 ≤ M` and `0 ≤ x`. -/
theorem phi1Poly_le_four {M x : ℝ} (hM : 1 / 6 ≤ M) (hx : 0 ≤ x) : phi1Poly M x ≤ 4 := by
  rw [phi1Poly_def]
  nlinarith [quad_39_24_8_pos M, sq_nonneg x, mul_nonneg (by linarith : 0 ≤ 6 * M - 1) hx]

/-- Positivity of `ξ₁(M, x)` for `0 ≤ M` and `x ∈ [0, 1]`. -/
theorem xi1_pos_of_mem_Icc {M x : ℝ} (hM : 0 ≤ M) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < xi1 M x := by
  rw [xi1_def]
  by_cases hM3 : M < 1 / 3
  · have hq := quad_39_12_2_pos M; have hcoeff : 39 * M ^ 2 - 12 * M < 1 / 3 := by nlinarith
    have hprod : (39 * M ^ 2 - 12 * M) * (1 + x) < 2 := by nlinarith [hx.1, hx.2]
    nlinarith [sub_nonneg.mpr hx.2, show (39 * M ^ 2 - 12 * M) * x ^ 2 - 2 * x + 4 =
      (39 * M ^ 2 - 12 * M + 2) + (1 - x) * (2 - (39 * M ^ 2 - 12 * M) * (1 + x)) by ring]
  · have hc : 1 / 3 ≤ 39 * M ^ 2 - 12 * M := by nlinarith [le_of_not_gt hM3]
    nlinarith [sq_nonneg x, sq_nonneg (x - 3)]

/-- Positivity of `ξ₂(M, x)` for all `M : ℝ` and `0 ≤ x`. -/
theorem xi2_pos_of_nonneg (M : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 < xi2 M x := by
  rw [xi2_def]; have h16 : 0 < 16 * M ^ 2 - 6 * M + 1 := by nlinarith [sq_nonneg (16 * M - 3)]
  exact div_pos (by nlinarith [sq_nonneg M]) (mul_pos (quad_39_12_2_pos M) (by linarith))

/-- On `x ∈ [t₁, 1]` for `M ∈ (0, 1 / 3)`, `ξ₁(x) * √ξ₂(x) ≤ ξ₁(t₁) * √ξ₂(t₁)`. -/
theorem xi1_mul_sqrt_xi2_le_of_lt_third {M x : ℝ} (hM : M ∈ Set.Ioo 0 (1 / 3))
    (hx : x ∈ Set.Icc (hankelRootT1 M) 1) :
    xi1 M x * Real.sqrt (xi2 M x) ≤
      xi1 M (hankelRootT1 M) * Real.sqrt (xi2 M (hankelRootT1 M)) := by
  set t := hankelRootT1 M; have ht1 := hankelRootT1_mem_Ioo hM
  have hxi1_le : xi1 M x ≤ xi1 M t := by
    rw [xi1_def, xi1_def]; have hc : 39 * M ^ 2 - 12 * M < 1 / 3 := by nlinarith [hM.1, hM.2]
    linarith [mul_nonneg (sub_nonneg.mpr hx.1) (by nlinarith [hx.1, hx.2, ht1.1, ht1.2] :
        0 ≤ 2 - (39 * M ^ 2 - 12 * M) * (x + t)),
      show ((39 * M ^ 2 - 12 * M) * t ^ 2 - 2 * t + 4) -
          ((39 * M ^ 2 - 12 * M) * x ^ 2 - 2 * x + 4) =
        (x - t) * (2 - (39 * M ^ 2 - 12 * M) * (x + t)) by ring]
  have hxi2_le : xi2 M x ≤ xi2 M t := by
    rw [xi2_def, xi2_def]; have hden1 := quad_39_12_2_pos M
    rw [div_le_div_iff₀ (mul_pos hden1 (by linarith [ht1.1, hx.1]))
      (mul_pos hden1 (by linarith [ht1.1]))]
    linarith [mul_nonneg (by positivity : 0 ≤ 6 * (3 * M - 1) ^ 2 * (39 * M ^ 2 - 12 * M + 2))
        (sub_nonneg.mpr hx.1),
      show (21 * M ^ 2 * t + 6 * (16 * M ^ 2 - 6 * M + 1)) *
            ((39 * M ^ 2 - 12 * M + 2) * (2 + x)) -
          (21 * M ^ 2 * x + 6 * (16 * M ^ 2 - 6 * M + 1)) *
            ((39 * M ^ 2 - 12 * M + 2) * (2 + t)) =
        6 * (3 * M - 1) ^ 2 * (39 * M ^ 2 - 12 * M + 2) * (x - t) by ring]
  exact mul_le_mul hxi1_le (Real.sqrt_le_sqrt hxi2_le) (Real.sqrt_nonneg _)
    (le_trans (xi1_pos_of_mem_Icc hM.1.le ⟨le_trans ht1.1.le hx.1, hx.2⟩).le hxi1_le)

/-- Identity `ξ₁(t₁) * √ξ₂(t₁) = Φ₁(t₁)` at the root `t₁` for `M ∈ (0, 1 / 3)`. -/
theorem xi1_mul_sqrt_xi2_at_t1_eq_phi1Poly {M : ℝ} (hM : M ∈ Set.Ioo 0 (1 / 3)) :
    xi1 M (hankelRootT1 M) * Real.sqrt (xi2 M (hankelRootT1 M)) =
      phi1Poly M (hankelRootT1 M) := by
  set t := hankelRootT1 M; have ht1 := hankelRootT1_mem_Ioo hM
  obtain ⟨a, ha, heq⟩ := omega1_factor ⟨hM.1.le, le_trans hM.2.le (by norm_num)⟩ ht1.1.le
  have hom_t1 : (117 * M ^ 3 - 153 * M ^ 2 + 48 * M - 8) * t ^ 2 +
      (-156 * M ^ 2 + 54 * M - 10) * t + 4 * (1 - 3 * M) = 0 := by rw [heq]; ring
  have ht1_half : t < 1 / 2 := by
    have hom_half : (117 * M ^ 3 - 153 * M ^ 2 + 48 * M - 8) * (1 / 2 : ℝ) ^ 2 +
        (-156 * M ^ 2 + 54 * M - 10) * (1 / 2 : ℝ) + 4 * (1 - 3 * M) < 0 := by
      have h142 : 0 < 142 * M ^ 2 - 36 * M + 4 := by nlinarith [sq_nonneg (71 * M - 9)]
      nlinarith [sq_nonneg M, hM.2, show (117 * M ^ 3 - 153 * M ^ 2 + 48 * M - 8) *
          (1 / 2 : ℝ) ^ 2 + (-156 * M ^ 2 + 54 * M - 10) * (1 / 2 : ℝ) + 4 * (1 - 3 * M) =
          -3 / 4 * ((155 - 39 * M) * M ^ 2 - 36 * M + 4) by ring]
    by_contra hge; push Not at hge
    linarith [(omega1_nonneg_iff_le_hankelRootT1 hM (by norm_num)).mpr hge]
  have hphi_pos : 0 < phi1Poly M t := by
    rw [phi1Poly_def]; have hq24 := quad_39_24_8_pos M
    have ht1sq : t ^ 2 < 1 / 4 := by nlinarith [ht1.1, ht1_half]
    have hm2 : 39 / 4 * M ^ 2 < 2 := by nlinarith [hM.1, hM.2]
    rw [show -(39 * M ^ 2 - 24 * M + 8) * t ^ 2 + 2 * (1 - 6 * M) * t + 4 =
        (39 * M ^ 2 - 24 * M + 8) * (1 / 4 - t ^ 2) + 2 * t + 6 * M * (1 - 2 * t) +
          (2 - 39 / 4 * M ^ 2) by ring]
    nlinarith [ht1.1, ht1_half, hM.1]
  have hsq_eq : (xi1 M t * Real.sqrt (xi2 M t)) ^ 2 = phi1Poly M t ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (xi2_pos_of_nonneg M ht1.1.le).le, xi1_def, xi2_def, phi1Poly_def,
      mul_div_assoc', div_eq_iff (mul_pos (quad_39_12_2_pos M) (by linarith [ht1.1])).ne']
    have hid : ((39 * M ^ 2 - 12 * M) * t ^ 2 - 2 * t + 4) ^ 2 *
          (21 * M ^ 2 * t + 6 * (16 * M ^ 2 - 6 * M + 1)) -
        (-(39 * M ^ 2 - 24 * M + 8) * t ^ 2 + 2 * (1 - 6 * M) * t + 4) ^ 2 *
          ((39 * M ^ 2 - 12 * M + 2) * (2 + t)) =
        -2 * (t - 1) * ((117 * M ^ 3 - 153 * M ^ 2 + 48 * M - 8) * t ^ 2 +
          (-156 * M ^ 2 + 54 * M - 10) * t + 4 * (1 - 3 * M)) ^ 2 := by ring
    rw [hom_t1] at hid; linarith [hid]
  exact (sq_eq_sq₀ (mul_nonneg (xi1_pos_of_mem_Icc hM.1.le ⟨ht1.1.le, ht1.2.le⟩).le
    (Real.sqrt_nonneg _)) hphi_pos.le).mp hsq_eq

/-- Upper bound `Φ₁(t₁) ≤ 4` on `M ∈ (0, 1 / 3)`. -/
theorem phi1Poly_t1_le_four {M : ℝ} (hM : M ∈ Set.Ioo 0 (1 / 3)) :
    phi1Poly M (hankelRootT1 M) ≤ 4 := by
  have hM01 : M ∈ Set.Icc 0 (361 / 500) := ⟨hM.1.le, le_trans hM.2.le (by norm_num)⟩
  have hc2 := c2_neg hM01; have hd1 := delta1_pos hM01
  set t := hankelRootT1 M; set c₂ := 117 * M ^ 3 - 153 * M ^ 2 + 48 * M - 8
  set b := 78 * M ^ 2 - 27 * M + 5
  set D := 2496 * M ^ 4 - 2172 * M ^ 3 + 899 * M ^ 2 - 186 * M + 19; set S := Real.sqrt (3 * D)
  have hSsq : S ^ 2 = 3 * D := Real.sq_sqrt (by linarith)
  set ψ₁ := -24336 * M ^ 6 + 33345 * M ^ 5 - 21801 * M ^ 4 + 8415 * M ^ 3 -
    2023 * M ^ 2 + 288 * M - 20
  set ψ₂ := 312 * M ^ 4 - 330 * M ^ 3 + 159 * M ^ 2 - 36 * M + 4
  have hct : c₂ * t = b - S := by dsimp [t]; rw [hankelRootT1_def]; exact mul_div_cancel₀ _ hc2.ne
  have hphi_eq : phi1Poly M t = 24 * (ψ₁ + ψ₂ * S) / c₂ ^ 2 := by
    rw [phi1Poly_def, eq_div_iff (pow_ne_zero 2 hc2.ne),
      show (-(39 * M ^ 2 - 24 * M + 8) * t ^ 2 + 2 * (1 - 6 * M) * t + 4) * c₂ ^ 2 =
          -(39 * M ^ 2 - 24 * M + 8) * (c₂ * t) ^ 2 + 2 * (1 - 6 * M) * (c₂ * t) * c₂ +
            4 * c₂ ^ 2 by ring, hct,
      show -(39 * M ^ 2 - 24 * M + 8) * (b - S) ^ 2 + 2 * (1 - 6 * M) * (b - S) * c₂ +
          4 * c₂ ^ 2 = 24 * (ψ₁ + ψ₂ * S) - (39 * M ^ 2 - 24 * M + 8) * (S ^ 2 - 3 * D) by
        dsimp [b, c₂, D, ψ₁, ψ₂]; ring, hSsq]; ring
  have h1 : 0 < c₂ ^ 2 - 6 * ψ₁ := pos_of_bern (1 / 27) 4968 [7344, 12870, 10350, 7899, 3108, 980]
    hM.1.le hM.2.le (by
      simp only [bernEval, List.length_cons, List.length_nil, Nat.cast_ofNat]
      dsimp [c₂, ψ₁]; ring)
  have hfac341 :
      0 < 17901 * M ^ 5 - 20367 * M ^ 4 + 9936 * M ^ 3 - 2148 * M ^ 2 + 144 * M + 16 :=
    pos_of_bern (1 / 27) 144 [1152, 1020, 900, 365, 140] hM.1.le hM.2.le
  have hrem_nn : 0 ≤ (c₂ ^ 2 - 6 * ψ₁) ^ 2 - (6 * ψ₂ * S) ^ 2 := by
    rw [show (c₂ ^ 2 - 6 * ψ₁) ^ 2 - (6 * ψ₂ * S) ^ 2 =
        (c₂ ^ 2 - 6 * ψ₁) ^ 2 - 36 * ψ₂ ^ 2 * S ^ 2 by ring, hSsq,
      show (c₂ ^ 2 - 6 * ψ₁) ^ 2 - 36 * ψ₂ ^ 2 * (3 * D) = -(3 * M - 1) * c₂ ^ 2 *
        (17901 * M ^ 5 - 20367 * M ^ 4 + 9936 * M ^ 3 - 2148 * M ^ 2 + 144 * M + 16) by
        dsimp [c₂, ψ₁, ψ₂, D]; ring]
    exact mul_nonneg (mul_nonneg (by linarith [hM.2]) (sq_nonneg _)) hfac341.le
  rw [hphi_eq, div_le_iff₀ (sq_pos_of_neg hc2)]; linarith [le_of_sq_sub_nonneg h1.le hrem_nn]

/-- Root `t₄` lies strictly in `(0, 1)` whenever `M ∈ (1 / 3, 361 / 500]`. -/
theorem hankelRootT4_mem_Ioo {M : ℝ} (hM : M ∈ Set.Ioc (1 / 3) (361 / 500)) :
    hankelRootT4 M ∈ Set.Ioo 0 1 := by
  have hMcc : M ∈ Set.Icc (1 / 3) (361 / 500) := ⟨hM.1.le, hM.2⟩
  obtain ⟨a₀, ha₀, heq₀⟩ := omega2_factor hMcc (t := 0) le_rfl
  obtain ⟨a₁, ha₁, heq₁⟩ := omega2_factor hMcc (t := 1) zero_le_one
  have hom1 : 0 < (117 * M ^ 3 + 3 * M ^ 2) * 1 ^ 2 +
      2 * (78 * M ^ 2 - 21 * M + 3) * 1 + 4 * (1 - 3 * M) := by
    rw [show (117 * M ^ 3 + 3 * M ^ 2) * 1 ^ 2 + 2 * (78 * M ^ 2 - 21 * M + 3) * 1 +
        4 * (1 - 3 * M) = (3 * M + 5) * (39 * M ^ 2 - 12 * M + 2) by ring]
    exact mul_pos (by linarith [hM.1]) (quad_39_12_2_pos M)
  exact ⟨by nlinarith [hM.1], by nlinarith⟩

/-- On `t ∈ (0, 1)` for `M ∈ (1 / 3, 361 / 500]`, `Ω₂(t) ≤ 0` iff `t ≤ t₄`. -/
theorem omega2_nonpos_iff_le_hankelRootT4 {M t : ℝ} (hM : M ∈ Set.Ioc (1 / 3) (361 / 500))
    (ht : t ∈ Set.Ioo 0 1) :
    (117 * M ^ 3 + 3 * M ^ 2) * t ^ 2 + 2 * (78 * M ^ 2 - 21 * M + 3) * t +
        4 * (1 - 3 * M) ≤ 0 ↔ t ≤ hankelRootT4 M := by
  obtain ⟨a, ha, heq⟩ := omega2_factor ⟨hM.1.le, hM.2⟩ ht.1.le; rw [heq]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr h)⟩

/-- For `M ∈ (1 / 2, 361 / 500)`, the vertex `y₁` satisfies `0 < y₁ ≤ t₄`. -/
theorem subcase342Vertex_le_hankelRootT4 {M : ℝ} (hM : M ∈ Set.Ioo (1 / 2) (361 / 500)) :
    0 < subcase342Vertex M ∧ subcase342Vertex M ≤ hankelRootT4 M := by
  have hM0 : 0 < M := by linarith [hM.1]
  set d := 13 * M ^ 2; set y := subcase342Vertex M
  have hm_pos : 0 < d := by dsimp [d]; positivity
  have hy1_pos : 0 < y := div_pos (by linarith [hM.1]) hm_pos
  have hy1_lt1 : y < 1 := by
    dsimp [y]; rw [subcase342Vertex_def, div_lt_one hm_pos]
    dsimp [d]; nlinarith [sq_nonneg (13 * M - 1)]
  have hphi2 := phi2_nonneg ⟨hM.1.le, hM.2.le⟩
  have hcy : d * y = 2 * M - 1 := by
    dsimp [y]; rw [subcase342Vertex_def]; exact mul_div_cancel₀ _ hm_pos.ne'
  have hid : ((117 * M ^ 3 + 3 * M ^ 2) * y ^ 2 + 2 * (78 * M ^ 2 - 21 * M + 3) * y +
        4 * (1 - 3 * M)) * (117 * M ^ 3 + 3 * M ^ 2) * d ^ 2 =
      -M ^ 4 * (-292032 * M ^ 4 + 331812 * M ^ 3 - 85719 * M ^ 2 + 6354 * M + 225) := by
    rw [show ((117 * M ^ 3 + 3 * M ^ 2) * y ^ 2 + 2 * (78 * M ^ 2 - 21 * M + 3) * y +
          4 * (1 - 3 * M)) * (117 * M ^ 3 + 3 * M ^ 2) * d ^ 2 =
        ((117 * M ^ 3 + 3 * M ^ 2) * (d * y) ^ 2 + 2 * (78 * M ^ 2 - 21 * M + 3) * d * (d * y) +
          4 * (1 - 3 * M) * d ^ 2) * (117 * M ^ 3 + 3 * M ^ 2) by ring, hcy]
    dsimp [d]; ring
  have hom_le : (117 * M ^ 3 + 3 * M ^ 2) * y ^ 2 + 2 * (78 * M ^ 2 - 21 * M + 3) * y +
      4 * (1 - 3 * M) ≤ 0 :=
    nonpos_of_mul_nonpos_left (by nlinarith [hid, mul_nonneg (pow_nonneg hM0.le 4) hphi2])
      (mul_pos (by positivity : 0 < 117 * M ^ 3 + 3 * M ^ 2) (sq_pos_of_pos hm_pos))
  exact ⟨hy1_pos, (omega2_nonpos_iff_le_hankelRootT4 ⟨by linarith [hM.1], hM.2.le⟩
    ⟨hy1_pos, hy1_lt1⟩).mp hom_le⟩

/-- Upper bound `Φ₂(x) ≤ 4` for `M ∈ (1 / 3, 1 / 2]` and `0 ≤ x`. -/
theorem phi2Poly_le_of_Ioc_third_half {M x : ℝ} (hM : M ∈ Set.Ioc (1 / 3) (1 / 2))
    (hx : 0 ≤ x) : phi2Poly M x ≤ 4 := by
  rw [phi2Poly_def]; have h1 : 0 ≤ 1 - 2 * M := by linarith [hM.2]
  nlinarith [sq_nonneg M, sq_nonneg x]

/-- Global upper bound on `Φ₂(x)` for `M ∈ (1 / 2, 361 / 500)`. -/
theorem phi2Poly_le_of_Ioo_half {M x : ℝ} (hM : M ∈ Set.Ioo (1 / 2) (361 / 500)) :
    phi2Poly M x ≤ (64 * M ^ 2 - 12 * M + 3) / (13 * M ^ 2) := by
  set d := 13 * M ^ 2; have hm_pos : 0 < d := by dsimp [d]; nlinarith [hM.1]
  have hnn : 0 ≤ ((64 * M ^ 2 - 12 * M + 3) / d - phi2Poly M x) * d := by
    rw [show ((64 * M ^ 2 - 12 * M + 3) / d - phi2Poly M x) * d = 3 * (d * x - 2 * M + 1) ^ 2
      by rw [phi2Poly_def, sub_mul, div_mul_cancel₀ _ hm_pos.ne']; dsimp [d]; ring]
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  nlinarith

/-- Upper comparison `(M ^ 2 / 144) * (39 * M ^ 2 - 12 * M + 2) ≤ M ^ 2 / 36` on
`[0, (6 + √114) / 39]`. -/
theorem case4_I_le {M : ℝ} (hM : M ∈ Set.Icc 0 ((6 + Real.sqrt 114) / 39)) :
    M ^ 2 / 144 * (39 * M ^ 2 - 12 * M + 2) ≤ M ^ 2 / 36 := by
  have hs : 6 < Real.sqrt 114 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq : (39 * M - 6) ^ 2 ≤ 114 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith [hM.2] : 39 * M - 6 ≤ Real.sqrt 114))
      (by linarith [hM.1, hs] : 0 ≤ Real.sqrt 114 + (39 * M - 6)),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 114)]
  nlinarith [show (0 : ℝ) ≤ M ^ 2 / 144 by positivity]

/-- Lower comparison `M ^ 2 / 36 ≤ (M ^ 2 / 144) * (39 * M ^ 2 - 12 * M + 2)` for
`(6 + √114) / 39 ≤ M`. -/
theorem case4_II_ge {M : ℝ} (hM : (6 + Real.sqrt 114) / 39 ≤ M) :
    M ^ 2 / 36 ≤ M ^ 2 / 144 * (39 * M ^ 2 - 12 * M + 2) := by
  have hsq : 114 ≤ (39 * M - 6) ^ 2 := by
    nlinarith [Real.sqrt_nonneg 114, show Real.sqrt 114 ≤ 39 * M - 6 by linarith,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 114)]
  nlinarith [show (0 : ℝ) ≤ M ^ 2 / 144 by positivity]

/-- The threshold `(6 + √114) / 39` strictly exceeds `1 / 6`. -/
theorem case4_sixth_lt_threshold : (1 : ℝ) / 6 < (6 + Real.sqrt 114) / 39 := by
  linarith [show (10 : ℝ) < Real.sqrt 114 by rw [Real.lt_sqrt (by norm_num)]; norm_num]

/-- The threshold `(6 + √114) / 39` strictly exceeds `1 / 3`. -/
theorem case4_third_lt_threshold : (1 : ℝ) / 3 < (6 + Real.sqrt 114) / 39 := by
  linarith [show (10 : ℝ) < Real.sqrt 114 by rw [Real.lt_sqrt (by norm_num)]; norm_num]

/-- The threshold `(6 + √114) / 39` is strictly less than `1 / 2`. -/
theorem case4_half_gt_threshold : (6 + Real.sqrt 114) / 39 < (1 : ℝ) / 2 := by
  linarith [show Real.sqrt 114 < 11 by rw [Real.sqrt_lt' (by norm_num)]; norm_num]

/-- On `(0, 1 / 6)`, the sharp low-`M` bound strictly exceeds `M ^ 2 / 36`. -/
theorem case4_sharp_low_gt_quarter {M : ℝ} (hM : M ∈ Set.Ioo 0 (1 / 6)) :
    M ^ 2 / 36 < M ^ 2 * (64 * M ^ 2 - 36 * M + 11) / (48 * (39 * M ^ 2 - 24 * M + 8)) := by
  rw [div_lt_div_iff₀ (by norm_num) (mul_pos (by norm_num) (quad_39_24_8_pos M))]
  nlinarith [mul_pos (sq_pos_of_pos hM.1) (sq_pos_of_neg (by linarith [hM.2] : 6 * M - 1 < 0)),
    show 36 * (M ^ 2 * (64 * M ^ 2 - 36 * M + 11)) -
      M ^ 2 * (48 * (39 * M ^ 2 - 24 * M + 8)) = 12 * M ^ 2 * (6 * M - 1) ^ 2 by ring]

/-- Comparison `(64 * M ^ 2 - 12 * M + 3) / 1872 ≤ M ^ 2 * (39 * M ^ 2 - 12 * M + 2) / 144`
on `[1 / 2, 361 / 500]`. -/
theorem case4_V {M : ℝ} (hM : M ∈ Set.Icc (1 / 2) (361 / 500)) :
    (64 * M ^ 2 - 12 * M + 3) / 1872 ≤ M ^ 2 * (39 * M ^ 2 - 12 * M + 2) / 144 := by
  have hphiV : 0 < 507 * M ^ 4 - 156 * M ^ 3 - 38 * M ^ 2 + 12 * M - 3 :=
    pos_of_bern 151807041 355468750000
      [2955062500000, 8237077125000, 9617555449000, 4057038243787] hM.1 hM.2
  linarith

private abbrev d2P (M : ℝ) : ℝ := 2496 * M ^ 4 - 1236 * M ^ 3 + 299 * M ^ 2 - 42 * M + 3
private abbrev a1P (M : ℝ) : ℝ :=
  48672 * M ^ 5 - 34515 * M ^ 4 + 12486 * M ^ 3 - 2577 * M ^ 2 + 312 * M - 18
private abbrev b1P (M : ℝ) : ℝ := 507 * M ^ 3 - 273 * M ^ 2 + 62 * M - 6
private abbrev a2P (M : ℝ) : ℝ := 3744 * M ^ 3 - 1854 * M ^ 2 + 345 * M - 15
private abbrev b2P (M : ℝ) : ℝ := 234 * M ^ 3 - 72 * M ^ 2 + 21 * M - 3

private lemma case4_VI_num_sq_eq {M S : ℝ} (hSsq : S ^ 2 = 3 * d2P M) :
    (4 * (a1P M - b1P M * S)) ^ 2 * (3 * M ^ 2 * (a2P M + 7 * S)) =
      48 * M ^ 2 * (((a1P M ^ 2 + 3 * d2P M * b1P M ^ 2) * a2P M +
          21 * d2P M * (-2 * a1P M * b1P M)) +
        (7 * (a1P M ^ 2 + 3 * d2P M * b1P M ^ 2) + (-2 * a1P M * b1P M) * a2P M) * S) := by
  rw [mul_pow, show (a1P M - b1P M * S) ^ 2 =
      a1P M ^ 2 - 2 * a1P M * b1P M * S + b1P M ^ 2 * S ^ 2 by ring, hSsq,
    show (4 ^ 2 * (a1P M ^ 2 - 2 * a1P M * b1P M * S + b1P M ^ 2 * (3 * d2P M))) *
        (3 * M ^ 2 * (a2P M + 7 * S)) =
      48 * M ^ 2 * ((a1P M ^ 2 + 3 * d2P M * b1P M ^ 2) * a2P M +
        7 * (-2 * a1P M * b1P M) * S ^ 2 +
        (7 * (a1P M ^ 2 + 3 * d2P M * b1P M ^ 2) + (-2 * a1P M * b1P M) * a2P M) * S) by ring,
    hSsq]; ring

private lemma case4_VI_low_bound {M S : ℝ} (hM : M ∈ Set.Ioc (1 / 3) (17 / 40)) (hS : 0 < S)
    (hSsq : S ^ 2 = 3 * d2P M) :
    (4 * (a1P M - b1P M * S)) ^ 2 * (3 * M ^ 2 * (a2P M + 7 * S)) ≤
      16 * ((3 * M ^ 3 * (1 + 39 * M) ^ 2) ^ 2 * ((39 * M ^ 2 - 12 * M + 2) * (b2P M + S))) := by
  have hq := quad_39_12_2_pos M; have hM0 : 0 < M := by linarith [hM.1]
  have hp1 : 0 < 175478784 * M ^ 8 - 221622375 * M ^ 7 + 131396655 * M ^ 6 -
      47663993 * M ^ 5 + 11531985 * M ^ 4 - 1902064 * M ^ 3 + 208944 * M ^ 2 - 13968 * M + 432 :=
    pos_of_bern (214358881 / 24) 750793523200000000
      [8588922961920000000, 43038879141888000000, 123390061748467200000, 221377832409542400000,
        254538971118467568000, 183182807764264456800, 75450885874461621495,
        13620096174245594391] hM.1.le hM.2
  have hnf3 : 0 < -1989 * M ^ 3 + 1847 * M ^ 2 - 456 * M + 36 :=
    pos_of_bern (1331 / 3) 8960000 [32811200, 38055120, 13321467] hM.1.le hM.2
  have hnf4 : 0 < 23621 * M ^ 4 - 15718 * M ^ 3 + 4301 * M ^ 2 - 612 * M + 36 :=
    pos_of_bern 14641 4014080000 [25853184000, 61020244800, 63057106800, 24221801061]
      hM.1.le hM.2
  set den1 := 3 * M ^ 3 * (1 + 39 * M) ^ 2; set K0 := a1P M ^ 2 + 3 * d2P M * b1P M ^ 2
  set K1 := -2 * a1P M * b1P M
  set d₀ := 16 * den1 ^ 2 * (39 * M ^ 2 - 12 * M + 2) * b2P M -
    48 * M ^ 2 * (K0 * a2P M + 21 * d2P M * K1)
  set d₁ := 16 * den1 ^ 2 * (39 * M ^ 2 - 12 * M + 2) - 48 * M ^ 2 * (7 * K0 + K1 * a2P M)
  have hd1_pos : 0 < d₁ := by
    rw [show d₁ = 432 * M ^ 2 * (3 * M - 1) * (39 * M ^ 2 - 12 * M + 2) *
        (175478784 * M ^ 8 - 221622375 * M ^ 7 + 131396655 * M ^ 6 - 47663993 * M ^ 5 +
          11531985 * M ^ 4 - 1902064 * M ^ 3 + 208944 * M ^ 2 - 13968 * M + 432) by
      dsimp [d₁, den1, K0, K1]; ring]
    have h3m1 : 0 < 3 * M - 1 := by linarith [hM.1]
    positivity
  have hdiff_nn : 0 ≤ (d₁ * S) ^ 2 - d₀ ^ 2 := by
    rw [show (d₁ * S) ^ 2 - d₀ ^ 2 = 3 * d2P M * d₁ ^ 2 - d₀ ^ 2 by rw [← hSsq]; ring,
      show 3 * d2P M * d₁ ^ 2 - d₀ ^ 2 = 746496 * M ^ 10 * (3 * M - 1) ^ 2 * (39 * M + 1) ^ 5 *
        (39 * M ^ 2 - 12 * M + 2) ^ 3 * (-1989 * M ^ 3 + 1847 * M ^ 2 - 456 * M + 36) *
        (23621 * M ^ 4 - 15718 * M ^ 3 + 4301 * M ^ 2 - 612 * M + 36) by
      dsimp [d₀, d₁, den1, K0, K1]; ring]
    positivity
  have hsub : 16 * (den1 ^ 2 * ((39 * M ^ 2 - 12 * M + 2) * (b2P M + S))) -
      (4 * (a1P M - b1P M * S)) ^ 2 * (3 * M ^ 2 * (a2P M + 7 * S)) = d₀ + d₁ * S := by
    rw [case4_VI_num_sq_eq hSsq]; dsimp [d₀, d₁, K0, K1]; ring
  linarith [add_nonneg_of_sq_sub (mul_pos hd1_pos hS).le hdiff_nn]

private lemma case4_VI_high_bound {M S : ℝ} (hM : M ∈ Set.Icc (17 / 40) (361 / 500)) (hS : 0 < S)
    (hSsq : S ^ 2 = 3 * d2P M) :
    (4 * (a1P M - b1P M * S)) ^ 2 * (3 * M ^ 2 * (a2P M + 7 * S)) ≤
      (39 * M ^ 2 - 12 * M + 2) ^ 2 *
        ((3 * M ^ 3 * (1 + 39 * M) ^ 2) ^ 2 * ((39 * M ^ 2 - 12 * M + 2) * (b2P M + S))) := by
  have hQ := quad_39_12_2_pos M; have hM0 : 0 < M := by linarith [hM.1]
  have hq1 : 0 < 30074733 * M ^ 10 - 6169176 * M ^ 9 + 711828 * M ^ 8 +
      216097596 * M ^ 7 - 278614687 * M ^ 6 + 155803748 * M ^ 5 - 50343146 * M ^ 4 +
      10267520 * M ^ 3 - 1331136 * M ^ 2 + 101376 * M - 3456 :=
    pos_of_bern 5340285714719489633060049 8364148829640108588886260986328125
      [177802525184041002215957641601562500, 1610280330862359217891030883789062500,
        8313985317806813142438966796875000000, 27335853969579746701879439414062500000,
        60105529111010019420955678053750000000, 89772951783935594969763407936250000000,
        90100933195440713957957848997040000000, 58226330952407184183717567239671200000,
        21899099231942569273152634265246336000, 3643728803436645517701364568700449792]
      hM.1 hM.2
  have hnf5 : 0 < -19773 * M ^ 5 + 38025 * M ^ 4 - 20826 * M ^ 3 + 8246 * M ^ 2 -
      1824 * M + 144 :=
    pos_of_bern 2310905821257 225925036513671875
      [1827739592371093750, 5732996983131875000, 8704047939929150000, 6359372190258838000,
        1740813136800426464] hM.1 hM.2
  have hnf6 : 0 < 19773 * M ^ 6 - 5070 * M ^ 5 + 43979 * M ^ 4 - 26368 * M ^ 3 +
      998 * M ^ 2 + 1200 * M - 144 :=
    pos_of_bern 686339028913329 3161765292236328125
      [637442723404804687500, 4976788235918742187500, 15419251183249322500000,
        23399227389359135550000, 17384413383910366276800, 5075500881613082652992]
      hM.1 hM.2
  set Q := 39 * M ^ 2 - 12 * M + 2; set den1 := 3 * M ^ 3 * (1 + 39 * M) ^ 2
  set K0 := a1P M ^ 2 + 3 * d2P M * b1P M ^ 2; set K1 := -2 * a1P M * b1P M
  set u₀ := Q ^ 3 * den1 ^ 2 * b2P M - 48 * M ^ 2 * (K0 * a2P M + 21 * d2P M * K1)
  set u₁ := Q ^ 3 * den1 ^ 2 - 48 * M ^ 2 * (7 * K0 + K1 * a2P M)
  have hu1_pos : 0 < u₁ := by
    rw [show u₁ = 27 * M ^ 2 * Q ^ 2 *
        (30074733 * M ^ 10 - 6169176 * M ^ 9 + 711828 * M ^ 8 + 216097596 * M ^ 7 -
          278614687 * M ^ 6 + 155803748 * M ^ 5 - 50343146 * M ^ 4 + 10267520 * M ^ 3 -
          1331136 * M ^ 2 + 101376 * M - 3456) by dsimp [u₁, Q, den1, K0, K1]; ring]
    positivity
  have hdiff_neg : u₀ ^ 2 - (u₁ * S) ^ 2 < 0 := by
    rw [show u₀ ^ 2 - (u₁ * S) ^ 2 = u₀ ^ 2 - 3 * d2P M * u₁ ^ 2 by rw [← hSsq]; ring,
      show u₀ ^ 2 - 3 * d2P M * u₁ ^ 2 = -2916 * M ^ 10 * (3 * M - 1) * (3 * M + 5) *
        (39 * M + 1) ^ 5 * Q ^ 5 *
        (-19773 * M ^ 5 + 38025 * M ^ 4 - 20826 * M ^ 3 + 8246 * M ^ 2 - 1824 * M + 144) *
        (19773 * M ^ 6 - 5070 * M ^ 5 + 43979 * M ^ 4 - 26368 * M ^ 3 +
          998 * M ^ 2 + 1200 * M - 144) by dsimp [u₀, u₁, Q, den1, K0, K1]; ring]
    have h1 : 0 < 3 * M - 1 := by linarith [hM.1]
    linarith [show 0 < 2916 * M ^ 10 * (3 * M - 1) * (3 * M + 5) * (39 * M + 1) ^ 5 * Q ^ 5 *
        (-19773 * M ^ 5 + 38025 * M ^ 4 - 20826 * M ^ 3 + 8246 * M ^ 2 - 1824 * M + 144) *
        (19773 * M ^ 6 - 5070 * M ^ 5 + 43979 * M ^ 4 - 26368 * M ^ 3 +
          998 * M ^ 2 + 1200 * M - 144) by positivity]
  have hsub : Q ^ 2 * (den1 ^ 2 * (Q * (b2P M + S))) -
      (4 * (a1P M - b1P M * S)) ^ 2 * (3 * M ^ 2 * (a2P M + 7 * S)) = u₀ + u₁ * S := by
    rw [case4_VI_num_sq_eq hSsq]; dsimp [u₀, u₁, Q, K0, K1]; ring
  linarith [add_pos_of_sq_lt (mul_pos hu1_pos hS) hdiff_neg]

private lemma case4_VI_Ioc {M : ℝ} (hM : M ∈ Set.Ioc (1 / 3) (361 / 500)) :
    xi1 M (hankelRootT4 M) * Real.sqrt (xi2 M (hankelRootT4 M)) ≤
      max 4 (39 * M ^ 2 - 12 * M + 2) := by
  have hMcc : M ∈ Set.Icc (1 / 3) (361 / 500) := ⟨hM.1.le, hM.2⟩; have hd2 := delta2_pos hMcc
  have hq := quad_39_12_2_pos M; have hM0 : 0 < M := by linarith [hM.1]
  set t := hankelRootT4 M; set S := Real.sqrt (3 * d2P M)
  have hSpos : 0 < S := Real.sqrt_pos.mpr (by linarith)
  have hSsq : S ^ 2 = 3 * d2P M := Real.sq_sqrt (by linarith)
  have hA1 : 0 < a1P M := pos_of_bern (67350802343143 / 36) 7656250000000000
    [91334250000000000, 445728867281250000, 1120199759762625000,
      1454602868882341875, 787512261168896211] hMcc.1 hMcc.2
  have hB1 : 0 < b1P M := pos_of_bern (198155287 / 3) 3500000000
    [31925250000, 93117513000, 98180506503] hMcc.1 hMcc.2
  have hA2 : 0 < a2P M := pos_of_bern (198155287 / 72) 1531250000
    [11097843750, 30985066875, 31722548049] hMcc.1 hMcc.2
  have hB2 : 0 < b2P M := by
    rw [show b2P M = 78 * M ^ 2 * (3 * M - 1) + 6 * M ^ 2 + 3 * (7 * M - 1) by ring]
    nlinarith [hM.1, sq_nonneg M]
  have hA1B1 : 0 < a1P M - b1P M * S := by
    have h16 : 0 < 16 * M - 3 := by linarith [hM.1]
    have hnorm : 0 < a1P M ^ 2 - (b1P M * S) ^ 2 := by
      rw [show a1P M ^ 2 - (b1P M * S) ^ 2 = a1P M ^ 2 - b1P M ^ 2 * (3 * d2P M) by
          rw [mul_pow, hSsq],
        show a1P M ^ 2 - b1P M ^ 2 * (3 * d2P M) =
          12 * M ^ 3 * (16 * M - 3) * (39 * M + 1) ^ 2 * (39 * M ^ 2 - 12 * M + 2) ^ 2 by ring]
      positivity
    exact sub_pos_of_sq_sub hA1 (mul_pos hB1 hSpos) hnorm
  set c₂ := 117 * M ^ 3 + 3 * M ^ 2; set b₂ := 78 * M ^ 2 - 21 * M + 3
  set den1 := 3 * M ^ 3 * (1 + 39 * M) ^ 2; set den2 := (39 * M ^ 2 - 12 * M + 2) * (b2P M + S)
  have hc2_pos : 0 < c₂ := by positivity
  have hden1_pos : 0 < den1 := by positivity
  have hden2_pos : 0 < den2 := mul_pos hq (by linarith)
  have hct : c₂ * t = -b₂ + S := by
    dsimp [t]; rw [hankelRootT4_def]; exact mul_div_cancel₀ _ hc2_pos.ne'
  have hxi1_eq : xi1 M t = 4 * (a1P M - b1P M * S) / den1 := by
    rw [xi1_def, eq_div_iff hden1_pos.ne']; apply mul_right_cancel₀ (pow_ne_zero 2 hc2_pos.ne')
    rw [show ((39 * M ^ 2 - 12 * M) * t ^ 2 - 2 * t + 4) * den1 * c₂ ^ 2 =
          ((39 * M ^ 2 - 12 * M) * (c₂ * t) ^ 2 - 2 * c₂ * (c₂ * t) + 4 * c₂ ^ 2) * den1 by ring,
      hct, show ((39 * M ^ 2 - 12 * M) * (-b₂ + S) ^ 2 - 2 * c₂ * (-b₂ + S) + 4 * c₂ ^ 2) *
          den1 = 4 * (a1P M - b1P M * S) * c₂ ^ 2 +
            9 * M ^ 4 * (13 * M - 4) * (39 * M + 1) ^ 2 * (S ^ 2 - 3 * d2P M) by
        dsimp [b₂, c₂, den1]; ring, hSsq]; ring
  have hxi2_eq : xi2 M t = 3 * M ^ 2 * (a2P M + 7 * S) / den2 := by
    rw [xi2_def, div_eq_div_iff (mul_pos hq (by linarith [(hankelRootT4_mem_Ioo hM).1])).ne'
      hden2_pos.ne']; apply mul_right_cancel₀ hc2_pos.ne'
    rw [show (21 * M ^ 2 * t + 6 * (16 * M ^ 2 - 6 * M + 1)) * den2 * c₂ =
          (21 * M ^ 2 * (c₂ * t) + 6 * (16 * M ^ 2 - 6 * M + 1) * c₂) * den2 by ring,
      hct, show (21 * M ^ 2 * (-b₂ + S) + 6 * (16 * M ^ 2 - 6 * M + 1) * c₂) * den2 =
          3 * M ^ 2 * (a2P M + 7 * S) * (39 * M ^ 2 - 12 * M + 2) * (2 * c₂ + (-b₂ + S)) by
        dsimp [den2, b₂, c₂]; ring, ← hct]; ring
  have hden12 : 0 < den1 ^ 2 * den2 := mul_pos (sq_pos_of_pos hden1_pos) hden2_pos
  have hlhs : (xi1 M t * Real.sqrt (xi2 M t)) ^ 2 =
      ((4 * (a1P M - b1P M * S)) ^ 2 * (3 * M ^ 2 * (a2P M + 7 * S))) / (den1 ^ 2 * den2) := by
    rw [mul_pow, Real.sq_sqrt (xi2_pos_of_nonneg M (hankelRootT4_mem_Ioo hM).1.le).le,
      hxi1_eq, hxi2_eq, div_pow, div_mul_div_comm]
  by_cases hsplit : M ≤ 17 / 40
  · refine le_trans (le_of_pow_le_pow_left₀ (Nat.succ_ne_zero 1) (by norm_num) ?_)
      (le_max_left _ _)
    rw [hlhs, div_le_iff₀ hden12, show (4 : ℝ) ^ 2 = 16 by norm_num]
    exact case4_VI_low_bound ⟨hM.1, hsplit⟩ hSpos hSsq
  · refine le_trans (le_of_pow_le_pow_left₀ (Nat.succ_ne_zero 1) hq.le ?_) (le_max_right _ _)
    rw [hlhs, div_le_iff₀ hden12]
    exact case4_VI_high_bound ⟨le_of_not_ge hsplit, hM.2⟩ hSpos hSsq

/-- Interior root maximum bound on `[1 / 3, 361 / 500]`:
`(M ^ 2 / 144) * ξ₁(t₄) * √ξ₂(t₄) ≤ max (M ^ 2 / 36) ((M ^ 2 / 144) * (39 * M ^ 2 - 12 * M + 2))`.
-/
theorem case4_VI_and_max {M : ℝ} (hM : M ∈ Set.Icc (1 / 3) (361 / 500)) :
    M ^ 2 / 144 * (xi1 M (hankelRootT4 M) * Real.sqrt (xi2 M (hankelRootT4 M))) ≤
      max (M ^ 2 / 36) (M ^ 2 / 144 * (39 * M ^ 2 - 12 * M + 2)) := by
  have hm2 : 0 ≤ M ^ 2 / 144 := by positivity
  rw [← show M ^ 2 / 144 * max 4 (39 * M ^ 2 - 12 * M + 2) =
      max (M ^ 2 / 36) (M ^ 2 / 144 * (39 * M ^ 2 - 12 * M + 2)) by
    rw [mul_max_of_nonneg _ _ hm2]; ring_nf]
  refine mul_le_mul_of_nonneg_left ?_ hm2
  rcases eq_or_lt_of_le hM.1 with rfl | hgt
  · have ht4_zero : hankelRootT4 (1 / 3) = 0 := by
      rw [hankelRootT4_def, show (3 * (2496 * (1 / 3 : ℝ) ^ 4 - 1236 * (1 / 3 : ℝ) ^ 3 +
          299 * (1 / 3 : ℝ) ^ 2 - 42 * (1 / 3 : ℝ) + 3) : ℝ) = (14 / 3) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]; norm_num
    rw [ht4_zero, xi1_def, xi2_def]; norm_num
  · exact case4_VI_Ioc ⟨hgt, hM.2⟩

end Papers.arxiv_2505_19160
