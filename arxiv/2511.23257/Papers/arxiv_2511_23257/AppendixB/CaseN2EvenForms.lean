module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Connes, Walter D. van Suijlekom,
   "Quadratic Forms, Real Zeros and Echoes of the Spectral Action", arXiv:2511.23257v1,
   https://arxiv.org/abs/2511.23257, DOI: https://doi.org/10.1007/s00220-025-05493-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23257.AppendixB.CaseN2EvenDisc

import Mathlib.Algebra.Order.Star.Real

/-!
# Appendix B.3: Linear and Quadratic Positivity Forms for `N = 2` Even (`arXiv:2511.23257v1`)

Formalizes the quadratic form `q4Form`, the linear forms `l1Form` and `l3Form` arising from the
four strict positivity conditions at `w = 1`, their parametric chord/midpoint factorizations along
`fEvenMinus` and `fEvenPlus`, and the impossibility lemma `positivity_impossible_mid` for the
lower region `0 < u < 3√2` and `-1 - u/√2 < v < f_-(u)` in Appendix B.3 of Alain Connes and
Walter D. van Suijlekom, *Quadratic Forms, Real Zeros and Echoes of the Spectral Action*
(`arXiv:2511.23257v1`, `Araki-final-oct25.tex`, lines 1937–1974).

## Main declarations

- **Normalized positivity forms at `w = 1`**: `q4Form`, `l1Form`, `l3Form`, `cond1TraceAlpha_eq`,
  `cond2DetAlpha_eq`, `cond3TraceSigma_eq`, `cond4MinorsSigma_eq`, `cond1TraceAlpha_w_one`,
  `cond3TraceSigma_w_one`, `cond4MinorsSigma_w_one`.
- **Discriminant completion & parametric sign lemmas**: `q4Form_mid`, `q4Form_complete_sq`,
  `l1_mid_param`, `l3_mid_param`, `l1_mid_lfm_pos`, `l3_mid_lfm_neg`, `l1_l3_mid_fp0`,
  `q4Form_l3_perp_nonpos`, `q4Form_l1_perp_nonpos`, `positivity_impossible_mid`.

## Source correspondence

Corresponds to `Araki-final-oct25.tex`, lines 1937–1974.
-/

public section

noncomputable section

open Complex Matrix
open scoped Real

namespace Papers.arxiv_2511_23257.AppendixB

open Papers.arxiv_2511_23257

private lemma sqrt2_pos' : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt2_ne0' : Real.sqrt 2 ≠ 0 := sqrt2_pos'.ne'
private lemma sqrt2_sq' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma sqrt2_pow_three' : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
  rw [pow_succ, sqrt2_sq']
private lemma sqrt2_pow_four' : Real.sqrt 2 ^ 4 = 4 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sqrt2_sq']; norm_num
private lemma sqrt2_pow_five' : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by
  rw [pow_succ, sqrt2_pow_four']

private lemma div_pos_iff_neg_right' {x y : ℝ} (hy : y < 0) : 0 < x / y ↔ x < 0 := by
  rw [div_pos_iff]; constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact absurd h hy.not_gt
    · exact h
  · intro hx; exact Or.inr ⟨hx, hy⟩

/-- Quadratic form `q_4(u, v; a, b)` appearing in `cond4MinorsSigma a b u v 1`. -/
@[expose] def q4Form (u v a b : ℝ) : ℝ :=
  2 * Real.sqrt 2 * a ^ 2 * v + a * b * (Real.sqrt 2 * (1 - 4 * v) - 3 * u) -
    2 * Real.sqrt 2 * b ^ 2

theorem q4Form_def (u v a b : ℝ) :
    q4Form u v a b =
      2 * Real.sqrt 2 * a ^ 2 * v + a * b * (Real.sqrt 2 * (1 - 4 * v) - 3 * u) -
        2 * Real.sqrt 2 * b ^ 2 := rfl

/-- Linear form `l_1(u, v; a, b)` appearing in `cond1TraceAlpha a b u v 1`. -/
@[expose] def l1Form (u v a b : ℝ) : ℝ :=
  (-6 * Real.sqrt 2 * u + 4 * v ^ 2 - 12 * v + 4) * a +
    (-3 * Real.sqrt 2 * u * v - 8 * v ^ 2 - 6 * v - 8) * b

theorem l1Form_def (u v a b : ℝ) :
    l1Form u v a b =
      (-6 * Real.sqrt 2 * u + 4 * v ^ 2 - 12 * v + 4) * a +
        (-3 * Real.sqrt 2 * u * v - 8 * v ^ 2 - 6 * v - 8) * b := rfl

/-- Linear form `l_3(u, v; a, b)` appearing in `cond3TraceSigma a b u v 1`. -/
@[expose] def l3Form (u v a b : ℝ) : ℝ :=
  (-6 * u ^ 2 + 2 * Real.sqrt 2 * u * v ^ 2 + 2 * Real.sqrt 2 * u - 6 * v ^ 2) * a +
    (-3 * u ^ 2 * v - 4 * Real.sqrt 2 * u * v ^ 2 - 4 * Real.sqrt 2 * u - 3 * v) * b

theorem l3Form_def (u v a b : ℝ) :
    l3Form u v a b =
      (-6 * u ^ 2 + 2 * Real.sqrt 2 * u * v ^ 2 + 2 * Real.sqrt 2 * u - 6 * v ^ 2) * a +
        (-3 * u ^ 2 * v - 4 * Real.sqrt 2 * u * v ^ 2 - 4 * Real.sqrt 2 * u - 3 * v) * b := rfl

theorem cond1TraceAlpha_eq (a b u v w : ℝ) :
    cond1TraceAlpha a b u v w =
      -(3 * Real.sqrt 2 * a * u + 6 * a * v - 2 * a * w + 4 * b * w) / (3 * v) -
        (-4 * a * v + 3 * Real.sqrt 2 * b * u + 8 * b * v + 6 * b * w) / (6 * w) := rfl

theorem cond2DetAlpha_eq (a b u v w : ℝ) :
    cond2DetAlpha a b u v w =
      (-2 * a ^ 2 * v * (Real.sqrt 2 * u + 2 * (v + w)) +
        a * b * (3 * u ^ 2 + Real.sqrt 2 * u * (7 * v + 2 * w) +
          8 * v ^ 2 + 6 * v * w - 2 * w ^ 2) +
        2 * b ^ 2 * w * (Real.sqrt 2 * u + 2 * (v + w))) / (3 * v * w) := rfl

theorem cond3TraceSigma_eq (a b u v w : ℝ) :
    cond3TraceSigma a b u v w =
      (2 * a * (-3 * u ^ 2 * w + Real.sqrt 2 * u * (v ^ 2 + w ^ 2) - 3 * v ^ 2 * w) -
        b * (3 * u ^ 2 * v + 4 * Real.sqrt 2 * u * (v ^ 2 + w ^ 2) + 3 * v * w ^ 2)) /
        (3 * Real.sqrt 2 * u * v * w) := rfl

theorem cond4MinorsSigma_eq (a b u v w : ℝ) :
    cond4MinorsSigma a b u v w =
      -((u ^ 2 + v ^ 2 + w ^ 2) *
        (2 * Real.sqrt 2 * a ^ 2 * v + a * b * (Real.sqrt 2 * (w - 4 * v) - 3 * u) -
          2 * Real.sqrt 2 * b ^ 2 * w)) / (3 * u * v * w) := rfl

theorem cond1TraceAlpha_w_one {a b u v : ℝ} (hv : v ≠ 0) :
    cond1TraceAlpha a b u v 1 = l1Form u v a b / (6 * v) := by
  rw [cond1TraceAlpha_eq, l1Form]; field_simp; ring

theorem cond3TraceSigma_w_one {a b u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    cond3TraceSigma a b u v 1 = l3Form u v a b / (3 * Real.sqrt 2 * u * v) := by
  rw [cond3TraceSigma_eq, l3Form]; field_simp [sqrt2_ne0']; ring

theorem cond4MinorsSigma_w_one {a b u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    cond4MinorsSigma a b u v 1 = -((u ^ 2 + v ^ 2 + 1) * q4Form u v a b) / (3 * u * v) := by
  rw [cond4MinorsSigma_eq, q4Form]; field_simp

theorem q4Form_mid (u v : ℝ) :
    q4Form u v (4 * Real.sqrt 2) (Real.sqrt 2 * (1 - 4 * v) - 3 * u) =
      2 * Real.sqrt 2 * polyP5Disc u v 1 := by
  rw [q4Form, polyP5Disc_def]; ring_nf; simp only [sqrt2_sq', sqrt2_pow_three']; ring

theorem q4Form_complete_sq (u v a b : ℝ) :
    8 * Real.sqrt 2 * q4Form u v a b =
      a ^ 2 * polyP5Disc u v 1 -
        (4 * Real.sqrt 2 * b - (Real.sqrt 2 * (1 - 4 * v) - 3 * u) * a) ^ 2 := by
  rw [q4Form, polyP5Disc_def]; ring_nf; rw [sqrt2_sq']; ring

theorem l1_mid_param (r v : ℝ) :
    l1Form (Real.sqrt 2 * r ^ 2 / 3) v (4 * Real.sqrt 2)
      (Real.sqrt 2 * (1 - 4 * v) - 3 * (Real.sqrt 2 * r ^ 2 / 3)) =
      2 * Real.sqrt 2 *
        (r ^ 4 * v + 8 * r ^ 2 * v ^ 2 + 2 * r ^ 2 * v - 4 * r ^ 2 +
          16 * v ^ 3 + 16 * v ^ 2 - 11 * v + 4) := by
  rw [l1Form]; ring_nf; simp only [sqrt2_pow_three']; ring

theorem l3_mid_param (r v : ℝ) :
    l3Form (Real.sqrt 2 * r ^ 2 / 3) v (4 * Real.sqrt 2)
      (Real.sqrt 2 * (1 - 4 * v) - 3 * (Real.sqrt 2 * r ^ 2 / 3)) =
      Real.sqrt 2 / 3 *
        (2 * r ^ 6 * v + 16 * r ^ 4 * v ^ 2 - 2 * r ^ 4 * v - 8 * r ^ 4 +
          32 * r ^ 2 * v ^ 3 + 8 * r ^ 2 * v ^ 2 + 41 * r ^ 2 * v + 8 * r ^ 2 -
          36 * v ^ 2 - 9 * v) := by
  rw [l3Form]; ring_nf; simp only [sqrt2_pow_three']; ring

private lemma cubic_bary {s t L F v A B C D : ℝ} (hst : s + t ≠ 0)
    (hv : v = (s * L + t * F) / (s + t)) :
    (s + t) ^ 3 * (A + B * v + C * v ^ 2 + D * v ^ 3) =
      A * (s + t) ^ 3 + B * (s * L + t * F) * (s + t) ^ 2 +
        C * (s * L + t * F) ^ 2 * (s + t) + D * (s * L + t * F) ^ 3 := by
  rw [hv]; field_simp

private lemma bary_coeffs {s t L F A B C D k30 k21 k12 k03 : ℝ}
    (h30 : A + B * L + C * L ^ 2 + D * L ^ 3 = k30)
    (h21 : 3 * A + B * (2 * L + F) + C * (L ^ 2 + 2 * L * F) + 3 * D * L ^ 2 * F = k21)
    (h12 : 3 * A + B * (L + 2 * F) + C * (2 * L * F + F ^ 2) + 3 * D * L * F ^ 2 = k12)
    (h03 : A + B * F + C * F ^ 2 + D * F ^ 3 = k03) :
    A * (s + t) ^ 3 + B * (s * L + t * F) * (s + t) ^ 2 +
      C * (s * L + t * F) ^ 2 * (s + t) + D * (s * L + t * F) ^ 3 =
      s ^ 3 * k30 + s ^ 2 * t * k21 + s * t ^ 2 * k12 + t ^ 3 * k03 := by
  rw [← h30, ← h21, ← h12, ← h03]; ring

theorem l1_mid_lfm_pos {r v : ℝ} (hr0 : 0 < r)
    (hv1 : -(r ^ 2 + 3) / 3 < v) (hv2 : v < -(r + 1) ^ 2 / 4) :
    (r < 3 → 0 < l1Form (Real.sqrt 2 * r ^ 2 / 3) v (4 * Real.sqrt 2)
      (Real.sqrt 2 * (1 - 4 * v) - 3 * (Real.sqrt 2 * r ^ 2 / 3))) ∧
    (3 < r → l1Form (Real.sqrt 2 * r ^ 2 / 3) v (4 * Real.sqrt 2)
      (Real.sqrt 2 * (1 - 4 * v) - 3 * (Real.sqrt 2 * r ^ 2 / 3)) < 0) := by
  let line_r : ℝ := -(r ^ 2 + 3) / 3
  let fm : ℝ := -(r + 1) ^ 2 / 4
  let s : ℝ := fm - v
  let t : ℝ := v - line_r
  have hs : 0 < s := sub_pos.mpr hv2
  have ht : 0 < t := sub_pos.mpr hv1
  have hst : 0 < s + t := add_pos hs ht
  have hv_eq : v = (s * line_r + t * fm) / (s + t) := by
    rw [eq_div_iff hst.ne']; dsimp [s, t]; ring
  have hpoly :
      (s + t) ^ 3 *
        (r ^ 4 * v + 8 * r ^ 2 * v ^ 2 + 2 * r ^ 2 * v - 4 * r ^ 2 +
          16 * v ^ 3 + 16 * v ^ 2 - 11 * v + 4) =
        (-(r - 3)) *
          (s ^ 3 * ((r + 3) * (r ^ 4 + 6 * r ^ 2 + 45) / 27) +
            s ^ 2 * t * ((r ^ 5 + 21 * r ^ 4 + 2 * r ^ 3 + 138 * r ^ 2 + 165 * r + 585) / 36) +
            s * t ^ 2 * ((2 * r ^ 4 + 7 * r ^ 3 + 13 * r ^ 2 + 61 * r + 69) / 6) +
            t ^ 3 * ((r + 1) * (r ^ 2 + 2 * r + 5) / 2)) := by
    have hsplit : r ^ 4 * v + 8 * r ^ 2 * v ^ 2 + 2 * r ^ 2 * v - 4 * r ^ 2 +
        16 * v ^ 3 + 16 * v ^ 2 - 11 * v + 4 =
        (-4 * r ^ 2 + 4) + (r ^ 4 + 2 * r ^ 2 - 11) * v + (8 * r ^ 2 + 16) * v ^ 2 + 16 * v ^ 3 :=
      by ring
    rw [hsplit, cubic_bary hst.ne' hv_eq]
    rw [bary_coeffs (L := line_r) (F := fm)
      (k30 := (-(r - 3)) * ((r + 3) * (r ^ 4 + 6 * r ^ 2 + 45) / 27))
      (k21 := (-(r - 3)) * ((r ^ 5 + 21 * r ^ 4 + 2 * r ^ 3 + 138 * r ^ 2 + 165 * r + 585) / 36))
      (k12 := (-(r - 3)) * ((2 * r ^ 4 + 7 * r ^ 3 + 13 * r ^ 2 + 61 * r + 69) / 6))
      (k03 := (-(r - 3)) * ((r + 1) * (r ^ 2 + 2 * r + 5) / 2))]
    · ring
    · dsimp [line_r]; ring
    · dsimp [line_r, fm]; ring
    · dsimp [line_r, fm]; ring
    · dsimp [fm]; ring
  have hfac_pos :
      0 < s ^ 3 * ((r + 3) * (r ^ 4 + 6 * r ^ 2 + 45) / 27) +
        s ^ 2 * t * ((r ^ 5 + 21 * r ^ 4 + 2 * r ^ 3 + 138 * r ^ 2 + 165 * r + 585) / 36) +
        s * t ^ 2 * ((2 * r ^ 4 + 7 * r ^ 3 + 13 * r ^ 2 + 61 * r + 69) / 6) +
        t ^ 3 * ((r + 1) * (r ^ 2 + 2 * r + 5) / 2) := by
    positivity
  rw [l1_mid_param]
  constructor
  · intro hlt
    have hprod : 0 < (s + t) ^ 3 *
        (r ^ 4 * v + 8 * r ^ 2 * v ^ 2 + 2 * r ^ 2 * v - 4 * r ^ 2 +
          16 * v ^ 3 + 16 * v ^ 2 - 11 * v + 4) := by
      rw [hpoly]; exact mul_pos (show 0 < -(r - 3) by linarith) hfac_pos
    have hinner := pos_of_mul_pos_right hprod (pow_pos hst 3).le
    exact mul_pos (mul_pos two_pos sqrt2_pos') hinner
  · intro hgt
    have hprod : (s + t) ^ 3 *
        (r ^ 4 * v + 8 * r ^ 2 * v ^ 2 + 2 * r ^ 2 * v - 4 * r ^ 2 +
          16 * v ^ 3 + 16 * v ^ 2 - 11 * v + 4) < 0 := by
      rw [hpoly]; exact mul_neg_of_neg_of_pos (show -(r - 3) < 0 by linarith) hfac_pos
    have hinner := neg_of_mul_neg_right hprod (pow_pos hst 3).le
    exact mul_neg_of_pos_of_neg (mul_pos two_pos sqrt2_pos') hinner

theorem l3_mid_lfm_neg {r v : ℝ} (hr0 : 0 < r) (hv1 : -(r ^ 2 + 3) / 3 < v)
    (hv2 : v < -(r + 1) ^ 2 / 4) :
    l3Form (Real.sqrt 2 * r ^ 2 / 3) v (4 * Real.sqrt 2)
      (Real.sqrt 2 * (1 - 4 * v) - 3 * (Real.sqrt 2 * r ^ 2 / 3)) < 0 := by
  let line_r : ℝ := -(r ^ 2 + 3) / 3
  let fm : ℝ := -(r + 1) ^ 2 / 4
  let s : ℝ := fm - v
  let t : ℝ := v - line_r
  have hs : 0 < s := sub_pos.mpr hv2
  have ht : 0 < t := sub_pos.mpr hv1
  have hst : 0 < s + t := add_pos hs ht
  have hv_eq : v = (s * line_r + t * fm) / (s + t) := by
    rw [eq_div_iff hst.ne']; dsimp [s, t]; ring
  let c30 := (2 * r ^ 8 + 12 * r ^ 6 + 927 * r ^ 4 + 2106 * r ^ 2 + 729) / 27
  let c21 := (2 * r ^ 8 + r ^ 5 * (36 * r ^ 2 - 80 * r + 444) +
    2607 * r ^ 4 + 2610 * r ^ 3 + 4320 * r ^ 2 + 1134 * r + 1215) / 36
  let c12 := (8 * r ^ 7 + 10 * r ^ 6 + 64 * r ^ 5 + 1009 * r ^ 4 +
    912 * r ^ 3 + 828 * r ^ 2 + 432 * r + 81) / 12
  let c03 := r * (r + 1) * (2 * r ^ 4 + 4 * r ^ 3 + 43 * r ^ 2 + 18 * r + 9) / 2
  have hpoly :
      (s + t) ^ 3 *
        (2 * r ^ 6 * v + 16 * r ^ 4 * v ^ 2 - 2 * r ^ 4 * v - 8 * r ^ 4 +
          32 * r ^ 2 * v ^ 3 + 8 * r ^ 2 * v ^ 2 + 41 * r ^ 2 * v + 8 * r ^ 2 -
          36 * v ^ 2 - 9 * v) =
        -(s ^ 3 * c30 + s ^ 2 * t * c21 + s * t ^ 2 * c12 + t ^ 3 * c03) := by
    have hsplit : 2 * r ^ 6 * v + 16 * r ^ 4 * v ^ 2 - 2 * r ^ 4 * v - 8 * r ^ 4 +
        32 * r ^ 2 * v ^ 3 + 8 * r ^ 2 * v ^ 2 + 41 * r ^ 2 * v + 8 * r ^ 2 -
        36 * v ^ 2 - 9 * v =
        (-8 * r ^ 4 + 8 * r ^ 2) + (2 * r ^ 6 - 2 * r ^ 4 + 41 * r ^ 2 - 9) * v +
          (16 * r ^ 4 + 8 * r ^ 2 - 36) * v ^ 2 + (32 * r ^ 2) * v ^ 3 := by ring
    rw [hsplit, cubic_bary hst.ne' hv_eq]
    rw [bary_coeffs (L := line_r) (F := fm)
      (k30 := -c30) (k21 := -c21) (k12 := -c12) (k03 := -c03)]
    · ring
    · dsimp [line_r, c30]; ring
    · dsimp [line_r, fm, c21]; ring
    · dsimp [line_r, fm, c12]; ring
    · dsimp [fm, c03]; ring
  have hq : 0 < 36 * r ^ 2 - 80 * r + 444 := by
    have : 36 * r ^ 2 - 80 * r + 444 = (6 * r - 7) ^ 2 + 4 * r + 395 := by ring
    linarith [sq_nonneg (6 * r - 7)]
  have hc30 : 0 < c30 := by dsimp [c30]; positivity
  have hc21 : 0 < c21 := by dsimp [c21]; positivity
  have hc12 : 0 < c12 := by dsimp [c12]; positivity
  have hc03 : 0 < c03 := by dsimp [c03]; positivity
  have hsum : 0 < s ^ 3 * c30 + s ^ 2 * t * c21 + s * t ^ 2 * c12 + t ^ 3 * c03 := by positivity
  have hprod :
      (s + t) ^ 3 *
        (2 * r ^ 6 * v + 16 * r ^ 4 * v ^ 2 - 2 * r ^ 4 * v - 8 * r ^ 4 +
          32 * r ^ 2 * v ^ 3 + 8 * r ^ 2 * v ^ 2 + 41 * r ^ 2 * v + 8 * r ^ 2 -
          36 * v ^ 2 - 9 * v) < 0 := by
    rw [hpoly]; linarith
  rw [l3_mid_param]
  exact mul_neg_of_pos_of_neg (div_pos sqrt2_pos' (by norm_num))
    (neg_of_mul_neg_right hprod (pow_pos hst 3).le)

theorem l1_l3_mid_fp0 {r v : ℝ} (hr0 : 0 < r)
    (hv1 : -(r - 1) ^ 2 / 4 < v) (hv2 : v < 0) :
    (1 < r →
      l1Form (Real.sqrt 2 * r ^ 2 / 3) v (4 * Real.sqrt 2)
        (Real.sqrt 2 * (1 - 4 * v) - 3 * (Real.sqrt 2 * r ^ 2 / 3)) < 0 ∧
      l3Form (Real.sqrt 2 * r ^ 2 / 3) v (4 * Real.sqrt 2)
        (Real.sqrt 2 * (1 - 4 * v) - 3 * (Real.sqrt 2 * r ^ 2 / 3)) < 0) ∧
    (r < 1 →
      0 < l1Form (Real.sqrt 2 * r ^ 2 / 3) v (4 * Real.sqrt 2)
        (Real.sqrt 2 * (1 - 4 * v) - 3 * (Real.sqrt 2 * r ^ 2 / 3)) ∧
      0 < l3Form (Real.sqrt 2 * r ^ 2 / 3) v (4 * Real.sqrt 2)
        (Real.sqrt 2 * (1 - 4 * v) - 3 * (Real.sqrt 2 * r ^ 2 / 3))) := by
  let fp : ℝ := -(r - 1) ^ 2 / 4
  let s : ℝ := -v
  let t : ℝ := v - fp
  have hs : 0 < s := neg_pos.mpr hv2
  have ht : 0 < t := sub_pos.mpr hv1
  have hst : 0 < s + t := add_pos hs ht
  have hv_eq : v = (s * fp + t * 0) / (s + t) := by
    rw [eq_div_iff hst.ne']; dsimp [s, t]; ring
  let p1 := s ^ 3 * ((r + 3) * ((r - 1) ^ 2 + 4) / 2) +
    s ^ 2 * t * ((r ^ 2 * (4 * r ^ 2 + (2 * r - 3) ^ 2 + 11) + 28 * r + 148) / 8) +
    s * t ^ 2 * ((r ^ 3 * ((2 * r - 1) ^ 2 + 3) + 4 * r * (r - 1) ^ 2 + 144 * r + 236) / 16) +
    t ^ 3 * (4 * (r + 1))
  let q1 := r * (2 * r ^ 2 * (r - 1) ^ 2 + 32 * r ^ 2 + (3 * r - 3) ^ 2) / 2
  let q2 := (r ^ 4 * (8 * (r - 9 / 8) ^ 2 + 31 / 8) +
    177 * r ^ 3 + r * (2 * r - 3) ^ 2 + r ^ 2 + 9) / 4
  let q3 := (2 * r ^ 4 * (r - 1) ^ 2 * (r + 1) +
    137 * r ^ 3 + 51 * r ^ 2 + 3 * r + (2 * r - 3) ^ 2) / 4
  let q4 := 8 * r ^ 2 * (r + 1)
  let p3 := s ^ 3 * q1 + s ^ 2 * t * q2 + s * t ^ 2 * q3 + t ^ 3 * q4
  have hp1_id :
      (s + t) ^ 3 *
        (r ^ 4 * v + 8 * r ^ 2 * v ^ 2 + 2 * r ^ 2 * v - 4 * r ^ 2 +
          16 * v ^ 3 + 16 * v ^ 2 - 11 * v + 4) =
        (1 - r) * p1 := by
    have hsplit : r ^ 4 * v + 8 * r ^ 2 * v ^ 2 + 2 * r ^ 2 * v - 4 * r ^ 2 +
        16 * v ^ 3 + 16 * v ^ 2 - 11 * v + 4 =
        (-4 * r ^ 2 + 4) + (r ^ 4 + 2 * r ^ 2 - 11) * v + (8 * r ^ 2 + 16) * v ^ 2 + 16 * v ^ 3 :=
      by ring
    rw [hsplit, cubic_bary hst.ne' hv_eq]
    rw [bary_coeffs (L := fp) (F := 0)
      (k30 := (1 - r) * ((r + 3) * ((r - 1) ^ 2 + 4) / 2))
      (k21 := (1 - r) * ((r ^ 2 * (4 * r ^ 2 + (2 * r - 3) ^ 2 + 11) + 28 * r + 148) / 8))
      (k12 := (1 - r) *
        ((r ^ 3 * ((2 * r - 1) ^ 2 + 3) + 4 * r * (r - 1) ^ 2 + 144 * r + 236) / 16))
      (k03 := (1 - r) * (4 * (r + 1)))]
    · dsimp [p1]; ring
    · dsimp [fp]; ring
    · dsimp [fp]; ring
    · dsimp [fp]; ring
    · ring
  have hp3_id :
      (s + t) ^ 3 *
        (2 * r ^ 6 * v + 16 * r ^ 4 * v ^ 2 - 2 * r ^ 4 * v - 8 * r ^ 4 +
          32 * r ^ 2 * v ^ 3 + 8 * r ^ 2 * v ^ 2 + 41 * r ^ 2 * v + 8 * r ^ 2 -
          36 * v ^ 2 - 9 * v) =
        (1 - r) * p3 := by
    have hsplit : 2 * r ^ 6 * v + 16 * r ^ 4 * v ^ 2 - 2 * r ^ 4 * v - 8 * r ^ 4 +
        32 * r ^ 2 * v ^ 3 + 8 * r ^ 2 * v ^ 2 + 41 * r ^ 2 * v + 8 * r ^ 2 -
        36 * v ^ 2 - 9 * v =
        (-8 * r ^ 4 + 8 * r ^ 2) + (2 * r ^ 6 - 2 * r ^ 4 + 41 * r ^ 2 - 9) * v +
          (16 * r ^ 4 + 8 * r ^ 2 - 36) * v ^ 2 + (32 * r ^ 2) * v ^ 3 := by ring
    rw [hsplit, cubic_bary hst.ne' hv_eq]
    rw [bary_coeffs (L := fp) (F := 0)
      (k30 := (1 - r) * q1) (k21 := (1 - r) * q2) (k12 := (1 - r) * q3) (k03 := (1 - r) * q4)]
    · dsimp [p3]; ring
    · dsimp [fp, q1]; ring
    · dsimp [fp, q2]; ring
    · dsimp [fp, q3]; ring
    · dsimp [q4]; ring
  have hp1_pos : 0 < p1 := by dsimp [p1]; positivity
  have hq1 : 0 < q1 := by dsimp [q1]; positivity
  have hq2 : 0 < q2 := by dsimp [q2]; positivity
  have hq3 : 0 < q3 := by dsimp [q3]; positivity
  have hq4 : 0 < q4 := by dsimp [q4]; positivity
  have hp3_pos : 0 < p3 := by dsimp [p3]; positivity
  rw [l1_mid_param, l3_mid_param]
  constructor
  · intro hgt
    have h1m : 1 - r < 0 := sub_neg.mpr hgt
    have h1 : r ^ 4 * v + 8 * r ^ 2 * v ^ 2 + 2 * r ^ 2 * v - 4 * r ^ 2 +
        16 * v ^ 3 + 16 * v ^ 2 - 11 * v + 4 < 0 :=
      neg_of_mul_neg_right (by rw [hp1_id]; exact mul_neg_of_neg_of_pos h1m hp1_pos)
        (pow_pos hst 3).le
    have h3 : 2 * r ^ 6 * v + 16 * r ^ 4 * v ^ 2 - 2 * r ^ 4 * v - 8 * r ^ 4 +
        32 * r ^ 2 * v ^ 3 + 8 * r ^ 2 * v ^ 2 + 41 * r ^ 2 * v + 8 * r ^ 2 -
        36 * v ^ 2 - 9 * v < 0 :=
      neg_of_mul_neg_right (by rw [hp3_id]; exact mul_neg_of_neg_of_pos h1m hp3_pos)
        (pow_pos hst 3).le
    exact ⟨mul_neg_of_pos_of_neg (mul_pos two_pos sqrt2_pos') h1,
      mul_neg_of_pos_of_neg (div_pos sqrt2_pos' (by norm_num)) h3⟩
  · intro hlt
    have h1p : 0 < 1 - r := sub_pos.mpr hlt
    have h1 : 0 < r ^ 4 * v + 8 * r ^ 2 * v ^ 2 + 2 * r ^ 2 * v - 4 * r ^ 2 +
        16 * v ^ 3 + 16 * v ^ 2 - 11 * v + 4 :=
      pos_of_mul_pos_right (by rw [hp1_id]; exact mul_pos h1p hp1_pos) (pow_pos hst 3).le
    have h3 : 0 < 2 * r ^ 6 * v + 16 * r ^ 4 * v ^ 2 - 2 * r ^ 4 * v - 8 * r ^ 4 +
        32 * r ^ 2 * v ^ 3 + 8 * r ^ 2 * v ^ 2 + 41 * r ^ 2 * v + 8 * r ^ 2 -
        36 * v ^ 2 - 9 * v :=
      pos_of_mul_pos_right (by rw [hp3_id]; exact mul_pos h1p hp3_pos) (pow_pos hst 3).le
    exact ⟨mul_pos (mul_pos two_pos sqrt2_pos') h1,
      mul_pos (div_pos sqrt2_pos' (by norm_num)) h3⟩

theorem q4Form_l3_perp_nonpos {u v : ℝ} (hu : 0 < u) (hv : v < 0)
    (hdisc : 0 ≤ polyP5Disc u v 1) :
    let l3a := -6 * u ^ 2 + 2 * Real.sqrt 2 * u * v ^ 2 + 2 * Real.sqrt 2 * u - 6 * v ^ 2
    let l3b := -3 * u ^ 2 * v - 4 * Real.sqrt 2 * u * v ^ 2 - 4 * Real.sqrt 2 * u - 3 * v
    q4Form u v l3b (-l3a) ≤ 0 := by
  intro l3a l3b
  have hid :
      q4Form u v l3b (-l3a) =
        6 * u * v * ((u ^ 2 + v ^ 2 + 1) * polyP5Disc u v 1 +
          (Real.sqrt 2 * u * (v - 4) + 3 * v) ^ 2) := by
    simp only [q4Form, polyP5Disc_def, l3a, l3b]; ring_nf; rw [sqrt2_sq']; ring
  rw [hid]
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith)
    (add_nonneg (mul_nonneg (by positivity) hdisc) (sq_nonneg _))

theorem q4Form_l1_perp_nonpos {u v : ℝ} (hv : v < 0)
    (hline : -1 - u / Real.sqrt 2 < v) :
    let l1a := -6 * Real.sqrt 2 * u + 4 * v ^ 2 - 12 * v + 4
    let l1b := -3 * Real.sqrt 2 * u * v - 8 * v ^ 2 - 6 * v - 8
    q4Form u v l1b (-l1a) ≤ 0 := by
  intro l1a l1b
  have hid :
      5 * Real.sqrt 2 * q4Form u v l1b (-l1a) =
        12 * v * (v + 1 + u / Real.sqrt 2) *
          ((20 * v + 6 * Real.sqrt 2 * u) ^ 2 + 2 * (3 * u - 5 * Real.sqrt 2) ^ 2) := by
    have hs0 := sqrt2_ne0'; have hs2 := sqrt2_sq'
    simp only [q4Form, l1a, l1b]; field_simp; ring_nf
    simp [hs2, sqrt2_pow_three', sqrt2_pow_four', sqrt2_pow_five']; ring
  have hline' : 0 < v + 1 + u / Real.sqrt 2 := by linarith
  have hrhs :
      12 * v * (v + 1 + u / Real.sqrt 2) *
        ((20 * v + 6 * Real.sqrt 2 * u) ^ 2 + 2 * (3 * u - 5 * Real.sqrt 2) ^ 2) ≤ 0 := by
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hline'.le
  exact nonpos_of_mul_nonpos_right (hid ▸ hrhs) (by positivity)

/-- Impossibility of joint positivity `cond1, cond3, cond4 > 0` in the sub-region
`0 < u < 3√2` and `-1 - u/√2 < v < f_-(u)`. -/
theorem positivity_impossible_mid {u v : ℝ} (hu0 : 0 < u) (hu3 : u < 3 * Real.sqrt 2)
    (hv_line : -1 - u / Real.sqrt 2 < v) (hv_fm : v < fEvenMinus u) :
    ¬ ∃ a b : ℝ, 0 < cond1TraceAlpha a b u v 1 ∧ 0 < cond3TraceSigma a b u v 1 ∧
      0 < cond4MinorsSigma a b u v 1 := by
  rintro ⟨a, b, h1, h3, h4⟩
  have hv0 : v < 0 := by
    have hlt : fEvenMinus u < 0 := by
      rw [fEvenMinus_def]
      have hnonneg : 0 ≤ Real.sqrt (3 * Real.sqrt 2 * u) := Real.sqrt_nonneg _
      have hm : 0 < Real.sqrt 2 * u := mul_pos sqrt2_pos' hu0
      have hdiv : 0 ≤ Real.sqrt (3 * Real.sqrt 2 * u) / (2 * Real.sqrt 2) :=
        div_nonneg hnonneg (by positivity [sqrt2_pos'])
      linarith
    linarith
  have hL1 : l1Form u v a b < 0 := by
    rw [cond1TraceAlpha_w_one hv0.ne, div_pos_iff_neg_right' (by linarith)] at h1; exact h1
  have hL3 : l3Form u v a b < 0 := by
    rw [cond3TraceSigma_w_one hu0.ne' hv0.ne,
      div_pos_iff_neg_right' (mul_neg_of_pos_of_neg (by positivity [sqrt2_pos']) hv0)] at h3
    exact h3
  have hq4 : 0 < q4Form u v a b := by
    rw [cond4MinorsSigma_w_one hu0.ne' hv0.ne,
      div_pos_iff_neg_right' (by nlinarith)] at h4
    have hnum : 0 < (u ^ 2 + v ^ 2 + 1) * q4Form u v a b := by linarith
    exact pos_of_mul_pos_right hnum (by positivity)
  have ha_ne : a ≠ 0 := fun ha0 ↦ by
    rw [ha0, q4Form] at hq4
    nlinarith [sqrt2_pos', sq_nonneg b]
  let r : ℝ := Real.sqrt (3 * u / Real.sqrt 2)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (div_pos (by linarith) sqrt2_pos')
  have hu_eq : u = Real.sqrt 2 * r ^ 2 / 3 := by
    rw [Real.sq_sqrt (div_pos (by linarith) sqrt2_pos').le]; field_simp [sqrt2_ne0']
  have hr3 : r < 3 := by
    have hr2 : r ^ 2 < 3 ^ 2 := by
      rw [Real.sq_sqrt (div_pos (by linarith) sqrt2_pos').le, div_lt_iff₀ sqrt2_pos']
      nlinarith [sqrt2_sq']
    nlinarith
  have hv_l : -(r ^ 2 + 3) / 3 < v := by
    have : -(r ^ 2 + 3) / 3 = -1 - u / Real.sqrt 2 := by
      rw [hu_eq]; field_simp [sqrt2_ne0']; ring
    linarith
  have hv_f : v < -(r + 1) ^ 2 / 4 := by
    rwa [hu_eq, fEvenMinus_param hr0.le] at hv_fm
  have hdisc : 0 < polyP5Disc u v 1 := by
    rw [hu_eq, polyP5Disc_w_one_param]
    have h41 : 4 * v + (r + 1) ^ 2 < 0 := by linarith
    have h42 : 4 * v + (r - 1) ^ 2 < 0 := by nlinarith
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg two_pos h41) h42
  let aMid : ℝ := 4 * Real.sqrt 2
  let bMid : ℝ := Real.sqrt 2 * (1 - 4 * v) - 3 * u
  let tMid : ℝ := bMid / aMid
  let t : ℝ := b / a
  let q : ℝ → ℝ := fun x ↦ q4Form u v 1 x
  have hq_chord (θ x y : ℝ) :
      q (θ * x + (1 - θ) * y) =
        θ * q x + (1 - θ) * q y + 2 * Real.sqrt 2 * θ * (1 - θ) * (x - y) ^ 2 := by
    simp only [q, q4Form]; ring
  have hqt : 0 < q t := by
    have hid : a ^ 2 * q t = q4Form u v a b := by
      simp only [q, q4Form, t]; field_simp [ha_ne]
    exact pos_of_mul_pos_right (hid ▸ hq4) (sq_nonneg a)
  have hqtMid : 0 < q tMid := by
    have hid : aMid ^ 2 * q tMid = q4Form u v aMid bMid := by
      simp only [q, q4Form, tMid, aMid]; field_simp [sqrt2_ne0']
    rw [q4Form_mid] at hid
    exact pos_of_mul_pos_right (hid ▸ mul_pos (mul_pos two_pos sqrt2_pos') hdisc) (sq_nonneg aMid)
  let l1a := -6 * Real.sqrt 2 * u + 4 * v ^ 2 - 12 * v + 4
  let l1b := -3 * Real.sqrt 2 * u * v - 8 * v ^ 2 - 6 * v - 8
  let l3a := -6 * u ^ 2 + 2 * Real.sqrt 2 * u * v ^ 2 + 2 * Real.sqrt 2 * u - 6 * v ^ 2
  let l3b := -3 * u ^ 2 * v - 4 * Real.sqrt 2 * u * v ^ 2 - 4 * Real.sqrt 2 * u - 3 * v
  let l1 : ℝ → ℝ := fun x ↦ l1a + l1b * x
  let l3 : ℝ → ℝ := fun x ↦ l3a + l3b * x
  have hl1_mid : 0 < l1 tMid := by
    have hmid := (l1_mid_lfm_pos hr0 hv_l hv_f).1 hr3
    have hid : aMid * l1 tMid = l1Form (Real.sqrt 2 * r ^ 2 / 3) v (4 * Real.sqrt 2)
        (Real.sqrt 2 * (1 - 4 * v) - 3 * (Real.sqrt 2 * r ^ 2 / 3)) := by
      rw [← hu_eq]; simp only [l1, tMid, aMid, bMid, l1Form, l1a, l1b]; field_simp [sqrt2_ne0']
    exact pos_of_mul_pos_right (hid ▸ hmid) (by positivity [sqrt2_pos'])
  have hl3_mid : l3 tMid < 0 := by
    have hmid := l3_mid_lfm_neg hr0 hv_l hv_f
    have hid : aMid * l3 tMid = l3Form (Real.sqrt 2 * r ^ 2 / 3) v (4 * Real.sqrt 2)
        (Real.sqrt 2 * (1 - 4 * v) - 3 * (Real.sqrt 2 * r ^ 2 / 3)) := by
      rw [← hu_eq]; simp only [l3, tMid, aMid, bMid, l3Form, l3a, l3b]; field_simp [sqrt2_ne0']
    exact neg_of_mul_neg_right (hid ▸ hmid) (by positivity [sqrt2_pos'])
  rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
  · have hl3_t : 0 < l3 t := by
      have hid : a * l3 t = l3Form u v a b := by
        simp only [l3, t, l3Form, l3a, l3b]; field_simp [ha_ne]
      exact pos_of_mul_neg_right (hid ▸ hL3) ha_neg.le
    have hden : 0 < l3 t - l3 tMid := by linarith
    let θ : ℝ := (-l3 tMid) / (l3 t - l3 tMid)
    have hθ0 : 0 < θ := div_pos (neg_pos.mpr hl3_mid) hden
    have h1θ : 0 < 1 - θ := by
      rw [show 1 - θ = l3 t / (l3 t - l3 tMid) by dsimp [θ]; field_simp [hden.ne']; ring]
      exact div_pos hl3_t hden
    have hl3b_ne : l3b ≠ 0 := fun hb0 ↦ by
      have : l3 t = l3 tMid := by simp [l3, hb0]
      linarith
    have hroot : θ * t + (1 - θ) * tMid = -l3a / l3b := by
      have hl : l3a + l3b * (θ * t + (1 - θ) * tMid) = 0 := by
        dsimp [l3, θ] at *; field_simp [hden.ne']; ring
      rw [eq_div_iff hl3b_ne]; linear_combination hl
    have hq_root : 0 < q (-l3a / l3b) := by
      rw [← hroot, hq_chord]
      have h1 : 0 < θ * q t := mul_pos hθ0 hqt
      have h2 : 0 < (1 - θ) * q tMid := mul_pos h1θ hqtMid
      have h3 : 0 ≤ 2 * Real.sqrt 2 * θ * (1 - θ) * (t - tMid) ^ 2 := by
        positivity [sqrt2_pos']
      linarith
    have hq_scaled : 0 < q4Form u v l3b (-l3a) := by
      have hid : l3b ^ 2 * q (-l3a / l3b) = q4Form u v l3b (-l3a) := by
        simp only [q, q4Form]; field_simp [hl3b_ne]
      rw [← hid]; exact mul_pos (sq_pos_of_ne_zero hl3b_ne) hq_root
    exact absurd hq_scaled (not_lt.mpr (q4Form_l3_perp_nonpos hu0 hv0 hdisc.le))
  · have hl1_t : l1 t < 0 := by
      have hid : a * l1 t = l1Form u v a b := by
        simp only [l1, t, l1Form, l1a, l1b]; field_simp [ha_ne]
      exact neg_of_mul_neg_right (hid ▸ hL1) ha_pos.le
    have hden : 0 < l1 tMid - l1 t := by linarith
    let θ : ℝ := l1 tMid / (l1 tMid - l1 t)
    have hθ0 : 0 < θ := div_pos hl1_mid hden
    have h1θ : 0 < 1 - θ := by
      rw [show 1 - θ = (-l1 t) / (l1 tMid - l1 t) by dsimp [θ]; field_simp [hden.ne']; ring]
      exact div_pos (neg_pos.mpr hl1_t) hden
    have hl1b_ne : l1b ≠ 0 := fun hb0 ↦ by
      have : l1 t = l1 tMid := by simp [l1, hb0]
      linarith
    have hroot : θ * t + (1 - θ) * tMid = -l1a / l1b := by
      have hl : l1a + l1b * (θ * t + (1 - θ) * tMid) = 0 := by
        dsimp [l1, θ] at *; field_simp [hden.ne']; ring
      rw [eq_div_iff hl1b_ne]; linear_combination hl
    have hq_root : 0 < q (-l1a / l1b) := by
      rw [← hroot, hq_chord]
      have h1 : 0 < θ * q t := mul_pos hθ0 hqt
      have h2 : 0 < (1 - θ) * q tMid := mul_pos h1θ hqtMid
      have h3 : 0 ≤ 2 * Real.sqrt 2 * θ * (1 - θ) * (t - tMid) ^ 2 := by
        positivity [sqrt2_pos']
      linarith
    have hq_scaled : 0 < q4Form u v l1b (-l1a) := by
      have hid : l1b ^ 2 * q (-l1a / l1b) = q4Form u v l1b (-l1a) := by
        simp only [q, q4Form]; field_simp [hl1b_ne]
      rw [← hid]; exact mul_pos (sq_pos_of_ne_zero hl1b_ne) hq_root
    exact absurd hq_scaled (not_lt.mpr (q4Form_l1_perp_nonpos hv0 hv_line))

end Papers.arxiv_2511_23257.AppendixB
end
