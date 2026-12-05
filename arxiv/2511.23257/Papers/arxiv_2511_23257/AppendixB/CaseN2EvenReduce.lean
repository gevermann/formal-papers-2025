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

public import Papers.arxiv_2511_23257.AppendixB.CaseN2EvenForms

import Mathlib.Algebra.Order.Star.Real

/-!
# Appendix B.3: Positivity Reduction for `N = 2` Even (`arXiv:2511.23257v1`)

Formalizes the exact reduction `positivityReductionEven_iff` of the four strict positivity
conditions (`cond1..4 > 0` at `w = 1`) and `positivityReductionEven_implies_real_roots` in
Appendix B.3 of Alain Connes and Walter D. van Suijlekom, *Quadratic Forms, Real Zeros and Echoes
of the Spectral Action* (`arXiv:2511.23257v1`,
`Araki-final-oct25.tex`, lines 1937–1974).

The main `N = 2` even real-zeros theorems and sharpness counterexamples live in
`AppendixB/CaseN2EvenRealZeros.lean`.

## Main declarations

- **Exact reduction of the 4 strict positivity conditions**: `PositivityReductionEven`,
  `positivityReductionEven_def`, `positivityReductionEven_iff`,
  `positivityReductionEven_implies_real_roots`.

## Source correspondence

Corresponds to `Araki-final-oct25.tex`, lines 1937–1974, together
with Figures `realzeros.pdf`, `above.pdf`, and `above2.pdf`.

## Formalization notes

See `Papers/arxiv_2511_23257/Errata.lean` (`erratum7a_complex_root`) for the missing discriminant
condition `0 ≤ polyP5Disc u v w` in Eqs. (31)–(32).
-/

public section

noncomputable section

open Complex Matrix
open scoped Real

namespace Papers.arxiv_2511_23257.AppendixB

open Papers.arxiv_2511_23257

private lemma sqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt2_ne0 : Real.sqrt 2 ≠ 0 := sqrt2_pos.ne'
private lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma div_pos_iff_neg_right {x y : ℝ} (hy : y < 0) : 0 < x / y ↔ x < 0 := by
  rw [div_pos_iff]; constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact absurd h hy.not_gt
    · exact h
  · intro hx; exact Or.inr ⟨hx, hy⟩

/-! ### 3. Reduction of the four strict positivity conditions (`w = 1`, lines 1937–1974) -/

/-- Exact case disjunction on `(u, v)` (`w = 1`) describing the existence of `(a, b)`
satisfying all four strict positivity conditions `cond1..4 > 0`. -/
@[expose] def PositivityReductionEven (u v : ℝ) : Prop :=
  if u ≤ -Real.sqrt 2 then
    v < 0 ∨ (0 < v ∧ v < -1 - u / Real.sqrt 2)
  else if u < 0 then
    v < -1 - u / Real.sqrt 2
  else if 0 < u then
    if u ≤ 3 * Real.sqrt 2 then
      (u ≠ Real.sqrt 2 / 3 ∧ fEvenPlus u < v ∧ v < 0) ∨ 0 < v
    else
      (-1 - u / Real.sqrt 2 < v ∧ v < fEvenMinus u) ∨
        (fEvenPlus u < v ∧ v < 0) ∨ 0 < v
  else
    False

theorem positivityReductionEven_def (u v : ℝ) :
    PositivityReductionEven u v ↔
      (if u ≤ -Real.sqrt 2 then
        v < 0 ∨ (0 < v ∧ v < -1 - u / Real.sqrt 2)
      else if u < 0 then
        v < -1 - u / Real.sqrt 2
      else if 0 < u then
        if u ≤ 3 * Real.sqrt 2 then
          (u ≠ Real.sqrt 2 / 3 ∧ fEvenPlus u < v ∧ v < 0) ∨ 0 < v
        else
          (-1 - u / Real.sqrt 2 < v ∧ v < fEvenMinus u) ∨
            (fEvenPlus u < v ∧ v < 0) ∨ 0 < v
      else
        False) := Iff.rfl

private lemma positivity_witness_neg_neg {u v : ℝ} (hu : u < 0) (hv : v < 0)
    (hv_line : v < -1 - u / Real.sqrt 2) :
    0 < cond1TraceAlpha 0 1 u v 1 ∧ 0 < cond2DetAlpha 0 1 u v 1 ∧
      0 < cond3TraceSigma 0 1 u v 1 ∧ 0 < cond4MinorsSigma 0 1 u v 1 := by
  have h1 : 0 < cond1TraceAlpha 0 1 u v 1 := by
    rw [cond1TraceAlpha_w_one hv.ne, l1Form_def, div_pos_iff_neg_right (by linarith)]
    have hsq : (-6 * Real.sqrt 2 * u + 4 * v ^ 2 - 12 * v + 4) * 0 +
        (-3 * Real.sqrt 2 * u * v - 8 * v ^ 2 - 6 * v - 8) * 1 =
        -3 * Real.sqrt 2 * u * v - 8 * (v + 3 / 8) ^ 2 - 55 / 8 := by ring
    rw [hsq]
    nlinarith [mul_pos (neg_pos.mpr hu) (neg_pos.mpr hv), sqrt2_pos, sq_nonneg (v + 3 / 8)]
  have h3 : 0 < cond3TraceSigma 0 1 u v 1 := by
    rw [cond3TraceSigma_w_one hu.ne hv.ne, l3Form_def,
      div_pos_iff_of_pos_right
        (by nlinarith [mul_pos (neg_pos.mpr hu) (neg_pos.mpr hv), sqrt2_pos])]
    have hs : (-6 * u ^ 2 + 2 * Real.sqrt 2 * u * v ^ 2 + 2 * Real.sqrt 2 * u - 6 * v ^ 2) * 0 +
        (-3 * u ^ 2 * v - 4 * Real.sqrt 2 * u * v ^ 2 - 4 * Real.sqrt 2 * u - 3 * v) * 1 =
        3 * u ^ 2 * (-v) + 4 * Real.sqrt 2 * (-u) * (v ^ 2 + 1) + 3 * (-v) := by ring
    rw [hs]; positivity [neg_pos.mpr hu, neg_pos.mpr hv, sqrt2_pos]
  have h4 : 0 < cond4MinorsSigma 0 1 u v 1 := by
    rw [cond4MinorsSigma_w_one hu.ne hv.ne, q4Form_def,
      div_pos_iff_of_pos_right (by nlinarith)]
    have hq : -((u ^ 2 + v ^ 2 + 1) *
        (2 * Real.sqrt 2 * 0 ^ 2 * v + 0 * 1 * (Real.sqrt 2 * (1 - 4 * v) - 3 * u) -
          2 * Real.sqrt 2 * 1 ^ 2)) =
        2 * Real.sqrt 2 * (u ^ 2 + v ^ 2 + 1) := by ring
    rw [hq]; positivity [sqrt2_pos]
  have h2 : 0 < cond2DetAlpha 0 1 u v 1 := by
    have hfac : u + Real.sqrt 2 * v + Real.sqrt 2 * 1 < 0 := by
      have : v + 1 + u / Real.sqrt 2 < 0 := by linarith
      have hm := mul_neg_of_pos_of_neg sqrt2_pos this
      have heq : Real.sqrt 2 * (v + 1 + u / Real.sqrt 2) =
          u + Real.sqrt 2 * v + Real.sqrt 2 * 1 := by
        field_simp [sqrt2_ne0]; ring
      linarith
    have hid := det_alpha5_eq_mul_minorsSum3_sigma5 (a := 0) (b := 1) hu.ne hv.ne one_ne_zero
    have hrhs : 0 < u * (u + Real.sqrt 2 * v + Real.sqrt 2 * 1) * cond4MinorsSigma 0 1 u v 1 :=
      mul_pos (mul_pos_of_neg_of_neg hu hfac) h4
    exact pos_of_mul_pos_right (hid ▸ hrhs) (by positivity)
  exact ⟨h1, h2, h3, h4⟩

private lemma positivity_witness_neg_pos {u v : ℝ} (hu : u < -Real.sqrt 2) (hv0 : 0 < v)
    (hv_line : v < -1 - u / Real.sqrt 2) :
    0 < cond1TraceAlpha 1 0 u v 1 ∧ 0 < cond2DetAlpha 1 0 u v 1 ∧
      0 < cond3TraceSigma 1 0 u v 1 ∧ 0 < cond4MinorsSigma 1 0 u v 1 := by
  have hu0 : u < 0 := by linarith [sqrt2_pos]
  have hline' : Real.sqrt 2 * u + 2 * v + 2 < 0 := by
    have : v + 1 + u / Real.sqrt 2 < 0 := by linarith
    have hm := mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 2) this
    have heq : 2 * (v + 1 + u / Real.sqrt 2) = Real.sqrt 2 * u + 2 * v + 2 := by
      field_simp [sqrt2_ne0]; ring_nf; rw [sqrt2_sq]; ring
    linarith
  have h1 : 0 < cond1TraceAlpha 1 0 u v 1 := by
    rw [cond1TraceAlpha_w_one hv0.ne', l1Form_def, div_pos_iff_of_pos_right (by linarith)]
    have heq : (-6 * Real.sqrt 2 * u + 4 * v ^ 2 - 12 * v + 4) * 1 +
        (-3 * Real.sqrt 2 * u * v - 8 * v ^ 2 - 6 * v - 8) * 0 =
        -6 * (Real.sqrt 2 * u + 2 * v + 2) + 4 * v ^ 2 + 16 := by ring
    rw [heq]; linarith [sq_nonneg v]
  have h3 : 0 < cond3TraceSigma 1 0 u v 1 := by
    rw [cond3TraceSigma_w_one hu0.ne hv0.ne', l3Form_def,
      div_pos_iff_neg_right (by nlinarith [sqrt2_pos])]
    have heq : (-6 * u ^ 2 + 2 * Real.sqrt 2 * u * v ^ 2 + 2 * Real.sqrt 2 * u - 6 * v ^ 2) * 1 +
        (-3 * u ^ 2 * v - 4 * Real.sqrt 2 * u * v ^ 2 - 4 * Real.sqrt 2 * u - 3 * v) * 0 =
        -(6 * u ^ 2 + 2 * Real.sqrt 2 * (-u) * v ^ 2 + 2 * Real.sqrt 2 * (-u) + 6 * v ^ 2) := by
      ring
    rw [heq]; nlinarith [mul_pos (neg_pos.mpr hu0) sqrt2_pos, sq_nonneg u, sq_nonneg v]
  have h4 : 0 < cond4MinorsSigma 1 0 u v 1 := by
    rw [cond4MinorsSigma_w_one hu0.ne hv0.ne', q4Form_def,
      div_pos_iff_neg_right (by nlinarith)]
    have heq : -((u ^ 2 + v ^ 2 + 1) *
        (2 * Real.sqrt 2 * 1 ^ 2 * v + 1 * 0 * (Real.sqrt 2 * (1 - 4 * v) - 3 * u) -
          2 * Real.sqrt 2 * 0 ^ 2)) =
        -(2 * Real.sqrt 2 * v * (u ^ 2 + v ^ 2 + 1)) := by ring
    rw [heq]; nlinarith [mul_pos sqrt2_pos hv0, sq_nonneg u, sq_nonneg v]
  have h2 : 0 < cond2DetAlpha 1 0 u v 1 := by
    have hid := det_alpha5_eq_mul_minorsSum3_sigma5 (a := 1) (b := 0) hu0.ne hv0.ne' one_ne_zero
    have hfac : u + Real.sqrt 2 * v + Real.sqrt 2 * 1 < 0 := by
      have : v + 1 + u / Real.sqrt 2 < 0 := by linarith
      have hm := mul_neg_of_pos_of_neg sqrt2_pos this
      have heq : Real.sqrt 2 * (v + 1 + u / Real.sqrt 2) =
          u + Real.sqrt 2 * v + Real.sqrt 2 * 1 := by
        field_simp [sqrt2_ne0]; ring
      linarith
    have hrhs : 0 < u * (u + Real.sqrt 2 * v + Real.sqrt 2 * 1) * cond4MinorsSigma 1 0 u v 1 :=
      mul_pos (mul_pos_of_neg_of_neg hu0 hfac) h4
    exact pos_of_mul_pos_right (hid ▸ hrhs) (by positivity)
  exact ⟨h1, h2, h3, h4⟩

private lemma positivity_witness_pos_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 < cond1TraceAlpha 0 (-1) u v 1 ∧ 0 < cond2DetAlpha 0 (-1) u v 1 ∧
      0 < cond3TraceSigma 0 (-1) u v 1 ∧ 0 < cond4MinorsSigma 0 (-1) u v 1 := by
  have h1 : 0 < cond1TraceAlpha 0 (-1) u v 1 := by
    rw [cond1TraceAlpha_w_one hv.ne', l1Form_def, div_pos_iff_of_pos_right (by linarith)]
    have heq : (-6 * Real.sqrt 2 * u + 4 * v ^ 2 - 12 * v + 4) * 0 +
        (-3 * Real.sqrt 2 * u * v - 8 * v ^ 2 - 6 * v - 8) * (-1) =
        3 * Real.sqrt 2 * u * v + 8 * v ^ 2 + 6 * v + 8 := by ring
    rw [heq]; positivity [sqrt2_pos]
  have h3 : 0 < cond3TraceSigma 0 (-1) u v 1 := by
    rw [cond3TraceSigma_w_one hu.ne' hv.ne', l3Form_def,
      div_pos_iff_of_pos_right (by positivity [sqrt2_pos])]
    have heq : (-6 * u ^ 2 + 2 * Real.sqrt 2 * u * v ^ 2 + 2 * Real.sqrt 2 * u - 6 * v ^ 2) * 0 +
        (-3 * u ^ 2 * v - 4 * Real.sqrt 2 * u * v ^ 2 - 4 * Real.sqrt 2 * u - 3 * v) * (-1) =
        3 * u ^ 2 * v + 4 * Real.sqrt 2 * u * v ^ 2 + 4 * Real.sqrt 2 * u + 3 * v := by ring
    rw [heq]; positivity [sqrt2_pos]
  have h4 : 0 < cond4MinorsSigma 0 (-1) u v 1 := by
    rw [cond4MinorsSigma_w_one hu.ne' hv.ne', q4Form_def,
      div_pos_iff_of_pos_right (by positivity)]
    have heq : -((u ^ 2 + v ^ 2 + 1) *
        (2 * Real.sqrt 2 * 0 ^ 2 * v + 0 * (-1) * (Real.sqrt 2 * (1 - 4 * v) - 3 * u) -
          2 * Real.sqrt 2 * (-1) ^ 2)) =
        2 * Real.sqrt 2 * (u ^ 2 + v ^ 2 + 1) := by ring
    rw [heq]; positivity [sqrt2_pos]
  have h2 : 0 < cond2DetAlpha 0 (-1) u v 1 := by
    have hid := det_alpha5_eq_mul_minorsSum3_sigma5 (a := 0) (b := -1) hu.ne' hv.ne' one_ne_zero
    have hrhs : 0 < u * (u + Real.sqrt 2 * v + Real.sqrt 2 * 1) *
        cond4MinorsSigma 0 (-1) u v 1 := by
      refine mul_pos (mul_pos hu ?_) h4
      positivity [sqrt2_pos]
    exact pos_of_mul_pos_right (hid ▸ hrhs) (by positivity)
  exact ⟨h1, h2, h3, h4⟩

private lemma cond_pos_of_forms {a b u v : ℝ} (hu : 0 < u) (hv0 : v < 0)
    (hline : -1 - u / Real.sqrt 2 < v) (hL1 : l1Form u v a b < 0) (hL3 : l3Form u v a b < 0)
    (hq4 : 0 < q4Form u v a b) :
    0 < cond1TraceAlpha a b u v 1 ∧ 0 < cond2DetAlpha a b u v 1 ∧
      0 < cond3TraceSigma a b u v 1 ∧ 0 < cond4MinorsSigma a b u v 1 := by
  have h1 : 0 < cond1TraceAlpha a b u v 1 := by
    rw [cond1TraceAlpha_w_one hv0.ne, div_pos_iff_neg_right (by linarith)]; exact hL1
  have h3 : 0 < cond3TraceSigma a b u v 1 := by
    rw [cond3TraceSigma_w_one hu.ne' hv0.ne,
      div_pos_iff_neg_right (mul_neg_of_pos_of_neg (by positivity [sqrt2_pos]) hv0)]
    exact hL3
  have h4 : 0 < cond4MinorsSigma a b u v 1 := by
    rw [cond4MinorsSigma_w_one hu.ne' hv0.ne, div_pos_iff_neg_right (by nlinarith)]
    nlinarith [mul_pos (by positivity : 0 < u ^ 2 + v ^ 2 + 1) hq4]
  have hfac : 0 < u + Real.sqrt 2 * v + Real.sqrt 2 * 1 := by
    have : 0 < v + 1 + u / Real.sqrt 2 := by linarith
    have hm := mul_pos sqrt2_pos this
    have heq : Real.sqrt 2 * (v + 1 + u / Real.sqrt 2) =
        u + Real.sqrt 2 * v + Real.sqrt 2 * 1 := by
      field_simp [sqrt2_ne0]; ring
    linarith
  have hid := det_alpha5_eq_mul_minorsSum3_sigma5 (a := a) (b := b) hu.ne' hv0.ne one_ne_zero
  have h2 : 0 < cond2DetAlpha a b u v 1 :=
    pos_of_mul_pos_right (hid ▸ mul_pos (mul_pos hu hfac) h4) (by positivity)
  exact ⟨h1, h2, h3, h4⟩

private lemma positivity_witness_pos_upper {u v : ℝ} (hu : 0 < u) (hne : u ≠ Real.sqrt 2 / 3)
    (hfp : fEvenPlus u < v) (hv0 : v < 0) :
    ∃ a b : ℝ, 0 < cond1TraceAlpha a b u v 1 ∧ 0 < cond2DetAlpha a b u v 1 ∧
      0 < cond3TraceSigma a b u v 1 ∧ 0 < cond4MinorsSigma a b u v 1 := by
  let r : ℝ := Real.sqrt (3 * u / Real.sqrt 2)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (div_pos (by linarith) sqrt2_pos)
  have hu_eq : u = Real.sqrt 2 * r ^ 2 / 3 := by
    rw [Real.sq_sqrt (div_pos (by linarith) sqrt2_pos).le]; field_simp [sqrt2_ne0]
  have hr1 : r ≠ 1 := fun h1 ↦ hne (by rw [hu_eq, h1]; ring)
  have hv_f : -(r - 1) ^ 2 / 4 < v := by rwa [hu_eq, fEvenPlus_param hr0.le] at hfp
  have hdisc : 0 < polyP5Disc u v 1 := by
    rw [hu_eq, polyP5Disc_w_one_param]
    have h42 : 0 < 4 * v + (r - 1) ^ 2 := by linarith
    have h41 : 0 < 4 * v + (r + 1) ^ 2 := by nlinarith
    positivity
  let a0 : ℝ := 4 * Real.sqrt 2
  let b0 : ℝ := Real.sqrt 2 * (1 - 4 * v) - 3 * u
  have hline : -1 - u / Real.sqrt 2 < v := lt_trans (above2_comparison hu.le) hfp
  have hmid := l1_l3_mid_fp0 hr0 hv_f hv0
  rcases lt_or_gt_of_ne hr1 with hlt1 | hgt1
  · refine ⟨-a0, -b0, cond_pos_of_forms hu hv0 hline ?_ ?_ ?_⟩
    · have := (hmid.2 hlt1).1
      rw [← hu_eq] at this
      have heq : l1Form u v (-a0) (-b0) = -l1Form u v a0 b0 := by simp only [l1Form_def]; ring
      linarith
    · have := (hmid.2 hlt1).2
      rw [← hu_eq] at this
      have heq : l3Form u v (-a0) (-b0) = -l3Form u v a0 b0 := by simp only [l3Form_def]; ring
      linarith
    · have heq : q4Form u v (-a0) (-b0) = q4Form u v a0 b0 := by simp only [q4Form_def]; ring
      rw [heq, q4Form_mid]; exact mul_pos (mul_pos two_pos sqrt2_pos) hdisc
  · refine ⟨a0, b0, cond_pos_of_forms hu hv0 hline ?_ ?_ ?_⟩
    · have := (hmid.1 hgt1).1; rwa [← hu_eq] at this
    · have := (hmid.1 hgt1).2; rwa [← hu_eq] at this
    · rw [q4Form_mid]; exact mul_pos (mul_pos two_pos sqrt2_pos) hdisc

private lemma positivity_witness_pos_lower {u v : ℝ} (hu : 3 * Real.sqrt 2 < u)
    (hv_line : -1 - u / Real.sqrt 2 < v) (hv_fm : v < fEvenMinus u) :
    ∃ a b : ℝ, 0 < cond1TraceAlpha a b u v 1 ∧ 0 < cond2DetAlpha a b u v 1 ∧
      0 < cond3TraceSigma a b u v 1 ∧ 0 < cond4MinorsSigma a b u v 1 := by
  have hu0 : 0 < u := by linarith [sqrt2_pos]
  have hv0 : v < 0 := by
    have hlt : fEvenMinus u < 0 := by
      have hprod : 0 < 3 * Real.sqrt 2 * u := by positivity [sqrt2_pos]
      have hdiv : 0 ≤ Real.sqrt (3 * Real.sqrt 2 * u) / (2 * Real.sqrt 2) := by
        positivity [sqrt2_pos]
      rw [fEvenMinus_def]; linarith
    linarith
  let r : ℝ := Real.sqrt (3 * u / Real.sqrt 2)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (div_pos (by linarith) sqrt2_pos)
  have hu_eq : u = Real.sqrt 2 * r ^ 2 / 3 := by
    rw [Real.sq_sqrt (div_pos (by linarith) sqrt2_pos).le]; field_simp [sqrt2_ne0]
  have hr3 : 3 < r := by
    have hr2 : 3 ^ 2 < r ^ 2 := by
      rw [Real.sq_sqrt (div_pos (by linarith) sqrt2_pos).le, lt_div_iff₀ sqrt2_pos]
      nlinarith [sqrt2_sq]
    nlinarith
  have hv_l : -(r ^ 2 + 3) / 3 < v := by
    have : -(r ^ 2 + 3) / 3 = -1 - u / Real.sqrt 2 := by
      rw [hu_eq]; field_simp [sqrt2_ne0]; ring
    linarith
  have hv_f : v < -(r + 1) ^ 2 / 4 := by rwa [hu_eq, fEvenMinus_param hr0.le] at hv_fm
  have hdisc : 0 < polyP5Disc u v 1 := by
    rw [hu_eq, polyP5Disc_w_one_param]
    have h41 : 4 * v + (r + 1) ^ 2 < 0 := by linarith
    have h42 : 4 * v + (r - 1) ^ 2 < 0 := by nlinarith
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg two_pos h41) h42
  let a0 : ℝ := 4 * Real.sqrt 2
  let b0 : ℝ := Real.sqrt 2 * (1 - 4 * v) - 3 * u
  refine ⟨a0, b0, cond_pos_of_forms hu0 hv0 hv_line ?_ ?_ ?_⟩
  · have h := (l1_mid_lfm_pos hr0 hv_l hv_f).2 hr3
    rwa [← hu_eq] at h
  · have h := l3_mid_lfm_neg hr0 hv_l hv_f
    rwa [← hu_eq] at h
  · rw [q4Form_mid]; exact mul_pos (mul_pos two_pos sqrt2_pos) hdisc

/-- Exact reduction of the four strict positivity conditions at `w = 1` (Appendix B.3,
lines 1937–1974). -/
theorem positivityReductionEven_iff {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (∃ a b : ℝ, 0 < cond1TraceAlpha a b u v 1 ∧ 0 < cond2DetAlpha a b u v 1 ∧
      0 < cond3TraceSigma a b u v 1 ∧ 0 < cond4MinorsSigma a b u v 1) ↔
      PositivityReductionEven u v := by
  rw [positivityReductionEven_def]
  constructor
  · rintro ⟨a, b, h1, h2, h3, h4⟩
    have hid := det_alpha5_eq_mul_minorsSum3_sigma5 (a := a) (b := b) hu hv one_ne_zero
    have hlhs : 0 < (u ^ 2 + v ^ 2 + 1 ^ 2) * cond2DetAlpha a b u v 1 :=
      mul_pos (by positivity) h2
    have hfac_pos : 0 < u * (u + Real.sqrt 2 * v + Real.sqrt 2 * 1) := by
      rw [hid] at hlhs
      exact pos_of_mul_pos_left hlhs h4.le
    rcases lt_or_gt_of_ne hu with hu_neg | hu_pos
    · have hv_line : v < -1 - u / Real.sqrt 2 := by
        have hlt : u + Real.sqrt 2 * v + Real.sqrt 2 * 1 < 0 :=
          neg_of_mul_pos_right hfac_pos hu_neg.le
        have heq : u + Real.sqrt 2 * v + Real.sqrt 2 * 1 =
            Real.sqrt 2 * (v - (-1 - u / Real.sqrt 2)) := by
          field_simp [sqrt2_ne0]; ring
        rw [heq] at hlt
        exact sub_neg.mp (neg_of_mul_neg_right hlt sqrt2_pos.le)
      split_ifs with hle
      · rcases lt_or_gt_of_ne hv with hv_neg | hv_pos
        · exact Or.inl hv_neg
        · exact Or.inr ⟨hv_pos, hv_line⟩
      · exact hv_line
    · have hv_line : -1 - u / Real.sqrt 2 < v := by
        have hgt : 0 < u + Real.sqrt 2 * v + Real.sqrt 2 * 1 :=
          pos_of_mul_pos_right hfac_pos hu_pos.le
        have heq : u + Real.sqrt 2 * v + Real.sqrt 2 * 1 =
            Real.sqrt 2 * (v - (-1 - u / Real.sqrt 2)) := by
          field_simp [sqrt2_ne0]; ring
        rw [heq] at hgt
        exact sub_pos.mp (pos_of_mul_pos_right hgt sqrt2_pos.le)
      simp only [not_le.mpr (by linarith [sqrt2_pos] : -Real.sqrt 2 < u), ↓reduceIte,
        not_lt.mpr hu_pos.le, hu_pos]
      rcases lt_or_gt_of_ne hv with hv_neg | hv_pos
      · have hq4_pos : 0 < q4Form u v a b := by
          rw [cond4MinorsSigma_w_one hu hv, div_pos_iff_neg_right (by nlinarith)] at h4
          have hnum : 0 < (u ^ 2 + v ^ 2 + 1) * q4Form u v a b := by linarith
          exact pos_of_mul_pos_right hnum (by positivity)
        have hdisc : 0 < polyP5Disc u v 1 := by
          have hs := q4Form_complete_sq u v a b
          have : 0 < a ^ 2 * polyP5Disc u v 1 := by
            linarith [mul_pos (by positivity : 0 < 8 * Real.sqrt 2) hq4_pos,
              sq_nonneg (4 * Real.sqrt 2 * b - (Real.sqrt 2 * (1 - 4 * v) - 3 * u) * a)]
          exact pos_of_mul_pos_right this (sq_nonneg a)
        let r : ℝ := Real.sqrt (3 * u / Real.sqrt 2)
        have hr0 : 0 < r := Real.sqrt_pos.mpr (div_pos (by linarith) sqrt2_pos)
        have hu_eq : u = Real.sqrt 2 * r ^ 2 / 3 := by
          rw [Real.sq_sqrt (div_pos (by linarith) sqrt2_pos).le]; field_simp [sqrt2_ne0]
        rw [hu_eq, polyP5Disc_w_one_param] at hdisc
        have hfp_or : v < fEvenMinus u ∨ fEvenPlus u < v := by
          rw [hu_eq, fEvenMinus_param hr0.le, fEvenPlus_param hr0.le]
          by_contra hnot; push Not at hnot
          have h41 : 0 ≤ 4 * v + (r + 1) ^ 2 := by linarith [hnot.1]
          have h42 : 4 * v + (r - 1) ^ 2 ≤ 0 := by linarith [hnot.2]
          nlinarith
        split_ifs with hu3
        · rcases hfp_or with hfm | hfp
          · exfalso
            by_cases hu3_eq : u = 3 * Real.sqrt 2
            · rw [hu3_eq, fEvenMinus_at_three_sqrt2] at hfm
              rw [hu3_eq, show -1 - 3 * Real.sqrt 2 / Real.sqrt 2 = -4 by
                field_simp [sqrt2_ne0]; norm_num] at hv_line
              linarith
            · exact positivity_impossible_mid hu_pos (lt_of_le_of_ne hu3 hu3_eq) hv_line hfm
                ⟨a, b, h1, h3, h4⟩
          · have hne : u ≠ Real.sqrt 2 / 3 := fun heq ↦ by
              have hfp0 : fEvenPlus (Real.sqrt 2 / 3) = 0 := by
                have := fEvenPlus_param (r := 1) (by norm_num)
                simpa [show Real.sqrt 2 * (1 : ℝ) ^ 2 / 3 = Real.sqrt 2 / 3 by ring] using this
              rw [heq, hfp0] at hfp; linarith
            exact Or.inl ⟨hne, hfp, hv_neg⟩
        · rcases hfp_or with hfm | hfp
          · exact Or.inl ⟨hv_line, hfm⟩
          · exact Or.inr (Or.inl ⟨hfp, hv_neg⟩)
      · split_ifs <;> [exact Or.inr hv_pos; exact Or.inr (Or.inr hv_pos)]
  · intro hred
    split_ifs at hred with hle hu_neg hu_pos hu3
    · rcases hred with hv_neg | ⟨hv_pos, hv_line⟩
      · have hv_line : v < -1 - u / Real.sqrt 2 := by
          have hnonneg : 0 ≤ -1 - u / Real.sqrt 2 := by
            have heq : -1 - u / Real.sqrt 2 = (-u - Real.sqrt 2) / Real.sqrt 2 := by
              field_simp [sqrt2_ne0]; ring
            rw [heq]; exact div_nonneg (by linarith) sqrt2_pos.le
          linarith
        exact ⟨0, 1, positivity_witness_neg_neg (lt_of_le_of_lt hle (by linarith [sqrt2_pos]))
          hv_neg hv_line⟩
      · have hlt : u < -Real.sqrt 2 := lt_of_le_of_ne hle fun heq ↦ by
          rw [heq, show -1 - -Real.sqrt 2 / Real.sqrt 2 = 0 by
            field_simp [sqrt2_ne0]; ring] at hv_line
          linarith
        exact ⟨1, 0, positivity_witness_neg_pos hlt hv_pos hv_line⟩
    · have hline_neg : -1 - u / Real.sqrt 2 < 0 := by
        have hgt : -Real.sqrt 2 < u := not_le.mp hle
        have heq : -1 - u / Real.sqrt 2 = -(u + Real.sqrt 2) / Real.sqrt 2 := by
          field_simp [sqrt2_ne0]; ring
        rw [heq]; exact div_neg_of_neg_of_pos (by linarith) sqrt2_pos
      exact ⟨0, 1, positivity_witness_neg_neg hu_neg (by linarith) hred⟩
    · rcases hred with ⟨hne, hfp, hv_neg⟩ | hv_pos
      · exact positivity_witness_pos_upper hu_pos hne hfp hv_neg
      · exact ⟨0, -1, positivity_witness_pos_pos hu_pos hv_pos⟩
    · have hu_gt3 : 3 * Real.sqrt 2 < u := not_le.mp hu3
      rcases hred with ⟨hv_line, hfm⟩ | ⟨hfp, hv_neg⟩ | hv_pos
      · exact positivity_witness_pos_lower hu_gt3 hv_line hfm
      · have hne : u ≠ Real.sqrt 2 / 3 := by
          have : Real.sqrt 2 / 3 < 3 * Real.sqrt 2 := by nlinarith [sqrt2_pos]
          linarith
        exact positivity_witness_pos_upper hu_pos hne hfp hv_neg
      · exact ⟨0, -1, positivity_witness_pos_pos hu_pos hv_pos⟩

/-- Every `(u, v)` in `PositivityReductionEven u v` satisfies Eq. (32) and
`0 < polyP5Disc u v 1`, hence all complex roots of `polyP5 u v 1` lie on `ℝ`. -/
theorem positivityReductionEven_implies_real_roots {u v : ℝ} (h : PositivityReductionEven u v) :
    CondRealRooPol1 u v ∧ 0 < polyP5Disc u v 1 ∧ ∀ s : ℂ, polyP5 u v 1 s = 0 → s.im = 0 := by
  have hdisc_pos_of_pos : ∀ {u v : ℝ}, 0 < u → 0 < v → 0 < polyP5Disc u v 1 := fun {u v} hu hv ↦ by
    have heq : polyP5Disc u v 1 =
        (3 * u - Real.sqrt 2) ^ 2 + 24 * Real.sqrt 2 * u * v + 32 * v ^ 2 + 16 * v := by
      rw [polyP5Disc_def]; ring_nf; rw [sqrt2_sq]; ring
    rw [heq]
    have h1 : 0 ≤ (3 * u - Real.sqrt 2) ^ 2 := sq_nonneg _
    have h2 : 0 < 24 * Real.sqrt 2 * u * v + 32 * v ^ 2 + 16 * v := by positivity [sqrt2_pos]
    linarith
  have hdisc_pos_of_fp : ∀ {u v : ℝ}, 0 < u → fEvenPlus u < v → v < 0 → 0 < polyP5Disc u v 1 :=
    fun {u v} hu hfp hv0 ↦ by
      let r : ℝ := Real.sqrt (3 * u / Real.sqrt 2)
      have hr0 : 0 < r := Real.sqrt_pos.mpr (div_pos (by linarith) sqrt2_pos)
      have hu_eq : u = Real.sqrt 2 * r ^ 2 / 3 := by
        rw [Real.sq_sqrt (div_pos (by linarith) sqrt2_pos).le]; field_simp [sqrt2_ne0]
      rw [hu_eq, fEvenPlus_param hr0.le] at hfp
      rw [hu_eq, polyP5Disc_w_one_param]
      have h42 : 0 < 4 * v + (r - 1) ^ 2 := by linarith
      have h41 : 0 < 4 * v + (r + 1) ^ 2 := by nlinarith
      positivity
  have hcond : CondRealRooPol1 u v ∧ 0 < polyP5Disc u v 1 := by
    rw [positivityReductionEven_def] at h
    rw [condRealRooPol1_def]
    split_ifs at h with hle hu_neg hu_pos hu3
    · have hu0 : u < 0 := lt_of_le_of_lt hle (by linarith [sqrt2_pos])
      have hv_line : v < (-u - Real.sqrt 2) / Real.sqrt 2 := by
        have h0 : 0 ≤ -1 - u / Real.sqrt 2 := by
          have heq : -1 - u / Real.sqrt 2 = (-u - Real.sqrt 2) / Real.sqrt 2 := by
            field_simp [sqrt2_ne0]; ring
          rw [heq]; exact div_nonneg (by linarith) sqrt2_pos.le
        have hlt : v < -1 - u / Real.sqrt 2 := h.elim (fun hv0 ↦ lt_of_lt_of_le hv0 h0) And.right
        rwa [show -1 - u / Real.sqrt 2 = (-u - Real.sqrt 2) / Real.sqrt 2 by
          field_simp [sqrt2_ne0]; ring] at hlt
      exact ⟨Or.inl ⟨hu0, hv_line⟩, polyP5Disc_pos_of_u_neg hu0 v⟩
    · have hlt : v < (-u - Real.sqrt 2) / Real.sqrt 2 := by
        rwa [show -1 - u / Real.sqrt 2 = (-u - Real.sqrt 2) / Real.sqrt 2 by
          field_simp [sqrt2_ne0]; ring] at h
      exact ⟨Or.inl ⟨hu_neg, hlt⟩, polyP5Disc_pos_of_u_neg hu_neg v⟩
    · have hline_lt_of_v : (-1 - u / Real.sqrt 2 < v) →
          (-u - Real.sqrt 2) / Real.sqrt 2 < v := fun hv_l ↦ by
        rwa [show (-u - Real.sqrt 2) / Real.sqrt 2 = -1 - u / Real.sqrt 2 by
          field_simp [sqrt2_ne0]; ring]
      rcases h with ⟨_, hfp, hv0⟩ | hv0
      · refine ⟨?_, hdisc_pos_of_fp hu_pos hfp hv0⟩
        by_cases hlt3 : u < 3 * Real.sqrt 2
        · refine Or.inr (Or.inl ⟨hu_pos, hlt3, ?_⟩)
          have hcmp := above_comparison hu_pos
          have heq : (-5 * u - Real.sqrt 2) / (4 * Real.sqrt 2) =
              -5 * u / (4 * Real.sqrt 2) - 1 / 4 := by field_simp [sqrt2_ne0]
          rw [heq]; linarith
        · refine Or.inr (Or.inr ⟨le_of_not_gt hlt3, ?_⟩)
          exact hline_lt_of_v (lt_trans (above2_comparison hu_pos.le) hfp)
      · refine ⟨?_, hdisc_pos_of_pos hu_pos hv0⟩
        by_cases hlt3 : u < 3 * Real.sqrt 2
        · refine Or.inr (Or.inl ⟨hu_pos, hlt3, ?_⟩)
          rw [gt_iff_lt, div_lt_iff₀ (by positivity [sqrt2_pos])]; nlinarith [sqrt2_pos]
        · refine Or.inr (Or.inr ⟨le_of_not_gt hlt3, ?_⟩)
          rw [gt_iff_lt, div_lt_iff₀ sqrt2_pos]; nlinarith [sqrt2_pos]
    · have hu_gt3 : 3 * Real.sqrt 2 < u := not_le.mp hu3
      have hline_lt_of_v : (-1 - u / Real.sqrt 2 < v) →
          (-u - Real.sqrt 2) / Real.sqrt 2 < v := fun hv_l ↦ by
        rwa [show (-u - Real.sqrt 2) / Real.sqrt 2 = -1 - u / Real.sqrt 2 by
          field_simp [sqrt2_ne0]; ring]
      rcases h with ⟨hv_line, hfm⟩ | ⟨hfp, hv0⟩ | hv0
      · let r : ℝ := Real.sqrt (3 * u / Real.sqrt 2)
        have hr0 : 0 < r := Real.sqrt_pos.mpr (div_pos (by linarith) sqrt2_pos)
        have hu_eq : u = Real.sqrt 2 * r ^ 2 / 3 := by
          rw [Real.sq_sqrt (div_pos (by linarith) sqrt2_pos).le]; field_simp [sqrt2_ne0]
        have hdisc : 0 < polyP5Disc u v 1 := by
          rw [hu_eq, fEvenMinus_param hr0.le] at hfm
          rw [hu_eq, polyP5Disc_w_one_param]
          have h41 : 4 * v + (r + 1) ^ 2 < 0 := by linarith
          have h42 : 4 * v + (r - 1) ^ 2 < 0 := by nlinarith
          exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg two_pos h41) h42
        exact ⟨Or.inr (Or.inr ⟨hu_gt3.le, hline_lt_of_v hv_line⟩), hdisc⟩
      · exact ⟨Or.inr (Or.inr ⟨hu_gt3.le,
          hline_lt_of_v (lt_trans (above2_comparison hu_pos.le) hfp)⟩),
          hdisc_pos_of_fp hu_pos hfp hv0⟩
      · refine ⟨Or.inr (Or.inr ⟨hu_gt3.le, ?_⟩), hdisc_pos_of_pos hu_pos hv0⟩
        rw [gt_iff_lt, div_lt_iff₀ sqrt2_pos]; nlinarith [sqrt2_pos]
  obtain ⟨hroo1, hdisc⟩ := hcond
  obtain ⟨hu_ne, hlead⟩ := condRealRooPol1_ne_zero hroo1
  exact ⟨hroo1, hdisc, (polyP5_roots_real_iff hu_ne hlead).mpr
    ⟨(condRealRooPol_w_one_iff u v).mpr hroo1, hdisc.le⟩⟩

end Papers.arxiv_2511_23257.AppendixB
end
