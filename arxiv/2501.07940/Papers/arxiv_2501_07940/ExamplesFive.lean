module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hana Formánková Levá, Gabriela Holubová,
   "Notes on number of one-troughed travelling waves in asymmetrically supported bending beam",
   arXiv:2501.07940, https://arxiv.org/abs/2501.07940v1, DOI:
   https://doi.org/10.21136/AM.2025.0035-25. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07940.ExamplesZero

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Five-Wave Multiplicity Example (`c = 0.61005`, `p = 0.00065`)

This module formalizes the five-wave multiplicity example from Section 5 of Hana Formánková Levá
and Gabriela Holubová, *Notes on number of one-troughed travelling waves in asymmetrically
supported bending beam* (`arXiv:2501.07940v1`):

At $(c, p) = (61005 / 100000, 65 / 100000)$, there exist five distinct even one-troughed
travelling wave profiles (and five corresponding bending-beam PDE solutions) indexed by
$k \in \{2, 3, 4, 5, 6\}$, none of which is a spatial/temporal translate of another, and the
exact cardinality of the even one-troughed wave set is $5$.

## Main declarations

* `cExample`, `pExample`, `xiExample`: rational example parameters $c = 0.61005$, $p = 0.00065$,
  and $\xi = p c^4 / 4$.
* `thetaMin_lt_at_example`, `neg_twenty_nine_half_lt_thetaMin_at_example`,
  `theta1_gt_at_example`: certified slope bounds isolating the five roots.
* `five_waves_at_061005_000065`, `five_pde_waves_at_061005_000065`,
  `ncard_waves_at_061005_000065`, `five_le_ncard_waves_at_061005_000065`: five distinct
  non-translate even one-troughed waves and PDE solutions at $(c, p) = (0.61005, 0.00065)$.

## Source correspondence

* Section 5 of `arXiv:2501.07940v1`: explicit five-wave multiplicity example.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2501_07940

/-! ### 1. Local Polynomial and `thetaMin` Bounds -/

private lemma rat_lt_sqrt {a x : ℝ} (hx : 0 ≤ x) (h : x ^ 2 < a) : x < Real.sqrt a :=
  (Real.lt_sqrt hx).mpr h

private lemma sqrt_lt_rat {a x : ℝ} (hx : 0 < x) (h : a < x ^ 2) : Real.sqrt a < x :=
  (Real.sqrt_lt' hx).mpr h

private lemma sqrt_disc_eq_p_local (c p : ℝ) :
    Real.sqrt (c ^ 4 - 4 * (p * c ^ 4 / 4)) = c ^ 2 * Real.sqrt (1 - p) := by
  rw [show c ^ 4 - 4 * (p * c ^ 4 / 4) = (c ^ 2) ^ 2 * (1 - p) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg c)]

private noncomputable def arctanPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * x ^ (2 * i + 1) / (2 * i + 1)

private noncomputable def arctanDerivPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * x ^ (2 * i)

private lemma arctanPoly_zero (n : ℕ) : arctanPoly n 0 = 0 := by simp [arctanPoly]

private lemma arctanPoly4_eq (x : ℝ) :
    arctanPoly 4 x = x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 := by
  simp only [arctanPoly, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma arctanPoly5_eq (x : ℝ) :
    arctanPoly 5 x = x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 := by
  simp only [arctanPoly, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma arctanPoly6_eq (x : ℝ) :
    arctanPoly 6 x = x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 - x ^ 11 / 11 := by
  simp only [arctanPoly, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma arctanPoly7_eq (x : ℝ) :
    arctanPoly 7 x =
      x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 - x ^ 11 / 11 + x ^ 13 / 13 := by
  simp only [arctanPoly, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma arctanPoly4_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ arctanPoly 4 x := by
  rw [arctanPoly4_eq]
  have h1 : 0 ≤ x * (1 - x ^ 2 / 3) := mul_nonneg hx0 (by nlinarith)
  have h2 : 0 ≤ x ^ 5 * (1 / 5 - x ^ 2 / 7) := mul_nonneg (pow_nonneg hx0 5) (by nlinarith)
  linarith [show x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 =
      x * (1 - x ^ 2 / 3) + x ^ 5 * (1 / 5 - x ^ 2 / 7) by ring]

private lemma hasDerivAt_arctanPoly (n : ℕ) (x : ℝ) :
    HasDerivAt (arctanPoly n) (arctanDerivPoly n x) x := by
  have hterm : ∀ i ∈ Finset.range n,
      HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) ^ i * t ^ (2 * i + 1) / (2 * i + 1))
        ((-1 : ℝ) ^ i * x ^ (2 * i)) x := fun i _ ↦ by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ (2 * i + 1))
        (((2 * i + 1 : ℕ) : ℝ) * x ^ (2 * i)) x := by simpa using hasDerivAt_pow (2 * i + 1) x
    refine ((hp.const_mul ((-1 : ℝ) ^ i)).div_const ((2 * i + 1 : ℝ))).congr_deriv ?_
    have hne : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hne]
  exact HasDerivAt.fun_sum hterm

private lemma arctanDerivPoly_mul_one_add_sq (n : ℕ) (t : ℝ) :
    (1 + t ^ 2) * arctanDerivPoly n t = 1 - (-t ^ 2) ^ n := by
  induction n with
  | zero => simp [arctanDerivPoly]
  | succ n ih =>
    rw [arctanDerivPoly, Finset.sum_range_succ, ← arctanDerivPoly, mul_add, ih, pow_succ]; ring

private lemma arctanPoly_even_le_arctan {k : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    arctanPoly (2 * k) x ≤ Real.arctan x := by
  let f : ℝ → ℝ := fun t ↦ Real.arctan t - arctanPoly (2 * k) t
  have hf_cont : ContinuousOn f (Set.Ici 0) := fun t _ ↦
    ((Real.hasDerivAt_arctan t).sub
      (hasDerivAt_arctanPoly (2 * k) t)).continuousAt.continuousWithinAt
  have hf_deriv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt f (1 / (1 + t ^ 2) - arctanDerivPoly (2 * k) t)
        (interior (Set.Ici (0 : ℝ))) t := fun t _ ↦
    ((Real.hasDerivAt_arctan t).sub (hasDerivAt_arctanPoly (2 * k) t)).hasDerivWithinAt
  have hf_nonneg : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      0 ≤ 1 / (1 + t ^ 2) - arctanDerivPoly (2 * k) t := fun t _ ↦ by
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hid : 1 / (1 + t ^ 2) - arctanDerivPoly (2 * k) t = (t ^ 2) ^ (2 * k) / (1 + t ^ 2) := by
      have hmul := arctanDerivPoly_mul_one_add_sq (2 * k) t
      rw [neg_pow, Even.neg_one_pow (even_two_mul k), one_mul] at hmul
      field_simp [hpos.ne']; linarith
    rw [hid]; positivity
  have hle := (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hf_cont hf_deriv hf_nonneg)
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp only [f] at hle; rw [Real.arctan_zero, arctanPoly_zero] at hle; linarith

private lemma arctan_le_arctanPoly_odd {k : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤ arctanPoly (2 * k + 1) x := by
  let f : ℝ → ℝ := fun t ↦ arctanPoly (2 * k + 1) t - Real.arctan t
  have hf_cont : ContinuousOn f (Set.Ici 0) := fun t _ ↦
    ((hasDerivAt_arctanPoly (2 * k + 1) t).sub
      (Real.hasDerivAt_arctan t)).continuousAt.continuousWithinAt
  have hf_deriv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt f (arctanDerivPoly (2 * k + 1) t - 1 / (1 + t ^ 2))
        (interior (Set.Ici (0 : ℝ))) t := fun t _ ↦
    ((hasDerivAt_arctanPoly (2 * k + 1) t).sub (Real.hasDerivAt_arctan t)).hasDerivWithinAt
  have hf_nonneg : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      0 ≤ arctanDerivPoly (2 * k + 1) t - 1 / (1 + t ^ 2) := fun t _ ↦ by
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hid : arctanDerivPoly (2 * k + 1) t - 1 / (1 + t ^ 2) =
        (t ^ 2) ^ (2 * k + 1) / (1 + t ^ 2) := by
      have hmul := arctanDerivPoly_mul_one_add_sq (2 * k + 1) t
      rw [neg_pow, Odd.neg_one_pow (odd_two_mul_add_one k), neg_one_mul, sub_neg_eq_add] at hmul
      field_simp [hpos.ne']; linarith
    rw [hid]; positivity
  have hle := (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hf_cont hf_deriv hf_nonneg)
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp only [f] at hle; rw [Real.arctan_zero, arctanPoly_zero] at hle; linarith

private noncomputable def expPoly (n : ℕ) (y : ℝ) : ℝ :=
  ∑ m ∈ Finset.range n, y ^ m / m.factorial

private lemma expPoly6_eq (y : ℝ) :
    expPoly 6 y = 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 := by
  simp only [expPoly, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num

private lemma expPoly7_eq (y : ℝ) :
    expPoly 7 y = 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 / 720 := by
  simp only [expPoly, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num

private lemma exp_ge_pow8_of_ge {x y : ℝ} (hy : 0 ≤ y) (hxy : 8 * y ≤ x) (n : ℕ) :
    (expPoly n y) ^ 8 ≤ Real.exp x := by
  have h0 : 0 ≤ expPoly n y :=
    Finset.sum_nonneg fun m _ ↦ div_nonneg (pow_nonneg hy m) (Nat.cast_nonneg _)
  have h8 := pow_le_pow_left₀ h0 (Real.sum_le_exp_of_nonneg hy n) 8
  rw [← Real.exp_nat_mul] at h8; push_cast at h8; exact h8.trans (Real.exp_le_exp.mpr hxy)

private lemma exp_le_pow8_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ 8 * y) (hy1 : y ≤ 1)
    {n : ℕ} (hn : 0 < n) :
    Real.exp x ≤ (expPoly n y + y ^ n * (n + 1) / (n.factorial * n)) ^ 8 := by
  have hy0 : 0 ≤ y := by linarith
  have h8 := pow_le_pow_left₀ (Real.exp_pos y).le (Real.exp_bound' hy0 hy1 hn) 8
  rw [← Real.exp_nat_mul] at h8; push_cast at h8; exact (Real.exp_le_exp.mpr hxy).trans h8

private lemma cos_le_poly4 {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [f]; fun_prop)
      (by dsimp [f]; fun_prop) fun t ht ↦ ?_
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24) (-t + t ^ 3 / 6) t :=
      (((hasDerivAt_const t 1).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).fun_add
        ((hasDerivAt_pow 4 t).div_const 24)).congr_deriv (by norm_num; ring)
    rw [(h1.fun_sub (Real.hasDerivAt_cos t)).deriv]
    linarith [Real.sin_ge_sub_cube (interior_subset ht)]
  have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp only [f] at hle; rw [Real.cos_zero] at hle; norm_num at hle; linarith

private lemma sin_le_poly5 {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [f]; fun_prop)
      (by dsimp [f]; fun_prop) fun t ht ↦ ?_
    have h1 : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6 + s ^ 5 / 120) (1 - t ^ 2 / 2 + t ^ 4 / 24) t :=
      (((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 3 t).div_const 6)).fun_add
        ((hasDerivAt_pow 5 t).div_const 120)).congr_deriv (by norm_num; ring)
    rw [(h1.fun_sub (Real.hasDerivAt_sin t)).deriv]
    exact sub_nonneg.mpr (cos_le_poly4 (interior_subset ht))
  have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp only [f] at hle; rw [Real.sin_zero] at hle; norm_num at hle; linarith

private lemma poly6_le_cos (x : ℝ) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y → 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 ≤ Real.cos y by
    rcases le_or_gt 0 x with hx | hx
    · exact hnonneg x hx
    · simpa only [neg_sq, Real.cos_neg, show (-x) ^ 4 = x ^ 4 by ring,
        show (-x) ^ 6 = x ^ 6 by ring] using hnonneg (-x) (by linarith)
  intro y hy
  let f : ℝ → ℝ := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [f]; fun_prop)
      (by dsimp [f]; fun_prop) fun t ht ↦ ?_
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)
        (-t + t ^ 3 / 6 - t ^ 5 / 120) t :=
      ((((hasDerivAt_const t 1).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).fun_add
        ((hasDerivAt_pow 4 t).div_const 24)).fun_sub
          ((hasDerivAt_pow 6 t).div_const 720)).congr_deriv (by norm_num; ring)
    rw [((Real.hasDerivAt_cos t).fun_sub h1).deriv]; linarith [sin_le_poly5 (interior_subset ht)]
  have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  dsimp only [f] at hle; rw [Real.cos_zero] at hle; norm_num at hle; linarith

private noncomputable def thetaDiff5 (c θ : ℝ) : ℝ :=
  Real.exp (Real.sqrt (2 - c ^ 2) * tStarExpr c θ) - (θ ^ 2 + Real.sqrt (2 - c ^ 2) * θ + 1)

private lemma thetaDiff5_thetaMin {c : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2) :
    thetaDiff5 c (thetaMin c) = 0 := by
  have hspec := thetaMin_spec hc0 hc2
  rw [tStar_def, show 2 * (Real.sqrt (2 - c ^ 2) / 2) = Real.sqrt (2 - c ^ 2) by ring] at hspec
  exact sub_eq_zero.mpr hspec

private lemma thetaDiff5_strictMonoOn {c : ℝ} (hc2 : c ^ 2 < 2) :
    StrictMonoOn (thetaDiff5 c) (Set.Iic (-Real.sqrt (2 - c ^ 2) / 2)) := by
  intro x _ y hy hxy
  have hs_pos : 0 < Real.sqrt (2 - c ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hom_pos : 0 < Real.sqrt (2 + c ^ 2) / 2 :=
    div_pos (Real.sqrt_pos.mpr (by positivity)) two_pos
  have hy_neg : y < 0 := lt_of_le_of_lt hy (by linarith)
  have hx_neg : x < 0 := lt_trans hxy hy_neg
  have harg : (Real.sqrt (2 - c ^ 2) / 2 * y + 1) / (Real.sqrt (2 + c ^ 2) / 2 * y) <
      (Real.sqrt (2 - c ^ 2) / 2 * x + 1) / (Real.sqrt (2 + c ^ 2) / 2 * x) := by
    rw [← sub_pos]
    have hprod := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hom_pos hx_neg) hy_neg
    have hdiff : (Real.sqrt (2 - c ^ 2) / 2 * x + 1) / (Real.sqrt (2 + c ^ 2) / 2 * x) -
        (Real.sqrt (2 - c ^ 2) / 2 * y + 1) / (Real.sqrt (2 + c ^ 2) / 2 * y) =
        (y - x) / (Real.sqrt (2 + c ^ 2) / 2 * x * y) := by
      field_simp [hom_pos.ne', hx_neg.ne, hy_neg.ne]; ring
    rw [hdiff]; exact div_pos (sub_pos.mpr hxy) hprod
  have hexp_lt : Real.exp (Real.sqrt (2 - c ^ 2) * tStarExpr c x) <
      Real.exp (Real.sqrt (2 - c ^ 2) * tStarExpr c y) := by
    rw [Real.exp_lt_exp]; refine mul_lt_mul_of_pos_left ?_ hs_pos
    rw [tStarExpr_def, tStarExpr_def]
    exact div_lt_div_of_pos_right (by linarith [Real.arctan_lt_arctan_iff.mpr harg]) hom_pos
  have hquad_lt : y ^ 2 + Real.sqrt (2 - c ^ 2) * y + 1 <
      x ^ 2 + Real.sqrt (2 - c ^ 2) * x + 1 := by
    have hfac : (x ^ 2 + Real.sqrt (2 - c ^ 2) * x + 1) -
        (y ^ 2 + Real.sqrt (2 - c ^ 2) * y + 1) = (x - y) * (x + y + Real.sqrt (2 - c ^ 2)) := by
      ring
    linarith [mul_pos_of_neg_of_neg (sub_neg.mpr hxy)
      (by linarith [Set.mem_Iic.mp hy, hxy] : x + y + Real.sqrt (2 - c ^ 2) < 0)]
  dsimp only [thetaDiff5]; linarith

private lemma lt_thetaMin_of_thetaDiff5_neg {c a : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (ha : a ≤ -Real.sqrt (2 - c ^ 2) / 2) (hneg : thetaDiff5 c a < 0) : a < thetaMin c := by
  by_contra hge; push Not at hge
  have hs : 0 < Real.sqrt (2 - c ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hmin : thetaMin c ≤ -Real.sqrt (2 - c ^ 2) / 2 := by
    linarith [thetaMin_lt_neg_sqrt hc0 hc2]
  have hmono := (thetaDiff5_strictMonoOn hc2).monotoneOn hmin ha hge
  rw [thetaDiff5_thetaMin hc0 hc2] at hmono; linarith

private lemma thetaMin_lt_of_thetaDiff5_pos {c b : ℝ} (hc0 : 0 < c) (hc2 : c ^ 2 < 2)
    (hb : b ≤ -Real.sqrt (2 - c ^ 2) / 2) (hpos : 0 < thetaDiff5 c b) : thetaMin c < b := by
  by_contra hle; push Not at hle
  have hs : 0 < Real.sqrt (2 - c ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hmin : thetaMin c ≤ -Real.sqrt (2 - c ^ 2) / 2 := by
    linarith [thetaMin_lt_neg_sqrt hc0 hc2]
  have hmono := (thetaDiff5_strictMonoOn hc2).monotoneOn hb hmin hle
  rw [thetaDiff5_thetaMin hc0 hc2] at hmono; linarith

/-! ### 2. Five-Wave Multiplicity Example (`c = 0.61005`, `p = 0.00065`) -/

/-- Wave speed `cExample = 61005 / 100000` for the five-wave multiplicity example. -/
noncomputable def cExample : ℝ := 61005 / 100000

/-- Defining value of `cExample`. -/
theorem cExample_def : cExample = 61005 / 100000 := rfl

/-- Dimensionless restoring ratio `pExample = 65 / 100000` for the five-wave example. -/
noncomputable def pExample : ℝ := 65 / 100000

/-- Defining value of `pExample`. -/
theorem pExample_def : pExample = 65 / 100000 := rfl

/-- Unrescaled restoring parameter `xiExample = pExample * cExample ^ 4 / 4`. -/
noncomputable def xiExample : ℝ := pExample * cExample ^ 4 / 4

/-- Defining formula for `xiExample`. -/
theorem xiExample_def : xiExample = pExample * cExample ^ 4 / 4 := rfl

private lemma cEx_pos : 0 < cExample := by rw [cExample_def]; norm_num
private lemma cEx_sq_lt_two : cExample ^ 2 < 2 := by rw [cExample_def]; norm_num
private lemma pEx_pos : 0 < pExample := by rw [pExample_def]; norm_num
private lemma pEx_lt_one : pExample < 1 := by rw [pExample_def]; norm_num
private lemma p0_at_example_lt : p0 cExample < pExample := by
  rw [p0_def, cExample_def, pExample_def]; norm_num
private lemma xiEx_pos : 0 < xiExample := by
  rw [xiExample_def, pExample_def, cExample_def]; norm_num
private lemma xiEx_lt : xiExample < cExample ^ 4 / 4 := by
  rw [xiExample_def, pExample_def, cExample_def]; norm_num

private lemma sEx_bounds :
    (1275867 / 10 ^ 6 : ℝ) < Real.sqrt (2 - cExample ^ 2) ∧
      Real.sqrt (2 - cExample ^ 2) < 1275868 / 10 ^ 6 := by
  rw [cExample_def]
  exact ⟨rat_lt_sqrt (by norm_num) (by norm_num), sqrt_lt_rat (by norm_num) (by norm_num)⟩

private lemma om2Ex_bounds :
    (1540182 / 10 ^ 6 : ℝ) < Real.sqrt (2 + cExample ^ 2) ∧
      Real.sqrt (2 + cExample ^ 2) < 1540183 / 10 ^ 6 := by
  rw [cExample_def]
  exact ⟨rat_lt_sqrt (by norm_num) (by norm_num), sqrt_lt_rat (by norm_num) (by norm_num)⟩

private lemma sq1mpEx_bounds :
    (999674947 / 10 ^ 9 : ℝ) < Real.sqrt (1 - pExample) ∧
      Real.sqrt (1 - pExample) < 999674948 / 10 ^ 9 := by
  rw [pExample_def]
  exact ⟨rat_lt_sqrt (by norm_num) (by norm_num), sqrt_lt_rat (by norm_num) (by norm_num)⟩

private lemma discEx_bounds :
    cExample ^ 2 * (999674947 / 10 ^ 9 : ℝ) < Real.sqrt (cExample ^ 4 - 4 * xiExample) ∧
      Real.sqrt (cExample ^ 4 - 4 * xiExample) < cExample ^ 2 * (999674948 / 10 ^ 9) := by
  rw [xiExample_def, sqrt_disc_eq_p_local]
  obtain ⟨hlo, hhi⟩ := sq1mpEx_bounds; have hc2 := sq_pos_of_pos cEx_pos
  exact ⟨mul_lt_mul_of_pos_left hlo hc2, mul_lt_mul_of_pos_left hhi hc2⟩

private lemma k1Ex_bounds :
    (777726 / 10 ^ 8 : ℝ) < kappa1 cExample xiExample ∧
      kappa1 cExample xiExample < 777728 / 10 ^ 8 := by
  rw [kappa1_def]; obtain ⟨hd_lo, hd_hi⟩ := discEx_bounds
  refine ⟨rat_lt_sqrt (by norm_num) ?_, sqrt_lt_rat (by norm_num) ?_⟩
  · rw [cExample_def] at hd_hi ⊢
    linarith [show (777726 / 10 ^ 8 : ℝ) ^ 2 <
        ((61005 / 100000) ^ 2 - (61005 / 100000) ^ 2 * (999674948 / 10 ^ 9)) / 2 by norm_num]
  · rw [cExample_def] at hd_lo ⊢
    linarith [show ((61005 / 100000 : ℝ) ^ 2 -
          (61005 / 100000) ^ 2 * (999674947 / 10 ^ 9)) / 2 < (777728 / 10 ^ 8) ^ 2 by norm_num]

private lemma k2Ex_bounds :
    (6100004 / 10 ^ 7 : ℝ) < kappa2 cExample xiExample ∧
      kappa2 cExample xiExample < 6100005 / 10 ^ 7 := by
  rw [kappa2_def]; obtain ⟨hd_lo, hd_hi⟩ := discEx_bounds
  refine ⟨rat_lt_sqrt (by norm_num) ?_, sqrt_lt_rat (by norm_num) ?_⟩
  · rw [cExample_def] at hd_lo ⊢
    linarith [show (6100004 / 10 ^ 7 : ℝ) ^ 2 <
        ((61005 / 100000) ^ 2 + (61005 / 100000) ^ 2 * (999674947 / 10 ^ 9)) / 2 by norm_num]
  · rw [cExample_def] at hd_hi ⊢
    linarith [show ((61005 / 100000 : ℝ) ^ 2 +
          (61005 / 100000) ^ 2 * (999674948 / 10 ^ 9)) / 2 < (6100005 / 10 ^ 7) ^ 2 by norm_num]

/-- Upper bound `thetaMin cExample < -286 / 10` for the five-wave example. -/
theorem thetaMin_lt_at_example : thetaMin cExample < -286 / 10 := by
  obtain ⟨hs_lo, hs_hi⟩ := sEx_bounds; obtain ⟨_, hom_hi⟩ := om2Ex_bounds
  refine thetaMin_lt_of_thetaDiff5_pos cEx_pos cEx_sq_lt_two (by linarith) ?_
  have harg_hi : (Real.sqrt (2 - cExample ^ 2) / 2 * (-286 / 10) + 1) /
      (Real.sqrt (2 + cExample ^ 2) / 2 * (-286 / 10)) ≤ 7835 / 10000 := by
    have hden_pos : 0 < (286 / 20 : ℝ) * Real.sqrt (2 + cExample ^ 2) := by positivity
    rw [show (Real.sqrt (2 - cExample ^ 2) / 2 * (-286 / 10) + 1) /
        (Real.sqrt (2 + cExample ^ 2) / 2 * (-286 / 10)) =
        ((286 / 20) * Real.sqrt (2 - cExample ^ 2) - 1) /
          ((286 / 20) * Real.sqrt (2 + cExample ^ 2)) by field_simp; ring,
      div_le_iff₀ hden_pos]
    nlinarith
  have harc_hi : Real.arctan _ ≤ arctanPoly 7 (7835 / 10000) :=
    (Real.arctan_mono harg_hi).trans (arctan_le_arctanPoly_odd (k := 3) (by norm_num))
  have harc_val : arctanPoly 7 (7835 / 10000) < 666 / 1000 := by rw [arctanPoly7_eq]; norm_num
  have hpi : 3141592 / 10 ^ 6 < Real.pi := by norm_num; linarith [Real.pi_gt_d6]
  have hnum_ge : 3 * (3141592 / 10 ^ 6 : ℝ) / 2 - 666 / 1000 ≤
      3 * Real.pi / 2 - Real.arctan ((Real.sqrt (2 - cExample ^ 2) / 2 * (-286 / 10) + 1) /
        (Real.sqrt (2 + cExample ^ 2) / 2 * (-286 / 10))) := by linarith
  have htstar_lo : (3 * (3141592 / 10 ^ 6) / 2 - 666 / 1000) / (1540183 / (2 * 10 ^ 6)) ≤
      tStarExpr cExample (-286 / 10) := by
    rw [tStarExpr_def]; exact div_le_div₀ (by linarith) hnum_ge (by positivity) (by linarith)
  have hprod_ge : 8 * (836 / 1000 : ℝ) ≤
      Real.sqrt (2 - cExample ^ 2) * tStarExpr cExample (-286 / 10) := by
    have h1 := mul_le_mul hs_lo.le htstar_lo (by norm_num) (by positivity)
    linarith [show 8 * (836 / 1000 : ℝ) ≤ (1275867 / 10 ^ 6) *
        ((3 * (3141592 / 10 ^ 6) / 2 - 666 / 1000) / (1540183 / (2 * 10 ^ 6))) by norm_num]
  have hexp_lo := exp_ge_pow8_of_ge (by norm_num) hprod_ge 6
  have hexp_num : (800 : ℝ) < (expPoly 6 (836 / 1000)) ^ 8 := by rw [expPoly6_eq]; norm_num
  have hquad_hi : (-286 / 10 : ℝ) ^ 2 + Real.sqrt (2 - cExample ^ 2) * (-286 / 10) + 1 < 790 := by
    nlinarith
  dsimp only [thetaDiff5]; linarith

/-- Lower bound `-295 / 10 < thetaMin cExample` used for wave finiteness at the five-wave
parameters. -/
theorem neg_twenty_nine_half_lt_thetaMin_at_example : -295 / 10 < thetaMin cExample := by
  obtain ⟨hs_lo, hs_hi⟩ := sEx_bounds; obtain ⟨hom_lo, _⟩ := om2Ex_bounds
  refine lt_thetaMin_of_thetaDiff5_neg cEx_pos cEx_sq_lt_two (by linarith) ?_
  have harg_lo : (784 / 1000 : ℝ) ≤ (Real.sqrt (2 - cExample ^ 2) / 2 * (-295 / 10) + 1) /
      (Real.sqrt (2 + cExample ^ 2) / 2 * (-295 / 10)) := by
    have hden_pos : 0 < (295 / 20 : ℝ) * Real.sqrt (2 + cExample ^ 2) := by positivity
    rw [show (Real.sqrt (2 - cExample ^ 2) / 2 * (-295 / 10) + 1) /
        (Real.sqrt (2 + cExample ^ 2) / 2 * (-295 / 10)) =
        ((295 / 20) * Real.sqrt (2 - cExample ^ 2) - 1) /
          ((295 / 20) * Real.sqrt (2 + cExample ^ 2)) by field_simp; ring,
      le_div_iff₀ hden_pos]
    nlinarith
  have harc_lo : arctanPoly 6 (784 / 1000) ≤ Real.arctan _ :=
    (arctanPoly_even_le_arctan (k := 3) (by norm_num)).trans (Real.arctan_mono harg_lo)
  have harc_val : (662 / 1000 : ℝ) < arctanPoly 6 (784 / 1000) := by rw [arctanPoly6_eq]; norm_num
  have hpi : Real.pi < 3141593 / 10 ^ 6 := by norm_num; linarith [Real.pi_lt_d6]
  have htstar_hi : tStarExpr cExample (-295 / 10) ≤
      (3 * (3141593 / 10 ^ 6) / 2 - 662 / 1000) / (1540182 / (2 * 10 ^ 6)) := by
    rw [tStarExpr_def]; exact div_le_div₀ (by norm_num) (by linarith) (by norm_num) (by linarith)
  have htstar_nonneg : 0 ≤ tStarExpr cExample (-295 / 10) := by
    rw [tStarExpr_def]
    have harc_lt := Real.arctan_lt_pi_div_two
      ((Real.sqrt (2 - cExample ^ 2) / 2 * (-295 / 10) + 1) /
        (Real.sqrt (2 + cExample ^ 2) / 2 * (-295 / 10)))
    exact div_nonneg (by linarith [Real.pi_pos]) (by positivity)
  have hprod_le :
      Real.sqrt (2 - cExample ^ 2) * tStarExpr cExample (-295 / 10) ≤ 8 * (21 / 25) := by
    have h1 := mul_le_mul hs_hi.le htstar_hi htstar_nonneg (by positivity)
    linarith [show (1275868 / 10 ^ 6 : ℝ) *
        ((3 * (3141593 / 10 ^ 6) / 2 - 662 / 1000) / (1540182 / (2 * 10 ^ 6))) ≤
        8 * (21 / 25) by norm_num]
  have hexp_hi := exp_le_pow8_of_le (mul_nonneg (by positivity) htstar_nonneg) hprod_le
    (by norm_num) (by norm_num : (0 : ℕ) < 7)
  have hexp_num : (expPoly 7 (21 / 25) +
      (21 / 25) ^ 7 * (7 + 1) / ((7 : ℕ).factorial * 7)) ^ 8 < 830 := by
    rw [expPoly7_eq]; norm_num [Nat.factorial]
  have hquad_lo : (833 : ℝ) < (-295 / 10 : ℝ) ^ 2 +
      Real.sqrt (2 - cExample ^ 2) * (-295 / 10) + 1 := by nlinarith
  dsimp only [thetaDiff5]; linarith

/-- Lower bound `-21 / 10 < theta1 cExample pExample` separating the five roots from the first
discontinuity slope. -/
theorem theta1_gt_at_example : -21 / 10 < theta1 cExample pExample := by
  obtain ⟨_, hs_hi⟩ := sEx_bounds; obtain ⟨_, hsq_hi⟩ := sq1mpEx_bounds
  rw [theta1_def, cExample_def]; rw [cExample_def] at hs_hi
  have hden_pos : 0 < 2 - (61005 / 100000 : ℝ) ^ 2 -
      (61005 / 100000) ^ 2 * Real.sqrt (1 - pExample) := by nlinarith
  rw [lt_div_iff₀ hden_pos]; nlinarith

private lemma ex_md1_pos {b : ℝ} (hb : b ≤ -21 / 10) :
    0 < xiExample * ((-b) * ((777726 / 10 ^ 8 : ℝ) ^ 2 + (1 - cExample ^ 2)) -
      1275868 / 10 ^ 6) := by
  have hc : 0 < (777726 / 10 ^ 8 : ℝ) ^ 2 + (1 - cExample ^ 2) := by rw [cExample_def]; norm_num
  have h1 := mul_le_mul_of_nonneg_right (by linarith : (21 / 10 : ℝ) ≤ -b) hc.le
  have h2 : (1275868 / 10 ^ 6 : ℝ) < (21 / 10 : ℝ) * ((777726 / 10 ^ 8 : ℝ) ^ 2 +
      (1 - cExample ^ 2)) := by rw [cExample_def]; norm_num
  exact mul_pos xiEx_pos (by linarith)

private lemma ex_md2_pos {b : ℝ} (hb : b ≤ -21 / 10) :
    0 < xiExample * ((-b) * ((6100004 / 10 ^ 7 : ℝ) ^ 2 + (1 - cExample ^ 2)) -
      1275868 / 10 ^ 6) := by
  have hc : 0 < (6100004 / 10 ^ 7 : ℝ) ^ 2 + (1 - cExample ^ 2) := by rw [cExample_def]; norm_num
  have h1 := mul_le_mul_of_nonneg_right (by linarith : (21 / 10 : ℝ) ≤ -b) hc.le
  have h2 : (1275868 / 10 ^ 6 : ℝ) < (21 / 10 : ℝ) * ((6100004 / 10 ^ 7 : ℝ) ^ 2 +
      (1 - cExample ^ 2)) := by rw [cExample_def]; norm_num
  exact mul_pos xiEx_pos (by linarith)

private lemma ratio1_bounds_of_Icc {a b θ : ℝ} (hθ : θ ∈ Set.Icc a b) (hb : b ≤ -21 / 10)
    (r1lo r1hi : ℝ) (hr1lo_nn : 0 ≤ r1lo)
    (hlo : r1lo * ((6100005 / 10 ^ 7 : ℝ) * ((777728 / 10 ^ 8) ^ 2 - xiExample +
        xiExample * (-a) * (1275868 / 10 ^ 6))) ≤
      xiExample * ((-b) * ((777726 / 10 ^ 8) ^ 2 + (1 - cExample ^ 2)) - 1275868 / 10 ^ 6))
    (hhi : xiExample * ((-a) * ((777728 / 10 ^ 8) ^ 2 + (1 - cExample ^ 2)) - 1275867 / 10 ^ 6) ≤
      r1hi * ((6100004 / 10 ^ 7 : ℝ) * ((777726 / 10 ^ 8) ^ 2 - xiExample +
        xiExample * (-b) * (1275867 / 10 ^ 6)))) :
    0 < -num1 cExample xiExample θ ∧ 0 < -denom1 cExample xiExample θ ∧
      r1lo ≤ denom1 cExample xiExample θ / num1 cExample xiExample θ ∧
      denom1 cExample xiExample θ / num1 cExample xiExample θ ≤ r1hi := by
  obtain ⟨hs_lo, hs_hi⟩ := sEx_bounds; obtain ⟨hk1_lo, hk1_hi⟩ := k1Ex_bounds
  obtain ⟨hk2_lo, hk2_hi⟩ := k2Ex_bounds
  have hk1_sq_nn : 0 ≤ kappa1 cExample xiExample ^ 2 := sq_nonneg _
  have hk1_sq_lo : (777726 / 10 ^ 8 : ℝ) ^ 2 < kappa1 cExample xiExample ^ 2 := by nlinarith
  have hk1_sq_hi : kappa1 cExample xiExample ^ 2 < (777728 / 10 ^ 8 : ℝ) ^ 2 := by nlinarith
  have hc2 : 0 < 1 - cExample ^ 2 := by rw [cExample_def]; norm_num
  have hprod_lo : (-b) * (1275867 / 10 ^ 6 : ℝ) < (-θ) * Real.sqrt (2 - cExample ^ 2) := by
    nlinarith [hθ.2]
  have hprod_hi : (-θ) * Real.sqrt (2 - cExample ^ 2) < (-a) * (1275868 / 10 ^ 6 : ℝ) := by
    nlinarith [hθ.1]
  have hbr_pos : 0 < (777726 / 10 ^ 8 : ℝ) ^ 2 - xiExample +
      xiExample * (-b) * (1275867 / 10 ^ 6) := by
    rw [xiExample_def, cExample_def, pExample_def]
    nlinarith [show (0 : ℝ) < (65 / 100000) * (61005 / 100000) ^ 4 / 4 by norm_num]
  have hnum_eq : -num1 cExample xiExample θ = kappa2 cExample xiExample *
      (kappa1 cExample xiExample ^ 2 - xiExample - xiExample * θ * Real.sqrt (2 - cExample ^ 2)) :=
    by rw [num1_def]; ring
  have hden_eq : -denom1 cExample xiExample θ = xiExample * ((-θ) *
      (kappa1 cExample xiExample ^ 2 + (1 - cExample ^ 2)) - Real.sqrt (2 - cExample ^ 2)) := by
    rw [denom1_def]; ring
  have hn_lo : (6100004 / 10 ^ 7 : ℝ) * ((777726 / 10 ^ 8) ^ 2 - xiExample +
      xiExample * (-b) * (1275867 / 10 ^ 6)) < -num1 cExample xiExample θ := by
    rw [hnum_eq]; exact mul_lt_mul' hk2_lo.le
      (by linarith [mul_lt_mul_of_pos_left hprod_lo xiEx_pos]) hbr_pos.le (by positivity)
  have hn_hi : -num1 cExample xiExample θ < (6100005 / 10 ^ 7 : ℝ) *
      ((777728 / 10 ^ 8) ^ 2 - xiExample + xiExample * (-a) * (1275868 / 10 ^ 6)) := by
    rw [hnum_eq]; exact mul_lt_mul' hk2_hi.le
      (by linarith [mul_lt_mul_of_pos_left hprod_hi xiEx_pos])
      (by linarith [mul_lt_mul_of_pos_left hprod_lo xiEx_pos]) (by positivity)
  have hd_lo : xiExample * ((-b) * ((777726 / 10 ^ 8) ^ 2 + (1 - cExample ^ 2)) -
      1275868 / 10 ^ 6) < -denom1 cExample xiExample θ := by
    rw [hden_eq]
    have h1 : (-b) * ((777726 / 10 ^ 8 : ℝ) ^ 2 + (1 - cExample ^ 2)) <
        (-θ) * (kappa1 cExample xiExample ^ 2 + (1 - cExample ^ 2)) :=
      mul_lt_mul' (by linarith [hθ.2]) (by linarith) (by positivity) (by linarith [hθ.2])
    exact mul_lt_mul_of_pos_left (by linarith) xiEx_pos
  have hd_hi : -denom1 cExample xiExample θ < xiExample * ((-a) * ((777728 / 10 ^ 8) ^ 2 +
      (1 - cExample ^ 2)) - 1275867 / 10 ^ 6) := by
    rw [hden_eq]
    have h2 : (-θ) * (kappa1 cExample xiExample ^ 2 + (1 - cExample ^ 2)) <
        (-a) * ((777728 / 10 ^ 8 : ℝ) ^ 2 + (1 - cExample ^ 2)) :=
      mul_lt_mul' (by linarith [hθ.1]) (by linarith) (by positivity) (by linarith [hθ.1])
    exact mul_lt_mul_of_pos_left (by linarith) xiEx_pos
  have hmd_pos := ex_md1_pos hb
  have hn_pos : 0 < -num1 cExample xiExample θ := lt_trans (mul_pos (by norm_num) hbr_pos) hn_lo
  have hr1_hi_pos : 0 ≤ r1hi := by
    have h1 := lt_trans (lt_trans hmd_pos hd_lo) hd_hi
    have h2 : 0 < (6100004 / 10 ^ 7 : ℝ) * ((777726 / 10 ^ 8) ^ 2 - xiExample +
        xiExample * (-b) * (1275867 / 10 ^ 6)) := mul_pos (by norm_num) hbr_pos
    nlinarith
  rw [show denom1 cExample xiExample θ / num1 cExample xiExample θ =
      (-denom1 cExample xiExample θ) / (-num1 cExample xiExample θ) by ring]
  exact ⟨hn_pos, lt_trans hmd_pos hd_lo,
    (le_div_iff₀ hn_pos).mpr (by have := mul_le_mul_of_nonneg_left hn_hi.le hr1lo_nn; linarith),
    (div_le_iff₀ hn_pos).mpr (by have := mul_le_mul_of_nonneg_left hn_lo.le hr1_hi_pos; linarith)⟩

private lemma ratio2_bounds_of_Icc {a b θ : ℝ} (hθ : θ ∈ Set.Icc a b) (hb : b ≤ -21 / 10)
    (r2lo r2hi : ℝ) (hr2lo_nn : 0 ≤ r2lo)
    (hlo : r2lo * ((777728 / 10 ^ 8 : ℝ) * ((6100005 / 10 ^ 7) ^ 2 - xiExample +
        xiExample * (-a) * (1275868 / 10 ^ 6))) ≤
      xiExample * ((-b) * ((6100004 / 10 ^ 7) ^ 2 + (1 - cExample ^ 2)) - 1275868 / 10 ^ 6))
    (hhi : xiExample * ((-a) * ((6100005 / 10 ^ 7) ^ 2 + (1 - cExample ^ 2)) - 1275867 / 10 ^ 6) ≤
      r2hi * ((777726 / 10 ^ 8 : ℝ) * ((6100004 / 10 ^ 7) ^ 2 - xiExample +
        xiExample * (-b) * (1275867 / 10 ^ 6)))) :
    0 < -num2 cExample xiExample θ ∧ 0 < -denom2 cExample xiExample θ ∧
      r2lo ≤ denom2 cExample xiExample θ / num2 cExample xiExample θ ∧
      denom2 cExample xiExample θ / num2 cExample xiExample θ ≤ r2hi := by
  obtain ⟨hs_lo, hs_hi⟩ := sEx_bounds; obtain ⟨hk1_lo, hk1_hi⟩ := k1Ex_bounds
  obtain ⟨hk2_lo, hk2_hi⟩ := k2Ex_bounds
  have hk2_sq_nn : 0 ≤ kappa2 cExample xiExample ^ 2 := sq_nonneg _
  have hk2_sq_lo : (6100004 / 10 ^ 7 : ℝ) ^ 2 < kappa2 cExample xiExample ^ 2 := by nlinarith
  have hk2_sq_hi : kappa2 cExample xiExample ^ 2 < (6100005 / 10 ^ 7 : ℝ) ^ 2 := by nlinarith
  have hc2 : 0 < 1 - cExample ^ 2 := by rw [cExample_def]; norm_num
  have hprod_lo : (-b) * (1275867 / 10 ^ 6 : ℝ) < (-θ) * Real.sqrt (2 - cExample ^ 2) := by
    nlinarith [hθ.2]
  have hprod_hi : (-θ) * Real.sqrt (2 - cExample ^ 2) < (-a) * (1275868 / 10 ^ 6 : ℝ) := by
    nlinarith [hθ.1]
  have hbr_pos : 0 < (6100004 / 10 ^ 7 : ℝ) ^ 2 - xiExample +
      xiExample * (-b) * (1275867 / 10 ^ 6) := by
    rw [xiExample_def, cExample_def, pExample_def]
    nlinarith [show (0 : ℝ) < (65 / 100000) * (61005 / 100000) ^ 4 / 4 by norm_num]
  have hnum_eq : -num2 cExample xiExample θ = kappa1 cExample xiExample *
      (kappa2 cExample xiExample ^ 2 - xiExample - xiExample * θ * Real.sqrt (2 - cExample ^ 2)) :=
    by rw [num2_def]; ring
  have hden_eq : -denom2 cExample xiExample θ = xiExample * ((-θ) *
      (kappa2 cExample xiExample ^ 2 + (1 - cExample ^ 2)) - Real.sqrt (2 - cExample ^ 2)) := by
    rw [denom2_def]; ring
  have hn_lo : (777726 / 10 ^ 8 : ℝ) * ((6100004 / 10 ^ 7) ^ 2 - xiExample +
      xiExample * (-b) * (1275867 / 10 ^ 6)) < -num2 cExample xiExample θ := by
    rw [hnum_eq]; exact mul_lt_mul' hk1_lo.le
      (by linarith [mul_lt_mul_of_pos_left hprod_lo xiEx_pos]) hbr_pos.le (by positivity)
  have hn_hi : -num2 cExample xiExample θ < (777728 / 10 ^ 8 : ℝ) *
      ((6100005 / 10 ^ 7) ^ 2 - xiExample + xiExample * (-a) * (1275868 / 10 ^ 6)) := by
    rw [hnum_eq]; exact mul_lt_mul' hk1_hi.le
      (by linarith [mul_lt_mul_of_pos_left hprod_hi xiEx_pos])
      (by linarith [mul_lt_mul_of_pos_left hprod_lo xiEx_pos]) (by positivity)
  have hd_lo : xiExample * ((-b) * ((6100004 / 10 ^ 7) ^ 2 + (1 - cExample ^ 2)) -
      1275868 / 10 ^ 6) < -denom2 cExample xiExample θ := by
    rw [hden_eq]
    have h1 : (-b) * ((6100004 / 10 ^ 7 : ℝ) ^ 2 + (1 - cExample ^ 2)) <
        (-θ) * (kappa2 cExample xiExample ^ 2 + (1 - cExample ^ 2)) :=
      mul_lt_mul' (by linarith [hθ.2]) (by linarith) (by positivity) (by linarith [hθ.2])
    exact mul_lt_mul_of_pos_left (by linarith) xiEx_pos
  have hd_hi : -denom2 cExample xiExample θ < xiExample * ((-a) * ((6100005 / 10 ^ 7) ^ 2 +
      (1 - cExample ^ 2)) - 1275867 / 10 ^ 6) := by
    rw [hden_eq]
    have h2 : (-θ) * (kappa2 cExample xiExample ^ 2 + (1 - cExample ^ 2)) <
        (-a) * ((6100005 / 10 ^ 7 : ℝ) ^ 2 + (1 - cExample ^ 2)) :=
      mul_lt_mul' (by linarith [hθ.1]) (by linarith) (by positivity) (by linarith [hθ.1])
    exact mul_lt_mul_of_pos_left (by linarith) xiEx_pos
  have hmd_pos := ex_md2_pos hb
  have hn_pos : 0 < -num2 cExample xiExample θ := lt_trans (mul_pos (by norm_num) hbr_pos) hn_lo
  have hr2_hi_pos : 0 ≤ r2hi := by
    have h1 := lt_trans (lt_trans hmd_pos hd_lo) hd_hi
    have h2 : 0 < (777726 / 10 ^ 8 : ℝ) * ((6100004 / 10 ^ 7) ^ 2 - xiExample +
        xiExample * (-b) * (1275867 / 10 ^ 6)) := mul_pos (by norm_num) hbr_pos
    nlinarith
  rw [show denom2 cExample xiExample θ / num2 cExample xiExample θ =
      (-denom2 cExample xiExample θ) / (-num2 cExample xiExample θ) by ring]
  exact ⟨hn_pos, lt_trans hmd_pos hd_lo,
    (le_div_iff₀ hn_pos).mpr (by have := mul_le_mul_of_nonneg_left hn_hi.le hr2lo_nn; linarith),
    (div_le_iff₀ hn_pos).mpr (by have := mul_le_mul_of_nonneg_left hn_lo.le hr2_hi_pos; linarith)⟩

private lemma L1Term_ex_bounds {θ r1lo r1hi : ℝ}
    (hn_pos : 0 < -num1 cExample xiExample θ) (hd_pos : 0 < -denom1 cExample xiExample θ)
    (hr1lo_nn : 0 ≤ r1lo)
    (hr1lo : r1lo ≤ denom1 cExample xiExample θ / num1 cExample xiExample θ)
    (hr1hi : denom1 cExample xiExample θ / num1 cExample xiExample θ ≤ r1hi) :
    1 - arctanPoly 7 r1hi / (3141592 / 10 ^ 6) ≤ L1Term cExample xiExample θ ∧
      L1Term cExample xiExample θ ≤ 1 - arctanPoly 6 r1lo / (3141593 / 10 ^ 6) := by
  rw [L1Term_def, ← num1_def, ← denom1_def]
  have hpos : 0 < denom1 cExample xiExample θ / num1 cExample xiExample θ := by
    rw [show denom1 cExample xiExample θ / num1 cExample xiExample θ =
        (-denom1 cExample xiExample θ) / (-num1 cExample xiExample θ) by ring]
    exact div_pos hd_pos hn_pos
  rw [← inv_div (denom1 cExample xiExample θ) (num1 cExample xiExample θ),
    Real.arctan_inv_of_pos hpos,
    show 1 / 2 + (Real.pi / 2 - Real.arctan (denom1 cExample xiExample θ /
      num1 cExample xiExample θ)) / Real.pi = 1 - Real.arctan (denom1 cExample xiExample θ /
      num1 cExample xiExample θ) / Real.pi by field_simp [Real.pi_ne_zero]; ring]
  have hpi_lo : 3141592 / 10 ^ 6 < Real.pi := by norm_num; linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 10 ^ 6 := by norm_num; linarith [Real.pi_lt_d6]
  have harc_nn := Real.arctan_nonneg.mpr hpos.le
  have harc_lo := (arctanPoly_even_le_arctan (k := 3) hr1lo_nn).trans (Real.arctan_mono hr1lo)
  have harc_hi := (Real.arctan_mono hr1hi).trans
    (arctan_le_arctanPoly_odd (k := 3) (hpos.le.trans hr1hi))
  exact ⟨by linarith [div_le_div₀ (harc_nn.trans harc_hi) harc_hi (by norm_num) hpi_lo.le],
    by linarith [div_le_div₀ harc_nn harc_lo Real.pi_pos hpi_hi.le]⟩

private lemma L2Term_ex_bounds {θ r2lo r2hi : ℝ}
    (hn_pos : 0 < -num2 cExample xiExample θ) (hd_pos : 0 < -denom2 cExample xiExample θ)
    (hr2lo_nn : 0 ≤ r2lo) (hr2lo_le1 : r2lo ≤ 1)
    (hr2lo : r2lo ≤ denom2 cExample xiExample θ / num2 cExample xiExample θ)
    (hr2hi : denom2 cExample xiExample θ / num2 cExample xiExample θ ≤ r2hi) :
    ((6100004 / 10 ^ 7 : ℝ) / (777728 / 10 ^ 8)) * arctanPoly 4 r2lo / (3141593 / 10 ^ 6) ≤
        L2Term cExample xiExample θ ∧ L2Term cExample xiExample θ ≤
        ((6100005 / 10 ^ 7 : ℝ) / (777726 / 10 ^ 8)) * arctanPoly 5 r2hi / (3141592 / 10 ^ 6) := by
  obtain ⟨hk1_lo, hk1_hi⟩ := k1Ex_bounds; obtain ⟨hk2_lo, hk2_hi⟩ := k2Ex_bounds
  have hk2_pos : 0 ≤ kappa2 cExample xiExample := by linarith
  have hk1_pos : 0 < kappa1 cExample xiExample := by linarith
  rw [L2Term_def, ← num2_def, ← denom2_def]
  have hpos : 0 < denom2 cExample xiExample θ / num2 cExample xiExample θ := by
    rw [show denom2 cExample xiExample θ / num2 cExample xiExample θ =
        (-denom2 cExample xiExample θ) / (-num2 cExample xiExample θ) by ring]
    exact div_pos hd_pos hn_pos
  rw [← inv_div (denom2 cExample xiExample θ) (num2 cExample xiExample θ),
    Real.arctan_inv_of_pos hpos,
    show (kappa2 cExample xiExample / kappa1 cExample xiExample) * (1 / 2 -
        (Real.pi / 2 - Real.arctan (denom2 cExample xiExample θ /
          num2 cExample xiExample θ)) / Real.pi) =
        (kappa2 cExample xiExample / kappa1 cExample xiExample) *
          Real.arctan (denom2 cExample xiExample θ / num2 cExample xiExample θ) / Real.pi by
      field_simp [Real.pi_ne_zero]; ring]
  have hpi_lo : 3141592 / 10 ^ 6 < Real.pi := by norm_num; linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 10 ^ 6 := by norm_num; linarith [Real.pi_lt_d6]
  have harc_nn := Real.arctan_nonneg.mpr hpos.le
  have harc_lo := (arctanPoly_even_le_arctan (k := 2) hr2lo_nn).trans (Real.arctan_mono hr2lo)
  have harc_hi := (Real.arctan_mono hr2hi).trans
    (arctan_le_arctanPoly_odd (k := 2) (hpos.le.trans hr2hi))
  have hk_lo := div_le_div₀ hk2_pos hk2_lo.le hk1_pos hk1_hi.le
  have hk_hi := div_le_div₀ (by norm_num : (0 : ℝ) ≤ 6100005 / 10 ^ 7) hk2_hi.le
    (by norm_num) hk1_lo.le
  have hmul_lo := mul_le_mul hk_lo harc_lo (arctanPoly4_nonneg hr2lo_nn hr2lo_le1)
    (div_nonneg hk2_pos hk1_pos.le)
  have hmul_hi := mul_le_mul hk_hi harc_hi harc_nn (by norm_num)
  exact ⟨div_le_div₀ (mul_nonneg (div_nonneg hk2_pos hk1_pos.le) harc_nn)
      hmul_lo Real.pi_pos hpi_hi.le,
    div_le_div₀ (mul_nonneg (by norm_num) (harc_nn.trans harc_hi))
      hmul_hi (by norm_num) hpi_lo.le⟩

private lemma Lfun_gt_ex_pt (a r1hi r2lo : ℝ) {k : ℕ} (ha_ge : -30 ≤ a) (ha : a ≤ -21 / 10)
    (hr2lo_nn : 0 ≤ r2lo) (hr2lo_le1 : r2lo ≤ 1)
    (h1hi : xiExample * ((-a) * ((777728 / 10 ^ 8) ^ 2 + (1 - cExample ^ 2)) - 1275867 / 10 ^ 6) ≤
      r1hi * ((6100004 / 10 ^ 7 : ℝ) * ((777726 / 10 ^ 8) ^ 2 - xiExample +
        xiExample * (-a) * (1275867 / 10 ^ 6))))
    (h2lo : r2lo * ((777728 / 10 ^ 8 : ℝ) * ((6100005 / 10 ^ 7) ^ 2 - xiExample +
        xiExample * (-a) * (1275868 / 10 ^ 6))) ≤
      xiExample * ((-a) * ((6100004 / 10 ^ 7) ^ 2 + (1 - cExample ^ 2)) - 1275868 / 10 ^ 6))
    (hcheck : (k : ℝ) < (1 - arctanPoly 7 r1hi / (3141592 / 10 ^ 6)) +
      ((6100004 / 10 ^ 7 : ℝ) / (777728 / 10 ^ 8)) * arctanPoly 4 r2lo / (3141593 / 10 ^ 6)) :
    (k : ℝ) < Lfun cExample pExample a := by
  have ha_mem : a ∈ Set.Icc a a := ⟨le_rfl, le_rfl⟩
  obtain ⟨hn1, hd1, _, hr1hi⟩ := ratio1_bounds_of_Icc ha_mem ha 0 r1hi le_rfl
    (by rw [zero_mul]; exact (ex_md1_pos ha).le) h1hi
  have hr2_ub : xiExample * ((-a) * ((6100005 / 10 ^ 7 : ℝ) ^ 2 + (1 - cExample ^ 2)) -
      1275867 / 10 ^ 6) ≤ (1 : ℝ) * ((777726 / 10 ^ 8 : ℝ) * ((6100004 / 10 ^ 7) ^ 2 - xiExample +
        xiExample * (-a) * (1275867 / 10 ^ 6))) := by
    rw [xiExample_def, cExample_def, pExample_def]
    have h30 : (65 / 100000 * (61005 / 100000) ^ 4 / 4 : ℝ) *
        (30 * ((6100005 / 10 ^ 7) ^ 2 + (1 - (61005 / 100000) ^ 2)) - 1275867 / 10 ^ 6) ≤
        1 * ((777726 / 10 ^ 8 : ℝ) * ((6100004 / 10 ^ 7) ^ 2 -
          65 / 100000 * (61005 / 100000) ^ 4 / 4 +
          (65 / 100000 * (61005 / 100000) ^ 4 / 4) * 30 * (1275867 / 10 ^ 6))) := by norm_num
    have hc := mul_nonneg (by linarith : 0 ≤ 30 + a) (by norm_num :
      0 ≤ (65 / 100000 * (61005 / 100000) ^ 4 / 4 : ℝ) * ((6100005 / 10 ^ 7) ^ 2 +
        (1 - (61005 / 100000) ^ 2) - (777726 / 10 ^ 8) * (1275867 / 10 ^ 6)))
    linarith
  obtain ⟨hn2, hd2, hr2lo, _⟩ := ratio2_bounds_of_Icc ha_mem ha r2lo 1 hr2lo_nn h2lo hr2_ub
  have hpos1 : 0 ≤ denom1 cExample xiExample a / num1 cExample xiExample a := by
    rw [show denom1 cExample xiExample a / num1 cExample xiExample a =
        (-denom1 cExample xiExample a) / (-num1 cExample xiExample a) by ring]
    exact (div_pos hd1 hn1).le
  have h1 := (L1Term_ex_bounds hn1 hd1 hpos1 le_rfl hr1hi).1
  have h2 := (L2Term_ex_bounds hn2 hd2 hr2lo_nn hr2lo_le1 hr2lo le_rfl).1
  rw [Lfun_def, ← xiExample_def, Lxi_def]; linarith

private lemma Lfun_lt_ex_pt (b r1lo r2hi : ℝ) {k : ℕ} (hb : b ≤ -21 / 10) (hr1lo_nn : 0 ≤ r1lo)
    (h1lo : r1lo * ((6100005 / 10 ^ 7 : ℝ) * ((777728 / 10 ^ 8) ^ 2 - xiExample +
        xiExample * (-b) * (1275868 / 10 ^ 6))) ≤
      xiExample * ((-b) * ((777726 / 10 ^ 8) ^ 2 + (1 - cExample ^ 2)) - 1275868 / 10 ^ 6))
    (h2hi : xiExample * ((-b) * ((6100005 / 10 ^ 7) ^ 2 + (1 - cExample ^ 2)) - 1275867 / 10 ^ 6) ≤
      r2hi * ((777726 / 10 ^ 8 : ℝ) * ((6100004 / 10 ^ 7) ^ 2 - xiExample +
        xiExample * (-b) * (1275867 / 10 ^ 6))))
    (hcheck : (1 - arctanPoly 6 r1lo / (3141593 / 10 ^ 6)) +
      ((6100005 / 10 ^ 7 : ℝ) / (777726 / 10 ^ 8)) * arctanPoly 5 r2hi / (3141592 / 10 ^ 6) <
      (k : ℝ)) :
    Lfun cExample pExample b < (k : ℝ) := by
  have hb_mem : b ∈ Set.Icc b b := ⟨le_rfl, le_rfl⟩
  have hr1_ub : xiExample * ((-b) * ((777728 / 10 ^ 8 : ℝ) ^ 2 + (1 - cExample ^ 2)) -
      1275867 / 10 ^ 6) ≤ (1 : ℝ) * ((6100004 / 10 ^ 7 : ℝ) * ((777726 / 10 ^ 8) ^ 2 - xiExample +
        xiExample * (-b) * (1275867 / 10 ^ 6))) := by
    rw [xiExample_def, cExample_def, pExample_def]
    have h21 : (65 / 100000 * (61005 / 100000) ^ 4 / 4 : ℝ) *
        ((21 / 10) * ((777728 / 10 ^ 8) ^ 2 + (1 - (61005 / 100000) ^ 2)) - 1275867 / 10 ^ 6) ≤
        1 * ((6100004 / 10 ^ 7 : ℝ) * ((777726 / 10 ^ 8) ^ 2 -
          65 / 100000 * (61005 / 100000) ^ 4 / 4 +
          (65 / 100000 * (61005 / 100000) ^ 4 / 4) * (21 / 10) * (1275867 / 10 ^ 6))) := by
      norm_num
    have hc := mul_nonneg (by linarith : 0 ≤ (-b) - 21 / 10) (by norm_num :
      0 ≤ (65 / 100000 * (61005 / 100000) ^ 4 / 4 : ℝ) * ((6100004 / 10 ^ 7) * (1275867 / 10 ^ 6) -
        ((777728 / 10 ^ 8) ^ 2 + (1 - (61005 / 100000) ^ 2))))
    linarith
  obtain ⟨hn1, hd1, hr1lo, _⟩ := ratio1_bounds_of_Icc hb_mem hb r1lo 1 hr1lo_nn h1lo hr1_ub
  obtain ⟨hn2, hd2, _, hr2hi⟩ := ratio2_bounds_of_Icc hb_mem hb 0 r2hi le_rfl
    (by rw [zero_mul]; exact (ex_md2_pos hb).le) h2hi
  have hpos2 : 0 ≤ denom2 cExample xiExample b / num2 cExample xiExample b := by
    rw [show denom2 cExample xiExample b / num2 cExample xiExample b =
        (-denom2 cExample xiExample b) / (-num2 cExample xiExample b) by ring]
    exact (div_pos hd2 hn2).le
  have h1 := (L1Term_ex_bounds hn1 hd1 hr1lo_nn hr1lo le_rfl).2
  have h2 := (L2Term_ex_bounds hn2 hd2 le_rfl zero_le_one hpos2 hr2hi).2
  rw [Lfun_def, ← xiExample_def, Lxi_def]; linarith

private lemma Lfun_at_example_neg_295_lt_seven : Lfun cExample pExample (-295 / 10) < 7 :=
  Lfun_lt_ex_pt (-295 / 10) (7189 / 10000) (2191 / 10000) (by norm_num) (by norm_num)
    (by rw [xiExample_def, cExample_def, pExample_def]; norm_num)
    (by rw [xiExample_def, cExample_def, pExample_def]; norm_num)
    (by rw [arctanPoly6_eq, arctanPoly5_eq]; norm_num)

private lemma L2Term_at_example_neg_21_lt_one : L2Term cExample xiExample (-21 / 10) < 1 := by
  have hθ : (-21 / 10 : ℝ) ∈ Set.Icc (-21 / 10) (-21 / 10) := ⟨le_rfl, le_rfl⟩
  obtain ⟨hn2, hd2, _, hr2hi⟩ := ratio2_bounds_of_Icc hθ le_rfl 0 (7 / 1000) le_rfl
    (by rw [xiExample_def, cExample_def, pExample_def]; norm_num)
    (by rw [xiExample_def, cExample_def, pExample_def]; norm_num)
  have hpos : 0 ≤ denom2 cExample xiExample (-21 / 10) / num2 cExample xiExample (-21 / 10) := by
    rw [show denom2 cExample xiExample (-21 / 10) / num2 cExample xiExample (-21 / 10) =
        (-denom2 cExample xiExample (-21 / 10)) / (-num2 cExample xiExample (-21 / 10)) by ring]
    exact (div_pos hd2 hn2).le
  have hle := (L2Term_ex_bounds hn2 hd2 le_rfl zero_le_one hpos hr2hi).2
  have hval : ((6100005 / 10 ^ 7 : ℝ) / (777726 / 10 ^ 8)) *
      arctanPoly 5 (7 / 1000) / (3141592 / 10 ^ 6) < 1 := by rw [arctanPoly5_eq]; norm_num
  linarith

private lemma gamma_delta_bounds_of_Icc {a b θ γ δ : ℝ} (hθ : θ ∈ Set.Icc a b) (hb : b < 0)
    (hγ : γ = -Real.sqrt (gammaSq cExample xiExample θ))
    (hδ : δ = Real.sqrt (deltaSq cExample xiExample θ) ∨
      δ = -Real.sqrt (deltaSq cExample xiExample θ))
    (glo ghi dhi : ℝ) (hglo_nn : 0 ≤ glo) (hghi_pos : 0 < ghi) (hdhi_pos : 0 < dhi)
    (hglo_sq : glo ^ 2 * (xiExample * (cExample ^ 4 - 4 * xiExample) *
        (cExample ^ 2 - cExample ^ 2 * (999674947 / 10 ^ 9))) <
      (1 - xiExample) * (cExample ^ 2 + cExample ^ 2 * (999674947 / 10 ^ 9) +
        2 * b ^ 2 * xiExample))
    (hghi_sq : (1 - xiExample) * (cExample ^ 2 + cExample ^ 2 * (999674948 / 10 ^ 9) +
        2 * a ^ 2 * xiExample) <
      ghi ^ 2 * (xiExample * (cExample ^ 4 - 4 * xiExample) *
        (cExample ^ 2 - cExample ^ 2 * (999674948 / 10 ^ 9))))
    (hdhi_sq : (1 - xiExample) * (cExample ^ 2 - cExample ^ 2 * (999674947 / 10 ^ 9) +
        2 * a ^ 2 * xiExample) <
      dhi ^ 2 * (xiExample * (cExample ^ 4 - 4 * xiExample) *
        (cExample ^ 2 + cExample ^ 2 * (999674947 / 10 ^ 9)))) :
    glo < |γ| ∧ |γ| < ghi ∧ |δ| < dhi := by
  obtain ⟨hd_lo, hd_hi⟩ := discEx_bounds
  have hθ2_lo : b ^ 2 ≤ θ ^ 2 := by nlinarith [hθ.2]
  have hθ2_hi : θ ^ 2 ≤ a ^ 2 := by nlinarith [hθ.1, hθ.2]
  have h1xi : 0 < 1 - xiExample := by rw [xiExample_def, cExample_def, pExample_def]; norm_num
  have hdisc_sq : 0 < cExample ^ 4 - 4 * xiExample := by
    rw [xiExample_def, cExample_def, pExample_def]; norm_num
  have hxi_disc : 0 ≤ xiExample * (cExample ^ 4 - 4 * xiExample) := (mul_pos xiEx_pos hdisc_sq).le
  have hcd_pos_hi : 0 < cExample ^ 2 - cExample ^ 2 * (999674948 / 10 ^ 9 : ℝ) := by
    rw [cExample_def]; norm_num
  have hcd_pos : 0 < cExample ^ 2 - Real.sqrt (cExample ^ 4 - 4 * xiExample) := by linarith
  have hγ_abs : |γ| = Real.sqrt (gammaSq cExample xiExample θ) := by
    rw [hγ, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hδ_abs : |δ| = Real.sqrt (deltaSq cExample xiExample θ) := by
    rcases hδ with rfl | rfl
    · exact abs_of_nonneg (Real.sqrt_nonneg _)
    · rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hγ_sq_eq : gammaSq cExample xiExample θ =
      (1 - xiExample) * (cExample ^ 2 + Real.sqrt (cExample ^ 4 - 4 * xiExample) +
        2 * θ ^ 2 * xiExample) / (xiExample * (cExample ^ 4 - 4 * xiExample) *
        (cExample ^ 2 - Real.sqrt (cExample ^ 4 - 4 * xiExample))) := by
    rw [gammaSq_def,
      show (xiExample - 1) * (cExample ^ 2 + Real.sqrt (cExample ^ 4 - 4 * xiExample) +
          2 * θ ^ 2 * xiExample) = -((1 - xiExample) * (cExample ^ 2 +
          Real.sqrt (cExample ^ 4 - 4 * xiExample) + 2 * θ ^ 2 * xiExample)) by ring,
      show xiExample * (cExample ^ 4 - 4 * xiExample) * (-cExample ^ 2 +
          Real.sqrt (cExample ^ 4 - 4 * xiExample)) = -(xiExample * (cExample ^ 4 - 4 * xiExample) *
          (cExample ^ 2 - Real.sqrt (cExample ^ 4 - 4 * xiExample))) by ring, neg_div_neg_eq]
  have hδ_sq_eq : deltaSq cExample xiExample θ =
      (1 - xiExample) * (cExample ^ 2 - Real.sqrt (cExample ^ 4 - 4 * xiExample) +
        2 * θ ^ 2 * xiExample) / (xiExample * (cExample ^ 4 - 4 * xiExample) *
        (cExample ^ 2 + Real.sqrt (cExample ^ 4 - 4 * xiExample))) := by
    rw [deltaSq_def, show (xiExample - 1) * (-cExample ^ 2 +
        Real.sqrt (cExample ^ 4 - 4 * xiExample) - 2 * θ ^ 2 * xiExample) =
      (1 - xiExample) * (cExample ^ 2 - Real.sqrt (cExample ^ 4 - 4 * xiExample) +
        2 * θ ^ 2 * xiExample) by ring]
  have h2b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ2_lo zero_le_two) xiEx_pos.le
  have h2a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ2_hi zero_le_two) xiEx_pos.le
  rw [hγ_abs, hδ_abs]
  refine ⟨rat_lt_sqrt hglo_nn ?_, sqrt_lt_rat hghi_pos ?_, sqrt_lt_rat hdhi_pos ?_⟩
  · rw [hγ_sq_eq, lt_div_iff₀ (mul_pos (mul_pos xiEx_pos hdisc_sq) hcd_pos)]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith :
      cExample ^ 2 - Real.sqrt (cExample ^ 4 - 4 * xiExample) ≤
        cExample ^ 2 - cExample ^ 2 * (999674947 / 10 ^ 9)) hxi_disc) (sq_nonneg glo)
    have h2 := mul_le_mul_of_nonneg_left (by linarith :
      cExample ^ 2 + cExample ^ 2 * (999674947 / 10 ^ 9) + 2 * b ^ 2 * xiExample ≤
        cExample ^ 2 + Real.sqrt (cExample ^ 4 - 4 * xiExample) + 2 * θ ^ 2 * xiExample) h1xi.le
    linarith
  · rw [hγ_sq_eq, div_lt_iff₀ (mul_pos (mul_pos xiEx_pos hdisc_sq) hcd_pos)]
    have h1 := mul_le_mul_of_nonneg_left (by linarith :
      cExample ^ 2 + Real.sqrt (cExample ^ 4 - 4 * xiExample) + 2 * θ ^ 2 * xiExample ≤
        cExample ^ 2 + cExample ^ 2 * (999674948 / 10 ^ 9) + 2 * a ^ 2 * xiExample) h1xi.le
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith :
      cExample ^ 2 - cExample ^ 2 * (999674948 / 10 ^ 9) ≤
        cExample ^ 2 - Real.sqrt (cExample ^ 4 - 4 * xiExample)) hxi_disc) (sq_nonneg ghi)
    linarith
  · rw [hδ_sq_eq, div_lt_iff₀ (mul_pos (mul_pos xiEx_pos hdisc_sq) (by positivity))]
    have h1 := mul_le_mul_of_nonneg_left (by linarith :
      cExample ^ 2 - Real.sqrt (cExample ^ 4 - 4 * xiExample) + 2 * θ ^ 2 * xiExample ≤
        cExample ^ 2 - cExample ^ 2 * (999674947 / 10 ^ 9) + 2 * a ^ 2 * xiExample) h1xi.le
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith :
      cExample ^ 2 + cExample ^ 2 * (999674947 / 10 ^ 9) ≤
        cExample ^ 2 + Real.sqrt (cExample ^ 4 - 4 * xiExample)) hxi_disc) (sq_nonneg dhi)
    linarith

private lemma exists_band_wave_trough
    {b θ γ δ Δ glo ghi dhi r2lo_b r2hi_a u_lo : ℝ}
    (hb_top : θ ≤ b) (hΔ : 0 < Δ) (hglo_nn : 0 ≤ glo) (hghi_pos : 0 < ghi)
    (hdhi_pos : 0 < dhi) (hr2lo_nn : 0 ≤ r2lo_b) (hr2lo_le1 : r2lo_b ≤ 1)
    (hu_pi : -(3141592 / 10 ^ 6) / 2 < u_lo)
    (hγ_eq : γ = -Real.sqrt (gammaSq cExample xiExample θ))
    (hm0 : z2Profile cExample xiExample γ δ (t1Param cExample xiExample θ) = -1)
    (hm1 : deriv (z2Profile cExample xiExample γ δ) (t1Param cExample xiExample θ) = θ)
    (hn2 : 0 < -num2 cExample xiExample θ) (hd2 : 0 < -denom2 cExample xiExample θ)
    (hr2_lo : r2lo_b ≤ denom2 cExample xiExample θ / num2 cExample xiExample θ)
    (hr2_hi : denom2 cExample xiExample θ / num2 cExample xiExample θ ≤ r2hi_a)
    (hglo : glo < |γ|) (hghi : |γ| < ghi) (hdhi : |δ| < dhi)
    (ht1_hi : -arctanPoly 4 r2lo_b / (777728 / 10 ^ 8) + Δ ≤ 0)
    (hu_lo : u_lo ≤ (777728 / 10 ^ 8) * (-arctanPoly 5 r2hi_a / (777726 / 10 ^ 8) + Δ))
    (hcond2 : b + (ghi * (777728 / 10 ^ 8) ^ 2 + dhi * (6100005 / 10 ^ 7) ^ 2) * Δ < 0)
    (hcond3 : -glo * (1 - u_lo ^ 2 / 2 + u_lo ^ 4 / 24 - u_lo ^ 6 / 720) + dhi +
      (1 - xiExample) / xiExample < -1) :
    ∀ t ∈ Set.Icc (t1Param cExample xiExample θ) 0,
      t ≠ t1Param cExample xiExample θ → z2Profile cExample xiExample γ δ t < -1 := by
  let t₁ := t1Param cExample xiExample θ
  obtain ⟨hk1_lo, hk1_hi⟩ := k1Ex_bounds
  obtain ⟨hk2_lo, hk2_hi⟩ := k2Ex_bounds
  have hk1_pos : 0 < kappa1 cExample xiExample := kappa1_pos xiEx_pos xiEx_lt.le
  have hk2_nn : 0 ≤ kappa2 cExample xiExample := (kappa2_pos (ξ := xiExample) cEx_pos.ne').le
  have ht1_eq_neg : t₁ = -Real.arctan (denom2 cExample xiExample θ /
      num2 cExample xiExample θ) / kappa1 cExample xiExample := by
    dsimp only [t₁]; rw [t1Param_def, ← num2_def, ← denom2_def]
    have hpos : 0 < denom2 cExample xiExample θ / num2 cExample xiExample θ := by
      rw [show denom2 cExample xiExample θ / num2 cExample xiExample θ =
          (-denom2 cExample xiExample θ) / (-num2 cExample xiExample θ) by ring]
      exact div_pos hd2 hn2
    rw [← inv_div (denom2 cExample xiExample θ) (num2 cExample xiExample θ),
      Real.arctan_inv_of_pos hpos]; field_simp [hk1_pos.ne']; ring
  have harc_lo := (arctanPoly_even_le_arctan (k := 2) hr2lo_nn).trans (Real.arctan_mono hr2_lo)
  have harc_hi := (Real.arctan_mono hr2_hi).trans
    (arctan_le_arctanPoly_odd (k := 2) (hr2lo_nn.trans (hr2_lo.trans hr2_hi)))
  have harc_nn := arctanPoly4_nonneg hr2lo_nn hr2lo_le1
  have ht1_le : t₁ ≤ -arctanPoly 4 r2lo_b / (777728 / 10 ^ 8) := by
    rw [ht1_eq_neg, neg_div, neg_div]
    linarith [div_le_div₀ (harc_nn.trans harc_lo) harc_lo hk1_pos hk1_hi.le]
  have ht1_ge : -arctanPoly 5 r2hi_a / (777726 / 10 ^ 8) ≤ t₁ := by
    rw [ht1_eq_neg, neg_div, neg_div]
    linarith [div_le_div₀ ((harc_nn.trans harc_lo).trans harc_hi) harc_hi (by norm_num) hk1_lo.le]
  have h1a : t₁ + Δ ≤ 0 := by linarith
  have hk1_u_ge : u_lo ≤ kappa1 cExample xiExample * (t₁ + Δ) := by
    have hstep1 := mul_le_mul_of_nonpos_right hk1_hi.le (by linarith :
      -arctanPoly 5 r2hi_a / (777726 / 10 ^ 8) + Δ ≤ 0)
    have hstep2 := mul_le_mul_of_nonneg_left (by linarith :
      -arctanPoly 5 r2hi_a / (777726 / 10 ^ 8) + Δ ≤ t₁ + Δ) hk1_pos.le
    linarith
  have hpi_lo : 3141592 / 10 ^ 6 < Real.pi := by norm_num; linarith [Real.pi_gt_d6]
  have h1b : -Real.pi / 2 < kappa1 cExample xiExample * (t₁ + Δ) := by linarith
  have h2_bound : b + (|γ| * kappa1 cExample xiExample ^ 2 +
      |δ| * kappa2 cExample xiExample ^ 2) * Δ < 0 := by
    have hsq1 : kappa1 cExample xiExample ^ 2 ≤ (777728 / 10 ^ 8 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hk1_pos.le hk1_hi.le 2
    have hsq2 : kappa2 cExample xiExample ^ 2 ≤ (6100005 / 10 ^ 7 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hk2_nn hk2_hi.le 2
    have hm1' : |γ| * kappa1 cExample xiExample ^ 2 ≤ ghi * (777728 / 10 ^ 8 : ℝ) ^ 2 :=
      mul_le_mul hghi.le hsq1 (sq_nonneg _) hghi_pos.le
    have hm2' : |δ| * kappa2 cExample xiExample ^ 2 ≤ dhi * (6100005 / 10 ^ 7 : ℝ) ^ 2 :=
      mul_le_mul hdhi.le hsq2 (sq_nonneg _) hdhi_pos.le
    linarith [mul_le_mul_of_nonneg_right (add_le_add hm1' hm2') hΔ.le]
  have hcos_ge : 1 - u_lo ^ 2 / 2 + u_lo ^ 4 / 24 - u_lo ^ 6 / 720 ≤
      Real.cos (kappa1 cExample xiExample * (t₁ + Δ)) := by
    have hcos_le : Real.cos u_lo ≤ Real.cos (kappa1 cExample xiExample * (t₁ + Δ)) := by
      rw [← Real.cos_neg u_lo, ← Real.cos_neg (kappa1 cExample xiExample * (t₁ + Δ))]
      exact Real.cos_le_cos_of_nonneg_of_le_pi
        (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hk1_pos.le h1a))
        (by linarith [Real.pi_pos]) (by linarith)
    exact (poly6_le_cos u_lo).trans hcos_le
  have hcos_nn : 0 ≤ Real.cos (kappa1 cExample xiExample * (t₁ + Δ)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith,
      by linarith [mul_nonpos_of_nonneg_of_nonpos hk1_pos.le h1a, Real.pi_pos]⟩
  have h3_bound : -|γ| * Real.cos (kappa1 cExample xiExample * (t₁ + Δ)) + |δ| +
      (1 - xiExample) / xiExample < -1 := by
    have hmul : glo * (1 - u_lo ^ 2 / 2 + u_lo ^ 4 / 24 - u_lo ^ 6 / 720) ≤
        |γ| * Real.cos (kappa1 cExample xiExample * (t₁ + Δ)) := by
      rcases le_or_gt 0 (1 - u_lo ^ 2 / 2 + u_lo ^ 4 / 24 - u_lo ^ 6 / 720) with h0 | h0
      · exact mul_le_mul hglo.le hcos_ge h0 (abs_nonneg _)
      · exact (mul_nonpos_of_nonneg_of_nonpos hglo_nn h0.le).trans
          (mul_nonneg (abs_nonneg _) hcos_nn)
    linarith
  exact z2Profile_lt_neg_one_of_bounds (a := θ) (b := b) hk1_pos
    (by rw [hγ_eq]; linarith [Real.sqrt_nonneg (gammaSq cExample xiExample θ)])
    ⟨le_rfl, hb_top⟩ hm0 hm1 hΔ h1b h2_bound h3_bound

private lemma exists_band_wave_helper
    (a b Δ glo ghi dhi r1hi_a r2lo_a r1lo_b r2hi_b r2lo_b r2hi_a u_lo : ℝ) (k : ℕ)
    (hbounds : -286 / 10 ≤ a ∧ a ≤ b ∧ b ≤ -71 / 10 ∧ 0 < Δ ∧ 0 ≤ glo ∧ 0 < ghi ∧ 0 < dhi ∧
      0 ≤ r2lo_a ∧ r2lo_a ≤ 1 ∧ 0 ≤ r1lo_b ∧ 0 ≤ r2lo_b ∧ r2lo_b ≤ 1 ∧
      -(3141592 / 10 ^ 6) / 2 < u_lo ∧ u_lo ≤ 0)
    (hchecks :
      (xiExample * ((-a) * ((777728 / 10 ^ 8) ^ 2 + (1 - cExample ^ 2)) - 1275867 / 10 ^ 6) ≤
        r1hi_a * ((6100004 / 10 ^ 7 : ℝ) * ((777726 / 10 ^ 8) ^ 2 - xiExample +
          xiExample * (-a) * (1275867 / 10 ^ 6)))) ∧
      (r2lo_a * ((777728 / 10 ^ 8 : ℝ) * ((6100005 / 10 ^ 7) ^ 2 - xiExample +
          xiExample * (-a) * (1275868 / 10 ^ 6))) ≤
        xiExample * ((-a) * ((6100004 / 10 ^ 7) ^ 2 + (1 - cExample ^ 2)) - 1275868 / 10 ^ 6)) ∧
      ((k : ℝ) < (1 - arctanPoly 7 r1hi_a / (3141592 / 10 ^ 6)) +
        ((6100004 / 10 ^ 7 : ℝ) / (777728 / 10 ^ 8)) * arctanPoly 4 r2lo_a / (3141593 / 10 ^ 6)) ∧
      (r1lo_b * ((6100005 / 10 ^ 7 : ℝ) * ((777728 / 10 ^ 8) ^ 2 - xiExample +
          xiExample * (-b) * (1275868 / 10 ^ 6))) ≤
        xiExample * ((-b) * ((777726 / 10 ^ 8) ^ 2 + (1 - cExample ^ 2)) - 1275868 / 10 ^ 6)) ∧
      (xiExample * ((-b) * ((6100005 / 10 ^ 7) ^ 2 + (1 - cExample ^ 2)) - 1275867 / 10 ^ 6) ≤
        r2hi_b * ((777726 / 10 ^ 8 : ℝ) * ((6100004 / 10 ^ 7) ^ 2 - xiExample +
          xiExample * (-b) * (1275867 / 10 ^ 6)))) ∧
      ((1 - arctanPoly 6 r1lo_b / (3141593 / 10 ^ 6)) +
        ((6100005 / 10 ^ 7 : ℝ) / (777726 / 10 ^ 8)) * arctanPoly 5 r2hi_b / (3141592 / 10 ^ 6) <
        (k : ℝ)) ∧
      (r2lo_b * ((777728 / 10 ^ 8 : ℝ) * ((6100005 / 10 ^ 7) ^ 2 - xiExample +
          xiExample * (-a) * (1275868 / 10 ^ 6))) ≤
        xiExample * ((-b) * ((6100004 / 10 ^ 7) ^ 2 + (1 - cExample ^ 2)) - 1275868 / 10 ^ 6)) ∧
      (xiExample * ((-a) * ((6100005 / 10 ^ 7) ^ 2 + (1 - cExample ^ 2)) - 1275867 / 10 ^ 6) ≤
        r2hi_a * ((777726 / 10 ^ 8 : ℝ) * ((6100004 / 10 ^ 7) ^ 2 - xiExample +
          xiExample * (-b) * (1275867 / 10 ^ 6)))) ∧
      (glo ^ 2 * (xiExample * (cExample ^ 4 - 4 * xiExample) *
          (cExample ^ 2 - cExample ^ 2 * (999674947 / 10 ^ 9))) <
        (1 - xiExample) * (cExample ^ 2 + cExample ^ 2 * (999674947 / 10 ^ 9) +
          2 * b ^ 2 * xiExample)) ∧
      ((1 - xiExample) * (cExample ^ 2 + cExample ^ 2 * (999674948 / 10 ^ 9) +
          2 * a ^ 2 * xiExample) <
        ghi ^ 2 * (xiExample * (cExample ^ 4 - 4 * xiExample) *
          (cExample ^ 2 - cExample ^ 2 * (999674948 / 10 ^ 9)))) ∧
      ((1 - xiExample) * (cExample ^ 2 - cExample ^ 2 * (999674947 / 10 ^ 9) +
          2 * a ^ 2 * xiExample) <
        dhi ^ 2 * (xiExample * (cExample ^ 4 - 4 * xiExample) *
          (cExample ^ 2 + cExample ^ 2 * (999674947 / 10 ^ 9)))) ∧
      (-arctanPoly 4 r2lo_b / (777728 / 10 ^ 8) + Δ ≤ 0) ∧
      (u_lo ≤ (777728 / 10 ^ 8) * (-arctanPoly 5 r2hi_a / (777726 / 10 ^ 8) + Δ)) ∧
      (b + (ghi * (777728 / 10 ^ 8) ^ 2 + dhi * (6100005 / 10 ^ 7) ^ 2) * Δ < 0) ∧
      (-glo * (1 - u_lo ^ 2 / 2 + u_lo ^ 4 / 24 - u_lo ^ 6 / 720) + dhi +
        (1 - xiExample) / xiExample < -1)) :
    ∃ θ ∈ Set.Icc a b, ∃ w : ℝ → ℝ, IsEvenOneTroughedWave cExample xiExample w ∧
      (∃ t₁ < 0, w t₁ = -1 ∧ deriv w t₁ = θ) ∧ Lfun cExample pExample θ = k := by
  rcases hbounds with ⟨ha_min, hab, hb_top, hΔ, hglo_nn, hghi_pos, hdhi_pos, hr2a_nn, hr2a_le1,
    hr1b_nn, hr2lo_nn, hr2lo_le1, hu_pi, hu_neg⟩
  rcases hchecks with ⟨h1hi_a, h2lo_a, hLa_chk, h1lo_b, h2hi_b, hLb_chk, h2lo, h2hi, hglo_sq,
    hghi_sq, hdhi_sq, ht1_hi, hu_lo, hcond2, hcond3⟩
  have hLa := Lfun_gt_ex_pt a r1hi_a r2lo_a (by linarith) (by linarith) hr2a_nn hr2a_le1
    h1hi_a h2lo_a hLa_chk
  have hLb := Lfun_lt_ex_pt b r1lo_b r2hi_b (by linarith) hr1b_nn h1lo_b h2hi_b hLb_chk
  have hb_th1 : b < theta1 cExample pExample := lt_of_le_of_lt (by linarith) theta1_gt_at_example
  obtain ⟨θ, hθ_mem, hLθ⟩ := exists_Lfun_root_in_Icc cEx_pos cEx_sq_lt_two pEx_pos pEx_lt_one
    p0_at_example_lt hab hb_th1 hLa.le hLb.le
  have hθ_gt_min : thetaMin cExample < θ :=
    lt_of_lt_of_le thetaMin_lt_at_example (by linarith [hθ_mem.1])
  have hθ_lt_th1 : θ < theta1 cExample pExample := lt_of_le_of_lt hθ_mem.2 hb_th1
  have h12 := theta1_lt_theta2_of_p_gt_p0 cEx_pos cEx_sq_lt_two pEx_lt_one p0_at_example_lt
  obtain ⟨γ, δ, hγ_eq, hδ_eq, hm0, hm1, hm2, hm3, hz1_gt⟩ :=
    gluedWave_matching_of_L_eq cEx_pos cEx_sq_lt_two pEx_pos pEx_lt_one
      ⟨hθ_gt_min, lt_trans hθ_lt_th1 h12⟩ hθ_lt_th1.ne hLθ
  rw [← xiExample_def] at hγ_eq hδ_eq hm0 hm1 hm2 hm3 hz1_gt
  let t₁ := t1Param cExample xiExample θ
  have ht₁_neg : t₁ < 0 := (t1Param_mem_Ioo xiEx_pos xiEx_lt.le θ).2
  obtain ⟨hn2, hd2, hr2_lo, hr2_hi⟩ :=
    ratio2_bounds_of_Icc hθ_mem (by linarith) r2lo_b r2hi_a hr2lo_nn h2lo h2hi
  obtain ⟨hglo, hghi, hdhi⟩ := gamma_delta_bounds_of_Icc hθ_mem (by linarith) hγ_eq hδ_eq
    glo ghi dhi hglo_nn hghi_pos hdhi_pos hglo_sq hghi_sq hdhi_sq
  have hz2_lt := exists_band_wave_trough hθ_mem.2 hΔ hglo_nn hghi_pos hdhi_pos
    hr2lo_nn hr2lo_le1 hu_pi hγ_eq hm0 hm1 hn2 hd2 hr2_lo hr2_hi hglo hghi hdhi
    ht1_hi hu_lo hcond2 hcond3
  let w := gluedWave cExample xiExample t₁ θ γ δ
  have hw := isEvenOneTroughedWave_gluedWave cEx_sq_lt_two xiEx_pos xiEx_lt ht₁_neg
    hm0 hm1 hm2 hm3 hz1_gt hz2_lt
  have hwt1 : w t₁ = -1 := by
    dsimp only [w]; simp only [gluedWave_def, le_rfl, ↓reduceIte, z1Profile_self]
  have hwderiv : deriv w t₁ = θ := by
    have hEqOn : Set.EqOn w (z1Profile cExample t₁ θ) (Set.Iic t₁) := fun t (ht : t ≤ t₁) ↦ by
      dsimp only [w]; simp only [gluedWave_def, ht, ↓reduceIte]
    have hwithin := derivWithin_congr hEqOn (hEqOn le_rfl)
    have hd1 := (hw.1.1.differentiable (by norm_num) t₁).derivWithin (uniqueDiffWithinAt_Iic t₁)
    have hd2 := ((contDiff_z1Profile cExample t₁ θ (n := 4)).differentiable (by norm_num)
      t₁).derivWithin (uniqueDiffWithinAt_Iic t₁)
    rw [← hd1, hwithin, hd2, deriv_z1Profile_self]
  exact ⟨θ, hθ_mem, w, hw, ⟨t₁, ht₁_neg, hwt1, hwderiv⟩, hLθ⟩

private lemma band_k2_wave :
    ∃ θ ∈ Set.Icc (-725 / 100 : ℝ) (-710 / 100), ∃ w : ℝ → ℝ,
      IsEvenOneTroughedWave cExample xiExample w ∧ (∃ t₁ < 0, w t₁ = -1 ∧ deriv w t₁ = θ) ∧
      Lfun cExample pExample θ = (2 : ℕ) :=
  exists_band_wave_helper (-725 / 100) (-710 / 100) (45 / 100) (1112632 / 25) (445083 / 10)
    (164 / 5) (4911 / 10000) (29 / 625) (2427 / 5000) (453 / 10000) (113 / 2500) (93 / 2000)
    (-43 / 1000) 2 (by norm_num) (by
      simp only [xiExample_def, cExample_def, pExample_def, arctanPoly4_eq, arctanPoly5_eq,
        arctanPoly6_eq, arctanPoly7_eq]; norm_num)

private lemma band_k3_wave :
    ∃ θ ∈ Set.Icc (-1260 / 100 : ℝ) (-1240 / 100), ∃ w : ℝ → ℝ,
      IsEvenOneTroughedWave cExample xiExample w ∧ (∃ t₁ < 0, w t₁ = -1 ∧ deriv w t₁ = θ) ∧
      Lfun cExample pExample θ = (3 : ℕ) :=
  exists_band_wave_helper (-1260 / 100) (-1240 / 100) (52 / 100) (178575 / 4) (223253 / 5) 56
    (1531 / 2500) (879 / 10000) (1219 / 2000) (173 / 2000) (54 / 625) (11 / 125) (-419 / 5000) 3
    (by norm_num) (by
      simp only [xiExample_def, cExample_def, pExample_def, arctanPoly4_eq, arctanPoly5_eq,
        arctanPoly6_eq, arctanPoly7_eq]; norm_num)

private lemma band_k4_wave :
    ∃ θ ∈ Set.Icc (-1790 / 100 : ℝ) (-1770 / 100), ∃ w : ℝ → ℝ,
      IsEvenOneTroughedWave cExample xiExample w ∧ (∃ t₁ < 0, w t₁ = -1 ∧ deriv w t₁ = θ) ∧
      Lfun cExample pExample θ = (4 : ℕ) :=
  exists_band_wave_helper (-1790 / 100) (-1770 / 100) (54 / 100) (897133 / 20) (448663 / 10)
    (793 / 10) (333 / 500) (1291 / 10000) (1329 / 2000) (319 / 2500) (51 / 400) (323 / 2500)
    (-1243 / 10000) 4 (by norm_num) (by
      simp only [xiExample_def, cExample_def, pExample_def, arctanPoly4_eq, arctanPoly5_eq,
        arctanPoly6_eq, arctanPoly7_eq]; norm_num)

private lemma band_k5_wave :
    ∃ θ ∈ Set.Icc (-2320 / 100 : ℝ) (-2300 / 100), ∃ w : ℝ → ℝ,
      IsEvenOneTroughedWave cExample xiExample w ∧ (∃ t₁ < 0, w t₁ = -1 ∧ deriv w t₁ = θ) ∧
      Lfun cExample pExample θ = (5 : ℕ) :=
  exists_band_wave_helper (-2320 / 100) (-2300 / 100) (55 / 100) (4514293 / 100) (451553 / 10)
    (205 / 2) (1393 / 2000) (851 / 5000) (1391 / 2000) (1687 / 10000) (843 / 5000) (1703 / 10000)
    (-329 / 2000) 5 (by norm_num) (by
      simp only [xiExample_def, cExample_def, pExample_def, arctanPoly4_eq, arctanPoly5_eq,
        arctanPoly6_eq, arctanPoly7_eq]; norm_num)

private lemma band_k6_wave :
    ∃ θ ∈ Set.Icc (-2860 / 100 : ℝ) (-2840 / 100), ∃ w : ℝ → ℝ,
      IsEvenOneTroughedWave cExample xiExample w ∧ (∃ t₁ < 0, w t₁ = -1 ∧ deriv w t₁ = θ) ∧
      Lfun cExample pExample θ = (6 : ℕ) :=
  exists_band_wave_helper (-2860 / 100) (-2840 / 100) (56 / 100) (1137716 / 25) (455237 / 10)
    (1263 / 10) (1791 / 2500) (53 / 250) (7157 / 10000) (421 / 2000) (263 / 1250) (2121 / 10000)
    (-2047 / 10000) 6 (by norm_num) (by
      simp only [xiExample_def, cExample_def, pExample_def, arctanPoly4_eq, arctanPoly5_eq,
        arctanPoly6_eq, arctanPoly7_eq]; norm_num)

private lemma exists_five_indexed_waves :
    ∃ (waves : Fin 5 → (ℝ → ℝ)) (thetas : Fin 5 → ℝ),
      (∀ i, IsEvenOneTroughedWave cExample xiExample (waves i)) ∧
      (∀ i, thetas i < theta1 cExample pExample) ∧
      (∀ i, Lfun cExample pExample (thetas i) = ((i : ℕ) + 2 : ℕ)) ∧
      (∀ i, ∃ t₁ < 0, waves i t₁ = -1 ∧ deriv (waves i) t₁ = thetas i) := by
  obtain ⟨θ₀, hθ₀, w₀, hw₀, ht₀, hL₀⟩ := band_k2_wave
  obtain ⟨θ₁, hθ₁, w₁, hw₁, ht₁, hL₁⟩ := band_k3_wave
  obtain ⟨θ₂, hθ₂, w₂, hw₂, ht₂, hL₂⟩ := band_k4_wave
  obtain ⟨θ₃, hθ₃, w₃, hw₃, ht₃, hL₃⟩ := band_k5_wave
  obtain ⟨θ₄, hθ₄, w₄, hw₄, ht₄, hL₄⟩ := band_k6_wave
  refine ⟨![w₀, w₁, w₂, w₃, w₄], ![θ₀, θ₁, θ₂, θ₃, θ₄], ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i
    · exact lt_of_le_of_lt hθ₀.2 (lt_trans (by norm_num) theta1_gt_at_example)
    · exact lt_of_le_of_lt hθ₁.2 (lt_trans (by norm_num) theta1_gt_at_example)
    · exact lt_of_le_of_lt hθ₂.2 (lt_trans (by norm_num) theta1_gt_at_example)
    · exact lt_of_le_of_lt hθ₃.2 (lt_trans (by norm_num) theta1_gt_at_example)
    · exact lt_of_le_of_lt hθ₄.2 (lt_trans (by norm_num) theta1_gt_at_example)
  · intro i; fin_cases i <;> simpa using ‹_›
  · intro i; fin_cases i <;> assumption

private lemma five_waves_inj_of_data {waves : Fin 5 → (ℝ → ℝ)} {thetas : Fin 5 → ℝ}
    (hw : ∀ i, IsEvenOneTroughedWave cExample xiExample (waves i))
    (hL : ∀ i, Lfun cExample pExample (thetas i) = ((i : ℕ) + 2 : ℕ))
    (ht : ∀ i, ∃ t₁ < 0, waves i t₁ = -1 ∧ deriv (waves i) t₁ = thetas i) :
    Function.Injective waves := by
  intro i j hij
  obtain ⟨ti, hti_neg, hti_val, hti_der⟩ := ht i
  obtain ⟨tj, htj_neg, htj_val, htj_der⟩ := ht j
  have ht_eq : ti = tj := by
    obtain ⟨t₀, ⟨_, ht₀_set, _⟩, _⟩ := evenOneTroughed_crossing_structure (hw i) cEx_sq_lt_two
    have hsi : ti ∈ ({t₀, -t₀} : Set ℝ) := by rw [← ht₀_set, Set.mem_ofPred_eq]; exact hti_val
    have hsj : tj ∈ ({t₀, -t₀} : Set ℝ) := by
      rw [← ht₀_set, Set.mem_ofPred_eq, hij]; exact htj_val
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsi hsj
    rcases hsi with rfl | rfl <;> rcases hsj with h | h <;> linarith
  have hθ_eq : thetas i = thetas j := by rw [← hti_der, ← htj_der, ht_eq, hij]
  have hLi := hL i; have hLj := hL j; rw [hθ_eq, hLj] at hLi
  have hij_nat : (j : ℕ) + 2 = (i : ℕ) + 2 := by exact_mod_cast hLi
  exact Fin.ext (by lia)

/-- Existence of five distinct even one-troughed travelling waves at `c = 0.61005` and
`p = 0.00065` (`ξ = p c ^ 4 / 4`), none of which is a spatial/temporal translate of another. -/
theorem five_waves_at_061005_000065 :
    ∃ waves : Fin 5 → (ℝ → ℝ), Function.Injective waves ∧
      (∀ i, IsEvenOneTroughedWave cExample xiExample (waves i)) ∧
      (∀ i j, i ≠ j → ¬ ∃ t₀, ∀ t, waves i t = waves j (t - t₀)) := by
  obtain ⟨waves, thetas, hw, _, hL, ht⟩ := exists_five_indexed_waves
  have hinj := five_waves_inj_of_data hw hL ht
  refine ⟨waves, hinj, hw, fun i j hij ⟨t₀, hshift⟩ ↦ ?_⟩
  obtain ⟨tj, _, htj_val, _⟩ := ht j
  have h_eq := (not_exists_shift_of_even_one_troughed (hw j).2.1 (hw i).2.1
    (hw j).1.2.2.1 htj_val hshift).2
  exact hij (hinj h_eq.symm)

/-- Existence of five distinct travelling-wave solutions to the bending-beam PDE at speed
`c = 0.61005` and restoring parameters `a = 1`, `b = xiExample`. -/
theorem five_pde_waves_at_061005_000065 :
    ∃ u : Fin 5 → (ℝ × ℝ → ℝ), Function.Injective u ∧
      ∀ i, IsBeamPDESolution 1 xiExample (u i) ∧
        ∃ z, u i = travellingWaveProfileToPDE 1 cExample z ∧
          IsEvenOneTroughedWave cExample xiExample z := by
  obtain ⟨waves, hinj, hw, _⟩ := five_waves_at_061005_000065
  refine ⟨fun i ↦ travellingWaveProfileToPDE 1 cExample (waves i),
    (travellingWaveProfileToPDE_injective (a := 1) one_pos).comp hinj,
    fun i ↦ ⟨?_, waves i, rfl, hw i⟩⟩
  rw [isBeamPDESolution_travellingWave_iff one_pos (hw i).1.1, div_one]; exact (hw i).1

/-- Exact cardinality `5` of the set of even one-troughed travelling waves at `c = 0.61005` and
`p = 0.00065`. -/
theorem ncard_waves_at_061005_000065 :
    ({z : ℝ → ℝ | IsEvenOneTroughedWave cExample xiExample z}).ncard = 5 := by
  classical
  obtain ⟨waves, thetas, hw, hθ1, hL, ht⟩ := exists_five_indexed_waves
  have hinj := five_waves_inj_of_data hw hL ht
  have hset : {z : ℝ → ℝ | IsEvenOneTroughedWave cExample xiExample z} =
      ↑(Finset.univ.image waves) := by
    ext z
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    constructor
    · intro hz
      obtain ⟨t₁, ⟨ht₁_neg, ht₁_set, _⟩, _⟩ := evenOneTroughed_crossing_structure hz cEx_sq_lt_two
      have ht₁ : z t₁ = -1 := by
        have : t₁ ∈ ({t₁, -t₁} : Set ℝ) := by simp
        rwa [← ht₁_set, Set.mem_ofPred_eq] at this
      have hzeq : IsEvenOneTroughedWave cExample (pExample * cExample ^ 4 / 4) z := by
        simpa only [← xiExample_def] using hz
      obtain ⟨hθ_mem, _, hmatch⟩ :=
        matching_system_of_wave cEx_pos cEx_sq_lt_two pEx_pos pEx_lt_one hzeq ht₁_neg ht₁
      set θ := deriv z t₁
      have h12 := theta1_lt_theta2_of_p_gt_p0 cEx_pos cEx_sq_lt_two pEx_lt_one p0_at_example_lt
      have hL2_th1 : L2Term cExample (pExample * cExample ^ 4 / 4) (theta1 cExample pExample) <
          1 := by
        have hlt := L2Term_strictAntiOn_Iio_theta2 cEx_pos cEx_sq_lt_two pEx_pos pEx_lt_one
          (lt_trans theta1_gt_at_example h12) h12 theta1_gt_at_example
        rw [← xiExample_def] at hlt ⊢; linarith [L2Term_at_example_neg_21_lt_one]
      rcases hmatch with ⟨hθ_ne, m, hm_pos, hLm⟩ | ⟨_, m, hm_pos, _, hL2m⟩
      · rcases lt_or_gt_of_ne hθ_ne with hlt | hgt
        · have hgt1 := (Lfun_mem_Ioo_of_lt_theta1 cEx_pos cEx_sq_lt_two pEx_pos pEx_lt_one
            p0_at_example_lt hlt).1
          have hgt_295 := lt_trans neg_twenty_nine_half_lt_thetaMin_at_example hθ_mem.1
          have hlt7 := Lfun_strictAntiOn_Iio_theta1 cEx_pos cEx_sq_lt_two pEx_pos pEx_lt_one
            p0_at_example_lt (lt_trans hgt_295 hlt) hlt hgt_295
          have hlt7' : (m : ℝ) < 7 := by linarith [Lfun_at_example_neg_295_lt_seven]
          have hm_ge : 2 ≤ m := by
            have : 1 < m := by exact_mod_cast (by linarith : (1 : ℝ) < m)
            lia
          have hm_le : m ≤ 6 := by
            have : m < 7 := by exact_mod_cast hlt7'
            lia
          let i : Fin 5 := ⟨m - 2, by lia⟩
          have hmi : m = (i : ℕ) + 2 := by dsimp [i]; lia
          have hθ_eq : θ = thetas i := by
            have hanti := Lfun_strictAntiOn_Iio_theta1 cEx_pos cEx_sq_lt_two pEx_pos pEx_lt_one
              p0_at_example_lt
            have hLeq : Lfun cExample pExample θ = Lfun cExample pExample (thetas i) := by
              rw [hLm, hL i, hmi]
            rcases lt_trichotomy θ (thetas i) with h1 | h2 | h3
            · exact False.elim ((hanti hlt (hθ1 i) h1).ne hLeq.symm)
            · exact h2
            · exact False.elim ((hanti (hθ1 i) hlt h3).ne hLeq)
          obtain ⟨ti, hti_neg, hti_val, hti_der⟩ := ht i
          have hwi : IsEvenOneTroughedWave cExample (pExample * cExample ^ 4 / 4) (waves i) := by
            simpa only [← xiExample_def] using hw i
          refine ⟨i, wave_to_theta_injective cEx_pos cEx_sq_lt_two pEx_pos pEx_lt_one hwi hzeq
            hti_neg hti_val ht₁_neg ht₁ ?_⟩
          rw [hti_der, ← hθ_eq]
        · have h0 := (Lfun_mem_Ioo_of_mem_Ioo_theta1_theta2 cEx_pos cEx_sq_lt_two pEx_pos pEx_lt_one
            p0_at_example_lt ⟨hgt, hθ_mem.2⟩).1
          have h1 := Lfun_gt_at_theta1 cEx_pos cEx_sq_lt_two pEx_pos pEx_lt_one p0_at_example_lt
            hgt hθ_mem.2
          have hlt1 : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
          lia
      · have hlt1 : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
        lia
    · rintro ⟨i, rfl⟩; exact hw i
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]

/-- Lower bound `5 ≤ ({z | IsEvenOneTroughedWave cExample xiExample z}).ncard` at the
five-wave parameters. -/
theorem five_le_ncard_waves_at_061005_000065 :
    5 ≤ ({z : ℝ → ℝ | IsEvenOneTroughedWave cExample xiExample z}).ncard :=
  ncard_waves_at_061005_000065.ge

end Papers.arxiv_2501_07940
