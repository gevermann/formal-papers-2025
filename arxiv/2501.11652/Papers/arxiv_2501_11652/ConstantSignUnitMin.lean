module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Alberto Cabada and Paula Cambeses-Franco, "Reflection equation with piecewise constant
   arguments", arXiv:2501.11652 (v2), https://arxiv.org/abs/2501.11652. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2501_11652.Defs
public import Papers.arxiv_2501_11652.Comparison
public import Papers.arxiv_2501_11652.SecondOrderGreen
public import Papers.arxiv_2501_11652.ReflectionGreen
public import Papers.arxiv_2501_11652.PeriodicPiecewise
public import Papers.arxiv_2501_11652.ConstantSignUnit

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2501_11652.ReflectionGreenSign

/-!
# Infimum of `\overline{q}` and Fixed-Point Boundary Limits for `T ∈ (0, 1]`

Formalization of Proposition 5.18 (`\label{minimo}`, lines 1752–1840),
positivity of `\overline{q}` below the upper curve, and the fixed-point boundary limits
(`\label{exprem22}`, lines 1873–1889) for `T ∈ (0, 1]` in Section 5.3 of `arXiv:2501.11652v2`.
Verified under standard Lean axioms.

## Formalization Notes and boundary notes

- Proposition 5.18 (`\label{minimo}`, lines 1757–1758): `\lim_{s \to 0^+}` and
  `\lim_{s \to 0^-}` are swapped relative to lines 1818–1819 and 1836 (`qBarZeroLeft` is `0^-`,
  `qBarZeroRight` is `0^+`).
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2501_11652

public section

private lemma mem_Icc_zero {T : ℝ} (hT : 0 < T) : (0 : ℝ) ∈ Icc (-T) T :=
  ⟨by linarith, hT.le⟩

private lemma neg_mem_Ioo {T x : ℝ} (hx : x ∈ Ioo (-T) T) : -x ∈ Ioo (-T) T :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma sin_neg_of_Ioo_neg {x : ℝ} (hx1 : -(Real.pi / 4) < x) (hx2 : x < 0) :
    Real.sin x < 0 := by
  rw [← neg_pos, ← Real.sin_neg]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])

private lemma nonEigenvalue_of_mem_Ioo {T m : ℝ} (hT : 0 < T)
    (hmT : m * T ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4)) (hm : m ≠ 0) :
    ∀ k : ℤ, m ≠ k * Real.pi / T := by
  refine (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mpr ⟨hm, ?_⟩
  rcases lt_or_gt_of_ne hm with hm0 | hm0
  · exact (sin_neg_of_Ioo_neg hmT.1 (mul_neg_of_neg_of_pos hm0 hT)).ne
  · exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos hm0 hT)
      (by linarith [hmT.2, Real.pi_pos])).ne'

private noncomputable def qBarNegF (T m M s : ℝ) : ℝ :=
  ((m + M) * (Real.cos (m * (T + 2 * s)) - Real.sin (m * T)) -
    M * (Real.cos (m * (T + s)) + Real.sin (m * (T + s)))) / (2 * (m + M) * Real.sin (m * T))

private noncomputable def qBarPosF (T m M s : ℝ) : ℝ :=
  ((m + M) * (Real.cos (m * (T - 2 * s)) - Real.sin (m * T)) -
    M * (Real.cos (m * (T - s)) - Real.sin (m * (T - s)))) / (2 * (m + M) * Real.sin (m * T))

private lemma qBar_eq_qBarNegF {T m M s : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) (hs : s ∈ Ico (-T) 0) :
    qBar T m M s = qBarNegF T m M s :=
  qBar_eq_neg_trig hT hT1 hm hmM hs

private lemma qBar_eq_qBarPosF {T m M s : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) (hs : s ∈ Icc 0 T) :
    qBar T m M s = qBarPosF T m M s :=
  qBar_eq_pos_trig hT hT1 hm hmM hs

private lemma qBarNegF_zero (T m M : ℝ) : qBarNegF T m M 0 = qBarZeroLeft T m M := by
  simp only [qBarNegF, qBarZeroLeft_def, mul_zero, add_zero]; ring

private lemma qBarPosF_zero (T m M : ℝ) : qBarPosF T m M 0 = qBarZeroRight T m M := by
  simp only [qBarPosF, qBarZeroRight_def, mul_zero, sub_zero]; ring

private lemma contDiff_qBarNegF (T m M : ℝ) : ContDiff ℝ 2 (qBarNegF T m M) := by
  unfold qBarNegF; fun_prop

private lemma contDiff_qBarPosF (T m M : ℝ) : ContDiff ℝ 2 (qBarPosF T m M) := by
  unfold qBarPosF; fun_prop

private noncomputable def qBarNegD (T m M s : ℝ) : ℝ :=
  (-2 * m * (m + M) * Real.sin (m * (T + 2 * s)) -
    m * M * (Real.cos (m * (T + s)) - Real.sin (m * (T + s)))) / (2 * (m + M) * Real.sin (m * T))

private noncomputable def qBarPosD (T m M s : ℝ) : ℝ :=
  (2 * m * (m + M) * Real.sin (m * (T - 2 * s)) -
    m * M * (Real.cos (m * (T - s)) + Real.sin (m * (T - s)))) / (2 * (m + M) * Real.sin (m * T))

private lemma hasDerivAt_qBarNegF (T m M s : ℝ) :
    HasDerivAt (qBarNegF T m M) (qBarNegD T m M s) s := by
  have h1 : HasDerivAt (fun x ↦ m * (T + 2 * x)) (2 * m) s :=
    ((((hasDerivAt_id s).const_mul 2).const_add T).const_mul m).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x ↦ m * (T + x)) m s := by
    simpa using ((hasDerivAt_id s).const_add T).const_mul m
  refine (((((((Real.hasDerivAt_cos _).comp s h1).sub_const (Real.sin (m * T))).const_mul
    (m + M)).sub ((((Real.hasDerivAt_cos _).comp s h2).add
    ((Real.hasDerivAt_sin _).comp s h2)).const_mul M)).div_const
    (2 * (m + M) * Real.sin (m * T))).congr_deriv ?_)
  simp only [qBarNegD]; ring

private lemma hasDerivAt_qBarPosF (T m M s : ℝ) :
    HasDerivAt (qBarPosF T m M) (qBarPosD T m M s) s := by
  have h1 : HasDerivAt (fun x ↦ m * (T - 2 * x)) (-2 * m) s :=
    ((((hasDerivAt_id s).const_mul 2).const_sub T).const_mul m).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x ↦ m * (T - x)) (-m) s := by
    simpa using ((hasDerivAt_id s).const_sub T).const_mul m
  refine (((((((Real.hasDerivAt_cos _).comp s h1).sub_const (Real.sin (m * T))).const_mul
    (m + M)).sub ((((Real.hasDerivAt_cos _).comp s h2).sub
    ((Real.hasDerivAt_sin _).comp s h2)).const_mul M)).div_const
    (2 * (m + M) * Real.sin (m * T))).congr_deriv ?_)
  simp only [qBarPosD, mul_neg]; ring

private noncomputable def qBarNegDD (T m M s : ℝ) : ℝ :=
  (-4 * m ^ 2 * (m + M) * Real.cos (m * (T + 2 * s)) +
    m ^ 2 * M * (Real.sin (m * (T + s)) + Real.cos (m * (T + s)))) /
    (2 * (m + M) * Real.sin (m * T))

private noncomputable def qBarPosDD (T m M s : ℝ) : ℝ :=
  (-4 * m ^ 2 * (m + M) * Real.cos (m * (T - 2 * s)) -
    m ^ 2 * M * (Real.sin (m * (T - s)) - Real.cos (m * (T - s)))) /
    (2 * (m + M) * Real.sin (m * T))

private lemma hasDerivAt_qBarNegD (T m M s : ℝ) :
    HasDerivAt (qBarNegD T m M) (qBarNegDD T m M s) s := by
  have h1 : HasDerivAt (fun x ↦ m * (T + 2 * x)) (2 * m) s :=
    ((((hasDerivAt_id s).const_mul 2).const_add T).const_mul m).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x ↦ m * (T + x)) m s := by
    simpa using ((hasDerivAt_id s).const_add T).const_mul m
  refine (((((((Real.hasDerivAt_sin _).comp s h1).const_mul (-2 * m * (m + M)))).sub
    ((((Real.hasDerivAt_cos _).comp s h2).sub
      ((Real.hasDerivAt_sin _).comp s h2)).const_mul (m * M))).div_const
    (2 * (m + M) * Real.sin (m * T))).congr_deriv ?_)
  simp only [qBarNegDD]; ring

private lemma hasDerivAt_qBarPosD (T m M s : ℝ) :
    HasDerivAt (qBarPosD T m M) (qBarPosDD T m M s) s := by
  have h1 : HasDerivAt (fun x ↦ m * (T - 2 * x)) (-2 * m) s :=
    ((((hasDerivAt_id s).const_mul 2).const_sub T).const_mul m).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x ↦ m * (T - x)) (-m) s := by
    simpa using ((hasDerivAt_id s).const_sub T).const_mul m
  refine (((((((Real.hasDerivAt_sin _).comp s h1).const_mul (2 * m * (m + M)))).sub
    ((((Real.hasDerivAt_cos _).comp s h2).add
      ((Real.hasDerivAt_sin _).comp s h2)).const_mul (m * M))).div_const
    (2 * (m + M) * Real.sin (m * T))).congr_deriv ?_)
  simp only [qBarPosDD]; ring

/-! ### 1. Concavity and Proposition `\label{minimo}` -/

private lemma cos_sub_sin_pos_of_Ioo {x : ℝ} (hx : x ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4)) :
    0 < Real.cos x - Real.sin x := by
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, hx.1], by linarith [Real.pi_pos, hx0]⟩
    linarith [sin_neg_of_Ioo_neg hx.1 hx0]
  · simp
  · have hsin := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos, hx.2]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hx.2
    have hcos := Real.strictAntiOn_cos ⟨hx0.le, by linarith [Real.pi_pos, hx.2]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hx.2
    rw [Real.sin_pi_div_four] at hsin; rw [Real.cos_pi_div_four] at hcos; linarith

private lemma cos_add_sin_pos_of_Ioo {x : ℝ} (hx : x ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4)) :
    0 < Real.cos x + Real.sin x := by
  simpa only [Real.cos_neg, Real.sin_neg, sub_neg_eq_add] using
    cos_sub_sin_pos_of_Ioo (x := -x) ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma one_lt_cos_add_sin_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx : x < Real.pi / 4) :
    1 < Real.cos x + Real.sin x := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, hx0], by linarith [Real.pi_pos, hx]⟩
  nlinarith [mul_pos hsin hcos, Real.cos_sq_add_sin_sq x,
    cos_add_sin_pos_of_Ioo ⟨by linarith [Real.pi_pos], hx⟩]

private lemma cos_add_sin_sub_one_div_sin_pos {x : ℝ}
    (hx : x ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4)) (hx0 : x ≠ 0) :
    0 < (Real.cos x + Real.sin x - 1) / Real.sin x := by
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · exact div_pos_of_neg_of_neg
      (by linarith [Real.cos_le_one x, sin_neg_of_Ioo_neg hx.1 hneg])
      (sin_neg_of_Ioo_neg hx.1 hneg)
  · exact div_pos (by linarith [one_lt_cos_add_sin_of_Ioo hpos hx.2])
      (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [hx.2, Real.pi_pos]))

private lemma qBar_secondDeriv_neg_of_nonneg {T m M s : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hmT0 : 0 < m * T) (hmT : m * T < Real.pi / 4) (hmM : 0 < m + M)
    (hs : s ∈ Ioo (-T) T) (hs0 : s ≠ 0) (hqs : 0 ≤ qBar T m M s) :
    deriv (deriv (qBar T m M)) s < 0 := by
  have hm0 : 0 < m := pos_of_mul_pos_left hmT0 hT.le
  have hm := nonEigenvalue_of_mem_Ioo hT ⟨by linarith [Real.pi_pos], hmT⟩ hm0.ne'
  rw [(hasDerivAt_deriv_qBar_of_le_one hT hT1 hm hmM.ne' hs hs0).2.deriv]
  have hG : 0 < reflGreenUpper T m s s :=
    ((reflGreen_pos_of_mem_Ioo_zero_pi_div_four hT hmT0 hmT).2 s (Ioo_subset_Icc_self hs)
      s (Ioo_subset_Icc_self hs)).2.trans_eq (reflGreen_of_le le_rfl)
  nlinarith [sq_pos_of_ne_zero hm0.ne']

/-- Strict concavity of the left continuous extension `Function.update (qBar T m M) 0
(qBarZeroLeft T m M)` on `[-T, 0]` when `0 < m * T < π / 4`, `0 < m + M`, and `qBar ≥ 0`. -/
theorem qBar_strictConcaveOn_neg {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hmT0 : 0 < m * T) (hmT : m * T < Real.pi / 4) (hmM : 0 < m + M)
    (hq : ∀ s ∈ Icc (-T) T, 0 ≤ qBar T m M s) :
    StrictConcaveOn ℝ (Icc (-T) 0) (Function.update (qBar T m M) 0 (qBarZeroLeft T m M)) := by
  have hm := nonEigenvalue_of_mem_Ioo hT ⟨by linarith [Real.pi_pos], hmT⟩
    (pos_of_mul_pos_left hmT0 hT.le).ne'
  refine strictConcaveOn_of_deriv2_neg (convex_Icc (-T) 0)
    ((contDiff_qBarNegF T m M).continuous.continuousOn.congr fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hsneg
      · rw [Function.update_self, qBarNegF_zero]
      · rw [Function.update_of_ne hsneg.ne, qBar_eq_qBarNegF hT hT1 hm hmM.ne' ⟨hs.1, hsneg⟩])
    fun s hs ↦ ?_
  rw [interior_Icc] at hs
  have hdeq : deriv (Function.update (qBar T m M) 0 (qBarZeroLeft T m M)) =ᶠ[𝓝 s]
      deriv (qBar T m M) := Eventually.mono (Ioo_mem_nhds hs.1 hs.2) fun x hx ↦
    Filter.EventuallyEq.deriv_eq (Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun _ hy ↦
      Function.update_of_ne hy.2.ne (qBarZeroLeft T m M) (qBar T m M))
  rw [Function.iterate_succ_apply, Function.iterate_one, hdeq.deriv_eq]
  exact qBar_secondDeriv_neg_of_nonneg hT hT1 hmT0 hmT hmM ⟨hs.1, hs.2.trans hT⟩ hs.2.ne
    (hq s (Ioo_subset_Icc_self ⟨hs.1, hs.2.trans hT⟩))

/-- Strict concavity of `qBar T m M` on `[0, T]` when `0 < m * T < π / 4`, `0 < m + M`, and
`qBar ≥ 0`. -/
theorem qBar_strictConcaveOn_pos {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hmT0 : 0 < m * T) (hmT : m * T < Real.pi / 4) (hmM : 0 < m + M)
    (hq : ∀ s ∈ Icc (-T) T, 0 ≤ qBar T m M s) :
    StrictConcaveOn ℝ (Icc 0 T) (qBar T m M) := by
  have hm := nonEigenvalue_of_mem_Ioo hT ⟨by linarith [Real.pi_pos], hmT⟩
    (pos_of_mul_pos_left hmT0 hT.le).ne'
  refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 T)
    ((contDiff_qBarPosF T m M).continuous.continuousOn.congr
      fun s hs ↦ qBar_eq_qBarPosF hT hT1 hm hmM.ne' hs) fun s hs ↦ ?_
  rw [interior_Icc] at hs; rw [Function.iterate_succ_apply, Function.iterate_one]
  exact qBar_secondDeriv_neg_of_nonneg hT hT1 hmT0 hmT hmM ⟨(neg_lt_zero.mpr hT).trans hs.1, hs.2⟩
    hs.1.ne' (hq s ⟨(neg_nonpos.mpr hT.le).trans hs.1.le, hs.2.le⟩)

private lemma strictConcaveOn_min_lt {a b s : ℝ} {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ (Icc a b) f) (hs : s ∈ Ioo a b) : min (f a) (f b) < f s := by
  have hab : 0 < b - a := sub_pos.mpr (hs.1.trans hs.2)
  have hsc := hf.2 (left_mem_Icc.mpr (hs.1.trans hs.2).le)
    (right_mem_Icc.mpr (hs.1.trans hs.2).le) (hs.1.trans hs.2).ne
    (div_pos (sub_pos.mpr hs.2) hab) (div_pos (sub_pos.mpr hs.1) hab)
    (by field_simp [hab.ne']; ring)
  rw [show ((b - s) / (b - a)) • a + ((s - a) / (b - a)) • b = s by
      simp only [smul_eq_mul]; field_simp [hab.ne']; ring, smul_eq_mul, smul_eq_mul] at hsc
  have hmin : min (f a) (f b) =
      ((b - s) / (b - a)) * min (f a) (f b) + ((s - a) / (b - a)) * min (f a) (f b) := by
    rw [← add_mul, show (b - s) / (b - a) + (s - a) / (b - a) = 1 by field_simp [hab.ne']; ring,
      one_mul]
  linarith [mul_le_mul_of_nonneg_left (min_le_left (f a) (f b))
      (div_nonneg (sub_nonneg.mpr hs.2.le) hab.le),
    mul_le_mul_of_nonneg_left (min_le_right (f a) (f b))
      (div_nonneg (sub_nonneg.mpr hs.1.le) hab.le)]

private lemma qBarZeroLeft_lt_qBar_T {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hmT : m * T ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4)) (hm : m ≠ 0) (hmM : 0 < m + M)
    (hM : 0 < M) : qBarZeroLeft T m M < qBar T m M T := by
  have hm_ne := nonEigenvalue_of_mem_Ioo hT hmT hm
  have hsin := ((nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm_ne).2
  rw [qBar_eq_qBarPosF hT hT1 hm_ne hmM.ne' ⟨hT.le, le_rfl⟩]
  have hdiff : qBarPosF T m M T - qBarZeroLeft T m M =
      M * ((Real.cos (m * T) + Real.sin (m * T) - 1) / Real.sin (m * T)) / (2 * (m + M)) := by
    simp only [qBarPosF, qBarZeroLeft_def, show m * (T - 2 * T) = -(m * T) by ring,
      show T - T = 0 by ring, Real.cos_neg, mul_zero, Real.cos_zero, Real.sin_zero, sub_zero]
    field_simp [hmM.ne', hsin]; ring
  linarith [div_pos (mul_pos hM (cos_add_sin_sub_one_div_sin_pos hmT (mul_ne_zero hm hT.ne')))
    (by positivity : 0 < 2 * (m + M))]

private lemma qBarZeroRight_lt_qBar_T {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hmT : m * T ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4)) (hm : m ≠ 0) (hmM : 0 < m + M)
    (hM : M < 0) : qBarZeroRight T m M < qBar T m M T := by
  have hm_ne := nonEigenvalue_of_mem_Ioo hT hmT hm
  have hm0 : 0 < m := by linarith
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi (mul_pos hm0 hT)
    (by linarith [hmT.2, Real.pi_pos])
  rw [qBar_eq_qBarPosF hT hT1 hm_ne hmM.ne' ⟨hT.le, le_rfl⟩]
  have hdiff : qBarPosF T m M T - qBarZeroRight T m M =
      M * (Real.cos (m * T) - Real.sin (m * T) - 1) / (2 * (m + M) * Real.sin (m * T)) := by
    simp only [qBarPosF, qBarZeroRight_def, show m * (T - 2 * T) = -(m * T) by ring,
      show T - T = 0 by ring, Real.cos_neg, mul_zero, Real.cos_zero, Real.sin_zero, sub_zero]
    field_simp [hmM.ne', hsin_pos.ne']; ring
  have hnum : Real.cos (m * T) - Real.sin (m * T) - 1 < 0 := by
    linarith [Real.cos_le_one (m * T)]
  linarith [div_pos (mul_pos_of_neg_of_neg hM hnum)
    (by positivity : 0 < 2 * (m + M) * Real.sin (m * T))]

/-- Infimum characterization of `qBar` on `[-T, T]` for `0 < T ≤ 1`,
`m * T ∈ (-π/4, π/4) \ {0}`, `0 < m + M`, and `qBar ≥ 0`:
`\inf_{s ∈ [-T, T]} \overline{q}(s)` equals `qBarZeroLeft T m M` (`\overline{q}(0^-)`, strictly
below all values on `[-T, T]`) for `M > 0`, and is attained at `qBarZeroRight T m M`
(`\overline{q}(0^+) = \overline{q}(0)`) for `M < 0` and at `s = 0` for `M = 0`. -/
theorem isGlb_qBar_of_le_one {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hmT : m * T ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4)) (hm : m ≠ 0) (hmM : 0 < m + M)
    (hq : ∀ s ∈ Icc (-T) T, 0 ≤ qBar T m M s) :
    (0 < M → IsGLB (qBar T m M '' Icc (-T) T) (qBarZeroLeft T m M) ∧
      ∀ s ∈ Icc (-T) T, qBarZeroLeft T m M < qBar T m M s) ∧
    (M < 0 → IsLeast (qBar T m M '' Icc (-T) T) (qBarZeroRight T m M)) ∧
    (M = 0 → IsLeast (qBar T m M '' Icc (-T) T) (qBar T m M 0)) := by
  have hm_ne := nonEigenvalue_of_mem_Ioo hT hmT hm
  have hsin := ((nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm_ne).2
  have hper := qBar_period hT hT1 hm_ne hmM.ne'
  have h0eq := qBar_zero_eq hT hT1 hm_ne hmM.ne'
  have hjump := qBarZeroRight_sub_qBarZeroLeft (T := T) hmM.ne' hsin
  have hcore : (0 < M → ∀ s ∈ Icc (-T) T, qBarZeroLeft T m M < qBar T m M s) ∧
      (M < 0 → ∀ s ∈ Icc (-T) T, qBarZeroRight T m M ≤ qBar T m M s) ∧
      (M = 0 → ∀ s ∈ Icc (-T) T, qBar T m M 0 ≤ qBar T m M s) := by
    rcases lt_or_gt_of_ne hm with hm0 | hm0
    · have hderiv_neg : ∀ s ∈ Ioo (-T) T, s ≠ 0 → deriv (qBar T m M) s < 0 := fun s hs hs0 ↦ by
        rw [(hasDerivAt_qBar_of_le_one hT hT1 hm_ne hmM.ne' hs hs0).deriv]
        have h1 := qBar_le_reflPieceGreen_of_le_one hT hT1 hmT hm hmM.ne'
          (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self (neg_mem_Ioo hs))
        have h2 := hq (-s) (Ioo_subset_Icc_self (neg_mem_Ioo hs))
        have h3 := ((reflGreen_neg_of_mem_Ioo_neg_pi_div_four_zero hT hmT.1
          (mul_neg_of_neg_of_pos hm0 hT)).2 (-s) (Ioo_subset_Icc_self (neg_mem_Ioo hs)) s
          (Ioo_subset_Icc_self hs)).2.1
        exact mul_neg_of_neg_of_pos hm0 (by linarith)
      have hL_anti : StrictAntiOn (Function.update (qBar T m M) 0 (qBarZeroLeft T m M))
          (Icc (-T) 0) :=
        strictAntiOn_of_deriv_neg (convex_Icc (-T) 0)
          ((contDiff_qBarNegF T m M).continuous.continuousOn.congr fun s hs ↦ by
            rcases eq_or_lt_of_le hs.2 with rfl | hsneg
            · rw [Function.update_self, qBarNegF_zero]
            · rw [Function.update_of_ne hsneg.ne, qBar_eq_qBarNegF hT hT1 hm_ne hmM.ne'
                ⟨hs.1, hsneg⟩])
          fun s hs ↦ by
            rw [interior_Icc] at hs
            rw [Filter.EventuallyEq.deriv_eq (Eventually.mono (Ioo_mem_nhds hs.1 hs.2) fun _ hy ↦
              Function.update_of_ne hy.2.ne (qBarZeroLeft T m M) (qBar T m M))]
            exact hderiv_neg s ⟨hs.1, hs.2.trans hT⟩ hs.2.ne
      have hR_anti : StrictAntiOn (qBar T m M) (Icc 0 T) :=
        strictAntiOn_of_deriv_neg (convex_Icc 0 T)
          ((contDiff_qBarPosF T m M).continuous.continuousOn.congr
            fun s hs ↦ qBar_eq_qBarPosF hT hT1 hm_ne hmM.ne' hs) fun s hs ↦ by
              rw [interior_Icc] at hs
              exact hderiv_neg s ⟨(neg_lt_zero.mpr hT).trans hs.1, hs.2⟩ hs.1.ne'
      have hM_pos : 0 < M := by linarith
      refine ⟨fun _ s hs ↦ ?_, fun hM ↦ absurd hM (by linarith), fun hM ↦ absurd hM hM_pos.ne'⟩
      have hT_gt := qBarZeroLeft_lt_qBar_T hT hT1 hmT hm hmM hM_pos
      rcases lt_trichotomy s 0 with hsneg | rfl | hspos
      · simpa only [Function.update_self, Function.update_of_ne hsneg.ne] using
          hL_anti ⟨hs.1, hsneg.le⟩ ⟨neg_nonpos.mpr hT.le, le_rfl⟩ hsneg
      · rw [h0eq]; linarith [div_pos hM_pos hmM]
      · linarith [hR_anti.antitoneOn ⟨hspos.le, hs.2⟩ ⟨hT.le, le_rfl⟩ hs.2]
    · have hmT0 : 0 < m * T := mul_pos hm0 hT
      have hsc_neg := qBar_strictConcaveOn_neg hT hT1 hmT0 hmT.2 hmM hq
      have hsc_pos := qBar_strictConcaveOn_pos hT hT1 hmT0 hmT.2 hmM hq
      have h_on_neg : ∀ s ∈ Ico (-T) 0,
          min (qBar T m M T) (qBarZeroLeft T m M) ≤ qBar T m M s := fun s hs ↦ by
        rcases eq_or_lt_of_le hs.1 with rfl | hgt
        · rw [hper]; exact min_le_left _ _
        · have hlt := strictConcaveOn_min_lt hsc_neg ⟨hgt, hs.2⟩
          rw [Function.update_of_ne (neg_lt_zero.mpr hT).ne, Function.update_self, ← hper,
            Function.update_of_ne hs.2.ne] at hlt
          exact hlt.le
      have h_on_pos : ∀ s ∈ Icc 0 T,
          min (qBarZeroRight T m M) (qBar T m M T) ≤ qBar T m M s := fun s hs ↦ by
        rcases eq_or_lt_of_le hs.1 with rfl | hgt1
        · rw [h0eq]; exact min_le_left _ _
        · rcases eq_or_lt_of_le hs.2 with rfl | hgt2
          · exact min_le_right _ _
          · have hlt := strictConcaveOn_min_lt hsc_pos ⟨hgt1, hgt2⟩
            rw [h0eq] at hlt; exact hlt.le
      refine ⟨fun hM s hs ↦ ?_, fun hM s hs ↦ ?_, fun hM s hs ↦ ?_⟩
      · have hT_gt := qBarZeroLeft_lt_qBar_T hT hT1 hmT hm hmM hM
        have hR_gt : qBarZeroLeft T m M < qBarZeroRight T m M := by linarith [div_pos hM hmM]
        rcases lt_trichotomy s 0 with hsneg | rfl | hspos
        · rcases eq_or_lt_of_le hs.1 with rfl | hgt
          · rw [← hper]; exact hT_gt
          · have hlt := strictConcaveOn_min_lt hsc_neg ⟨hgt, hsneg⟩
            rw [Function.update_of_ne (neg_lt_zero.mpr hT).ne, Function.update_self, ← hper,
              Function.update_of_ne hsneg.ne] at hlt
            exact (le_min hT_gt.le le_rfl).trans_lt hlt
        · rw [h0eq]; exact hR_gt
        · exact (lt_min hR_gt hT_gt).trans_le (h_on_pos s ⟨hspos.le, hs.2⟩)
      · have hT_gt := qBarZeroRight_lt_qBar_T hT hT1 hmT hm hmM hM
        have hL_gt : qBarZeroRight T m M < qBarZeroLeft T m M := by
          linarith [div_neg_of_neg_of_pos hM hmM]
        rcases lt_or_ge s 0 with hsneg | hsnonneg
        · exact (le_min hT_gt.le hL_gt.le).trans (h_on_neg s ⟨hs.1, hsneg⟩)
        · exact (le_min le_rfl hT_gt.le).trans (h_on_pos s ⟨hsnonneg, hs.2⟩)
      · subst hM
        have hLR : qBarZeroLeft T m 0 = qBarZeroRight T m 0 := by
          linarith [zero_div (m + 0) ▸ hjump]
        have hTR : qBar T m 0 T = qBarZeroRight T m 0 := by
          rw [qBar_eq_qBarPosF hT hT1 hm_ne hmM.ne' ⟨hT.le, le_rfl⟩]
          simp only [qBarPosF, qBarZeroRight_def, zero_mul, sub_zero, add_zero,
            show m * (T - 2 * T) = -(m * T) by ring, Real.cos_neg]
        rw [h0eq]; rcases lt_or_ge s 0 with hsneg | hsnonneg
        · simpa [hTR, hLR] using h_on_neg s ⟨hs.1, hsneg⟩
        · simpa [hTR] using h_on_pos s ⟨hsnonneg, hs.2⟩
  refine ⟨fun hM ↦ ⟨⟨fun _ ⟨s, hs, hsy⟩ ↦ hsy ▸ (hcore.1 hM s hs).le, fun _ hb ↦ ?_⟩,
      hcore.1 hM⟩,
    fun hM ↦ ⟨⟨0, mem_Icc_zero hT, h0eq⟩, fun _ ⟨s, hs, hsy⟩ ↦ hsy ▸ hcore.2.1 hM s hs⟩,
    fun hM ↦ ⟨⟨0, mem_Icc_zero hT, rfl⟩, fun _ ⟨s, hs, hsy⟩ ↦ hsy ▸ hcore.2.2 hM s hs⟩⟩
  refine ge_of_tendsto (tendsto_qBar_zero_left hT hT1 hm_ne hmM.ne') ?_
  filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (neg_lt_zero.mpr hT)))
    self_mem_nhdsWithin] with s hs
  exact hb ⟨s, ⟨hs.1.le, hs.2.le.trans hT.le⟩, rfl⟩

/-! ### 2. Positivity of `\overline{q}` below the upper boundary curve -/

/-- For `m * T ∈ (-π/4, π/4) \ {0}`, the upper boundary `(1 / 2) * m * (-1 + cot (m * T))` is
strictly positive and strictly exceeds `-m`. -/
theorem neg_lt_pos_upper_bound {T m : ℝ} (hT : 0 < T)
    (hmT : m * T ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4)) (hm : m ≠ 0) :
    0 < (1 / 2) * m * (-1 + Real.cot (m * T)) ∧
      -m < (1 / 2) * m * (-1 + Real.cot (m * T)) := by
  rw [Real.cot_eq_cos_div_sin]
  have hdiff := cos_sub_sin_pos_of_Ioo hmT
  have hadd := cos_add_sin_pos_of_Ioo hmT
  rcases lt_or_gt_of_ne hm with hm0 | hm0
  · have hsin_neg := sin_neg_of_Ioo_neg hmT.1 (mul_neg_of_neg_of_pos hm0 hT)
    have hsin_ne : Real.sin (m * T) ≠ 0 := hsin_neg.ne
    have e1 : (1 / 2) * m * (-1 + Real.cos (m * T) / Real.sin (m * T)) =
        (-m) * (Real.cos (m * T) - Real.sin (m * T)) / (2 * (-Real.sin (m * T))) := by
      field_simp [hsin_ne]; ring
    have e2 : (1 / 2) * m * (-1 + Real.cos (m * T) / Real.sin (m * T)) - (-m) =
        (-m) * (Real.cos (m * T) + Real.sin (m * T)) / (2 * (-Real.sin (m * T))) := by
      field_simp [hsin_ne]; ring
    exact ⟨e1 ▸ div_pos (mul_pos (neg_pos.mpr hm0) hdiff) (by linarith),
      by linarith [e2 ▸ div_pos (mul_pos (neg_pos.mpr hm0) hadd) (by linarith)]⟩
  · have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos hm0 hT) (by linarith [hmT.2, Real.pi_pos])
    have e1 : (1 / 2) * m * (-1 + Real.cos (m * T) / Real.sin (m * T)) =
        m * (Real.cos (m * T) - Real.sin (m * T)) / (2 * Real.sin (m * T)) := by
      field_simp [hs.ne']; ring
    have e2 : (1 / 2) * m * (-1 + Real.cos (m * T) / Real.sin (m * T)) - (-m) =
        m * (Real.cos (m * T) + Real.sin (m * T)) / (2 * Real.sin (m * T)) := by
      field_simp [hs.ne']; ring
    exact ⟨e1 ▸ div_pos (mul_pos hm0 hdiff) (by linarith),
      by linarith [e2 ▸ div_pos (mul_pos hm0 hadd) (by linarith)]⟩

private lemma qBar_nonneg_of_neg_param_le {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hmT : -(Real.pi / 4) < m * T) (hm0 : m < 0) (hmM : 0 < m + M)
    (hupp : M ≤ (1 / 2) * m * (-1 + Real.cot (m * T))) :
    ∀ s ∈ Icc (-T) T, 0 ≤ qBar T m M s := by
  have hm_ne := nonEigenvalue_of_mem_Ioo hT
    ⟨hmT, by linarith [mul_neg_of_neg_of_pos hm0 hT, Real.pi_pos]⟩ hm0.ne
  have hMpos : 0 < M := by linarith
  let a := -m; let x := a * T
  have hx_eq : x = a * T := rfl
  have ha : 0 < a := neg_pos.mpr hm0
  have hx0 : 0 < x := mul_pos ha hT
  have hxpi : x < Real.pi / 4 := by dsimp [x, a]; linarith
  have hsin_x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  have hsub_x := cos_sub_sin_pos_of_Ioo ⟨by linarith [Real.pi_pos], hxpi⟩
  let M₀ := (1 / 2) * m * (-1 + Real.cot (m * T))
  have hM0_val : M₀ = a * (Real.cos x + Real.sin x) / (2 * Real.sin x) := by
    dsimp [M₀]; rw [Real.cot_eq_cos_div_sin, show m * T = -x by dsimp [x, a]; ring,
      Real.cos_neg, Real.sin_neg]; field_simp [hsin_x.ne']; dsimp [a]; ring
  have hsum_M0 : m + M₀ = a * (Real.cos x - Real.sin x) / (2 * Real.sin x) := by
    rw [hM0_val]; dsimp [a]; field_simp [hsin_x.ne']; ring
  have hM0_pos : 0 < m + M₀ := by rw [hsum_M0]; exact div_pos (mul_pos ha hsub_x) (by linarith)
  have hM_ratio : (Real.cos x + Real.sin x) / (Real.cos x - Real.sin x) ≤ M / (m + M) := by
    have hfrac : M₀ / (m + M₀) = (Real.cos x + Real.sin x) / (Real.cos x - Real.sin x) := by
      rw [hsum_M0, hM0_val]; field_simp [ha.ne', hsin_x.ne', hsub_x.ne']
    have hdiff : M / (m + M) - M₀ / (m + M₀) = a * (M₀ - M) / ((m + M) * (m + M₀)) := by
      dsimp [a]; field_simp [hmM.ne', hM0_pos.ne']; ring
    rw [← hfrac]; linarith [div_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hupp))
      (mul_nonneg hmM.le hM0_pos.le)]
  have h2sin_lt : 2 * Real.sin x < (Real.cos x + Real.sin x) / (Real.cos x - Real.sin x) :=
    (lt_div_iff₀ hsub_x).mpr (by nlinarith [Real.cos_le_one x])
  have hL_anti : StrictAntiOn (qBarNegF T m M) (Icc (-T) 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (-T) 0)
      (contDiff_qBarNegF T m M).continuous.continuousOn fun s hs ↦ ?_
    rw [interior_Icc] at hs; rw [(hasDerivAt_qBarNegF T m M s).deriv]
    have heq : qBarNegD T m M s = a * (Real.sin (a * (T + 2 * s)) / Real.sin x -
        (M / (m + M)) * ((Real.cos (a * (T + s)) + Real.sin (a * (T + s))) /
          (2 * Real.sin x))) := by
      rw [qBarNegD, show m * T = -x by dsimp [x, a]; ring,
        show m * (T + 2 * s) = -(a * (T + 2 * s)) by dsimp [a]; ring,
        show m * (T + s) = -(a * (T + s)) by dsimp [a]; ring,
        Real.sin_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg]
      dsimp [a]; field_simp [hmM.ne', hsin_x.ne']; ring
    rw [heq]; refine mul_neg_of_pos_of_neg ha (sub_neg.mpr ?_)
    have h1 : Real.sin (a * (T + 2 * s)) / Real.sin x < 1 := (div_lt_one hsin_x).mpr
      (Real.strictMonoOn_sin ⟨by nlinarith [hs.1, hxpi, Real.pi_pos, ha, hx_eq],
        by nlinarith [hs.2, hxpi, Real.pi_pos, ha, hx_eq]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by nlinarith [hs.2, ha, hx_eq]))
    have h2 := one_lt_cos_add_sin_of_Ioo (mul_pos ha (by linarith [hs.1]))
      ((by nlinarith [hs.2, ha, hx_eq] : a * (T + s) < x).trans hxpi)
    have h3 : 2 * Real.sin x < (M / (m + M)) *
        (Real.cos (a * (T + s)) + Real.sin (a * (T + s))) :=
      (h2sin_lt.trans_le hM_ratio).trans (lt_mul_of_one_lt_right (div_pos hMpos hmM) h2)
    have h4 : 1 < (M / (m + M)) * ((Real.cos (a * (T + s)) + Real.sin (a * (T + s))) /
        (2 * Real.sin x)) := by
      rw [mul_div_assoc']; exact (one_lt_div (by positivity)).mpr h3
    linarith
  have hR_anti : StrictAntiOn (qBarPosF T m M) (Icc 0 T) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 T)
      (contDiff_qBarPosF T m M).continuous.continuousOn fun s hs ↦ ?_
    rw [interior_Icc] at hs; rw [(hasDerivAt_qBarPosF T m M s).deriv]
    have heq : qBarPosD T m M s = a * (-Real.sin (a * (T - 2 * s)) / Real.sin x -
        (M / (m + M)) * ((Real.cos (a * (T - s)) - Real.sin (a * (T - s))) /
          (2 * Real.sin x))) := by
      rw [qBarPosD, show m * T = -x by dsimp [x, a]; ring,
        show m * (T - 2 * s) = -(a * (T - 2 * s)) by dsimp [a]; ring,
        show m * (T - s) = -(a * (T - s)) by dsimp [a]; ring,
        Real.sin_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg]
      dsimp [a]; field_simp [hmM.ne', hsin_x.ne']; ring
    rw [heq]; refine mul_neg_of_pos_of_neg ha (sub_neg.mpr ?_)
    have h1 : -Real.sin (a * (T - 2 * s)) / Real.sin x < 1 := by
      rw [div_lt_one hsin_x, neg_lt, ← Real.sin_neg]
      have h_low : -(a * T) < -(a * (T - 2 * s)) := by nlinarith [hs.1, ha]
      have h_hi : -(a * (T - 2 * s)) < a * T := by nlinarith [hs.2, ha]
      exact Real.strictMonoOn_sin
        ⟨by linarith [h_low, hxpi, hx_eq, Real.pi_pos],
          by linarith [h_hi, hxpi, hx_eq, Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [h_hi, hx_eq])
    have hu : 0 < a * (T - s) ∧ a * (T - s) < x :=
      ⟨mul_pos ha (by linarith [hs.2]), by nlinarith [hs.1, ha, hx_eq]⟩
    have h2 : Real.cos x - Real.sin x < Real.cos (a * (T - s)) - Real.sin (a * (T - s)) := by
      have hc := Real.strictAntiOn_cos ⟨hu.1.le, by linarith [Real.pi_pos, hxpi]⟩
        ⟨hx0.le, by linarith [Real.pi_pos]⟩ hu.2
      have hs' := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos, hu.1],
        by linarith [Real.pi_pos, hxpi]⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hu.2
      linarith
    have h3 : 2 * Real.sin x < (M / (m + M)) *
        (Real.cos (a * (T - s)) - Real.sin (a * (T - s))) := by
      have hcs : Real.cos x + Real.sin x ≤ (M / (m + M)) * (Real.cos x - Real.sin x) := by
        calc Real.cos x + Real.sin x
            = ((Real.cos x + Real.sin x) / (Real.cos x - Real.sin x)) *
                (Real.cos x - Real.sin x) := by field_simp [hsub_x.ne']
          _ ≤ (M / (m + M)) * (Real.cos x - Real.sin x) :=
              mul_le_mul_of_nonneg_right hM_ratio hsub_x.le
      have hlt := mul_lt_mul_of_pos_left h2 (div_pos hMpos hmM)
      linarith
    have h4 : 1 < (M / (m + M)) * ((Real.cos (a * (T - s)) - Real.sin (a * (T - s))) /
        (2 * Real.sin x)) := by
      rw [mul_div_assoc']; exact (one_lt_div (by positivity)).mpr h3
    linarith
  have hsin := ((nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm_ne).2
  have hqL_nn : 0 ≤ qBarZeroLeft T m M := by
    rw [qBarZeroLeft_eq_div hmM.ne' hsin]; exact div_nonneg (by linarith) hmM.le
  have hqT_gt := qBarZeroLeft_lt_qBar_T hT hT1 ⟨hmT, by linarith [mul_neg_of_neg_of_pos hm0 hT,
    Real.pi_pos]⟩ hm0.ne hmM hMpos
  intro s hs
  rcases lt_or_ge s 0 with hsneg | hsnonneg
  · rw [qBar_eq_qBarNegF hT hT1 hm_ne hmM.ne' ⟨hs.1, hsneg⟩]
    have hlt := hL_anti ⟨hs.1, hsneg.le⟩ ⟨neg_nonpos.mpr hT.le, le_rfl⟩ hsneg
    rw [qBarNegF_zero] at hlt; linarith
  · rw [qBar_eq_qBarPosF hT hT1 hm_ne hmM.ne' ⟨hsnonneg, hs.2⟩]
    have hle := hR_anti.antitoneOn ⟨hsnonneg, hs.2⟩ ⟨hT.le, le_rfl⟩ hs.2
    rw [← qBar_eq_qBarPosF hT hT1 hm_ne hmM.ne' ⟨hT.le, le_rfl⟩] at hle; linarith

private lemma qBar_nonneg_of_pos_param_nonneg_M {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hmT0 : 0 < m * T) (hmT : m * T < Real.pi / 4) (hM : 0 ≤ M)
    (hupp : M ≤ (1 / 2) * m * (-1 + Real.cot (m * T))) :
    ∀ s ∈ Icc (-T) T, 0 ≤ qBar T m M s := by
  have hm0 : 0 < m := pos_of_mul_pos_left hmT0 hT.le
  have hmM : 0 < m + M := by linarith
  have hm_ne := nonEigenvalue_of_mem_Ioo hT ⟨by linarith [Real.pi_pos], hmT⟩ hm0.ne'
  have hsin := ((nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm_ne).2
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hmT0 (by linarith [hmT, Real.pi_pos])
  have hcos_gt : ∀ u ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4), Real.sqrt 2 / 2 < Real.cos u :=
    fun u hu ↦ by
      have hua := abs_lt.mpr hu
      rw [← Real.cos_abs, ← Real.cos_pi_div_four]
      exact Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hua
  have hsc_neg : StrictConcaveOn ℝ (Icc (-T) 0) (qBarNegF T m M) := by
    refine strictConcaveOn_of_deriv2_neg (convex_Icc (-T) 0)
      (contDiff_qBarNegF T m M).continuous.continuousOn fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [Function.iterate_succ_apply, Function.iterate_one, show deriv (qBarNegF T m M) =
        qBarNegD T m M from funext fun x ↦ (hasDerivAt_qBarNegF T m M x).deriv,
      (hasDerivAt_qBarNegD T m M s).deriv, qBarNegDD]
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    have hcos := hcos_gt (m * (T + 2 * s)) ⟨by nlinarith [hs.1, hmT], by nlinarith [hs.2, hmT0]⟩
    have hsq : (Real.sin (m * (T + s)) + Real.cos (m * (T + s))) ^ 2 ≤ 2 := by
      nlinarith [sq_nonneg (Real.sin (m * (T + s)) - Real.cos (m * (T + s))),
        Real.sin_sq_add_cos_sq (m * (T + s))]
    have hle : Real.sin (m * (T + s)) + Real.cos (m * (T + s)) ≤ Real.sqrt 2 :=
      Real.le_sqrt_of_sq_le hsq
    have hsum : Real.sin (m * (T + s)) + Real.cos (m * (T + s)) <
        4 * Real.cos (m * (T + 2 * s)) := by
      nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    have hM_le : M * (Real.sin (m * (T + s)) + Real.cos (m * (T + s))) ≤
        M * (4 * Real.cos (m * (T + 2 * s))) := mul_le_mul_of_nonneg_left hsum.le hM
    have hpos_cos : 0 < Real.cos (m * (T + 2 * s)) := by nlinarith [Real.sqrt_nonneg 2]
    rw [show -4 * m ^ 2 * (m + M) * Real.cos (m * (T + 2 * s)) +
        m ^ 2 * M * (Real.sin (m * (T + s)) + Real.cos (m * (T + s))) =
      m ^ 2 * (-4 * m * Real.cos (m * (T + 2 * s)) +
        (M * (Real.sin (m * (T + s)) + Real.cos (m * (T + s))) -
          M * (4 * Real.cos (m * (T + 2 * s))))) by ring]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hm0.ne')
      (by linarith [mul_pos hm0 hpos_cos])
  have hsc_pos : StrictConcaveOn ℝ (Icc 0 T) (qBarPosF T m M) := by
    refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 T)
      (contDiff_qBarPosF T m M).continuous.continuousOn fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [Function.iterate_succ_apply, Function.iterate_one, show deriv (qBarPosF T m M) =
        qBarPosD T m M from funext fun x ↦ (hasDerivAt_qBarPosF T m M x).deriv,
      (hasDerivAt_qBarPosD T m M s).deriv, qBarPosDD]
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    have hcos := hcos_gt (m * (T - 2 * s)) ⟨by nlinarith [hs.2, hmT], by nlinarith [hs.1, hmT0]⟩
    have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsin_v : 0 < Real.sin (m * (T - s)) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hm0 (by linarith [hs.2] : 0 < T - s))
        (by nlinarith [hs.1, hmT, Real.pi_pos])
    have hdiff : Real.cos (m * (T - s)) - Real.sin (m * (T - s)) <
        4 * Real.cos (m * (T - 2 * s)) := by linarith [Real.cos_le_one (m * (T - s))]
    have hM_le : M * (Real.cos (m * (T - s)) - Real.sin (m * (T - s))) ≤
        M * (4 * Real.cos (m * (T - 2 * s))) := mul_le_mul_of_nonneg_left hdiff.le hM
    have hpos_cos : 0 < Real.cos (m * (T - 2 * s)) := by nlinarith [Real.sqrt_nonneg 2]
    nlinarith [sq_pos_of_ne_zero hm0.ne', mul_pos hm0 hpos_cos]
  have hqL_nn : 0 ≤ qBarZeroLeft T m M := by
    rw [qBarZeroLeft_eq_div hmM.ne' hsin]; exact div_nonneg (by linarith) hmM.le
  have hqR_pos : 0 < qBarZeroRight T m M := by
    rw [qBarZeroRight_eq_div hmM.ne' hsin]
    exact div_pos (neg_lt_pos_upper_bound hT ⟨by linarith [Real.pi_pos], hmT⟩ hm0.ne').1 hmM
  have hqT_nn : 0 ≤ qBar T m M T := by
    rcases eq_or_lt_of_le hM with rfl | hMpos
    · rw [qBar_eq_qBarPosF hT hT1 hm_ne hmM.ne' ⟨hT.le, le_rfl⟩]
      simpa [qBarPosF, qBarZeroRight_def, show m * (T - 2 * T) = -(m * T) by ring] using hqR_pos.le
    · exact (hqL_nn.trans_lt (qBarZeroLeft_lt_qBar_T hT hT1 ⟨by linarith [Real.pi_pos], hmT⟩
        hm0.ne' hmM hMpos)).le
  have hper := qBar_period hT hT1 hm_ne hmM.ne'
  intro s hs
  rcases lt_or_ge s 0 with hsneg | hsnonneg
  · rw [qBar_eq_qBarNegF hT hT1 hm_ne hmM.ne' ⟨hs.1, hsneg⟩]
    rcases eq_or_lt_of_le hs.1 with rfl | hsgt
    · rw [← qBar_eq_qBarNegF hT hT1 hm_ne hmM.ne' ⟨le_rfl, neg_lt_zero.mpr hT⟩, ← hper]
      exact hqT_nn
    · have hmin := strictConcaveOn_min_lt hsc_neg ⟨hsgt, hsneg⟩
      rw [qBarNegF_zero, ← qBar_eq_qBarNegF hT hT1 hm_ne hmM.ne' ⟨le_rfl, neg_lt_zero.mpr hT⟩,
        ← hper] at hmin
      exact (le_min hqT_nn hqL_nn).trans hmin.le
  · rw [qBar_eq_qBarPosF hT hT1 hm_ne hmM.ne' ⟨hsnonneg, hs.2⟩]
    rcases eq_or_lt_of_le hsnonneg with rfl | hsgt
    · rw [qBarPosF_zero]; exact hqR_pos.le
    · rcases eq_or_lt_of_le hs.2 with rfl | hslt
      · rw [← qBar_eq_qBarPosF hT hT1 hm_ne hmM.ne' ⟨hT.le, le_rfl⟩]; exact hqT_nn
      · have hmin := strictConcaveOn_min_lt hsc_pos ⟨hsgt, hslt⟩
        rw [qBarPosF_zero, ← qBar_eq_qBarPosF hT hT1 hm_ne hmM.ne' ⟨hT.le, le_rfl⟩] at hmin
        exact (le_min hqR_pos.le hqT_nn).trans hmin.le

/-- Pointwise and uniform strict positivity of `qBar T m M` on `[-T, T]` for `0 < T ≤ 1`,
`m * T ∈ (-π/4, π/4) \ {0}`, and `-m < M ≤ (1 / 2) * m * (-1 + cot (m * T))`. -/
theorem qBar_pos_of_le_upper_bound {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hmT : m * T ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4)) (hm : m ≠ 0)
    (hlow : -m < M) (hupp : M ≤ (1 / 2) * m * (-1 + Real.cot (m * T))) :
    (∀ s ∈ Icc (-T) T, 0 < qBar T m M s) ∧
      (M < (1 / 2) * m * (-1 + Real.cot (m * T)) →
        ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Icc (-T) T, c ≤ qBar T m M s) := by
  have hmM : 0 < m + M := by linarith
  have hm_ne := nonEigenvalue_of_mem_Ioo hT hmT hm
  have hsin := ((nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm_ne).2
  have hq_nn : ∀ s ∈ Icc (-T) T, 0 ≤ qBar T m M s := by
    rcases lt_or_gt_of_ne hm with hm0 | hm0
    · exact qBar_nonneg_of_neg_param_le hT hT1 hmT.1 hm0 hmM hupp
    · rcases le_or_gt 0 M with hM | hM
      · exact qBar_nonneg_of_pos_param_nonneg_M hT hT1 (mul_pos hm0 hT) hmT.2 hM hupp
      · have hc0 := (reflGreen_pos_of_mem_Ioo_zero_pi_div_four hT (mul_pos hm0 hT) hmT.2).2
        intro s hs; rw [qBar_eq_of_le_one hT hT1 hm_ne hmM.ne' hs]
        have h1 := (hc0 s hs s hs).2.le; rw [reflGreen_of_le le_rfl] at h1
        have h2 := (hc0 0 (mem_Icc_zero hT) s hs).2.le
        have hcoef : 0 ≤ -(M / (m + M)) := by rw [← neg_div]; exact div_nonneg (by linarith) hmM.le
        linarith [mul_nonneg hcoef h2]
  have hglb := isGlb_qBar_of_le_one hT hT1 hmT hm hmM hq_nn
  have hqR_pos : 0 < qBarZeroRight T m M := by
    rw [qBarZeroRight_eq_div hmM.ne' hsin]
    exact div_pos (neg_lt_pos_upper_bound hT hmT hm).1 hmM
  have hqL_nn : 0 ≤ qBarZeroLeft T m M := by
    rw [qBarZeroLeft_eq_div hmM.ne' hsin]; exact div_nonneg (by linarith) hmM.le
  refine ⟨fun s hs ↦ ?_, fun hlt ↦ ?_⟩
  · rcases lt_trichotomy M 0 with hM | rfl | hM
    · exact hqR_pos.trans_le ((hglb.2.1 hM).2 ⟨s, hs, rfl⟩)
    · have h0 := (hglb.2.2 rfl).2 ⟨s, hs, rfl⟩
      rw [qBar_zero_eq hT hT1 hm_ne hmM.ne'] at h0; exact hqR_pos.trans_le h0
    · exact hqL_nn.trans_lt ((hglb.1 hM).2 s hs)
  · rcases lt_trichotomy M 0 with hM | rfl | hM
    · exact ⟨qBarZeroRight T m M, hqR_pos, fun s hs ↦ (hglb.2.1 hM).2 ⟨s, hs, rfl⟩⟩
    · exact ⟨qBar T m 0 0, by rw [qBar_zero_eq hT hT1 hm_ne hmM.ne']; exact hqR_pos,
        fun s hs ↦ (hglb.2.2 rfl).2 ⟨s, hs, rfl⟩⟩
    · have hqL_pos : 0 < qBarZeroLeft T m M := by
        rw [qBarZeroLeft_eq_div hmM.ne' hsin]; exact div_pos (by linarith) hmM
      exact ⟨qBarZeroLeft T m M, hqL_pos, fun s hs ↦ ((hglb.1 hM).2 s hs).le⟩

/-! ### 3. Fixed-point operator limits -/

private lemma mul_reflGreen_pos_of_mem_Ioo {T m t s : ℝ} (hT : 0 < T)
    (hmT : m * T ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4)) (hm : m ≠ 0)
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T) : 0 < m * reflGreen T m t s := by
  rcases lt_or_gt_of_ne hm with hm0 | hm0
  · exact mul_pos_of_neg_of_neg hm0 (((reflGreen_neg_of_mem_Ioo_neg_pi_div_four_zero hT hmT.1
      (mul_neg_of_neg_of_pos hm0 hT)).2 t ht s hs).2.1)
  · exact mul_pos hm0 (((reflGreen_pos_of_mem_Ioo_zero_pi_div_four hT (mul_pos hm0 hT)
      hmT.2).2 t ht s hs).2)

private lemma fixedPointOpZero_eq_of_le_one {T m M₀ t s : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M₀ ≠ 0)
    (ht : t ∈ Icc (-T) T) (hG0 : reflGreen T m 0 s ≠ 0) :
    fixedPointOpZero T (reflGreen T m) (reflPieceGreen T m M₀) t s =
      (m + M₀) * reflGreen T m t s / reflGreen T m 0 s := by
  have ⟨hm_ne, _⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  have hint : ∫ r in (-T)..T, reflGreen T m t r * reflPieceGreen T m M₀ (truncZero r) s =
      reflGreen T m 0 s / (m + M₀) := by
    have hcongr : (∫ r in (-T)..T, reflGreen T m t r * reflPieceGreen T m M₀ (truncZero r) s) =
        ∫ r in (-T)..T, reflGreen T m t r * reflPieceGreen T m M₀ 0 s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [show ∀ᵐ r : ℝ, r ≠ T by simp [ae_iff, measure_singleton]] with r hr2 hr
      rw [uIoc_of_le (by linarith)] at hr
      rw [truncZero_eq_zero_of_abs_lt_one (abs_lt.mpr
        ⟨by linarith [hr.1], by linarith [hr.2.lt_of_ne hr2]⟩), Int.cast_zero]
    rw [hcongr, intervalIntegral.integral_mul_const, integral_reflGreen_eq_inv hT hm ht,
      reflPieceGreen_of_le_one hT hT1 hm hmM (mem_Icc_zero hT)]
    field_simp [hm_ne, hmM]; ring
  rw [fixedPointOpZero_def, hint]; field_simp [hmM, hG0]

/-- Diagonal evaluation and left limit of `fixedPointOpZero` in `t → s⁻` for `0 < T ≤ 1`. -/
theorem tendsto_fixedPointOpZero_le_one_fst_left {T m M₀ s : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hmT : m * T ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4)) (hm : m ≠ 0) (hmM : m + M₀ ≠ 0)
    (hs : s ∈ Ioo (-T) T) :
    fixedPointOpZero T (reflGreen T m) (reflPieceGreen T m M₀) s s =
      (m + M₀) * reflGreenUpper T m s s / reflGreen T m 0 s ∧
    Tendsto (fun t ↦ fixedPointOpZero T (reflGreen T m) (reflPieceGreen T m M₀) t s)
      (𝓝[<] s) (𝓝 (fixedPointOpZero T (reflGreen T m) (reflPieceGreen T m M₀) s s)) := by
  have hm_ne := nonEigenvalue_of_mem_Ioo hT hmT hm
  have hG0 : reflGreen T m 0 s ≠ 0 := (mul_ne_zero_iff.mp (mul_reflGreen_pos_of_mem_Ioo hT hmT hm
    (mem_Icc_zero hT) (Ioo_subset_Icc_self hs)).ne').2
  have hev : fixedPointOpZero T (reflGreen T m) (reflPieceGreen T m M₀) s s =
      (m + M₀) * reflGreenUpper T m s s / reflGreen T m 0 s := by
    rw [fixedPointOpZero_eq_of_le_one hT hT1 hm_ne hmM (Ioo_subset_Icc_self hs) hG0,
      reflGreen_of_le le_rfl]
  refine ⟨hev, hev ▸ (((tendsto_reflGreen_fst_left T m s).const_mul (m + M₀)).div_const
    (reflGreen T m 0 s)).congr' ?_⟩
  filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs.1)) self_mem_nhdsWithin]
    with t ht
  exact (fixedPointOpZero_eq_of_le_one hT hT1 hm_ne hmM
    ⟨ht.1.le, ht.2.le.trans hs.2.le⟩ hG0).symm

/-- Fixed-point boundary limit as `s → 0⁻`:
`fixedPointOpZero T (reflGreen T m) (reflPieceGreen T m M₀) s s →
(m + M₀) * (cos (m T) - sin (m T)) / (cos (m T) + sin (m T))`. -/
theorem tendsto_fixedPointOpZero_le_one_left {T m M₀ : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hmT : m * T ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4)) (hm : m ≠ 0) (hmM : m + M₀ ≠ 0) :
    Tendsto (fun s ↦ fixedPointOpZero T (reflGreen T m) (reflPieceGreen T m M₀) s s)
      (𝓝[<] 0)
      (𝓝 ((m + M₀) * (Real.cos (m * T) - Real.sin (m * T)) /
        (Real.cos (m * T) + Real.sin (m * T)))) := by
  have hm_ne := nonEigenvalue_of_mem_Ioo hT hmT hm
  have hsin := ((nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm_ne).2
  have hadd_pos := cos_add_sin_pos_of_Ioo hmT
  have hnum := ((((continuous_reflGreenUpper T m).comp (continuous_id.prodMk continuous_id)
    ).continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 0))).const_mul
    (m + M₀)
  have hden_ne : reflGreenLower T m 0 0 ≠ 0 := by
    rw [reflGreenLower_def]; simp only [add_zero, abs_zero, sub_zero]
    exact div_ne_zero hadd_pos.ne' (mul_ne_zero two_ne_zero hsin)
  have hratio : (m + M₀) * reflGreenUpper T m 0 0 / reflGreenLower T m 0 0 =
      (m + M₀) * (Real.cos (m * T) - Real.sin (m * T)) /
        (Real.cos (m * T) + Real.sin (m * T)) := by
    rw [reflGreenUpper_def, reflGreenLower_def]; simp only [add_zero, abs_zero, sub_zero]
    field_simp [hsin, hadd_pos.ne']
  rw [← hratio]
  refine (hnum.div (tendsto_reflGreen_snd_left T m 0) hden_ne).congr' ?_
  filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (neg_lt_zero.mpr hT)))
    self_mem_nhdsWithin] with s hs
  exact (tendsto_fixedPointOpZero_le_one_fst_left hT hT1 hmT hm hmM
    ⟨hs.1, hs.2.trans hT⟩).1.symm

/-- Fixed-point boundary limit as `s → 0⁺`:
`fixedPointOpZero T (reflGreen T m) (reflPieceGreen T m M₀) s s → m + M₀`. -/
theorem tendsto_fixedPointOpZero_le_one_right {T m M₀ : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hmT : m * T ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4)) (hm : m ≠ 0) (hmM : m + M₀ ≠ 0) :
    Tendsto (fun s ↦ fixedPointOpZero T (reflGreen T m) (reflPieceGreen T m M₀) s s)
      (𝓝[>] 0) (𝓝 (m + M₀)) := by
  have hsin := ((nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp
    (nonEigenvalue_of_mem_Ioo hT hmT hm)).2
  have hnum := ((((continuous_reflGreenUpper T m).comp
    (continuous_id.prodMk continuous_id)).continuousAt (x := (0 : ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))).const_mul (m + M₀)
  have hden_ne : reflGreenUpper T m 0 0 ≠ 0 := by
    rw [reflGreenUpper_def]; simp only [add_zero, abs_zero, sub_zero]
    exact div_ne_zero (cos_sub_sin_pos_of_Ioo hmT).ne' (mul_ne_zero two_ne_zero hsin)
  rw [← mul_div_cancel_right₀ (m + M₀) hden_ne]
  refine (hnum.div (tendsto_reflGreen_snd_right T m 0) hden_ne).congr' ?_
  filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT))]
    with s hs
  exact (tendsto_fixedPointOpZero_le_one_fst_left hT hT1 hmT hm hmM
    ⟨(neg_lt_zero.mpr hT).trans hs.1, hs.2⟩).1.symm

/-- Fixed-point equation characterization for `T ∈ (0, 1]`:
the `0⁻` fixed-point equation is equivalent to `M₀ = (1 / 2) * m * (-1 + cot (m * T))`, while
`M₀ = m + M₀` has no solution for `m ≠ 0`. -/
theorem fixedPointOpZero_le_one_fixed_iff {T m M₀ : ℝ} (hT : 0 < T)
    (hmT : m * T ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4)) (hm : m ≠ 0) :
    (M₀ = (m + M₀) * (Real.cos (m * T) - Real.sin (m * T)) /
      (Real.cos (m * T) + Real.sin (m * T)) ↔ M₀ = (1 / 2) * m * (-1 + Real.cot (m * T))) ∧
    M₀ ≠ m + M₀ := by
  have hsin := ((nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp
    (nonEigenvalue_of_mem_Ioo hT hmT hm)).2
  have hadd := (cos_add_sin_pos_of_Ioo hmT).ne'
  refine ⟨?_, fun h ↦ hm (by linarith)⟩
  rw [Real.cot_eq_cos_div_sin]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; field_simp [hsin, hadd]; ring⟩
  have hmul := congr_arg (· * (Real.cos (m * T) + Real.sin (m * T))) h
  rw [div_mul_cancel₀ _ hadd] at hmul
  field_simp [hsin]; linarith

end

end Papers.arxiv_2501_11652
