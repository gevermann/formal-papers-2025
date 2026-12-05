module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Márcio Matheus de Lima Barboza and
Francisco Márcio Barboza, "The Mean Value Theorem: Analytical Proof and Computational Approaches",
arXiv:2501.02449 (v1), https://arxiv.org/abs/2501.02449v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2501_02449.BisectionMethod

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2501_02449.AnalyticalProofs

/-!
# Worked Examples and Computational Verification

Lean 4 formalization of the worked examples from Márcio Matheus de Lima Barboza and Francisco
Márcio Barboza, *The Mean Value Theorem: Analytical Proof and Computational Approaches*
(`arXiv:2501.02449v1`, `templateArxiv.tex`), together with a
non-midpoint convex verification witness, a counterexample demonstrating left-endpoint drift in
the unguarded bisection algorithm on `Real.sin`, and the repaired verification via
`Papers.arxiv_2501_02449.mvtSignBisection`.

## Main declarations

* `Papers.arxiv_2501_02449.exampleParabola`, `Papers.arxiv_2501_02449.exampleParabola_apply`,
  `Papers.arxiv_2501_02449.exampleParabola_one`, `Papers.arxiv_2501_02449.exampleParabola_three`,
  `Papers.arxiv_2501_02449.exampleParabola_one_eq_three`,
  `Papers.arxiv_2501_02449.continuousOn_exampleParabola`,
  `Papers.arxiv_2501_02449.differentiableOn_exampleParabola`,
  `Papers.arxiv_2501_02449.hasDerivAt_exampleParabola`,
  `Papers.arxiv_2501_02449.deriv_exampleParabola`,
  `Papers.arxiv_2501_02449.exists_rolle_point_exampleParabola`,
  `Papers.arxiv_2501_02449.deriv_exampleParabola_eq_zero_iff`,
  `Papers.arxiv_2501_02449.unique_rolle_point_exampleParabola`,
  `Papers.arxiv_2501_02449.mvtBisection_exampleParabola`,
  `Papers.arxiv_2501_02449.mvtVerify_exampleParabola`: Rolle's theorem and bisection
  verification for `f(x) = x ^ 2 - 4 * x + 3` on `[1, 3]`.
* `Papers.arxiv_2501_02449.mvtBisection_cube_approx`: multi-step `ε / 2` approximation of the
  unique non-midpoint Mean Value Theorem witness `1 / Real.sqrt 3 ∈ (0, 1)` for `x ↦ x ^ 3` on
  `[0, 1]`.
* `Papers.arxiv_2501_02449.secantSlope_sin_zero_pi_div_two`,
  `Papers.arxiv_2501_02449.exists_mvt_point_sin_pi_div_two`,
  `Papers.arxiv_2501_02449.pi_div_four_lt_arccos_two_div_pi`,
  `Papers.arxiv_2501_02449.unique_mvt_point_sin_pi_div_two`: analytical Mean Value Theorem
  verification for `Real.sin` on `[0, Real.pi / 2]` with unique witness
  `Real.arccos (2 / Real.pi) ∈ (Real.pi / 4, Real.pi / 2)`.
* `Papers.arxiv_2501_02449.mvtBisection_sin_mem_Ioc_half_eps`,
  `Papers.arxiv_2501_02449.mvtBisection_sin_counterexample`: counterexample satisfying all
  stated regularity hypotheses showing that `mvtBisection Real.sin 0 (Real.pi / 2) ε` drifts into
  `(0, ε / 2]` away from `Real.arccos (2 / Real.pi)` for every `0 < ε ≤ Real.pi / 4`.
* `Papers.arxiv_2501_02449.mvtSignBisection_sin_approx`: repaired sharp `ε / 2` approximation
  of `Real.arccos (2 / Real.pi)` via `mvtSignBisection`.

## Source correspondence

Formalized from `templateArxiv.tex` (`arXiv:2501.02449v1`):
* Section 5, Subsection 5.1 ("Example 1: Simple Function - Parabolic (Rolle's Theorem)", lines
  213–230): `Papers.arxiv_2501_02449.exampleParabola`,
  `Papers.arxiv_2501_02449.exampleParabola_one`, `Papers.arxiv_2501_02449.exampleParabola_three`,
  `Papers.arxiv_2501_02449.exampleParabola_one_eq_three`,
  `Papers.arxiv_2501_02449.continuousOn_exampleParabola`,
  `Papers.arxiv_2501_02449.differentiableOn_exampleParabola`,
  `Papers.arxiv_2501_02449.hasDerivAt_exampleParabola`,
  `Papers.arxiv_2501_02449.deriv_exampleParabola`,
  `Papers.arxiv_2501_02449.exists_rolle_point_exampleParabola`,
  `Papers.arxiv_2501_02449.deriv_exampleParabola_eq_zero_iff`,
  `Papers.arxiv_2501_02449.unique_rolle_point_exampleParabola`,
  `Papers.arxiv_2501_02449.mvtBisection_exampleParabola`,
  `Papers.arxiv_2501_02449.mvtVerify_exampleParabola`.
* Section 5, Subsection 5.2 ("Example 2: Trigonometric Function (Mean Value Theorem)", lines
  232–252): `Papers.arxiv_2501_02449.secantSlope_sin_zero_pi_div_two`,
  `Papers.arxiv_2501_02449.exists_mvt_point_sin_pi_div_two`,
  `Papers.arxiv_2501_02449.pi_div_four_lt_arccos_two_div_pi`,
  `Papers.arxiv_2501_02449.unique_mvt_point_sin_pi_div_two`, and repaired computational
  verification `Papers.arxiv_2501_02449.mvtSignBisection_sin_approx`.
* Section 4, Algorithm 1 (lines 163–206) and Subsection 5.2 (lines
  232–252): counterexample witness `Papers.arxiv_2501_02449.mvtBisection_sin_mem_Ioc_half_eps` and
  `Papers.arxiv_2501_02449.mvtBisection_sin_counterexample`, together with the non-midpoint
  monotone-derivative benchmark `Papers.arxiv_2501_02449.mvtBisection_cube_approx`.
-/

public section

namespace Papers.arxiv_2501_02449

open Set

/-! ### Parabolic Function on `[1, 3]` -/

/-- The quadratic function `x ↦ x ^ 2 - 4 * x + 3`. -/
@[expose]
def exampleParabola (x : ℝ) : ℝ :=
  x ^ 2 - 4 * x + 3

/-- Evaluation formula for `exampleParabola`. -/
@[simp, grind =]
theorem exampleParabola_apply (x : ℝ) :
    exampleParabola x = x ^ 2 - 4 * x + 3 := rfl

/-- Value of `exampleParabola` at `1`. -/
theorem exampleParabola_one : exampleParabola 1 = 0 := by
  rw [exampleParabola_apply]
  norm_num

/-- Value of `exampleParabola` at `3`. -/
theorem exampleParabola_three : exampleParabola 3 = 0 := by
  rw [exampleParabola_apply]
  norm_num

/-- Endpoint equality `exampleParabola 1 = exampleParabola 3`. -/
theorem exampleParabola_one_eq_three :
    exampleParabola 1 = exampleParabola 3 := by
  rw [exampleParabola_one, exampleParabola_three]

/-- Derivative `HasDerivAt exampleParabola (2 * x - 4) x` at every real point `x`. -/
theorem hasDerivAt_exampleParabola (x : ℝ) :
    HasDerivAt exampleParabola (2 * x - 4) x := by
  have hfn : exampleParabola = fun t : ℝ ↦ t ^ 2 - 4 * t + 3 :=
    funext exampleParabola_apply
  rw [hfn]
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h2 : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 x := by
    simpa using (hasDerivAt_id' x).const_mul 4
  exact (h1.sub h2).add_const 3

/-- Evaluation of `deriv exampleParabola x`. -/
@[simp]
theorem deriv_exampleParabola (x : ℝ) :
    deriv exampleParabola x = 2 * x - 4 :=
  (hasDerivAt_exampleParabola x).deriv

/-- Continuity of `exampleParabola` on `[1, 3]`. -/
theorem continuousOn_exampleParabola :
    ContinuousOn exampleParabola (Icc 1 3) :=
  fun x _ ↦ (hasDerivAt_exampleParabola x).continuousAt.continuousWithinAt

/-- Differentiability of `exampleParabola` on `(1, 3)`. -/
theorem differentiableOn_exampleParabola :
    DifferentiableOn ℝ exampleParabola (Ioo 1 3) :=
  fun x _ ↦ (hasDerivAt_exampleParabola x).differentiableAt.differentiableWithinAt

/-- Existence of an interior Rolle point for `exampleParabola` on `(1, 3)`. -/
theorem exists_rolle_point_exampleParabola :
    ∃ c ∈ Ioo (1 : ℝ) 3, HasDerivAt exampleParabola 0 c :=
  exists_hasDerivAt_zero_Ioo (by norm_num) continuousOn_exampleParabola
    exampleParabola_one_eq_three differentiableOn_exampleParabola

/-- Characterization of critical points of `exampleParabola`. -/
theorem deriv_exampleParabola_eq_zero_iff {c : ℝ} :
    deriv exampleParabola c = 0 ↔ c = 2 := by
  rw [deriv_exampleParabola]
  constructor <;> intro hc <;> linarith

/-- The point `2 ∈ (1, 3)` is the unique Rolle point of `exampleParabola` on `(1, 3)`. -/
theorem unique_rolle_point_exampleParabola :
    (2 : ℝ) ∈ Ioo 1 3 ∧ HasDerivAt exampleParabola 0 2 ∧
      ∀ c ∈ Ioo (1 : ℝ) 3, deriv exampleParabola c = 0 → c = 2 := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, fun c _ hc ↦ deriv_exampleParabola_eq_zero_iff.mp hc⟩
  convert hasDerivAt_exampleParabola 2 using 1
  norm_num

/-- For every tolerance `ε : ℝ`, `mvtBisection exampleParabola 1 3 ε` returns the exact Rolle
witness `2`. -/
theorem mvtBisection_exampleParabola (ε : ℝ) :
    mvtBisection exampleParabola 1 3 ε = 2 := by
  have hmid : deriv exampleParabola ((1 + 3) / 2) = secantSlope exampleParabola 1 3 := by
    rw [secantSlope_eq_zero_of_eq exampleParabola_one_eq_three, deriv_exampleParabola]
    norm_num
  rw [mvtBisection_eq_midpoint_of_deriv_eq hmid]
  norm_num

/-- For every tolerance `ε : ℝ`, `mvtVerify exampleParabola 1 3 ε` returns `some 2`. -/
theorem mvtVerify_exampleParabola (ε : ℝ) :
    mvtVerify exampleParabola 1 3 ε = some 2 := by
  rw [mvtVerify_of_continuousOn_differentiableOn continuousOn_exampleParabola
    differentiableOn_exampleParabola, mvtBisection_exampleParabola]

/-! ### Non-Midpoint Multi-Step Witness on `[0, 1]` -/

/-- For any positive tolerance `ε`, `mvtBisection` applied to `x ↦ x ^ 3` on `[0, 1]` stays in
`(0, 1)` and approximates the non-midpoint Mean Value Theorem witness `1 / Real.sqrt 3` within
`ε / 2`. -/
theorem mvtBisection_cube_approx {ε : ℝ} (hε : 0 < ε) :
    mvtBisection (fun x : ℝ ↦ x ^ 3) 0 1 ε ∈ Ioo 0 1 ∧
      |mvtBisection (fun x : ℝ ↦ x ^ 3) 0 1 ε - 1 / Real.sqrt 3| ≤ ε / 2 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3
  have hab : (0 : ℝ) < 1 := by norm_num
  have hhas : ∀ x : ℝ, HasDerivAt f (3 * x ^ 2) x := fun x ↦ by
    simpa [f] using hasDerivAt_pow 3 x
  have hfc : ContinuousOn f (Icc 0 1) :=
    fun x _ ↦ (hhas x).continuousAt.continuousWithinAt
  have hfd : DifferentiableOn ℝ f (Ioo 0 1) :=
    fun x _ ↦ (hhas x).differentiableAt.differentiableWithinAt
  have hderiv : ∀ x : ℝ, deriv f x = 3 * x ^ 2 := fun x ↦ (hhas x).deriv
  have hstrict : StrictMonoOn (deriv f) (Ioo 0 1) := by
    intro x hx y hy hxy
    rw [hderiv x, hderiv y]
    nlinarith [hx.1, hxy]
  obtain ⟨hmem, c, hc_mem, _, huniq, herr⟩ :=
    mvtBisection_approx_unique_of_strictMonoOn_deriv hab hε hfc hfd hstrict
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_gt_one : 1 < Real.sqrt 3 := by
    by_contra hle
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hsqrt3_pos]
  have hw_mem : 1 / Real.sqrt 3 ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos one_pos hsqrt3_pos, (div_lt_one hsqrt3_pos).mpr hsqrt3_gt_one⟩
  have hslope : secantSlope f 0 1 = 1 := by
    rw [secantSlope_apply]
    simp [f]
  have hw_deriv_val : 3 * (1 / Real.sqrt 3) ^ 2 = secantSlope f 0 1 := by
    rw [hslope, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hw_has : HasDerivAt f (secantSlope f 0 1) (1 / Real.sqrt 3) := by
    rw [← hw_deriv_val]
    exact hhas (1 / Real.sqrt 3)
  have hcw : 1 / Real.sqrt 3 = c := huniq (1 / Real.sqrt 3) hw_mem hw_has
  refine ⟨hmem, ?_⟩
  simpa only [hcw] using herr

/-! ### Trigonometric Function `Real.sin` on `[0, π / 2]` -/

private lemma two_div_pi_lt_cos_pi_div_four :
    2 / Real.pi < Real.cos (Real.pi / 4) := by
  rw [Real.cos_pi_div_four]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h4_lt : 4 < 3 * Real.sqrt 2 := by
    by_contra hle
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsqrt2_pos]
  have hpi_gt : Real.sqrt 2 * 3 < Real.sqrt 2 * Real.pi :=
    mul_lt_mul_of_pos_left Real.pi_gt_three hsqrt2_pos
  have hmul : 2 * 2 < Real.sqrt 2 * Real.pi := by linarith
  exact (div_lt_div_iff₀ Real.pi_pos (by norm_num)).mpr hmul

private lemma secantSlope_sin_lt_deriv_Ioc {x : ℝ} (hx : x ∈ Ioc 0 (Real.pi / 4)) :
    secantSlope Real.sin 0 (Real.pi / 2) < deriv Real.sin x := by
  rw [secantSlope_apply, Real.sin_pi_div_two, Real.sin_zero, Real.deriv_sin]
  have hslope : (1 - 0) / (Real.pi / 2 - 0) = 2 / Real.pi := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [hslope]
  have hx_icc : x ∈ Icc 0 Real.pi := ⟨hx.1.le, by linarith [hx.2, Real.pi_pos]⟩
  have hpi4_icc : Real.pi / 4 ∈ Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hcos_le : Real.cos (Real.pi / 4) ≤ Real.cos x :=
    Real.strictAntiOn_cos.antitoneOn hx_icc hpi4_icc hx.2
  exact lt_of_lt_of_le two_div_pi_lt_cos_pi_div_four hcos_le

/-- Secant slope of `Real.sin` on `[0, Real.pi / 2]` equals `2 / Real.pi`. -/
theorem secantSlope_sin_zero_pi_div_two :
    secantSlope Real.sin 0 (Real.pi / 2) = 2 / Real.pi := by
  rw [secantSlope_apply, Real.sin_pi_div_two, Real.sin_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Existence of an interior Mean Value Theorem witness for `Real.sin` on `(0, Real.pi / 2)`. -/
theorem exists_mvt_point_sin_pi_div_two :
    ∃ c ∈ Ioo 0 (Real.pi / 2), HasDerivAt Real.sin (2 / Real.pi) c := by
  obtain ⟨c, hc_mem, hc_deriv⟩ := exists_hasDerivAt_eq_slope_Ioo (half_pos Real.pi_pos)
    Real.continuous_sin.continuousOn Real.differentiable_sin.differentiableOn
  rw [← secantSlope_apply, secantSlope_sin_zero_pi_div_two] at hc_deriv
  exact ⟨c, hc_mem, hc_deriv⟩

/-- Strict lower bound `Real.pi / 4 < Real.arccos (2 / Real.pi)`. -/
theorem pi_div_four_lt_arccos_two_div_pi :
    Real.pi / 4 < Real.arccos (2 / Real.pi) := by
  have h2pi_nonneg : 0 ≤ 2 / Real.pi := div_nonneg (by norm_num) Real.pi_pos.le
  have h2pi_le_one : 2 / Real.pi ≤ 1 :=
    (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  have hcos_eq : Real.cos (Real.arccos (2 / Real.pi)) = 2 / Real.pi :=
    Real.cos_arccos (by linarith) h2pi_le_one
  have hcos_lt : Real.cos (Real.arccos (2 / Real.pi)) < Real.cos (Real.pi / 4) := by
    rw [hcos_eq]
    exact two_div_pi_lt_cos_pi_div_four
  by_contra hle
  have hle' : Real.arccos (2 / Real.pi) ≤ Real.pi / 4 := not_lt.mp hle
  have harccos_icc : Real.arccos (2 / Real.pi) ∈ Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hpi4_icc : Real.pi / 4 ∈ Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hanti : Real.cos (Real.pi / 4) ≤ Real.cos (Real.arccos (2 / Real.pi)) :=
    Real.strictAntiOn_cos.antitoneOn harccos_icc hpi4_icc hle'
  linarith

/-- The point `Real.arccos (2 / Real.pi)` is the unique Mean Value Theorem witness for
`Real.sin` on `(0, Real.pi / 2)`. -/
theorem unique_mvt_point_sin_pi_div_two :
    Real.arccos (2 / Real.pi) ∈ Ioo 0 (Real.pi / 2) ∧
      HasDerivAt Real.sin (secantSlope Real.sin 0 (Real.pi / 2)) (Real.arccos (2 / Real.pi)) ∧
      ∀ c ∈ Ioo 0 (Real.pi / 2),
        deriv Real.sin c = secantSlope Real.sin 0 (Real.pi / 2) →
        c = Real.arccos (2 / Real.pi) := by
  have h2pi_pos : 0 < 2 / Real.pi := div_pos (by norm_num) Real.pi_pos
  have h2pi_le_one : 2 / Real.pi ≤ 1 :=
    (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  have hmem : Real.arccos (2 / Real.pi) ∈ Ioo 0 (Real.pi / 2) :=
    ⟨lt_trans (by positivity) pi_div_four_lt_arccos_two_div_pi,
      Real.arccos_lt_pi_div_two.mpr h2pi_pos⟩
  have hhas : HasDerivAt Real.sin (secantSlope Real.sin 0 (Real.pi / 2))
      (Real.arccos (2 / Real.pi)) := by
    rw [secantSlope_sin_zero_pi_div_two]
    have hcos : Real.cos (Real.arccos (2 / Real.pi)) = 2 / Real.pi :=
      Real.cos_arccos (by linarith) h2pi_le_one
    have hderiv := Real.hasDerivAt_sin (Real.arccos (2 / Real.pi))
    rw [hcos] at hderiv
    exact hderiv
  refine ⟨hmem, hhas, fun c hc_mem hc_deriv ↦ ?_⟩
  rw [Real.deriv_sin, secantSlope_sin_zero_pi_div_two] at hc_deriv
  rw [← hc_deriv, Real.arccos_cos hc_mem.1.le (by linarith [hc_mem.2, Real.pi_pos])]

/-- For every `0 < ε`, the unguarded bisection `mvtBisection Real.sin 0 (Real.pi / 2) ε` drifts
into the left boundary interval `(0, ε / 2]`. -/
theorem mvtBisection_sin_mem_Ioc_half_eps {ε : ℝ} (hε : 0 < ε) :
    mvtBisection Real.sin 0 (Real.pi / 2) ε ∈ Ioc 0 (ε / 2) := by
  have hmem := mvtBisection_mem_Ioc_left_of_lt_deriv (half_pos Real.pi_pos) hε
    (fun x hx ↦ secantSlope_sin_lt_deriv_Ioc ⟨hx.1, by linarith [hx.2]⟩)
  simpa only [zero_add] using hmem

/-- Counterexample showing that for every `0 < ε ≤ Real.pi / 4`, `Real.sin` on `[0, Real.pi / 2]`
satisfies all interval and regularity hypotheses while `mvtBisection Real.sin 0 (Real.pi / 2) ε`
remains more than `ε / 2` away from the unique Mean Value Theorem witness and retains a derivative
strictly exceeding the secant slope. -/
theorem mvtBisection_sin_counterexample {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ Real.pi / 4) :
    0 < Real.pi / 2 ∧
      ContinuousOn Real.sin (Icc 0 (Real.pi / 2)) ∧
      DifferentiableOn ℝ Real.sin (Ioo 0 (Real.pi / 2)) ∧
      mvtBisection Real.sin 0 (Real.pi / 2) ε ∈ Ioc 0 (ε / 2) ∧
      ∀ c ∈ Ioo 0 (Real.pi / 2),
        deriv Real.sin c = secantSlope Real.sin 0 (Real.pi / 2) →
        ε / 2 < |mvtBisection Real.sin 0 (Real.pi / 2) ε - c| ∧
          secantSlope Real.sin 0 (Real.pi / 2) <
            deriv Real.sin (mvtBisection Real.sin 0 (Real.pi / 2) ε) := by
  have hmem : mvtBisection Real.sin 0 (Real.pi / 2) ε ∈ Ioc 0 (ε / 2) :=
    mvtBisection_sin_mem_Ioc_half_eps hε
  refine ⟨half_pos Real.pi_pos, Real.continuous_sin.continuousOn,
    Real.differentiable_sin.differentiableOn, hmem, fun c hc_mem hc_deriv ↦ ?_⟩
  have hc_eq : c = Real.arccos (2 / Real.pi) :=
    unique_mvt_point_sin_pi_div_two.2.2 c hc_mem hc_deriv
  have hc_gt : Real.pi / 4 < c := by
    rw [hc_eq]
    exact pi_div_four_lt_arccos_two_div_pi
  have hsub_neg : mvtBisection Real.sin 0 (Real.pi / 2) ε - c < 0 := by
    linarith [hmem.2, hε, hε_le, hc_gt]
  have herr : ε / 2 < |mvtBisection Real.sin 0 (Real.pi / 2) ε - c| := by
    rw [abs_of_neg hsub_neg]
    linarith [hmem.2, hε_le, hc_gt]
  have hbis_ioc : mvtBisection Real.sin 0 (Real.pi / 2) ε ∈ Ioc 0 (Real.pi / 4) :=
    ⟨hmem.1, by linarith [hmem.2, hε, hε_le]⟩
  exact ⟨herr, secantSlope_sin_lt_deriv_Ioc hbis_ioc⟩

/-- For every `0 < ε`, the sign-bracketing procedure `mvtSignBisection Real.sin 0 (Real.pi / 2) ε`
lies in `(0, Real.pi / 2)` and approximates the unique witness `Real.arccos (2 / Real.pi)` within
`ε / 2`. -/
theorem mvtSignBisection_sin_approx {ε : ℝ} (hε : 0 < ε) :
    mvtSignBisection Real.sin 0 (Real.pi / 2) ε ∈ Ioo 0 (Real.pi / 2) ∧
      |mvtSignBisection Real.sin 0 (Real.pi / 2) ε - Real.arccos (2 / Real.pi)| ≤ ε / 2 := by
  have hdfc : ContinuousOn (deriv Real.sin) (Icc 0 (Real.pi / 2)) := by
    rw [Real.deriv_sin]
    exact Real.continuous_cos.continuousOn
  have h2pi_pos : 0 < 2 / Real.pi := div_pos (by norm_num) Real.pi_pos
  have h2pi_lt_one : 2 / Real.pi < 1 :=
    (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  have hsign : (deriv Real.sin 0 - secantSlope Real.sin 0 (Real.pi / 2)) *
      (deriv Real.sin (Real.pi / 2) - secantSlope Real.sin 0 (Real.pi / 2)) < 0 := by
    rw [Real.deriv_sin, Real.cos_zero, Real.cos_pi_div_two, secantSlope_sin_zero_pi_div_two,
      zero_sub]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr h2pi_lt_one) (neg_lt_zero.mpr h2pi_pos)
  obtain ⟨hmem, c, hc_mem, hhas, herr⟩ :=
    mvtSignBisection_approx_of_continuousOn_deriv (half_pos Real.pi_pos) hε
      Real.differentiable_sin.differentiableOn hdfc hsign
  have hc_eq : c = Real.arccos (2 / Real.pi) :=
    unique_mvt_point_sin_pi_div_two.2.2 c hc_mem hhas.deriv
  refine ⟨hmem, ?_⟩
  simpa only [hc_eq] using herr

end Papers.arxiv_2501_02449
