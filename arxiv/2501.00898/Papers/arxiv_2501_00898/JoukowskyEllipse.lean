module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lloyd N. Trefethen, "Numerical computation
   of the Schwarz function", arXiv:2501.00898, https://arxiv.org/abs/2501.00898. Original paper
   copyright (c) 2025 Lloyd N. Trefethen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.LogarithmicPotential.Basic
public import Papers.arxiv_2501_00898.ReflectionPrinciples

/-!
# The Joukowsky Ellipse, Schwarz Function Branches, and Confocal Reflection

This module formalizes the complex geometry, exterior square-root branch, Schwarz function
branches, confocal reflection domain, involution residual indicator, two-branch approximation
error, and explicit reflection orbits of the Joukowsky `ρ`-ellipse `E_ρ` (`ρ > 1`) in Lloyd N.
Trefethen, *Numerical computation of the Schwarz function* (`arXiv:2501.00898`):

1. **Geometry and analytic Jordan structure of `E_ρ`**: axis-sum identity `a_ρ + b_ρ = ρ`,
   focal-sum characterizations of `E_ρ` and its interior, and proofs that `E_ρ` is an analytic
   Jordan curve while its open upper half is an analytic Jordan arc.
2. **Exterior square root and Schwarz function branches**: the exterior holomorphic branch
   `Complex.joukowskySqrt` of `√(z² - 1)` on `ℂ \ [-1, 1]`, the two branches
   `Complex.ellipseSchwarz` and `Complex.ellipseSchwarzOtherBranch`, branch points at `±1`,
   Joukowsky pullbacks, boundary conjugation `S(z) = conj z` on `E_ρ`, and determination on
   `ℂ \ [-1, 1]` from the open upper half-ellipse.
3. **Confocal reflection domain and continuation witness**: the real-slit candidate domain
   `Complex.ellipsePaperCandidateDomain`, an imaginary-axis counterexample and universal disproof
   showing it is not a reflection domain for `E_ρ`, proof that `E_{ρ²} \ [-1, 1]` is a
   preconnected reflection domain for `E_ρ`, and a non-entire continuation witness across `E_ρ`.
4. **Involution residual, two-branch error, and reflection orbits**: the single-branch residual
   `Complex.schwarzInvolutionResidual`, two-branch error `Complex.schwarzTwoBranchError`, strict
   positivity of the single-branch residual paired with two-branch recovery outside
   `closure E_{ρ²}`, and closed-form and four-decimal orbits from `1.3i` and `3i` at `ρ = 2`.

## Main declarations

* `Papers.arxiv_2501_00898.bernsteinSemiMajor_add_bernsteinSemiMinor`,
  `Papers.arxiv_2501_00898.norm_joukowsky_sub_one_add_norm_joukowsky_add_one`,
  `Papers.arxiv_2501_00898.mem_bernsteinEllipseBoundary_iff_focal_sum`,
  `Papers.arxiv_2501_00898.mem_bernsteinEllipse_iff_focal_sum`,
  `Papers.arxiv_2501_00898.isAnalyticJordanCurve_bernsteinEllipseBoundary`,
  `Papers.arxiv_2501_00898.isAnalyticJordanArc_upperBernsteinEllipseBoundary`: geometry and
  Jordan structure.
* `Papers.arxiv_2501_00898.joukowskySqrt`, `Papers.arxiv_2501_00898.differentiableOn_joukowskySqrt`,
  `Papers.arxiv_2501_00898.analyticOnNhd_joukowskySqrt`,
  `Papers.arxiv_2501_00898.joukowskySqrt_joukowsky`,
  `Papers.arxiv_2501_00898.ellipseSchwarz`, `Papers.arxiv_2501_00898.ellipseSchwarzOtherBranch`,
  `Papers.arxiv_2501_00898.analyticOnNhd_ellipseSchwarz`,
  `Papers.arxiv_2501_00898.analyticOnNhd_ellipseSchwarzOtherBranch`,
  `Papers.arxiv_2501_00898.not_analyticAt_ellipseSchwarz_one`,
  `Papers.arxiv_2501_00898.not_analyticAt_ellipseSchwarz_neg_one`,
  `Papers.arxiv_2501_00898.ellipseSchwarz_joukowsky`,
  `Papers.arxiv_2501_00898.ellipseSchwarzOtherBranch_joukowsky`,
  `Papers.arxiv_2501_00898.ellipseSchwarz_eq_conj_on_boundary`,
  `Papers.arxiv_2501_00898.eqOn_ellipseSchwarz_of_upperHalf_schwarzFunction`: square-root and
  Schwarz branches.
* `Papers.arxiv_2501_00898.ellipsePaperCandidateDomain`,
  `Papers.arxiv_2501_00898.reflect_ellipseSchwarz_semiMinor_mem_slit`,
  `Papers.arxiv_2501_00898.not_isReflectionDomain_ellipsePaperCandidateDomain`,
  `Papers.arxiv_2501_00898.isPreconnected_bernsteinEllipse_sdiff_slit`,
  `Papers.arxiv_2501_00898.isReflectionDomain_bernsteinEllipseBoundary`,
  `Papers.arxiv_2501_00898.analyticOnNhd_schwarzFunctionReflection_ellipse_witness`: confocal
  reflection domain.
* `Papers.arxiv_2501_00898.schwarzInvolutionResidual`,
  `Papers.arxiv_2501_00898.schwarzTwoBranchError`,
  `Papers.arxiv_2501_00898.schwarzInvolutionResidual_pos_of_notMem_closure`,
  `Papers.arxiv_2501_00898.reflect_ellipseSchwarzOtherBranch_reflect_ellipseSchwarz`,
  `Papers.arxiv_2501_00898.ellipseSchwarz_two_orbit_onePointThreeI`,
  `Papers.arxiv_2501_00898.ellipseSchwarz_two_orbit_threeI`: residual indicators, sheet
  switching, and orbits.

## Source correspondence

Corresponds to `p.tex` (`arXiv:2501.00898`):
* `p.tex` lines 242–247: `Papers.arxiv_2501_00898.bernsteinSemiMajor_add_bernsteinSemiMinor`,
  `Papers.arxiv_2501_00898.norm_joukowsky_sub_one_add_norm_joukowsky_add_one`,
  `Papers.arxiv_2501_00898.mem_bernsteinEllipseBoundary_iff_focal_sum`,
  `Papers.arxiv_2501_00898.mem_bernsteinEllipse_iff_focal_sum`,
  `Papers.arxiv_2501_00898.isAnalyticJordanCurve_bernsteinEllipseBoundary`.
* Eq. (8) (`p.tex` lines 248–255): `Papers.arxiv_2501_00898.joukowskySqrt`,
  `Papers.arxiv_2501_00898.ellipseSchwarz`, `Papers.arxiv_2501_00898.analyticOnNhd_ellipseSchwarz`,
  `Papers.arxiv_2501_00898.not_analyticAt_ellipseSchwarz_one`,
  `Papers.arxiv_2501_00898.not_analyticAt_ellipseSchwarz_neg_one`,
  `Papers.arxiv_2501_00898.ellipseSchwarz_joukowsky`,
  `Papers.arxiv_2501_00898.ellipseSchwarz_eq_conj_on_boundary`.
* `p.tex` lines 256–260: `Papers.arxiv_2501_00898.ellipsePaperCandidateDomain`,
  `Papers.arxiv_2501_00898.isOpen_ellipsePaperCandidateDomain`,
  `Papers.arxiv_2501_00898.isPreconnected_ellipsePaperCandidateDomain`,
  `Papers.arxiv_2501_00898.bernsteinEllipseBoundary_subset_ellipsePaperCandidateDomain`,
  `Papers.arxiv_2501_00898.reflect_ellipseSchwarz_semiMinor_mem_slit`,
  `Papers.arxiv_2501_00898.not_isReflectionDomain_ellipsePaperCandidateDomain`,
  `Papers.arxiv_2501_00898.isPreconnected_bernsteinEllipse_sdiff_slit`,
  `Papers.arxiv_2501_00898.isReflectionDomain_bernsteinEllipseBoundary`,
  `Papers.arxiv_2501_00898.analyticOnNhd_schwarzFunctionReflection_ellipse_witness`.
* `p.tex` lines 345–359:
  `Papers.arxiv_2501_00898.isAnalyticJordanArc_upperBernsteinEllipseBoundary`,
  `Papers.arxiv_2501_00898.eqOn_ellipseSchwarz_of_upperHalf_schwarzFunction`.
* Eq. (11) (`p.tex` lines 360–371): `Papers.arxiv_2501_00898.schwarzInvolutionResidual`,
  `Papers.arxiv_2501_00898.schwarzInvolutionResidual_eq_zero_iff`,
  `Papers.arxiv_2501_00898.schwarzInvolutionResidual_eq_zero_of_isReflectionDomain`.
* Eq. (14) (`p.tex` lines 479–509): `Papers.arxiv_2501_00898.ellipseSchwarzOtherBranch`,
  `Papers.arxiv_2501_00898.schwarzTwoBranchError`,
  `Papers.arxiv_2501_00898.schwarzInvolutionResidual_pos_of_notMem_closure`,
  `Papers.arxiv_2501_00898.reflect_ellipseSchwarzOtherBranch_reflect_ellipseSchwarz`,
  `Papers.arxiv_2501_00898.ellipseSchwarz_two_orbit_onePointThreeI`,
  `Papers.arxiv_2501_00898.ellipseSchwarz_two_orbit_threeI`.
-/

@[expose] public section

namespace Papers.arxiv_2501_00898

open Filter Metric Set Topology Complex
open scoped ComplexConjugate

/-! ### Part 1: Geometry and Analytic Jordan Structure of the `ρ`-Ellipse -/

section EllipseGeometry

/-- The semi-major and semi-minor axis lengths of the `ρ`-ellipse sum to `ρ`. -/
@[simp, grind =] theorem bernsteinSemiMajor_add_bernsteinSemiMinor (ρ : ℝ) :
    bernsteinSemiMajor ρ + bernsteinSemiMinor ρ = ρ := by
  rw [bernsteinSemiMajor_def, bernsteinSemiMinor_def]; ring

/-- For every nonzero `w ∈ ℂ`, `‖joukowsky w - 1‖ + ‖joukowsky w + 1‖ = ‖w‖ + ‖w‖⁻¹`. -/
theorem norm_joukowsky_sub_one_add_norm_joukowsky_add_one {w : ℂ} (hw : w ≠ 0) :
    ‖joukowsky w - 1‖ + ‖joukowsky w + 1‖ = ‖w‖ + ‖w‖⁻¹ := by
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hsub : joukowsky w - 1 = (w - 1) ^ 2 / (2 * w) := by rw [joukowsky_def]; field_simp; ring
  have hadd : joukowsky w + 1 = (w + 1) ^ 2 / (2 * w) := by rw [joukowsky_def]; field_simp; ring
  have hpar : ‖w - 1‖ ^ 2 + ‖w + 1‖ ^ 2 = 2 * (‖w‖ ^ 2 + 1) := by
    simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, one_re, sub_im, one_im, add_re, add_im]
    ring
  rw [hsub, hadd, norm_div, norm_div, norm_pow, norm_pow, norm_mul, Complex.norm_ofNat,
    ← add_div, hpar]
  field_simp

private lemma add_inv_sub_add_inv {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x + x⁻¹) - (y + y⁻¹) = (x - y) * (x * y - 1) / (x * y) := by field_simp; ring

/-- Focal-distance characterization of `bernsteinEllipseBoundary ρ` (`ρ > 1`): `z` lies on `E_ρ`
if and only if `‖z - 1‖ + ‖z + 1‖ = ρ + ρ⁻¹`. -/
theorem mem_bernsteinEllipseBoundary_iff_focal_sum {ρ : ℝ} (hρ : 1 < ρ) {z : ℂ} :
    z ∈ bernsteinEllipseBoundary ρ ↔ ‖z - 1‖ + ‖z + 1‖ = ρ + ρ⁻¹ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  constructor
  · rw [bernsteinEllipseBoundary_def]; rintro ⟨w, hw, rfl⟩; rw [mem_sphere_zero_iff_norm] at hw
    rw [norm_joukowsky_sub_one_add_norm_joukowsky_add_one (norm_ne_zero_iff.mp (hw ▸ hρ0.ne')), hw]
  · intro hsum
    obtain ⟨w, hw1, rfl⟩ := exists_one_le_norm_joukowsky_eq z
    have hwn : 0 < ‖w‖ := zero_lt_one.trans_le hw1
    rw [norm_joukowsky_sub_one_add_norm_joukowsky_add_one (norm_ne_zero_iff.mp hwn.ne')] at hsum
    have hdiff : (‖w‖ - ρ) * (‖w‖ * ρ - 1) / (‖w‖ * ρ) = 0 := by
      rw [← add_inv_sub_add_inv hwn.ne' hρ0.ne', hsum, sub_self]
    rw [div_eq_zero_iff, mul_eq_zero] at hdiff
    refine joukowsky_mem_bernsteinEllipseBoundary ?_
    rcases hdiff with (h1 | h2) | h3
    · linarith
    · nlinarith
    · exact absurd h3 (mul_pos hwn hρ0).ne'

/-- Focal-distance characterization of `bernsteinEllipse ρ` (`ρ > 1`): `z` lies in
`bernsteinEllipse ρ` if and only if `‖z - 1‖ + ‖z + 1‖ < ρ + ρ⁻¹`. -/
theorem mem_bernsteinEllipse_iff_focal_sum {ρ : ℝ} (hρ : 1 < ρ) {z : ℂ} :
    z ∈ bernsteinEllipse ρ ↔ ‖z - 1‖ + ‖z + 1‖ < ρ + ρ⁻¹ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  constructor
  · rw [bernsteinEllipse_def]; rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
    have hwn : 0 < ‖w‖ := (inv_pos.mpr hρ0).trans hw1
    rw [norm_joukowsky_sub_one_add_norm_joukowsky_add_one (norm_ne_zero_iff.mp hwn.ne')]
    have hmul : 1 < ρ * ‖w‖ := by linarith [(inv_lt_iff_one_lt_mul₀ hρ0).mp hw1]
    have hpos : 0 < (ρ - ‖w‖) * (ρ * ‖w‖ - 1) / (ρ * ‖w‖) :=
      div_pos (mul_pos (sub_pos.mpr hw2) (sub_pos.mpr hmul)) (mul_pos hρ0 hwn)
    linarith [add_inv_sub_add_inv hρ0.ne' hwn.ne']
  · intro hlt
    obtain ⟨w, hw1, rfl⟩ := exists_one_le_norm_joukowsky_eq z
    have hwn : 0 < ‖w‖ := zero_lt_one.trans_le hw1
    rw [norm_joukowsky_sub_one_add_norm_joukowsky_add_one (norm_ne_zero_iff.mp hwn.ne')] at hlt
    have hw2 : ‖w‖ < ρ := by
      by_contra! hge
      have hnn : 0 ≤ (‖w‖ - ρ) * (‖w‖ * ρ - 1) / (‖w‖ * ρ) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hge) (by nlinarith)) (mul_pos hwn hρ0).le
      linarith [add_inv_sub_add_inv hwn.ne' hρ0.ne']
    exact joukowsky_mem_bernsteinEllipse ((inv_lt_one_of_one_lt₀ hρ).trans_le hw1) hw2

private lemma scaledJoukowsky_props {ρ : ℝ} (hρ : 1 < ρ) :
    let U : Set ℂ := {ζ : ℂ | ρ⁻¹ < ‖ζ‖}
    let φ : ℂ → ℂ := fun ζ ↦ joukowsky ((ρ : ℂ) * ζ)
    IsOpen U ∧ Metric.sphere (0 : ℂ) 1 ⊆ U ∧ AnalyticOnNhd ℂ φ U ∧ Set.InjOn φ U ∧
      ∀ w ∈ Metric.sphere (0 : ℂ) 1, deriv φ w ≠ 0 := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ0.ne'
  let U : Set ℂ := {ζ : ℂ | ρ⁻¹ < ‖ζ‖}
  let φ : ℂ → ℂ := fun ζ ↦ joukowsky ((ρ : ℂ) * ζ)
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hSU : Metric.sphere (0 : ℂ) 1 ⊆ U := fun ζ hζ ↦ by
    rw [Set.mem_ofPred_eq, mem_sphere_zero_iff_norm.mp hζ]; exact inv_lt_one_of_one_lt₀ hρ
  have hφ_diff : DifferentiableOn ℂ φ U := fun ζ hζ ↦ by
    have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp ((inv_pos.mpr hρ0).trans hζ).ne'
    exact ((differentiableAt_joukowsky (mul_ne_zero hρc hζ0)).comp ζ
      (differentiableAt_id.const_mul (ρ : ℂ))).differentiableWithinAt
  have hinj : Set.InjOn φ U := fun ζ₁ hζ₁ ζ₂ hζ₂ heq ↦ by
    have hζ₁0 : ζ₁ ≠ 0 := norm_ne_zero_iff.mp ((inv_pos.mpr hρ0).trans hζ₁).ne'
    have hζ₂0 : ζ₂ ≠ 0 := norm_ne_zero_iff.mp ((inv_pos.mpr hρ0).trans hζ₂).ne'
    rcases (joukowsky_eq_joukowsky_iff (mul_ne_zero hρc hζ₁0) (mul_ne_zero hρc hζ₂0)).mp heq with
      h1 | hmul
    · exact mul_left_cancel₀ hρc h1
    · have hn1 := (inv_lt_iff_one_lt_mul₀ hρ0).mp hζ₁
      have hn2 := (inv_lt_iff_one_lt_mul₀ hρ0).mp hζ₂
      have hprod : ‖(ρ : ℂ) * ζ₁ * ((ρ : ℂ) * ζ₂)‖ = 1 := by rw [hmul, norm_one]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le] at hprod
      nlinarith
  refine ⟨hU, hSU, hφ_diff.analyticOnNhd hU, hinj, fun w hw ↦ ?_⟩
  have hwn : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have hu0 : (ρ : ℂ) * w ≠ 0 := mul_ne_zero hρc (norm_ne_zero_iff.mp (hwn ▸ one_ne_zero))
  have hd_jouk : HasDerivAt joukowsky ((1 - (((ρ : ℂ) * w) ^ 2)⁻¹) / 2) ((ρ : ℂ) * w) := by
    rw [funext joukowsky_def, sub_eq_add_neg]
    exact ((hasDerivAt_id ((ρ : ℂ) * w)).add (hasDerivAt_inv hu0)).div_const 2
  have hd_mul : HasDerivAt (fun ζ : ℂ ↦ (ρ : ℂ) * ζ) (ρ : ℂ) w := by
    simpa using (hasDerivAt_id w).const_mul (ρ : ℂ)
  have hd_φ : deriv φ w = (1 - (((ρ : ℂ) * w) ^ 2)⁻¹) / 2 * (ρ : ℂ) :=
    (hd_jouk.comp w hd_mul).deriv
  rw [hd_φ]
  refine mul_ne_zero (div_ne_zero (sub_ne_zero.mpr fun h1 ↦ ?_) two_ne_zero) hρc
  have hnsq : ‖((ρ : ℂ) * w) ^ 2‖ = 1 := by rw [inv_eq_one.mp h1.symm, norm_one]
  rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le, hwn, mul_one] at hnsq
  nlinarith

/-- For `ρ > 1`, the `ρ`-ellipse `bernsteinEllipseBoundary ρ` is an analytic Jordan curve. -/
theorem isAnalyticJordanCurve_bernsteinEllipseBoundary {ρ : ℝ} (hρ : 1 < ρ) :
    IsAnalyticJordanCurve (bernsteinEllipseBoundary ρ) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  obtain ⟨hU, hSU, hφ, hinj, hderiv⟩ := scaledJoukowsky_props hρ
  refine ⟨{ζ : ℂ | ρ⁻¹ < ‖ζ‖}, fun ζ ↦ joukowsky ((ρ : ℂ) * ζ), hU, hSU, hφ, hinj, hderiv, ?_⟩
  rw [bernsteinEllipseBoundary_def]; ext z; constructor
  · rintro ⟨w, hw, rfl⟩; rw [mem_sphere_zero_iff_norm] at hw
    refine ⟨(ρ : ℂ)⁻¹ * w, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hρ0.le, hw, inv_mul_cancel₀ hρ0.ne']
    · dsimp only; rw [← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr hρ0.ne'), one_mul]
  · rintro ⟨ζ, hζ, rfl⟩; refine ⟨(ρ : ℂ) * ζ, ?_, rfl⟩
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
      mem_sphere_zero_iff_norm.mp hζ, mul_one]

private lemma unitCircleArc_zero_pi_eq :
    unitCircleArc 0 Real.pi = Metric.sphere (0 : ℂ) 1 ∩ {ζ : ℂ | 0 < ζ.im} := by
  ext ζ; constructor
  · intro hζ; refine ⟨unitCircleArc_subset_sphere 0 Real.pi hζ, ?_⟩
    obtain ⟨t, ht, rfl⟩ := mem_unitCircleArc.mp hζ
    rw [Set.mem_ofPred_eq, mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  · rintro ⟨hζS, hζim⟩
    rw [mem_sphere_zero_iff_norm] at hζS; rw [Set.mem_ofPred_eq] at hζim
    have hexp : Complex.exp (Complex.I * (Complex.arg ζ : ℂ)) = ζ := by
      have harg := Complex.norm_mul_exp_arg_mul_I ζ
      rwa [hζS, ofReal_one, one_mul, mul_comm] at harg
    have hsin : Real.sin (Complex.arg ζ) = ζ.im := by
      conv_rhs => rw [← hexp, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    have hpos : 0 < Complex.arg ζ := by
      by_contra hle; push Not at hle
      have hsin_nn : 0 ≤ Real.sin (-Complex.arg ζ) := by
        rcases eq_or_lt_of_le (neg_nonneg.mpr hle) with h0 | hgt
        · rw [← h0, Real.sin_zero]
        · exact (Real.sin_pos_of_pos_of_lt_pi hgt (neg_lt.mpr (Complex.neg_pi_lt_arg ζ))).le
      rw [Real.sin_neg] at hsin_nn; linarith
    have hlt_pi : Complex.arg ζ < Real.pi :=
      lt_of_le_of_ne (Complex.arg_le_pi ζ) fun heq ↦ by rw [heq, Real.sin_pi] at hsin; linarith
    exact mem_unitCircleArc.mpr ⟨Complex.arg ζ, ⟨hpos, hlt_pi⟩, hexp⟩

/-- For `ρ > 1`, the open upper half `bernsteinEllipseBoundary ρ ∩ {z | 0 < z.im}` of the
`ρ`-ellipse is an analytic Jordan arc. -/
theorem isAnalyticJordanArc_upperBernsteinEllipseBoundary {ρ : ℝ} (hρ : 1 < ρ) :
    IsAnalyticJordanArc (bernsteinEllipseBoundary ρ ∩ {z : ℂ | 0 < z.im}) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hb_pos : 0 < bernsteinSemiMinor ρ := bernsteinSemiMinor_pos hρ
  obtain ⟨hU, hSU, hφ, hinj, hderiv⟩ := scaledJoukowsky_props hρ
  refine ⟨0, Real.pi, {ζ : ℂ | ρ⁻¹ < ‖ζ‖}, fun ζ ↦ joukowsky ((ρ : ℂ) * ζ), Real.pi_pos,
    by linarith [Real.pi_pos], hU, (unitCircleArc_subset_sphere 0 Real.pi).trans hSU, hφ, hinj,
    fun w hw ↦ hderiv w (unitCircleArc_subset_sphere 0 Real.pi hw), ?_⟩
  rw [unitCircleArc_zero_pi_eq, bernsteinEllipseBoundary_def]
  have him_eq : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1,
      (joukowsky ((ρ : ℂ) * ζ)).im = bernsteinSemiMinor ρ * ζ.im := fun ζ hζ ↦ by
    have hnsq : normSq ((ρ : ℂ) * ζ) = ρ ^ 2 := by
      rw [normSq_eq_norm_sq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
        mem_sphere_zero_iff_norm.mp hζ, mul_one]
    rw [joukowsky_def, bernsteinSemiMinor_def]
    simp only [div_ofNat_im, add_im, inv_im, hnsq, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    field_simp [hρ0.ne']; ring
  ext z; constructor
  · rintro ⟨⟨w, hw, rfl⟩, hzim⟩; rw [mem_sphere_zero_iff_norm] at hw
    let ζ : ℂ := (ρ : ℂ)⁻¹ * w
    have hζS : ζ ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hρ0.le, hw, inv_mul_cancel₀ hρ0.ne']
    have hw_eq : (ρ : ℂ) * ζ = w := by
      dsimp [ζ]; rw [← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr hρ0.ne'), one_mul]
    rw [Set.mem_ofPred_eq, ← hw_eq, him_eq ζ hζS] at hzim
    exact ⟨ζ, ⟨hζS, pos_of_mul_pos_right hzim hb_pos.le⟩, by dsimp only; rw [hw_eq]⟩
  · rintro ⟨ζ, ⟨hζS, hζim⟩, rfl⟩
    refine ⟨⟨(ρ : ℂ) * ζ, ?_, rfl⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
        mem_sphere_zero_iff_norm.mp hζS, mul_one]
    · rw [Set.mem_ofPred_eq, him_eq ζ hζS]; exact mul_pos hb_pos hζim

end EllipseGeometry

/-! ### Part 2: Exterior Holomorphic Square Root and Schwarz Function Branches -/

section ExteriorSquareRootAndSchwarzBranches

/-- The exterior holomorphic square root `(z + 1) * ((z - 1) / (z + 1)) ^ (1 / 2)` of
`z ^ 2 - 1`. -/
noncomputable def joukowskySqrt (z : ℂ) : ℂ := (z + 1) * ((z - 1) / (z + 1)) ^ (1 / 2 : ℂ)

/-- Explicit formula for `Complex.joukowskySqrt`. -/
theorem joukowskySqrt_def (z : ℂ) :
    joukowskySqrt z = (z + 1) * ((z - 1) / (z + 1)) ^ (1 / 2 : ℂ) := rfl

@[simp, grind =] theorem joukowskySqrt_one : joukowskySqrt 1 = 0 := by
  rw [joukowskySqrt_def, sub_self, zero_div, Complex.zero_cpow (by norm_num), mul_zero]

@[simp, grind =] theorem joukowskySqrt_neg_one : joukowskySqrt (-1) = 0 := by
  rw [joukowskySqrt_def, neg_add_cancel, zero_mul]

/-- For every `z ∈ ℂ`, `joukowskySqrt z ^ 2 = z ^ 2 - 1`. -/
theorem joukowskySqrt_sq (z : ℂ) : joukowskySqrt z ^ 2 = z ^ 2 - 1 := by
  by_cases hz1 : z = 1
  · simp [hz1]
  by_cases hzn1 : z = -1
  · simp [hzn1]
  have hadd : z + 1 ≠ 0 := fun h ↦ hzn1 (eq_neg_of_add_eq_zero_left h)
  have hdiv : (z - 1) / (z + 1) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hz1) hadd
  have hcpow_sq : (((z - 1) / (z + 1)) ^ (1 / 2 : ℂ)) ^ 2 = (z - 1) / (z + 1) := by
    rw [Complex.cpow_def_of_ne_zero hdiv, sq, ← Complex.exp_add]
    have hhalf : Complex.log ((z - 1) / (z + 1)) * (1 / 2) +
        Complex.log ((z - 1) / (z + 1)) * (1 / 2) = Complex.log ((z - 1) / (z + 1)) := by ring
    rw [hhalf, Complex.exp_log hdiv]
  rw [joukowskySqrt_def, mul_pow, hcpow_sq]; field_simp; ring

private lemma convex_linear_gt (L : ℂ → ℝ)
    (hL : ∀ (x y : ℂ) (u v : ℝ), L (u • x + v • y) = u * L x + v * L y) (a : ℝ) :
    Convex ℝ {z : ℂ | a < L z} := by
  rintro x hx y hy u v hu hv huv; rw [Set.mem_ofPred_eq] at hx hy ⊢; rw [hL]
  have hid : u * L x + v * L y - a = u * (L x - a) + v * (L y - a) := by
    calc u * L x + v * L y - a = u * L x + v * L y - (u + v) * a := by rw [huv, one_mul]
      _ = u * (L x - a) + v * (L y - a) := by ring
  rcases eq_or_lt_of_le hu with rfl | hu'
  · obtain rfl : v = 1 := by linarith
    linarith
  · linarith [mul_pos hu' (sub_pos.mpr hx), mul_nonneg hv (sub_pos.mpr hy).le]

private lemma convex_re_gt (a : ℝ) : Convex ℝ {z : ℂ | a < z.re} :=
  convex_linear_gt Complex.re (fun _ _ _ _ ↦ by simp [real_smul]) a

private lemma convex_re_lt (b : ℝ) : Convex ℝ {z : ℂ | z.re < b} := by
  simpa [neg_lt] using
    convex_linear_gt (fun z ↦ -z.re) (fun _ _ _ _ ↦ by simp [real_smul]; ring) (-b)

private lemma convex_im_gt (a : ℝ) : Convex ℝ {z : ℂ | a < z.im} :=
  convex_linear_gt Complex.im (fun _ _ _ _ ↦ by simp [real_smul]) a

private lemma convex_im_lt (b : ℝ) : Convex ℝ {z : ℂ | z.im < b} := by
  simpa [neg_lt] using
    convex_linear_gt (fun z ↦ -z.im) (fun _ _ _ _ ↦ by simp [real_smul]; ring) (-b)

private lemma isOpen_compl_ofReal_Icc : IsOpen (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ :=
  (isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl

private lemma isPreconnected_compl_ofReal_Icc :
    IsPreconnected (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ := by
  let Hpos : Set ℂ := {z : ℂ | 0 < z.im}
  let Hneg : Set ℂ := {z : ℂ | z.im < 0}
  let Vpos : Set ℂ := {z : ℂ | 1 < z.re}
  let Vneg : Set ℂ := {z : ℂ | z.re < -1}
  have heq : (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ = Hpos ∪ Vpos ∪ Hneg ∪ Vneg := by
    ext z; constructor
    · intro hz
      rcases lt_trichotomy z.im 0 with hlt | h0 | hgt
      · exact Or.inl (Or.inr hlt)
      · rcases lt_or_ge z.re (-1) with hre1 | hre1
        · exact Or.inr hre1
        · exact (le_or_gt z.re 1).elim
            (fun hre2 ↦ absurd ⟨z.re, ⟨hre1, hre2⟩, Complex.ext rfl h0.symm⟩ hz)
            (fun hre2 ↦ Or.inl (Or.inl (Or.inr hre2)))
      · exact Or.inl (Or.inl (Or.inl hgt))
    · rintro (((hz | hz) | hz) | hz) <;> rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      · simp [Hpos] at hz
      · simp [Vpos] at hz; linarith
      · simp [Hneg] at hz
      · simp [Vneg] at hz; linarith
  rw [heq]
  have h1 := (convex_im_gt 0).isPreconnected.union'
    ⟨(2 : ℂ) + Complex.I, by simp, by simp⟩ (convex_re_gt 1).isPreconnected
  have h2 := h1.union' ⟨(2 : ℂ) - Complex.I, Or.inr (by simp), by simp⟩
    (convex_im_lt 0).isPreconnected
  exact h2.union' ⟨(-2 : ℂ) + Complex.I, Or.inl (Or.inl (by simp [Hpos])),
    by simp [Vneg]⟩ (convex_re_lt (-1)).isPreconnected

private lemma sub_one_div_add_one_mem_slitPlane {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :
    (z - 1) / (z + 1) ∈ Complex.slitPlane := by
  have hadd : z + 1 ≠ 0 := fun h ↦
    hz ⟨-1, ⟨le_rfl, by norm_num⟩, by simp [eq_neg_of_add_eq_zero_left h]⟩
  rw [Complex.mem_slitPlane_iff]
  by_contra! hnot; obtain ⟨hre, him⟩ := hnot
  let t : ℝ := ((z - 1) / (z + 1)).re
  have hlin : z - 1 = (t : ℂ) * (z + 1) :=
    (div_eq_iff hadd).mp (Complex.ext rfl (him.trans (Complex.ofReal_im t).symm))
  have h1mt_pos : 0 < 1 - t := by linarith [show t ≤ 0 from hre]
  have hmul_z : ((1 - t : ℝ) : ℂ) * z = ((1 + t : ℝ) : ℂ) := by push_cast; linear_combination hlin
  have hz_eq : z = (((1 + t) / (1 - t) : ℝ) : ℂ) :=
    mul_left_cancel₀ (ofReal_ne_zero.mpr h1mt_pos.ne')
      (by rw [hmul_z, ← ofReal_mul, mul_div_cancel₀ _ h1mt_pos.ne'])
  exact hz ⟨(1 + t) / (1 - t),
    ⟨by rw [le_div_iff₀ h1mt_pos]; linarith, by rw [div_le_iff₀ h1mt_pos]; linarith⟩, hz_eq.symm⟩

/-- `joukowskySqrt` is complex differentiable on `(Complex.ofReal '' Set.Icc (-1) 1)ᶜ`. -/
theorem differentiableOn_joukowskySqrt :
    DifferentiableOn ℂ joukowskySqrt (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ := fun z hz ↦ by
  have hadd : z + 1 ≠ 0 := fun h ↦
    hz ⟨-1, ⟨le_rfl, by norm_num⟩, by simp [eq_neg_of_add_eq_zero_left h]⟩
  have hrat : DifferentiableAt ℂ (fun u : ℂ ↦ (u - 1) / (u + 1)) z :=
    (differentiableAt_id.sub (differentiableAt_const 1)).div
      (differentiableAt_id.add (differentiableAt_const 1)) hadd
  exact ((differentiableAt_id.add (differentiableAt_const 1)).mul
    (hrat.cpow_const (sub_one_div_add_one_mem_slitPlane hz))).differentiableWithinAt

/-- `joukowskySqrt` is complex analytic on `(Complex.ofReal '' Set.Icc (-1) 1)ᶜ`. -/
theorem analyticOnNhd_joukowskySqrt :
    AnalyticOnNhd ℂ joukowskySqrt (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ :=
  differentiableOn_joukowskySqrt.analyticOnNhd isOpen_compl_ofReal_Icc

private lemma isPreconnected_one_lt_norm : IsPreconnected {w : ℂ | 1 < ‖w‖} := by
  have himg : Complex.exp '' {z : ℂ | 0 < z.re} = {w : ℂ | 1 < ‖w‖} := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; rw [Set.mem_ofPred_eq] at hz ⊢
      rwa [Complex.norm_exp, Real.one_lt_exp_iff]
    · intro hw; rw [Set.mem_ofPred_eq] at hw
      exact ⟨Complex.log w, by rw [Set.mem_ofPred_eq, Complex.log_re]; exact Real.log_pos hw,
        Complex.exp_log (norm_ne_zero_iff.mp (zero_lt_one.trans hw).ne')⟩
  rw [← himg]
  exact (convex_re_gt 0).isPreconnected.image _ Complex.continuous_exp.continuousOn

private lemma joukowsky_notMem_ofReal_Icc_of_one_lt_norm {w : ℂ} (hw : 1 < ‖w‖) :
    joukowsky w ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
  rw [← image_joukowsky_sphere_one]; rintro ⟨u, hu, heq⟩; rw [mem_sphere_zero_iff_norm] at hu
  rcases (joukowsky_eq_joukowsky_iff (norm_ne_zero_iff.mp (hu ▸ one_ne_zero))
      (norm_ne_zero_iff.mp (zero_lt_one.trans hw).ne')).mp heq with rfl | hmul
  · linarith
  · have hn : ‖u‖ * ‖w‖ = 1 := by rw [← norm_mul, hmul, norm_one]
    rw [hu, one_mul] at hn; linarith

/-- On `{w ∈ ℂ : 1 < ‖w‖}`, `joukowskySqrt (joukowsky w) = (w - w⁻¹) / 2`. -/
theorem joukowskySqrt_joukowsky {w : ℂ} (hw : 1 < ‖w‖) :
    joukowskySqrt (joukowsky w) = (w - w⁻¹) / 2 := by
  let A : Set ℂ := {u : ℂ | 1 < ‖u‖}
  have hA_open : IsOpen A := isOpen_lt continuous_const continuous_norm
  let f : ℂ → ℂ := fun u ↦ joukowskySqrt (joukowsky u)
  let g : ℂ → ℂ := fun u ↦ (u - u⁻¹) / 2
  have hf_diff : DifferentiableOn ℂ f A :=
    differentiableOn_joukowskySqrt.comp
      (differentiableOn_joukowsky fun h0 ↦ by norm_num [A] at h0)
      fun _ hu ↦ joukowsky_notMem_ofReal_Icc_of_one_lt_norm hu
  have hg_diff : DifferentiableOn ℂ g A := fun u hu ↦
    ((differentiableAt_id.sub (differentiableAt_inv
      (norm_ne_zero_iff.mp (zero_lt_one.trans hu).ne'))).div_const 2).differentiableWithinAt
  have hsq_eq : ∀ u ∈ A, (f u - g u) * (f u + g u) = 0 := fun u hu ↦ by
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hu).ne'
    calc (f u - g u) * (f u + g u) = f u ^ 2 - g u ^ 2 := by ring
      _ = 0 := by dsimp [f, g]; rw [joukowskySqrt_sq, joukowsky_def]; field_simp; ring
  have h2_mem : (2 : ℂ) ∈ A := by norm_num [A]
  have hf2 : f 2 = 3 / 4 := by
    dsimp [f]; rw [joukowsky_def, joukowskySqrt_def]
    have hrpow : (1 / 9 : ℝ) ^ (1 / 2 : ℝ) = 1 / 3 := by
      rw [← Real.sqrt_eq_rpow, show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [show ((2 : ℂ) + 2⁻¹) / 2 = 5 / 4 by norm_num,
      show ((5 / 4 : ℂ) - 1) / (5 / 4 + 1) = ((1 / 9 : ℝ) : ℂ) by norm_num,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num), hrpow]; norm_num
  have hsum2 : f 2 + g 2 ≠ 0 := by rw [hf2]; dsimp [g]; norm_num
  have hcont_sum : ContinuousAt (fun u ↦ f u + g u) 2 :=
    (hf_diff.continuousOn.continuousAt (hA_open.mem_nhds h2_mem)).add
      (hg_diff.continuousOn.continuousAt (hA_open.mem_nhds h2_mem))
  have hev : ∀ᶠ u in 𝓝 (2 : ℂ), f u = g u := by
    filter_upwards [hA_open.mem_nhds h2_mem, hcont_sum.eventually_ne hsum2] with u hu hne
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hsq_eq u hu)).resolve_right hne)
  exact (hf_diff.analyticOnNhd hA_open).eqOn_of_preconnected_of_frequently_eq
    (hg_diff.analyticOnNhd hA_open) isPreconnected_one_lt_norm h2_mem
    (hev.filter_mono nhdsWithin_le_nhds).frequently hw

/-- The primary Schwarz function branch `(1/2)(ρ² + ρ⁻²)z - (1/2)(ρ² - ρ⁻²)√(z² - 1)` of `E_ρ`. -/
noncomputable def ellipseSchwarz (ρ : ℝ) (z : ℂ) : ℂ :=
  1 / 2 * ((ρ : ℂ) ^ 2 + (ρ : ℂ)⁻¹ ^ 2) * z -
    1 / 2 * ((ρ : ℂ) ^ 2 - (ρ : ℂ)⁻¹ ^ 2) * joukowskySqrt z

/-- Explicit formula for `Complex.ellipseSchwarz`. -/
theorem ellipseSchwarz_def (ρ : ℝ) (z : ℂ) :
    ellipseSchwarz ρ z = 1 / 2 * ((ρ : ℂ) ^ 2 + (ρ : ℂ)⁻¹ ^ 2) * z -
      1 / 2 * ((ρ : ℂ) ^ 2 - (ρ : ℂ)⁻¹ ^ 2) * joukowskySqrt z := rfl

/-- The second Schwarz function branch `(1/2)(ρ² + ρ⁻²)z + (1/2)(ρ² - ρ⁻²)√(z² - 1)` of `E_ρ`. -/
noncomputable def ellipseSchwarzOtherBranch (ρ : ℝ) (z : ℂ) : ℂ :=
  1 / 2 * ((ρ : ℂ) ^ 2 + (ρ : ℂ)⁻¹ ^ 2) * z +
    1 / 2 * ((ρ : ℂ) ^ 2 - (ρ : ℂ)⁻¹ ^ 2) * joukowskySqrt z

/-- Explicit formula for `Complex.ellipseSchwarzOtherBranch`. -/
theorem ellipseSchwarzOtherBranch_def (ρ : ℝ) (z : ℂ) :
    ellipseSchwarzOtherBranch ρ z = 1 / 2 * ((ρ : ℂ) ^ 2 + (ρ : ℂ)⁻¹ ^ 2) * z +
      1 / 2 * ((ρ : ℂ) ^ 2 - (ρ : ℂ)⁻¹ ^ 2) * joukowskySqrt z := rfl

/-- For every `ρ : ℝ`, `ellipseSchwarz ρ` is complex analytic on `ℂ \ [-1, 1]`. -/
theorem analyticOnNhd_ellipseSchwarz (ρ : ℝ) :
    AnalyticOnNhd ℂ (ellipseSchwarz ρ) (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ :=
  (analyticOnNhd_const.mul analyticOnNhd_id).sub
    (analyticOnNhd_const.mul analyticOnNhd_joukowskySqrt)

/-- For every `ρ : ℝ`, `ellipseSchwarzOtherBranch ρ` is complex analytic on `ℂ \ [-1, 1]`. -/
theorem analyticOnNhd_ellipseSchwarzOtherBranch (ρ : ℝ) :
    AnalyticOnNhd ℂ (ellipseSchwarzOtherBranch ρ) (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ :=
  (analyticOnNhd_const.mul analyticOnNhd_id).add
    (analyticOnNhd_const.mul analyticOnNhd_joukowskySqrt)

private lemma not_differentiableAt_joukowskySqrt_of_sq_eq_one {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    ¬ DifferentiableAt ℂ joukowskySqrt ε := by
  intro hd
  have hε0 : joukowskySqrt ε = 0 := by rcases hε with rfl | rfl <;> simp
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε_norm : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε_ne : ε ≠ 0 := norm_ne_zero_iff.mp (hε_norm ▸ one_ne_zero)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt)
      (Metric.ball_mem_nhds (deriv joukowskySqrt ε) zero_lt_one))
  let M : ℝ := ‖deriv joukowskySqrt ε‖ + 2
  have hM : 0 < M := by positivity
  let x : ℝ := min (δ / 2) (1 / M ^ 2)
  have hx_pos : 0 < x := lt_min (half_pos hδ) (by positivity)
  have hx_ne : ε + ε * (x : ℂ) ≠ ε := fun h ↦
    mul_ne_zero hε_ne (ofReal_ne_zero.mpr hx_pos.ne') (add_eq_left.mp h)
  have hx_dist : dist (ε + ε * (x : ℂ)) ε < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, hε_norm, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hx_pos.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hmem := hball ⟨hx_dist, hx_ne⟩
  rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, slope_def_field, hε0, sub_zero,
    add_sub_cancel_left] at hmem
  have hnorm_lt : ‖joukowskySqrt (ε + ε * (x : ℂ)) / (ε * (x : ℂ))‖ < M :=
    calc ‖joukowskySqrt (ε + ε * (x : ℂ)) / (ε * (x : ℂ))‖
        = ‖(joukowskySqrt (ε + ε * (x : ℂ)) / (ε * (x : ℂ)) - deriv joukowskySqrt ε) +
            deriv joukowskySqrt ε‖ := by ring_nf
      _ ≤ ‖joukowskySqrt (ε + ε * (x : ℂ)) / (ε * (x : ℂ)) - deriv joukowskySqrt ε‖ +
            ‖deriv joukowskySqrt ε‖ := norm_add_le _ _
      _ < M := by dsimp [M]; linarith
  have hsq_eq : (joukowskySqrt (ε + ε * (x : ℂ)) / (ε * (x : ℂ))) ^ 2 =
      (((2 / x + 1 : ℝ)) : ℂ) := by
    have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx_pos.ne'
    rw [div_pow, joukowskySqrt_sq, mul_pow, show (ε + ε * (x : ℂ)) ^ 2 =
      ε ^ 2 * (1 + (x : ℂ)) ^ 2 by ring, hε_sq, one_mul, one_mul]
    push_cast; field_simp; ring
  have hnorm_sq : 2 / x + 1 = ‖joukowskySqrt (ε + ε * (x : ℂ)) / (ε * (x : ℂ))‖ ^ 2 := by
    have hn := congrArg Norm.norm hsq_eq
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hn; exact hn.symm
  have hx_le : x ≤ 1 / M ^ 2 := min_le_right _ _
  have hinv_ge : M ^ 2 ≤ 1 / x := by
    rw [le_div_iff₀ hx_pos, mul_comm]; exact (le_div_iff₀ (sq_pos_of_pos hM)).mp hx_le
  have hsq_ub : ‖joukowskySqrt (ε + ε * (x : ℂ)) / (ε * (x : ℂ))‖ ^ 2 < M ^ 2 := by
    nlinarith [norm_nonneg (joukowskySqrt (ε + ε * (x : ℂ)) / (ε * (x : ℂ)))]
  linarith [one_div_pos.mpr hx_pos, hnorm_sq, show (2 : ℝ) / x = 2 * (1 / x) by ring]

private lemma not_analyticAt_linear_sub_joukowskySqrt {a b ε : ℂ} (hb : b ≠ 0)
    (hε : ε = 1 ∨ ε = -1) : ¬ AnalyticAt ℂ (fun z ↦ a * z - b * joukowskySqrt z) ε := by
  intro han
  have hrec : joukowskySqrt = fun z ↦ b⁻¹ * (a * z - (a * z - b * joukowskySqrt z)) := by
    ext z; rw [sub_sub_cancel, inv_mul_cancel_left₀ hb]
  refine not_differentiableAt_joukowskySqrt_of_sq_eq_one hε ?_
  rw [hrec]
  exact ((differentiableAt_id.const_mul a).sub han.differentiableAt).const_mul b⁻¹

private lemma semiMinor_sq_ne_zero {ρ : ℝ} (hρ : 1 < ρ) :
    (1 / 2 : ℂ) * ((ρ : ℂ) ^ 2 - (ρ : ℂ)⁻¹ ^ 2) ≠ 0 := by
  have hb : 0 < bernsteinSemiMinor (ρ ^ 2) := bernsteinSemiMinor_pos (one_lt_pow₀ hρ two_ne_zero)
  have heq : (1 / 2 : ℂ) * ((ρ : ℂ) ^ 2 - (ρ : ℂ)⁻¹ ^ 2) = (bernsteinSemiMinor (ρ ^ 2) : ℂ) := by
    rw [bernsteinSemiMinor_def]; push_cast; rw [inv_pow]; ring
  rw [heq]; exact ofReal_ne_zero.mpr hb.ne'

/-- For `ρ > 1`, `ellipseSchwarz ρ` has a branch point at `1` and is not complex analytic there. -/
theorem not_analyticAt_ellipseSchwarz_one {ρ : ℝ} (hρ : 1 < ρ) :
    ¬ AnalyticAt ℂ (ellipseSchwarz ρ) 1 :=
  not_analyticAt_linear_sub_joukowskySqrt (semiMinor_sq_ne_zero hρ) (Or.inl rfl)

/-- For `ρ > 1`, `ellipseSchwarz ρ` has a branch point at `-1` and is not complex analytic there. -/
theorem not_analyticAt_ellipseSchwarz_neg_one {ρ : ℝ} (hρ : 1 < ρ) :
    ¬ AnalyticAt ℂ (ellipseSchwarz ρ) (-1) :=
  not_analyticAt_linear_sub_joukowskySqrt (semiMinor_sq_ne_zero hρ) (Or.inr rfl)

/-- On `{w ∈ ℂ : 1 < ‖w‖}`, `ellipseSchwarz ρ (joukowsky w) = joukowsky (ρ⁻² * w)`. -/
theorem ellipseSchwarz_joukowsky (ρ : ℝ) {w : ℂ} (hw : 1 < ‖w‖) :
    ellipseSchwarz ρ (joukowsky w) = joukowsky ((ρ : ℂ)⁻¹ ^ 2 * w) := by
  rw [ellipseSchwarz_def, joukowskySqrt_joukowsky hw, joukowsky_def, joukowsky_def,
    mul_inv, inv_pow, inv_inv]; ring

/-- On `{w ∈ ℂ : 1 < ‖w‖}`, `ellipseSchwarzOtherBranch ρ (joukowsky w) = joukowsky (ρ² * w)`. -/
theorem ellipseSchwarzOtherBranch_joukowsky (ρ : ℝ) {w : ℂ} (hw : 1 < ‖w‖) :
    ellipseSchwarzOtherBranch ρ (joukowsky w) = joukowsky ((ρ : ℂ) ^ 2 * w) := by
  rw [ellipseSchwarzOtherBranch_def, joukowskySqrt_joukowsky hw, joukowsky_def, joukowsky_def,
    mul_inv, ← inv_pow]; ring

/-- On `bernsteinEllipseBoundary ρ` (`ρ > 1`), `ellipseSchwarz ρ` equals complex conjugation. -/
theorem ellipseSchwarz_eq_conj_on_boundary {ρ : ℝ} (hρ : 1 < ρ) {z : ℂ}
    (hz : z ∈ bernsteinEllipseBoundary ρ) :
    ellipseSchwarz ρ z = starRingEnd ℂ z := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  rw [bernsteinEllipseBoundary_def] at hz
  obtain ⟨w, hw, rfl⟩ := hz; rw [mem_sphere_zero_iff_norm] at hw
  rw [ellipseSchwarz_joukowsky ρ (hw ▸ hρ)]
  have hmul : w * starRingEnd ℂ w = (ρ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, normSq_eq_norm_sq, hw, ofReal_pow]
  have hρc : (ρ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.mpr hρ0.ne')
  have hinv_eq : (ρ : ℂ)⁻¹ ^ 2 * w = (starRingEnd ℂ w)⁻¹ := by
    rw [inv_pow]; exact eq_inv_of_mul_eq_one_left (by rw [mul_assoc, hmul, inv_mul_cancel₀ hρc])
  rw [hinv_eq, joukowsky_inv, joukowsky_conj]

/-- For `ρ > 1`, any function `S` complex analytic on `ℂ \ [-1, 1]` satisfying `S(z) = conj z` on
`bernsteinEllipseBoundary ρ ∩ {z | 0 < z.im}` agrees with `ellipseSchwarz ρ` on `ℂ \ [-1, 1]`. -/
theorem eqOn_ellipseSchwarz_of_upperHalf_schwarzFunction {ρ : ℝ} (hρ : 1 < ρ) {S : ℂ → ℂ}
    (hS : AnalyticOnNhd ℂ S (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ)
    (heq : ∀ z ∈ bernsteinEllipseBoundary ρ ∩ {z : ℂ | 0 < z.im}, S z = starRingEnd ℂ z) :
    Set.EqOn S (ellipseSchwarz ρ) (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ := by
  have harc := isAnalyticJordanArc_upperBernsteinEllipseBoundary hρ
  have hsub : bernsteinEllipseBoundary ρ ⊆ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ :=
    fun z hz hmem ↦ (disjoint_bernsteinEllipseBoundary_ofReal_Icc hρ).notMem_of_mem_left hz hmem
  obtain ⟨z₀, hz₀⟩ := harc.nonempty
  exact eqOn_schwarzFunction_of_subset harc.isRegularAnalyticCurve inter_subset_left
    isOpen_compl_ofReal_Icc isPreconnected_compl_ofReal_Icc ⟨z₀, hsub hz₀.1, hz₀⟩
    hS (analyticOnNhd_ellipseSchwarz ρ) (fun z hz ↦ heq z hz.2)
    (fun z hz ↦ ellipseSchwarz_eq_conj_on_boundary hρ hz.2)

end ExteriorSquareRootAndSchwarzBranches

/-! ### Part 3: Candidate Slit Domain Counterexample and Repaired Confocal Reflection Domain -/

section ConfocalReflectionDomain

/-- Candidate three-slit domain `ℂ \ ([-1, 1] ∪ (-∞, -a] ∪ [a, ∞))` with
`a = bernsteinSemiMajor (ρ ^ 2)`. -/
noncomputable def ellipsePaperCandidateDomain (ρ : ℝ) : Set ℂ :=
  (Complex.ofReal '' (Set.Icc (-1 : ℝ) 1 ∪ Set.Iic (-bernsteinSemiMajor (ρ ^ 2)) ∪
    Set.Ici (bernsteinSemiMajor (ρ ^ 2))))ᶜ

/-- Explicit set-complement formula for `Complex.ellipsePaperCandidateDomain`. -/
theorem ellipsePaperCandidateDomain_def (ρ : ℝ) :
    ellipsePaperCandidateDomain ρ =
      (Complex.ofReal '' (Set.Icc (-1 : ℝ) 1 ∪ Set.Iic (-bernsteinSemiMajor (ρ ^ 2)) ∪
        Set.Ici (bernsteinSemiMajor (ρ ^ 2))))ᶜ := rfl

/-- For every `ρ : ℝ`, `ellipsePaperCandidateDomain ρ` is an open subset of `ℂ`. -/
theorem isOpen_ellipsePaperCandidateDomain (ρ : ℝ) : IsOpen (ellipsePaperCandidateDomain ρ) := by
  let K : Set ℝ := Set.Icc (-1 : ℝ) 1 ∪ Set.Iic (-bernsteinSemiMajor (ρ ^ 2)) ∪
    Set.Ici (bernsteinSemiMajor (ρ ^ 2))
  have hK_closed : IsClosed K := (isClosed_Icc.union isClosed_Iic).union isClosed_Ici
  have himg : Complex.ofReal '' K = {z : ℂ | z.im = 0} ∩ (Complex.re ⁻¹' K) := by
    ext z; exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨Complex.ofReal_im x, hx⟩,
      by rintro ⟨him, hre⟩; exact ⟨z.re, hre, Complex.ext rfl him.symm⟩⟩
  change IsOpen (Complex.ofReal '' K)ᶜ; rw [himg]
  exact ((isClosed_eq Complex.continuous_im continuous_const).inter
    (hK_closed.preimage Complex.continuous_re)).isOpen_compl

/-- For `ρ > 1`, `ellipsePaperCandidateDomain ρ` is preconnected. -/
theorem isPreconnected_ellipsePaperCandidateDomain {ρ : ℝ} (hρ : 1 < ρ) :
    IsPreconnected (ellipsePaperCandidateDomain ρ) := by
  let a : ℝ := bernsteinSemiMajor (ρ ^ 2)
  have ha : 1 < a := one_lt_bernsteinSemiMajor (one_lt_pow₀ hρ two_ne_zero)
  let Hpos : Set ℂ := {z : ℂ | 0 < z.im}
  let Hneg : Set ℂ := {z : ℂ | z.im < 0}
  let Vpos : Set ℂ := {z : ℂ | 1 < z.re ∧ z.re < a}
  let Vneg : Set ℂ := {z : ℂ | -a < z.re ∧ z.re < -1}
  have hVpos : IsPreconnected Vpos := ((convex_re_gt 1).inter (convex_re_lt a)).isPreconnected
  have hVneg : IsPreconnected Vneg := ((convex_re_gt (-a)).inter (convex_re_lt (-1))).isPreconnected
  have heq : ellipsePaperCandidateDomain ρ = Hpos ∪ Vpos ∪ Hneg ∪ Vneg := by
    ext z; constructor
    · intro hz
      rcases lt_trichotomy z.im 0 with hlt | h0 | hgt
      · exact Or.inl (Or.inr hlt)
      · have hznot : z.re ∉ Set.Icc (-1 : ℝ) 1 ∪ Set.Iic (-a) ∪ Set.Ici a := fun hmem ↦
          hz ⟨z.re, hmem, Complex.ext rfl h0.symm⟩
        simp only [mem_union, mem_Icc, mem_Iic, mem_Ici, not_or, not_le, not_and] at hznot
        obtain ⟨⟨hmid, hleft⟩, hright⟩ := hznot
        exact (lt_or_ge z.re (-1)).elim (fun hlt1 ↦ Or.inr ⟨hleft, hlt1⟩)
          (fun hge1 ↦ Or.inl (Or.inl (Or.inr ⟨hmid hge1, hright⟩)))
      · exact Or.inl (Or.inl (Or.inl hgt))
    · rintro (((hz | hz) | hz) | hz) <;> rintro ⟨x, hx, rfl⟩
      · simp [Hpos] at hz
      · simp only [Vpos, mem_ofPred_eq, ofReal_re] at hz
        rcases hx with (⟨_, hx2⟩ | hx2) | hx2
        · linarith [hz.1]
        · linarith [mem_Iic.mp hx2, hz.1, ha]
        · linarith [mem_Ici.mp hx2, hz.2]
      · simp [Hneg] at hz
      · simp only [Vneg, mem_ofPred_eq, ofReal_re] at hz
        rcases hx with (⟨hx1, _⟩ | hx1) | hx1
        · linarith [hz.2]
        · linarith [mem_Iic.mp hx1, hz.1]
        · linarith [mem_Ici.mp hx1, hz.2, ha]
  rw [heq]
  let m : ℝ := (1 + a) / 2
  have hm1 : 1 < m := by dsimp [m]; linarith
  have hma : m < a := by dsimp [m]; linarith
  have h1 := (convex_im_gt 0).isPreconnected.union'
    ⟨(m : ℂ) + Complex.I, by simp, by simp [Vpos, hm1, hma]⟩ hVpos
  have h2 := h1.union' ⟨(m : ℂ) - Complex.I, Or.inr (by simp [Vpos, hm1, hma]), by simp⟩
    (convex_im_lt 0).isPreconnected
  exact h2.union'
    ⟨(-m : ℂ) + Complex.I, Or.inl (Or.inl (by change 0 < ((-m : ℂ) + Complex.I).im; simp)),
      by simp [Vneg]; constructor <;> linarith⟩ hVneg

/-- For `ρ > 1`, `bernsteinEllipseBoundary ρ ⊆ ellipsePaperCandidateDomain ρ`. -/
theorem bernsteinEllipseBoundary_subset_ellipsePaperCandidateDomain {ρ : ℝ} (hρ : 1 < ρ) :
    bernsteinEllipseBoundary ρ ⊆ ellipsePaperCandidateDomain ρ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hlt_sq : ρ < ρ ^ 2 := by nlinarith
  have ha_pos : 0 < bernsteinSemiMajor (ρ ^ 2) := bernsteinSemiMajor_pos (sq_pos_of_pos hρ0)
  intro z hz; rintro ⟨x, hx, rfl⟩
  rcases hx with (hx | hx) | hx
  · exact (disjoint_bernsteinEllipseBoundary_ofReal_Icc hρ).notMem_of_mem_left hz ⟨x, hx, rfl⟩
  · have hzE := (mem_bernsteinEllipse_iff (one_lt_pow₀ hρ two_ne_zero)).mp
      (bernsteinEllipseBoundary_subset_bernsteinEllipse hρ hlt_sq hz)
    simp only [ofReal_re, ofReal_im, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero] at hzE
    nlinarith [(div_le_iff₀ ha_pos).mpr (by linarith [mem_Iic.mp hx] :
      x ≤ -1 * bernsteinSemiMajor (ρ ^ 2))]
  · have hzE := (mem_bernsteinEllipse_iff (one_lt_pow₀ hρ two_ne_zero)).mp
      (bernsteinEllipseBoundary_subset_bernsteinEllipse hρ hlt_sq hz)
    simp only [ofReal_re, ofReal_im, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero] at hzE
    nlinarith [(one_le_div ha_pos).mpr (mem_Ici.mp hx)]

private lemma ofReal_mul_I_notMem_ofReal_image {t : ℝ} (ht : t ≠ 0) (S : Set ℝ) :
    (t : ℂ) * Complex.I ∉ Complex.ofReal '' S := by
  rintro ⟨x, _, heq⟩
  have him := congrArg Complex.im heq
  simp only [ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one, add_zero] at him
  exact ht him.symm

private lemma ofReal_mul_I_mem_bernsteinEllipse_iff {R : ℝ} (hR : 1 < R) (t : ℝ) :
    (t : ℂ) * Complex.I ∈ bernsteinEllipse R ↔ (t / bernsteinSemiMinor R) ^ 2 < 1 := by
  rw [mem_bernsteinEllipse_iff hR]
  simp [mul_re, mul_im]

private lemma ofReal_mul_I_mem_bernsteinEllipseBoundary_iff {R : ℝ} (hR : 1 < R) (t : ℝ) :
    (t : ℂ) * Complex.I ∈ bernsteinEllipseBoundary R ↔ (t / bernsteinSemiMinor R) ^ 2 = 1 := by
  rw [mem_bernsteinEllipseBoundary_iff hR]
  simp [mul_re, mul_im]

/-- For every `ρ > 1`, the minor-axis vertex `z₀ = bernsteinSemiMinor (ρ ^ 2) * I` of the confocal
`ρ²`-ellipse belongs to `ellipsePaperCandidateDomain ρ \ bernsteinEllipseBoundary ρ`, yet its
reflection `conj (ellipseSchwarz ρ z₀)` equals `0 ∉ ellipsePaperCandidateDomain ρ`. -/
theorem reflect_ellipseSchwarz_semiMinor_mem_slit {ρ : ℝ} (hρ : 1 < ρ) :
    (bernsteinSemiMinor (ρ ^ 2) : ℂ) * Complex.I ∈
        ellipsePaperCandidateDomain ρ \ bernsteinEllipseBoundary ρ ∧
      starRingEnd ℂ (ellipseSchwarz ρ ((bernsteinSemiMinor (ρ ^ 2) : ℂ) * Complex.I)) = 0 ∧
      (0 : ℂ) ∉ ellipsePaperCandidateDomain ρ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρ2 : 1 < ρ ^ 2 := one_lt_pow₀ hρ two_ne_zero
  have hb2 : 0 < bernsteinSemiMinor (ρ ^ 2) := bernsteinSemiMinor_pos hρ2
  have hb1 : 0 < bernsteinSemiMinor ρ := bernsteinSemiMinor_pos hρ
  refine ⟨⟨ofReal_mul_I_notMem_ofReal_image hb2.ne' _, ?_⟩, ?_, fun h0 ↦
    h0 ⟨0, Or.inl (Or.inl ⟨by norm_num, by norm_num⟩), Complex.ofReal_zero⟩⟩
  · rw [ofReal_mul_I_mem_bernsteinEllipseBoundary_iff hρ]
    have hb_lt : bernsteinSemiMinor ρ < bernsteinSemiMinor (ρ ^ 2) := by
      have hdiff : bernsteinSemiMinor (ρ ^ 2) - bernsteinSemiMinor ρ =
          (ρ ^ 2 - ρ) * (ρ ^ 3 + 1) / (2 * ρ ^ 3) := by
        rw [bernsteinSemiMinor_def, bernsteinSemiMinor_def]; field_simp; ring
      have hpos : 0 < (ρ ^ 2 - ρ) * (ρ ^ 3 + 1) / (2 * ρ ^ 3) :=
        div_pos (mul_pos (by nlinarith) (by positivity)) (by positivity)
      linarith
    nlinarith [(one_lt_div hb1).mpr hb_lt]
  · let w : ℂ := ((ρ ^ 2 : ℝ) : ℂ) * Complex.I
    have hw_norm : 1 < ‖w‖ := by
      dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_pos_of_pos hρ0).le,
        Complex.norm_I, mul_one]; exact hρ2
    have hw_jouk : joukowsky w = (bernsteinSemiMinor (ρ ^ 2) : ℂ) * Complex.I := by
      dsimp [w]; rw [joukowsky_def, bernsteinSemiMinor_def, mul_inv, Complex.inv_I]; push_cast; ring
    rw [← hw_jouk, ellipseSchwarz_joukowsky ρ hw_norm]
    have hsimp : (ρ : ℂ)⁻¹ ^ 2 * w = Complex.I := by
      dsimp [w]; rw [ofReal_pow, ← mul_assoc, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero 2 (ofReal_ne_zero.mpr hρ0.ne')), one_mul]
    rw [hsimp, joukowsky_def, Complex.inv_I, add_neg_cancel, zero_div, map_zero]

/-- Universal disproof: for every `ρ > 1`, every pair of subsets `Ωpos, Ωneg`, and every function
`S : ℂ → ℂ`, `ellipsePaperCandidateDomain ρ` is not a reflection domain for
`bernsteinEllipseBoundary ρ`. -/
theorem not_isReflectionDomain_ellipsePaperCandidateDomain {ρ : ℝ} (hρ : 1 < ρ)
    (Ωpos Ωneg : Set ℂ) (S : ℂ → ℂ) :
    ¬ IsReflectionDomain (ellipsePaperCandidateDomain ρ) Ωpos Ωneg
        (bernsteinEllipseBoundary ρ) S := by
  intro hdom
  have hsub_slit : ellipsePaperCandidateDomain ρ ⊆ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ :=
    fun _ hz ⟨x, hx, heq⟩ ↦ hz ⟨x, Or.inl (Or.inl hx), heq⟩
  obtain ⟨z₁, hz₁⟩ := nonempty_bernsteinEllipseBoundary (zero_lt_one.trans hρ)
  have heqS : Set.EqOn S (ellipseSchwarz ρ) (ellipsePaperCandidateDomain ρ) :=
    eqOn_of_schwarzFunction_on_regularAnalyticCurve hdom.isRegularAnalyticCurve
      hdom.isOpen_domain (isPreconnected_ellipsePaperCandidateDomain hρ)
      ⟨z₁, hdom.subset_domain hz₁, hz₁⟩
      (hdom.differentiableOn_S.analyticOnNhd hdom.isOpen_domain)
      ((analyticOnNhd_ellipseSchwarz ρ).mono hsub_slit)
      (fun z hz ↦ hdom.S_eq_conj_on_curve z hz.2)
      (fun z hz ↦ ellipseSchwarz_eq_conj_on_boundary hρ hz.2)
  obtain ⟨hz₀, hrefl0, h0not⟩ := reflect_ellipseSchwarz_semiMinor_mem_slit hρ
  have hrefl_mem := hdom.reflect_mem_domain hz₀.1
  rw [heqS hz₀.1, hrefl0] at hrefl_mem
  exact h0not hrefl_mem

/-- For every `R > 1`, the slit Bernstein ellipse `bernsteinEllipse R \ [-1, 1]` is preconnected. -/
theorem isPreconnected_bernsteinEllipse_sdiff_slit {R : ℝ} (hR : 1 < R) :
    IsPreconnected (bernsteinEllipse R \ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)) := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  let strip : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < Real.log R}
  have hexp_img : Complex.exp '' strip = {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < R} := by
    ext w; constructor
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩; rw [Set.mem_ofPred_eq, Complex.norm_exp]
      exact ⟨Real.one_lt_exp_iff.mpr hz1, (Real.exp_lt_exp.mpr hz2).trans_eq (Real.exp_log hR0)⟩
    · rintro ⟨hw1, hw2⟩
      have hwn : 0 < ‖w‖ := zero_lt_one.trans hw1
      exact ⟨Complex.log w, by rw [Set.mem_ofPred_eq, Complex.log_re]; exact
        ⟨Real.log_pos hw1, Real.log_lt_log hwn hw2⟩, Complex.exp_log (norm_ne_zero_iff.mp hwn.ne')⟩
  have hann_conn : IsPreconnected {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < R} := by
    rw [← hexp_img]
    exact ((convex_re_gt 0).inter (convex_re_lt (Real.log R))).isPreconnected.image _
      Complex.continuous_exp.continuousOn
  rw [← (bijOn_joukowsky_annulus hR).image_eq]
  exact hann_conn.image _ (differentiableOn_joukowsky fun h0 ↦ by norm_num at h0).continuousOn

private lemma closure_bernsteinEllipse_eq {ρ : ℝ} (hρ : 1 < ρ) :
    closure (bernsteinEllipse ρ) = bernsteinEllipse ρ ∪ bernsteinEllipseBoundary ρ := by
  rw [closure_eq_interior_union_frontier, (isOpen_bernsteinEllipse hρ).interior_eq,
    frontier_bernsteinEllipse hρ]

private lemma outer_annulus_joukowsky_eq_sdiff_closure {ρ : ℝ} (hρ : 1 < ρ) :
    joukowsky '' {w : ℂ | ρ < ‖w‖ ∧ ‖w‖ < ρ ^ 2} =
      bernsteinEllipse (ρ ^ 2) \ closure (bernsteinEllipse ρ) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρ2 : 1 < ρ ^ 2 := one_lt_pow₀ hρ two_ne_zero
  rw [closure_bernsteinEllipse_eq hρ]; ext z; constructor
  · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
    have hw_gt1 : 1 < ‖w‖ := hρ.trans hw1
    have hwn : 0 < ‖w‖ := zero_lt_one.trans hw_gt1
    have hgt_sum : ρ + ρ⁻¹ < ‖joukowsky w - 1‖ + ‖joukowsky w + 1‖ := by
      rw [norm_joukowsky_sub_one_add_norm_joukowsky_add_one (norm_ne_zero_iff.mp hwn.ne')]
      have hpos : 0 < (‖w‖ - ρ) * (‖w‖ * ρ - 1) / (‖w‖ * ρ) :=
        div_pos (mul_pos (sub_pos.mpr hw1) (by nlinarith)) (mul_pos hwn hρ0)
      linarith [add_inv_sub_add_inv hwn.ne' hρ0.ne']
    refine ⟨joukowsky_mem_bernsteinEllipse ((inv_lt_one_of_one_lt₀ hρ2).trans hw_gt1) hw2, ?_⟩
    rintro (hE | hB)
    · linarith [(mem_bernsteinEllipse_iff_focal_sum hρ).mp hE]
    · linarith [(mem_bernsteinEllipseBoundary_iff_focal_sum hρ).mp hB]
  · rintro ⟨hzE2, hznot⟩
    have hznot_slit : z ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := fun hslit ↦
      hznot (Or.inl (ofReal_Icc_subset_bernsteinEllipse hρ hslit))
    obtain ⟨w, ⟨hw1, hw2⟩, rfl⟩ := (bijOn_joukowsky_annulus hρ2).surjOn ⟨hzE2, hznot_slit⟩
    refine ⟨w, ⟨?_, hw2⟩, rfl⟩
    rcases lt_trichotomy ‖w‖ ρ with hlt | heq | hgt
    · exact absurd (Or.inl (joukowsky_mem_bernsteinEllipse
        ((inv_lt_one_of_one_lt₀ hρ).trans hw1) hlt)) hznot
    · exact absurd (Or.inr (joukowsky_mem_bernsteinEllipseBoundary heq)) hznot
    · exact hgt

/-- **Confocal reflection domain for the `ρ`-ellipse (`ρ > 1`).** The slit `ρ²`-ellipse
`bernsteinEllipse (ρ ^ 2) \ [-1, 1]` is partitioned by `bernsteinEllipseBoundary ρ` into
`bernsteinEllipse ρ \ [-1, 1]` and `bernsteinEllipse (ρ ^ 2) \ closure (bernsteinEllipse ρ)`,
forming a reflection domain with Schwarz function `ellipseSchwarz ρ`. -/
theorem isReflectionDomain_bernsteinEllipseBoundary {ρ : ℝ} (hρ : 1 < ρ) :
    IsReflectionDomain
      (bernsteinEllipse (ρ ^ 2) \ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1))
      (bernsteinEllipse ρ \ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1))
      (bernsteinEllipse (ρ ^ 2) \ closure (bernsteinEllipse ρ))
      (bernsteinEllipseBoundary ρ)
      (ellipseSchwarz ρ) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρ2 : 1 < ρ ^ 2 := one_lt_pow₀ hρ two_ne_zero
  have hlt_sq : ρ < ρ ^ 2 := by nlinarith
  have hslit_closed : IsClosed (Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :=
    (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  have hsub_E : bernsteinEllipse ρ ⊆ bernsteinEllipse (ρ ^ 2) := by
    rw [bernsteinEllipse_def, bernsteinEllipse_def]
    exact Set.image_mono fun _ ⟨hw1, hw2⟩ ↦
      ⟨(inv_strictAnti₀ hρ0 hlt_sq).trans hw1, hw2.trans hlt_sq⟩
  have hB_sub_dom : bernsteinEllipseBoundary ρ ⊆
      bernsteinEllipse (ρ ^ 2) \ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :=
    fun z hz ↦ ⟨bernsteinEllipseBoundary_subset_bernsteinEllipse hρ hlt_sq hz,
      fun hslit ↦ (disjoint_bernsteinEllipseBoundary_ofReal_Icc hρ).notMem_of_mem_left hz hslit⟩
  have hpos_sub_dom : bernsteinEllipse ρ \ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1) ⊆
      bernsteinEllipse (ρ ^ 2) \ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :=
    fun _ hz ↦ ⟨hsub_E hz.1, hz.2⟩
  have hneg_sub_dom : bernsteinEllipse (ρ ^ 2) \ closure (bernsteinEllipse ρ) ⊆
      bernsteinEllipse (ρ ^ 2) \ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :=
    fun _ hz ↦ ⟨hz.1, fun hslit ↦
      hz.2 (subset_closure (ofReal_Icc_subset_bernsteinEllipse hρ hslit))⟩
  let ι : ℂ → ℂ := fun w ↦ (ρ : ℂ) ^ 2 * (starRingEnd ℂ w)⁻¹
  have hι_inv : ∀ {w : ℂ}, w ≠ 0 → ι (ι w) = w := fun {w} _ ↦ by
    dsimp [ι]
    have hρc : (ρ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.mpr hρ0.ne')
    rw [map_mul, map_inv₀, starRingEnd_self_apply, ← ofReal_pow, Complex.conj_ofReal, ofReal_pow,
      mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hρc, one_mul]
  have hrefl_jouk : ∀ {w : ℂ}, 1 < ‖w‖ →
      starRingEnd ℂ (ellipseSchwarz ρ (joukowsky w)) = joukowsky (ι w) := fun {w} hw ↦ by
    rw [ellipseSchwarz_joukowsky ρ hw, ← joukowsky_conj, ← joukowsky_inv]
    congr 1; rw [map_mul, map_pow, map_inv₀, Complex.conj_ofReal, mul_inv, inv_pow, inv_inv]
  have hι_norm : ∀ w : ℂ, ‖ι w‖ = ρ ^ 2 / ‖w‖ := fun w ↦ by
    dsimp [ι]; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0.le, norm_inv,
      Complex.norm_conj, div_eq_mul_inv]
  refine {
    isOpen_domain := (isOpen_bernsteinEllipse hρ2).sdiff hslit_closed,
    isOpen_pos := (isOpen_bernsteinEllipse hρ).sdiff hslit_closed,
    isOpen_neg := (isOpen_bernsteinEllipse hρ2).sdiff isClosed_closure,
    isRegularAnalyticCurve :=
      (isAnalyticJordanCurve_bernsteinEllipseBoundary hρ).isRegularAnalyticCurve,
    subset_domain := hB_sub_dom,
    pos_subset := hpos_sub_dom,
    neg_subset := hneg_sub_dom,
    union_eq := ?_,
    disjoint_pos_neg := ?_,
    disjoint_pos_curve := ?_,
    disjoint_neg_curve := ?_,
    differentiableOn_S := (analyticOnNhd_ellipseSchwarz ρ).differentiableOn.mono fun _ hz ↦ hz.2,
    S_eq_conj_on_curve := fun _ hz ↦ ellipseSchwarz_eq_conj_on_boundary hρ hz,
    reflect_pos_eq_neg := ?_,
    reflect_neg_eq_pos := ?_,
    reflect_involutive := ?_ }
  · refine subset_antisymm ?_ fun z hz ↦ ?_
    · rintro z ((hz | hz) | hz)
      · exact hpos_sub_dom hz
      · exact hB_sub_dom hz
      · exact hneg_sub_dom hz
    · by_cases hzcl : z ∈ closure (bernsteinEllipse ρ)
      · rw [closure_bernsteinEllipse_eq hρ] at hzcl
        exact hzcl.elim (fun hzE ↦ Or.inl (Or.inl ⟨hzE, hz.2⟩)) (fun hzB ↦ Or.inl (Or.inr hzB))
      · exact Or.inr ⟨hz.1, hzcl⟩
  · exact Set.disjoint_left.mpr fun _ hz1 hz2 ↦ hz2.2 (subset_closure hz1.1)
  · rw [← frontier_bernsteinEllipse hρ]
    refine Set.disjoint_left.mpr fun _ hz1 hz2 ↦ ?_
    rw [frontier, (isOpen_bernsteinEllipse hρ).interior_eq] at hz2; exact hz2.2 hz1.1
  · exact Set.disjoint_left.mpr fun _ hz1 hz2 ↦
      hz1.2 ((closure_bernsteinEllipse_eq hρ).symm ▸ Or.inr hz2)
  · rw [← (bijOn_joukowsky_annulus hρ).image_eq, ← outer_annulus_joukowsky_eq_sdiff_closure hρ]
    ext z; constructor
    · rintro ⟨_, ⟨w, ⟨hw1, hw2⟩, rfl⟩, rfl⟩
      have hwn : 0 < ‖w‖ := zero_lt_one.trans hw1
      exact ⟨ι w, ⟨by rw [hι_norm, lt_div_iff₀ hwn]; nlinarith,
        by rw [hι_norm, div_lt_iff₀ hwn]; nlinarith⟩, (hrefl_jouk hw1).symm⟩
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      have hun : 0 < ‖u‖ := zero_lt_one.trans (hρ.trans hu1)
      have hι1 : 1 < ‖ι u‖ := by rw [hι_norm, one_lt_div hun]; exact hu2
      have hι2 : ‖ι u‖ < ρ := by rw [hι_norm, div_lt_iff₀ hun]; nlinarith
      exact ⟨joukowsky (ι u), ⟨ι u, ⟨hι1, hι2⟩, rfl⟩,
        by dsimp only; rw [hrefl_jouk hι1, hι_inv (norm_ne_zero_iff.mp hun.ne')]⟩
  · rw [← (bijOn_joukowsky_annulus hρ).image_eq, ← outer_annulus_joukowsky_eq_sdiff_closure hρ]
    ext z; constructor
    · rintro ⟨_, ⟨u, ⟨hu1, hu2⟩, rfl⟩, rfl⟩
      have hu_gt1 : 1 < ‖u‖ := hρ.trans hu1
      have hun : 0 < ‖u‖ := zero_lt_one.trans hu_gt1
      exact ⟨ι u, ⟨by rw [hι_norm, one_lt_div hun]; exact hu2,
        by rw [hι_norm, div_lt_iff₀ hun]; nlinarith⟩, (hrefl_jouk hu_gt1).symm⟩
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      have hwn : 0 < ‖w‖ := zero_lt_one.trans hw1
      have hι1 : ρ < ‖ι w‖ := by rw [hι_norm, lt_div_iff₀ hwn]; nlinarith
      have hι2 : ‖ι w‖ < ρ ^ 2 := by rw [hι_norm, div_lt_iff₀ hwn]; nlinarith
      exact ⟨joukowsky (ι w), ⟨ι w, ⟨hι1, hι2⟩, rfl⟩,
        by dsimp only; rw [hrefl_jouk (hρ.trans hι1), hι_inv (norm_ne_zero_iff.mp hwn.ne')]⟩
  · intro z hz
    obtain ⟨w, ⟨hw1, hw2⟩, rfl⟩ := (bijOn_joukowsky_annulus hρ2).surjOn hz
    have hwn : 0 < ‖w‖ := zero_lt_one.trans hw1
    have hι1 : 1 < ‖ι w‖ := by rw [hι_norm, one_lt_div hwn]; exact hw2
    rw [hrefl_jouk hw1, hrefl_jouk hι1, hι_inv (norm_ne_zero_iff.mp hwn.ne')]

/-- Non-entire continuation witness across `bernsteinEllipseBoundary ρ` (`ρ > 1`):
`f(z) = 2 a_ρ z - 2 b_ρ joukowskySqrt z` is not analytic at `1`, yet is analytic on
`bernsteinEllipse ρ \ [-1, 1]`, continuous up to `bernsteinEllipseBoundary ρ`, and real-valued on
`bernsteinEllipseBoundary ρ`, extending analytically to `bernsteinEllipse (ρ ^ 2) \ [-1, 1]` via
`schwarzFunctionReflection`. -/
theorem analyticOnNhd_schwarzFunctionReflection_ellipse_witness {ρ : ℝ} (hρ : 1 < ρ) :
    let f : ℂ → ℂ := fun z ↦
      2 * (bernsteinSemiMajor ρ : ℂ) * z - 2 * (bernsteinSemiMinor ρ : ℂ) * joukowskySqrt z
    let Ωpos : Set ℂ := bernsteinEllipse ρ \ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)
    let Ω : Set ℂ := bernsteinEllipse (ρ ^ 2) \ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)
    ¬ AnalyticAt ℂ f 1 ∧ AnalyticOnNhd ℂ f Ωpos ∧
      ContinuousOn f (Ωpos ∪ bernsteinEllipseBoundary ρ) ∧
      (∀ z ∈ bernsteinEllipseBoundary ρ, (f z).im = 0) ∧
      AnalyticOnNhd ℂ
        (schwarzFunctionReflection Ωpos (bernsteinEllipseBoundary ρ) (ellipseSchwarz ρ) f) Ω ∧
      Set.EqOn
        (schwarzFunctionReflection Ωpos (bernsteinEllipseBoundary ρ) (ellipseSchwarz ρ) f)
        f (Ωpos ∪ bernsteinEllipseBoundary ρ) ∧
      ∀ z ∈ Ω,
        schwarzFunctionReflection Ωpos (bernsteinEllipseBoundary ρ) (ellipseSchwarz ρ) f
          (starRingEnd ℂ (ellipseSchwarz ρ z)) =
        starRingEnd ℂ
          (schwarzFunctionReflection Ωpos (bernsteinEllipseBoundary ρ) (ellipseSchwarz ρ) f z) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  let f : ℂ → ℂ := fun z ↦
    2 * (bernsteinSemiMajor ρ : ℂ) * z - 2 * (bernsteinSemiMinor ρ : ℂ) * joukowskySqrt z
  let Ωpos : Set ℂ := bernsteinEllipse ρ \ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)
  have hf_not_an : ¬ AnalyticAt ℂ f 1 :=
    not_analyticAt_linear_sub_joukowskySqrt
      (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr (bernsteinSemiMinor_pos hρ).ne')) (Or.inl rfl)
  have hf_an_compl : AnalyticOnNhd ℂ f (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ :=
    (analyticOnNhd_const.mul analyticOnNhd_id).sub
      (analyticOnNhd_const.mul analyticOnNhd_joukowskySqrt)
  have hf_an_pos : AnalyticOnNhd ℂ f Ωpos := hf_an_compl.mono fun _ hz ↦ hz.2
  have hf_cont : ContinuousOn f (Ωpos ∪ bernsteinEllipseBoundary ρ) :=
    hf_an_compl.continuousOn.mono fun z hz ↦ hz.elim (fun h ↦ h.2) fun h hslit ↦
      (disjoint_bernsteinEllipseBoundary_ofReal_Icc hρ).notMem_of_mem_left h hslit
  have hf_real : ∀ z ∈ bernsteinEllipseBoundary ρ, (f z).im = 0 := by
    intro z hz; rw [bernsteinEllipseBoundary_def] at hz
    obtain ⟨w, hw, rfl⟩ := hz; rw [mem_sphere_zero_iff_norm] at hw
    have hf_jouk : f (joukowsky w) = 2 * joukowsky ((ρ : ℂ)⁻¹ * w) := by
      dsimp [f]; rw [joukowskySqrt_joukowsky (hw ▸ hρ), bernsteinSemiMajor_def,
        bernsteinSemiMinor_def, joukowsky_def, joukowsky_def, mul_inv, inv_inv]; push_cast; ring
    have huS : (ρ : ℂ)⁻¹ * w ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hρ0.le, hw, inv_mul_cancel₀ hρ0.ne']
    obtain ⟨x, _, hx_eq⟩ : joukowsky ((ρ : ℂ)⁻¹ * w) ∈ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
      rw [← image_joukowsky_sphere_one]; exact ⟨(ρ : ℂ)⁻¹ * w, huS, rfl⟩
    rw [hf_jouk, ← hx_eq]; simp
  have hdom := isReflectionDomain_bernsteinEllipseBoundary hρ
  obtain ⟨hF_an, hF_eq, hF_refl⟩ := analyticOnNhd_schwarzFunctionReflection_interior hdom
    (hdom.isOpen_pos.interior_eq.symm ▸ hf_an_pos) hf_cont hf_real
  exact ⟨hf_not_an, hf_an_pos, hf_cont, hf_real, hF_an, hF_eq, hF_refl⟩

end ConfocalReflectionDomain

/-! ### Part 4: Involution Residual, Two-Branch Error, and Iterated Reflection Orbits -/

section InvolutionResidualAndOrbits

/-- Single-branch involution residual `‖conj (r (conj (r z))) - z‖`. -/
noncomputable def schwarzInvolutionResidual (r : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖starRingEnd ℂ (r (starRingEnd ℂ (r z))) - z‖

/-- Explicit formula for `Complex.schwarzInvolutionResidual`. -/
theorem schwarzInvolutionResidual_def (r : ℂ → ℂ) (z : ℂ) :
    schwarzInvolutionResidual r z = ‖starRingEnd ℂ (r (starRingEnd ℂ (r z))) - z‖ := rfl

@[simp, grind .] theorem schwarzInvolutionResidual_nonneg (r : ℂ → ℂ) (z : ℂ) :
    0 ≤ schwarzInvolutionResidual r z := norm_nonneg _

/-- `schwarzInvolutionResidual r z = 0` if and only if `conj (r (conj (r z))) = z`. -/
@[simp, grind =] theorem schwarzInvolutionResidual_eq_zero_iff {r : ℂ → ℂ} {z : ℂ} :
    schwarzInvolutionResidual r z = 0 ↔ starRingEnd ℂ (r (starRingEnd ℂ (r z))) = z := by
  rw [schwarzInvolutionResidual_def, norm_sub_eq_zero_iff]

/-- On any reflection domain `Ω` with Schwarz function `S`, `schwarzInvolutionResidual S` vanishes
identically on `Ω`. -/
theorem schwarzInvolutionResidual_eq_zero_of_isReflectionDomain {Ω Ωpos Ωneg Γ : Set ℂ}
    {S : ℂ → ℂ} (hdom : IsReflectionDomain Ω Ωpos Ωneg Γ S) {z : ℂ} (hz : z ∈ Ω) :
    schwarzInvolutionResidual S z = 0 :=
  schwarzInvolutionResidual_eq_zero_iff.mpr (hdom.reflect_involutive z hz)

/-- Two-branch pointwise approximation error `min ‖r z - S₁ z‖ ‖r z - S₂ z‖`. -/
noncomputable def schwarzTwoBranchError (S₁ S₂ r : ℂ → ℂ) (z : ℂ) : ℝ :=
  min ‖r z - S₁ z‖ ‖r z - S₂ z‖

/-- Explicit formula for `Complex.schwarzTwoBranchError`. -/
theorem schwarzTwoBranchError_def (S₁ S₂ r : ℂ → ℂ) (z : ℂ) :
    schwarzTwoBranchError S₁ S₂ r z = min ‖r z - S₁ z‖ ‖r z - S₂ z‖ := rfl

@[simp, grind .] theorem schwarzTwoBranchError_nonneg (S₁ S₂ r : ℂ → ℂ) (z : ℂ) :
    0 ≤ schwarzTwoBranchError S₁ S₂ r z := le_min (norm_nonneg _) (norm_nonneg _)

/-- Branch-order symmetry of `schwarzTwoBranchError`. -/
theorem schwarzTwoBranchError_comm (S₁ S₂ r : ℂ → ℂ) (z : ℂ) :
    schwarzTwoBranchError S₁ S₂ r z = schwarzTwoBranchError S₂ S₁ r z := min_comm _ _

/-- `schwarzTwoBranchError S₁ S₂ r z = 0` if and only if `r z` agrees with `S₁ z` or `S₂ z`. -/
@[simp, grind =] theorem schwarzTwoBranchError_eq_zero_iff {S₁ S₂ r : ℂ → ℂ} {z : ℂ} :
    schwarzTwoBranchError S₁ S₂ r z = 0 ↔ r z = S₁ z ∨ r z = S₂ z := by
  rw [schwarzTwoBranchError_def]; constructor
  · intro h
    rcases min_cases ‖r z - S₁ z‖ ‖r z - S₂ z‖ with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Or.inl (norm_sub_eq_zero_iff.mp (h1.symm.trans h))
    · exact Or.inr (norm_sub_eq_zero_iff.mp (h2.symm.trans h))
  · rintro (h | h) <;> rw [h, sub_self, norm_zero]
    · exact min_eq_left (norm_nonneg _)
    · exact min_eq_right (norm_nonneg _)

private lemma exists_sq_lt_norm_joukowsky_of_notMem_closure {ρ : ℝ} (hρ : 1 < ρ) {z : ℂ}
    (hz : z ∉ closure (bernsteinEllipse (ρ ^ 2))) :
    ∃ w : ℂ, ρ ^ 2 < ‖w‖ ∧ joukowsky w = z := by
  have hρ2 : 1 < ρ ^ 2 := one_lt_pow₀ hρ two_ne_zero
  obtain ⟨w, hw1, rfl⟩ := exists_one_le_norm_joukowsky_eq z
  rw [closure_bernsteinEllipse_eq hρ2] at hz; refine ⟨w, ?_, rfl⟩
  rcases lt_trichotomy ‖w‖ (ρ ^ 2) with hlt | heq | hgt
  · exact absurd (Or.inl (joukowsky_mem_bernsteinEllipse
      ((inv_lt_one_of_one_lt₀ hρ2).trans_le hw1) hlt)) hz
  · exact absurd (Or.inr (joukowsky_mem_bernsteinEllipseBoundary heq)) hz
  · exact hgt

private lemma exterior_reflect_joukowsky_aux {ρ : ℝ} (hρ : 1 < ρ) {w : ℂ} (hw : ρ ^ 2 < ‖w‖) :
    1 < ‖(ρ : ℂ)⁻¹ ^ 2 * starRingEnd ℂ w‖ ∧
      starRingEnd ℂ (ellipseSchwarz ρ (joukowsky w)) =
        joukowsky ((ρ : ℂ)⁻¹ ^ 2 * starRingEnd ℂ w) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  refine ⟨?_, ?_⟩
  · rw [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
      Complex.norm_conj, inv_pow, ← div_eq_inv_mul, one_lt_div (sq_pos_of_pos hρ0)]
    exact hw
  · rw [ellipseSchwarz_joukowsky ρ ((one_lt_pow₀ hρ two_ne_zero).trans hw), ← joukowsky_conj,
      map_mul, map_pow, map_inv₀, Complex.conj_ofReal]

/-- Strictly outside `closure (bernsteinEllipse (ρ ^ 2))` (`ρ > 1`), the single-branch reflection
`z ↦ conj (ellipseSchwarz ρ z)` has strictly positive involution residual. -/
theorem schwarzInvolutionResidual_pos_of_notMem_closure {ρ : ℝ} (hρ : 1 < ρ) {z : ℂ}
    (hz : z ∉ closure (bernsteinEllipse (ρ ^ 2))) :
    0 < schwarzInvolutionResidual (ellipseSchwarz ρ) z := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  obtain ⟨w, hw_sq, rfl⟩ := exists_sq_lt_norm_joukowsky_of_notMem_closure hρ hz
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp
    (zero_lt_one.trans ((one_lt_pow₀ hρ two_ne_zero).trans hw_sq)).ne'
  obtain ⟨hv1, hrefl1⟩ := exterior_reflect_joukowsky_aux hρ hw_sq
  have hrefl2 : starRingEnd ℂ (ellipseSchwarz ρ (joukowsky ((ρ : ℂ)⁻¹ ^ 2 * starRingEnd ℂ w))) =
      joukowsky ((ρ : ℂ)⁻¹ ^ 4 * w) := by
    rw [ellipseSchwarz_joukowsky ρ hv1, ← joukowsky_conj, map_mul, map_mul, map_pow, map_inv₀,
      Complex.conj_ofReal, starRingEnd_self_apply, ← mul_assoc]
    congr 2; ring
  rw [schwarzInvolutionResidual_def, hrefl1, hrefl2, norm_pos_iff, sub_ne_zero]
  intro heq
  have hu0 : (ρ : ℂ)⁻¹ ^ 4 * w ≠ 0 :=
    mul_ne_zero (pow_ne_zero 4 (inv_ne_zero (ofReal_ne_zero.mpr hρ0.ne'))) hw0
  rcases (joukowsky_eq_joukowsky_iff hu0 hw0).mp heq with h1 | hmul
  · have hn : ‖(ρ : ℂ)⁻¹ ^ 4‖ = 1 := by
      rw [mul_right_cancel₀ hw0 (h1.trans (one_mul w).symm), norm_one]
    rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ0.le] at hn
    linarith [pow_lt_one₀ (inv_nonneg.mpr hρ0.le) (inv_lt_one_of_one_lt₀ hρ) (by norm_num : 4 ≠ 0)]
  · have hn : ‖(ρ : ℂ)⁻¹ ^ 4 * w * w‖ = 1 := by rw [hmul, norm_one]
    rw [norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hρ0.le, inv_pow] at hn
    have hprod_eq : ‖w‖ ^ 2 = ρ ^ 4 := by
      have hp4 : ρ ^ 4 ≠ 0 := pow_ne_zero 4 hρ0.ne'
      calc ‖w‖ ^ 2 = ρ ^ 4 * ((ρ ^ 4)⁻¹ * ‖w‖ * ‖w‖) := by field_simp
        _ = ρ ^ 4 := by rw [hn, mul_one]
    nlinarith [pow_lt_pow_left₀ hw_sq (sq_pos_of_pos hρ0).le two_ne_zero]

/-- Confocal sheet-switching identity: strictly outside `closure (bernsteinEllipse (ρ ^ 2))`
(`ρ > 1`), following `z ↦ conj (ellipseSchwarz ρ z)` by `w ↦ conj (ellipseSchwarzOtherBranch ρ w)`
recovers `z` identically. -/
theorem reflect_ellipseSchwarzOtherBranch_reflect_ellipseSchwarz {ρ : ℝ} (hρ : 1 < ρ) {z : ℂ}
    (hz : z ∉ closure (bernsteinEllipse (ρ ^ 2))) :
    starRingEnd ℂ (ellipseSchwarzOtherBranch ρ (starRingEnd ℂ (ellipseSchwarz ρ z))) = z := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  obtain ⟨w, hw_sq, rfl⟩ := exists_sq_lt_norm_joukowsky_of_notMem_closure hρ hz
  obtain ⟨hv1, hrefl1⟩ := exterior_reflect_joukowsky_aux hρ hw_sq
  rw [hrefl1, ellipseSchwarzOtherBranch_joukowsky ρ hv1, ← joukowsky_conj, ← mul_assoc, inv_pow,
    mul_inv_cancel₀ (pow_ne_zero 2 (ofReal_ne_zero.mpr hρ0.ne')), one_mul, starRingEnd_self_apply]

/-- On the positive imaginary axis (`t > 0`),
`joukowskySqrt (t * I) = Real.sqrt (t ^ 2 + 1) * I`. -/
theorem joukowskySqrt_ofReal_mul_I_of_pos {t : ℝ} (ht : 0 < t) :
    joukowskySqrt ((t : ℂ) * Complex.I) = (Real.sqrt (t ^ 2 + 1) : ℂ) * Complex.I := by
  let s : ℝ := Real.sqrt (t ^ 2 + 1)
  have hs_sq : s ^ 2 = t ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hs_gt1 : 1 < s := by nlinarith [Real.sqrt_nonneg (t ^ 2 + 1)]
  let w : ℂ := ((t + s : ℝ) : ℂ) * Complex.I
  have hw_norm : 1 < ‖w‖ := by
    dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      Complex.norm_I, mul_one]; linarith
  have hw_inv : w⁻¹ = ((t - s : ℝ) : ℂ) * Complex.I :=
    inv_eq_of_mul_eq_one_right <| by
      dsimp [w]; calc ((t + s : ℝ) : ℂ) * Complex.I * (((t - s : ℝ) : ℂ) * Complex.I)
          = (((t + s) * (t - s) : ℝ) : ℂ) * (Complex.I * Complex.I) := by push_cast; ring
        _ = 1 := by rw [show (t + s) * (t - s) = -1 by nlinarith, Complex.I_mul_I]; norm_num
  have hw_jouk : joukowsky w = (t : ℂ) * Complex.I := by
    rw [joukowsky_def, hw_inv]; dsimp [w]; push_cast; ring
  rw [← hw_jouk, joukowskySqrt_joukowsky hw_norm, hw_inv]; dsimp [w, s]; push_cast; ring

/-- On the negative imaginary axis (`t < 0`),
`joukowskySqrt (t * I) = -Real.sqrt (t ^ 2 + 1) * I`. -/
theorem joukowskySqrt_ofReal_mul_I_of_neg {t : ℝ} (ht : t < 0) :
    joukowskySqrt ((t : ℂ) * Complex.I) = -(Real.sqrt (t ^ 2 + 1) : ℂ) * Complex.I := by
  let s : ℝ := Real.sqrt (t ^ 2 + 1)
  have hs_sq : s ^ 2 = t ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hs_gt1 : 1 < s := by nlinarith [Real.sqrt_nonneg (t ^ 2 + 1)]
  let w : ℂ := ((t - s : ℝ) : ℂ) * Complex.I
  have hw_norm : 1 < ‖w‖ := by
    dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith),
      Complex.norm_I, mul_one]; linarith
  have hw_inv : w⁻¹ = ((t + s : ℝ) : ℂ) * Complex.I :=
    inv_eq_of_mul_eq_one_right <| by
      dsimp [w]; calc ((t - s : ℝ) : ℂ) * Complex.I * (((t + s : ℝ) : ℂ) * Complex.I)
          = (((t - s) * (t + s) : ℝ) : ℂ) * (Complex.I * Complex.I) := by push_cast; ring
        _ = 1 := by rw [show (t - s) * (t + s) = -1 by nlinarith, Complex.I_mul_I]; norm_num
  have hw_jouk : joukowsky w = (t : ℂ) * Complex.I := by
    rw [joukowsky_def, hw_inv]; dsimp [w]; push_cast; ring
  rw [← hw_jouk, joukowskySqrt_joukowsky hw_norm, hw_inv]; dsimp [w, s]; push_cast; ring

private lemma ofReal_mul_I_notMem_closure_bernsteinEllipse {R : ℝ} (hR : 1 < R) {t : ℝ}
    (ht : 1 < (t / bernsteinSemiMinor R) ^ 2) :
    (t : ℂ) * Complex.I ∉ closure (bernsteinEllipse R) := by
  rw [closure_bernsteinEllipse_eq hR]; rintro (hE | hB)
  · linarith [(ofReal_mul_I_mem_bernsteinEllipse_iff hR t).mp hE]
  · linarith [(ofReal_mul_I_mem_bernsteinEllipseBoundary_iff hR t).mp hB]

/-- Exact closed-form and four-decimal reflection orbit of `z₀ = 1.3i` across the `2`-ellipse:
`z₀` lies in `bernsteinEllipse 4 \ closure (bernsteinEllipse 2)`, reflects to
`z₁ = ((15 * √269 - 221) / 80) i` (`0.3127 < Im z₁ < 0.3128`), and reflects back to `z₀`. -/
theorem ellipseSchwarz_two_orbit_onePointThreeI :
    let z₀ : ℂ := ((13 / 10 : ℝ) : ℂ) * Complex.I
    let z₁ : ℂ := (((15 * Real.sqrt 269 - 221) / 80 : ℝ) : ℂ) * Complex.I
    z₀ ∈ bernsteinEllipse 4 \ closure (bernsteinEllipse 2) ∧
      starRingEnd ℂ (ellipseSchwarz 2 z₀) = z₁ ∧
      ((3127 / 10000 : ℝ) < (15 * Real.sqrt 269 - 221) / 80 ∧
        (15 * Real.sqrt 269 - 221) / 80 < 3128 / 10000) ∧
      starRingEnd ℂ (ellipseSchwarz 2 z₁) = z₀ := by
  let z₀ : ℂ := ((13 / 10 : ℝ) : ℂ) * Complex.I
  let z₁ : ℂ := (((15 * Real.sqrt 269 - 221) / 80 : ℝ) : ℂ) * Complex.I
  have hz₀_E4 : z₀ ∈ bernsteinEllipse 4 := by
    dsimp [z₀]; rw [ofReal_mul_I_mem_bernsteinEllipse_iff (by norm_num : (1 : ℝ) < 4),
      bernsteinSemiMinor_def]; norm_num
  have hz₀_not_cl2 : z₀ ∉ closure (bernsteinEllipse 2) :=
    ofReal_mul_I_notMem_closure_bernsteinEllipse one_lt_two
      (by rw [bernsteinSemiMinor_def]; norm_num)
  have hrefl1 : starRingEnd ℂ (ellipseSchwarz 2 z₀) = z₁ := by
    dsimp [z₀, z₁]
    rw [ellipseSchwarz_def, joukowskySqrt_ofReal_mul_I_of_pos (by norm_num : (0 : ℝ) < 13 / 10),
      show (13 / 10 : ℝ) ^ 2 + 1 = 269 / 10 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
    simp only [map_sub, map_mul, map_div₀, map_one, map_ofNat, map_add, map_pow, map_inv₀,
      Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  have hbounds : (3127 / 10000 : ℝ) < (15 * Real.sqrt 269 - 221) / 80 ∧
      (15 * Real.sqrt 269 - 221) / 80 < 3128 / 10000 := by
    have h269 : Real.sqrt 269 ^ 2 = 269 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 269 := Real.sqrt_nonneg 269
    have hsq1 : (30752 / 125 : ℝ) ^ 2 < (15 * Real.sqrt 269) ^ 2 := by rw [mul_pow, h269]; norm_num
    have hsq2 : (15 * Real.sqrt 269) ^ 2 < (30753 / 125 : ℝ) ^ 2 := by rw [mul_pow, h269]; norm_num
    exact ⟨by nlinarith, by nlinarith⟩
  have hrefl2 : starRingEnd ℂ (ellipseSchwarz 2 z₁) = z₀ := by
    have hdom := isReflectionDomain_bernsteinEllipseBoundary (ρ := 2) one_lt_two
    have hz₀_dom : z₀ ∈ bernsteinEllipse (2 ^ 2) \ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :=
      ⟨(show (2 : ℝ) ^ 2 = 4 by norm_num).symm ▸ hz₀_E4,
        ofReal_mul_I_notMem_ofReal_image (by norm_num) _⟩
    have hinv := hdom.reflect_involutive z₀ hz₀_dom
    rwa [hrefl1] at hinv
  exact ⟨⟨hz₀_E4, hz₀_not_cl2⟩, hrefl1, hbounds, hrefl2⟩

/-- Exact closed-form and four-decimal reflection orbit of `z₀ = 3i` across the `2`-ellipse:
`z₀` lies in `ellipsePaperCandidateDomain 2 \ closure (bernsteinEllipse 4)`, reflects to
`z₁ = ((15 * √10 - 51) / 8) i` (`-0.4458 < Im z₁ < -0.4457`), enters the two-cycle `z₁ ↔ z₂` with
`z₂ = ((771 - 255 * √10) / 32) i ≠ z₀` (`-1.1057 < Im z₂ < -1.1056`) under
`conj ∘ ellipseSchwarz 2`, returning from `z₁` to `z₀` via `conj ∘ ellipseSchwarzOtherBranch 2`. -/
theorem ellipseSchwarz_two_orbit_threeI :
    let z₀ : ℂ := (3 : ℂ) * Complex.I
    let z₁ : ℂ := (((15 * Real.sqrt 10 - 51) / 8 : ℝ) : ℂ) * Complex.I
    let z₂ : ℂ := (((771 - 255 * Real.sqrt 10) / 32 : ℝ) : ℂ) * Complex.I
    z₀ ∈ ellipsePaperCandidateDomain 2 \ closure (bernsteinEllipse 4) ∧
      starRingEnd ℂ (ellipseSchwarz 2 z₀) = z₁ ∧
      z₁ ∈ ellipsePaperCandidateDomain 2 ∧
      ((-4458 / 10000 : ℝ) < (15 * Real.sqrt 10 - 51) / 8 ∧
        (15 * Real.sqrt 10 - 51) / 8 < -4457 / 10000) ∧
      starRingEnd ℂ (ellipseSchwarz 2 z₁) = z₂ ∧
      ((-11057 / 10000 : ℝ) < (771 - 255 * Real.sqrt 10) / 32 ∧
        (771 - 255 * Real.sqrt 10) / 32 < -11056 / 10000) ∧
      z₂ ≠ z₀ ∧
      starRingEnd ℂ (ellipseSchwarz 2 z₂) = z₁ ∧
      starRingEnd ℂ (ellipseSchwarzOtherBranch 2 z₁) = z₀ := by
  let z₀ : ℂ := (3 : ℂ) * Complex.I
  let z₁ : ℂ := (((15 * Real.sqrt 10 - 51) / 8 : ℝ) : ℂ) * Complex.I
  let z₂ : ℂ := (((771 - 255 * Real.sqrt 10) / 32 : ℝ) : ℂ) * Complex.I
  have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hnn10 : 0 ≤ Real.sqrt 10 := Real.sqrt_nonneg 10
  have hz₀_eq : z₀ = ((3 : ℝ) : ℂ) * Complex.I := by simp [z₀]
  have hz₀_cand : z₀ ∈ ellipsePaperCandidateDomain 2 :=
    hz₀_eq ▸ ofReal_mul_I_notMem_ofReal_image (by norm_num) _
  have hz₀_not_cl4 : z₀ ∉ closure (bernsteinEllipse 4) :=
    hz₀_eq ▸ ofReal_mul_I_notMem_closure_bernsteinEllipse (by norm_num : (1 : ℝ) < 4)
      (by rw [bernsteinSemiMinor_def]; norm_num)
  have hrefl1 : starRingEnd ℂ (ellipseSchwarz 2 z₀) = z₁ := by
    rw [hz₀_eq, ellipseSchwarz_def, joukowskySqrt_ofReal_mul_I_of_pos (by norm_num : (0 : ℝ) < 3),
      show (3 : ℝ) ^ 2 + 1 = 10 by norm_num]; dsimp [z₁]
    simp only [map_sub, map_mul, map_div₀, map_one, map_ofNat, map_add, map_pow, map_inv₀,
      Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  have hbounds1 : (-4458 / 10000 : ℝ) < (15 * Real.sqrt 10 - 51) / 8 ∧
      (15 * Real.sqrt 10 - 51) / 8 < -4457 / 10000 := by
    have hsq1 : (29646 / 625 : ℝ) ^ 2 < (15 * Real.sqrt 10) ^ 2 := by rw [mul_pow, h10]; norm_num
    have hsq2 : (15 * Real.sqrt 10) ^ 2 < (59293 / 1250 : ℝ) ^ 2 := by rw [mul_pow, h10]; norm_num
    exact ⟨by nlinarith, by nlinarith⟩
  have ht₁_neg : (15 * Real.sqrt 10 - 51) / 8 < 0 := by linarith [hbounds1.2]
  have hz₁_cand : z₁ ∈ ellipsePaperCandidateDomain 2 :=
    ofReal_mul_I_notMem_ofReal_image ht₁_neg.ne _
  have hsqrt_t₁ : Real.sqrt (((15 * Real.sqrt 10 - 51) / 8) ^ 2 + 1) =
      (17 * Real.sqrt 10 - 45) / 8 := by
    have hpos17 : 0 ≤ (17 * Real.sqrt 10 - 45) / 8 := by
      have hsq : (45 : ℝ) ^ 2 < (17 * Real.sqrt 10) ^ 2 := by rw [mul_pow, h10]; norm_num
      nlinarith
    have hsq_eq : ((15 * Real.sqrt 10 - 51) / 8) ^ 2 + 1 = ((17 * Real.sqrt 10 - 45) / 8) ^ 2 := by
      linear_combination -h10
    rw [hsq_eq, Real.sqrt_sq hpos17]
  have hrefl2 : starRingEnd ℂ (ellipseSchwarz 2 z₁) = z₂ := by
    dsimp [z₁, z₂]
    rw [ellipseSchwarz_def, joukowskySqrt_ofReal_mul_I_of_neg ht₁_neg, hsqrt_t₁]
    simp only [map_sub, map_mul, map_div₀, map_one, map_ofNat, map_add, map_pow, map_inv₀,
      map_neg, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  have hbounds2 : (-11057 / 10000 : ℝ) < (771 - 255 * Real.sqrt 10) / 32 ∧
      (771 - 255 * Real.sqrt 10) / 32 < -11056 / 10000 := by
    have hsq1 : (255 * Real.sqrt 10) ^ 2 < (503989 / 625 : ℝ) ^ 2 := by rw [mul_pow, h10]; norm_num
    have hsq2 : (503987 / 625 : ℝ) ^ 2 < (255 * Real.sqrt 10) ^ 2 := by rw [mul_pow, h10]; norm_num
    exact ⟨by nlinarith, by nlinarith⟩
  have hz₂_ne : z₂ ≠ z₀ := fun heq ↦ by
    have him := congrArg Complex.im heq; dsimp [z₂, z₀] at him
    simp only [mul_im, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, add_zero,
      re_ofNat, im_ofNat] at him; linarith [hbounds2.2]
  have hrefl3 : starRingEnd ℂ (ellipseSchwarz 2 z₂) = z₁ := by
    have hdom := isReflectionDomain_bernsteinEllipseBoundary (ρ := 2) one_lt_two
    have hz₁_E4 : z₁ ∈ bernsteinEllipse 4 := by
      dsimp [z₁]; rw [ofReal_mul_I_mem_bernsteinEllipse_iff (by norm_num : (1 : ℝ) < 4),
        bernsteinSemiMinor_def, show (4 - 4⁻¹ : ℝ) / 2 = 15 / 8 by norm_num]
      nlinarith [hbounds1.1, ht₁_neg]
    have hz₁_dom : z₁ ∈ bernsteinEllipse (2 ^ 2) \ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :=
      ⟨(show (2 : ℝ) ^ 2 = 4 by norm_num).symm ▸ hz₁_E4,
        ofReal_mul_I_notMem_ofReal_image ht₁_neg.ne _⟩
    have hinv := hdom.reflect_involutive z₁ hz₁_dom
    rwa [hrefl2] at hinv
  have hrefl_other : starRingEnd ℂ (ellipseSchwarzOtherBranch 2 z₁) = z₀ := by
    have hz₀_not_cl2sq : z₀ ∉ closure (bernsteinEllipse (2 ^ 2)) :=
      (show (2 : ℝ) ^ 2 = 4 by norm_num).symm ▸ hz₀_not_cl4
    have hsw := reflect_ellipseSchwarzOtherBranch_reflect_ellipseSchwarz one_lt_two hz₀_not_cl2sq
    rwa [hrefl1] at hsw
  exact ⟨⟨hz₀_cand, hz₀_not_cl4⟩, hrefl1, hz₁_cand, hbounds1, hrefl2, hbounds2, hz₂_ne,
    hrefl3, hrefl_other⟩

end InvolutionResidualAndOrbits

end Papers.arxiv_2501_00898
