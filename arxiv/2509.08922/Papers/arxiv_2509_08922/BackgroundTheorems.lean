module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Nikitin, "On planar harmonic functions
   with identical Jacobians", arXiv:2509.08922, https://arxiv.org/abs/2509.08922. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08922.Defs
public import Papers.arxiv_2509_08922.WirtingerLaplacian
public import Papers.arxiv_2509_08922.SchwarzianUniqueness

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 1 Background Theorems (Theorems A, B, C and Entire-Plane Remark)

This module proves the Section 1 background theorems cited from Graf–Nikitin in
`Nikitin.tex` under standard Lean axioms:

* `Papers.arxiv_2509_08922.exists_exp_mul_of_norm_eq_of_analyticOnNhd`: constant-modulus
  rigidity for analytic functions on a connected open set.
* `Papers.arxiv_2509_08922.theoremA_iff_exists_dilatation` and
  `Papers.arxiv_2509_08922.theoremA_dichotomy`: Theorem A (`Теорема А`, `Nikitin.tex:39-52`).
* `Papers.arxiv_2509_08922.theoremB_forward`,
  `Papers.arxiv_2509_08922.theoremB_dilatation_iff`, and
  `Papers.arxiv_2509_08922.theoremB_literal_converse_counterexample`: Theorem B (`Теорема Б`,
  `Nikitin.tex:60-61`), together with the counterexample to the literal backward wording and the
  sharp characterization of dilatations.
* `Papers.arxiv_2509_08922.theoremC_part1`,
  `Papers.arxiv_2509_08922.theoremC_part2_counterexample`, and
  `Papers.arxiv_2509_08922.theoremC_part2_sharp`: Theorem C (`Теорема В`, `Nikitin.tex:68-71`),
  including the counterexample to the fixed-parameter wording of part 2 and its sharp form.
* `Papers.arxiv_2509_08922.entire_sensePreserving_harmonic_hasFirstTypeJacobian`: the remark
  on entire sense-preserving harmonic mappings (`Nikitin.tex:74`).
-/

public section

namespace Papers.arxiv_2509_08922

open Complex Filter InnerProductSpace Metric Real Set
open scoped ComplexConjugate Topology

/-! ### Auxiliary analytic lemmas -/

/-- If `φ` and `ψ` are complex-analytic on a connected open set `D` with `ψ` nonvanishing and
`‖φ z‖ = ‖ψ z‖` on `D`, then `φ = e^{iα} ψ` on `D` for some `α ∈ ℝ`. -/
theorem exists_exp_mul_of_norm_eq_of_analyticOnNhd {φ ψ : ℂ → ℂ} {D : Set ℂ}
    (hD_open : IsOpen D) (hD_conn : IsConnected D)
    (hφ : AnalyticOnNhd ℂ φ D) (hψ : AnalyticOnNhd ℂ ψ D)
    (hψ_ne : ∀ z ∈ D, ψ z ≠ 0)
    (hnorm : ∀ z ∈ D, ‖φ z‖ = ‖ψ z‖) :
    ∃ α : ℝ, ∀ z ∈ D, φ z = Complex.exp (I * (α : ℂ)) * ψ z := by
  let q : ℂ → ℂ := fun z ↦ φ z / ψ z
  have hq_an : AnalyticOnNhd ℂ q D := fun z hz ↦ (hφ z hz).div (hψ z hz) (hψ_ne z hz)
  have hq_norm : ∀ z ∈ D, ‖q z‖ = 1 := by
    intro z hz
    simp only [q, norm_div, hnorm z hz]
    exact div_self (norm_ne_zero_iff.mpr (hψ_ne z hz))
  obtain ⟨z₀, hz₀⟩ := hD_conn.nonempty
  have hmax : IsMaxOn (norm ∘ q) D z₀ := by
    intro z hz
    change ‖q z‖ ≤ ‖q z₀‖
    rw [hq_norm z hz, hq_norm z₀ hz₀]
  have hconst : EqOn q (fun _ ↦ q z₀) D :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hD_conn.isPreconnected hD_open
      hq_an.differentiableOn hz₀ hmax
  refine ⟨Complex.arg (q z₀), fun z hz ↦ ?_⟩
  have hqz : q z = q z₀ := hconst hz
  have hc : Complex.exp (I * (Complex.arg (q z₀) : ℂ)) = q z₀ := by
    have h := Complex.norm_mul_exp_arg_mul_I (q z₀)
    rw [hq_norm z₀ hz₀, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h
  rw [hc, ← hqz]
  simp only [q]
  exact (div_mul_cancel₀ (φ z) (hψ_ne z hz)).symm

/-- Every real-valued harmonic function on `ball (0 : ℂ) 1` is the real part of a complex-analytic
function on `ball (0 : ℂ) 1`. -/
theorem exists_analyticOnNhd_re_eq_of_harmonicOnNhd_ball {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u (ball (0 : ℂ) 1)) :
    ∃ Φ : ℂ → ℂ, AnalyticOnNhd ℂ Φ (ball (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, (Φ z).re = u z := by
  have huC : HarmonicOnNhd (fun z ↦ (u z : ℂ)) (ball (0 : ℂ) 1) := by
    intro z hz
    exact InnerProductSpace.HarmonicAt.comp_CLM (hu z hz) Complex.ofRealCLM
  obtain ⟨h, g, hh, hg, _, hdecomp⟩ :=
    Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball huC
  refine ⟨fun z ↦ h z + g z, hh.add hg, fun z hz ↦ ?_⟩
  have h1 := congrArg Complex.re (hdecomp z hz)
  simp only [Complex.ofReal_re, Complex.add_re, Complex.conj_re] at h1
  simpa [Complex.add_re] using h1.symm

/-- Congruence of `HarmonicAt` on `ℂ` under eventual equality near `z`. -/
private lemma harmonicAt_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℂ → F} {z : ℂ} (hf : HarmonicAt f z) (hfg : f =ᶠ[𝓝 z] g) :
    HarmonicAt g z := by
  refine ⟨hf.1.congr_of_eventuallyEq hfg.symm, ?_⟩
  have hlap : Laplacian.laplacian g =ᶠ[𝓝 z] Laplacian.laplacian f := by
    filter_upwards [hfg.symm.eventuallyEq_nhds] with w hw
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    dsimp only
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ (show g =ᶠ[𝓝 w] f from hw) 2).eq_of_nhds]
  exact hlap.trans hf.2

/-- An analytic function on `ball (0 : ℂ) 1` with vanishing derivative is constant. -/
private lemma eq_const_of_deriv_eq_zero_ball {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    (hderiv : ∀ z ∈ ball (0 : ℂ) 1, deriv f z = 0) :
    ∀ z ∈ ball (0 : ℂ) 1, f z = f 0 := by
  intro z hz
  have hconv : Convex ℝ (ball (0 : ℂ) 1) := convex_ball 0 1
  exact hconv.is_const_of_fderivWithin_eq_zero hf.differentiableOn
    (fun w hw ↦ by
      rw [fderivWithin_of_isOpen isOpen_ball hw]
      apply ContinuousLinearMap.ext
      intro v
      have hhas := (hf w hw).differentiableAt.hasDerivAt
      rw [hderiv w hw] at hhas
      simpa using congrArg (fun L : ℂ →L[ℂ] ℂ ↦ L v) hhas.hasFDerivAt.fderiv)
    hz (by simp : (0 : ℂ) ∈ ball (0 : ℂ) 1)

/-- Two analytic functions on `ball (0 : ℂ) 1` with identical derivatives differ by a constant. -/
private lemma eq_add_const_of_deriv_eqOn_ball {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hderiv : EqOn (deriv f) (deriv g) (ball (0 : ℂ) 1)) :
    ∃ C : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = g z + C := by
  have h0 := eq_const_of_deriv_eq_zero_ball (hf.sub hg) (fun z hz ↦ by
    change deriv (fun w ↦ f w - g w) z = 0
    rw [deriv_fun_sub (hf z hz).differentiableAt (hg z hz).differentiableAt, hderiv hz, sub_self])
  refine ⟨f 0 - g 0, fun z hz ↦ ?_⟩
  have hfz : f z - g z = f 0 - g 0 := h0 z hz
  linear_combination hfz

/-- Canonical second-type sense-preserving harmonic witness `f₀(z) = z + (1/2) conj (z^2)` on
`ball (0 : ℂ) 1` with Jacobian `1 - ‖z‖^2` and dilatation `z`. -/
private noncomputable def stdSecondTypeMap (z : ℂ) : ℂ := z + (2 : ℂ)⁻¹ * conj (z ^ 2)

private lemma stdSecondTypeMap_eq (z : ℂ) :
    stdSecondTypeMap z = z + conj ((2 : ℂ)⁻¹ * z ^ 2) := by
  simp only [stdSecondTypeMap, map_mul, map_inv₀, map_ofNat]

private lemma harmonicOnNhd_stdSecondTypeMap :
    HarmonicOnNhd stdSecondTypeMap (ball (0 : ℂ) 1) := by
  have heq : stdSecondTypeMap = fun z ↦ id z + conj ((2 : ℂ)⁻¹ * z ^ 2) := by
    ext z; exact stdSecondTypeMap_eq z
  rw [heq]
  exact harmonicOnNhd_add_conj_of_analyticOnNhd analyticOnNhd_id
    (analyticOnNhd_const.mul (analyticOnNhd_id.pow 2))

private lemma complexJacobian_stdSecondTypeMap (z : ℂ) :
    complexJacobian stdSecondTypeMap z = 1 - ‖z‖ ^ 2 := by
  have heq : stdSecondTypeMap = fun w ↦ w + conj ((2 : ℂ)⁻¹ * w ^ 2) := by
    ext w; exact stdSecondTypeMap_eq w
  rw [heq]
  have hh : DifferentiableAt ℂ (fun w : ℂ ↦ w) z := differentiableAt_id
  have hg : DifferentiableAt ℂ (fun w : ℂ ↦ (2 : ℂ)⁻¹ * w ^ 2) z :=
    (differentiableAt_id.pow 2).const_mul _
  rw [complexJacobian_add_conj hh hg, deriv_id'']
  have hdg : HasDerivAt (fun w : ℂ ↦ (2 : ℂ)⁻¹ * w ^ 2) z z := by
    have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z)
    convert hsq.const_mul (2 : ℂ)⁻¹ using 1
    ring
  rw [hdg.deriv, norm_one, one_pow]

private lemma harmonicDilatation_stdSecondTypeMap (z : ℂ) :
    harmonicDilatation stdSecondTypeMap z = z := by
  have heq : stdSecondTypeMap = fun w ↦ w + conj ((2 : ℂ)⁻¹ * w ^ 2) := by
    ext w; exact stdSecondTypeMap_eq w
  rw [heq]
  have hh : DifferentiableAt ℂ (fun w : ℂ ↦ w) z := differentiableAt_id
  have hg : DifferentiableAt ℂ (fun w : ℂ ↦ (2 : ℂ)⁻¹ * w ^ 2) z :=
    (differentiableAt_id.pow 2).const_mul _
  rw [harmonicDilatation_add_conj hh hg, deriv_id'']
  have hdg : HasDerivAt (fun w : ℂ ↦ (2 : ℂ)⁻¹ * w ^ 2) z z := by
    have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z)
    convert hsq.const_mul (2 : ℂ)⁻¹ using 1
    ring
  rw [hdg.deriv, div_one]

private lemma hasSecondTypeJacobian_stdSecondTypeMap :
    HasSecondTypeJacobian stdSecondTypeMap := by
  rw [hasSecondTypeJacobian_iff]
  have hharm := harmonicOnNhd_stdSecondTypeMap
  have hsp : IsSensePreservingOn stdSecondTypeMap (ball (0 : ℂ) 1) := by
    rw [isSensePreservingOn_iff_complexJacobian_pos]
    intro z hz
    rw [complexJacobian_stdSecondTypeMap]
    rw [Metric.mem_ball, dist_zero_right] at hz
    nlinarith [norm_nonneg z]
  refine ⟨hharm, hsp, ?_⟩
  rw [harmonicOnNhd_log_complexJacobian_iff_const_dilatation hharm hsp]
  rintro ⟨c, hc⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have h1 : (2⁻¹ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    norm_num
  have hc0 := hc 0 h0
  have hc1 := hc (2⁻¹ : ℂ) h1
  rw [harmonicDilatation_stdSecondTypeMap] at hc0 hc1
  have : (0 : ℂ) = (2⁻¹ : ℂ) := hc0.trans hc1.symm
  norm_num at this

/-! ### Theorem A (`Теорема А`, `Nikitin.tex:39-52`) -/

/-- **Theorem A (characterization of Jacobians, `Nikitin.tex:39-44`, equation (1))**:
A positive smooth function $J \in C^\infty(\mathbb{D})$ is the Jacobian of a sense-preserving
harmonic function on $\mathbb{D}$ if and only if there exists a holomorphic function
$\omega : \mathbb{D} \to \mathbb{D}$ satisfying
$(-\ln J)_{z\bar z} = |\omega'|^2(1 - |\omega|^2)^{-2}$ on $\mathbb{D}$. -/
theorem theoremA_iff_exists_dilatation {J : ℂ → ℝ}
    (hJ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) J (ball (0 : ℂ) 1))
    (hJ_pos : ∀ z ∈ ball (0 : ℂ) 1, 0 < J z) :
    IsSensePreservingHarmonicJacobian J ↔
      ∃ ω : ℂ → ℂ, AnalyticOnNhd ℂ ω (ball (0 : ℂ) 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, ‖ω z‖ < 1) ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          negLogDerivZZBar J z =
            ((‖deriv ω z‖ ^ 2 / (1 - ‖ω z‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
  rw [isSensePreservingHarmonicJacobian_iff]
  constructor
  · rintro ⟨f, hf, hsp, hfeq⟩
    refine ⟨harmonicDilatation f, analyticOnNhd_harmonicDilatation isOpen_ball hf hsp,
      fun z hz ↦ hsp.norm_harmonicDilatation_lt_one hz, fun z hz ↦ ?_⟩
    have hdz : planarWirtingerDeriv (fun w ↦ ((-Real.log (J w) : ℝ) : ℂ)) =ᶠ[𝓝 z]
        planarWirtingerDeriv (fun w ↦ ((-Real.log (complexJacobian f w) : ℝ) : ℂ)) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      have hevw : (fun y ↦ ((-Real.log (J y) : ℝ) : ℂ)) =ᶠ[𝓝 w]
          (fun y ↦ ((-Real.log (complexJacobian f y) : ℝ) : ℂ)) := by
        filter_upwards [isOpen_ball.mem_nhds hw] with y hy
        rw [hfeq hy]
      exact hevw.planarWirtingerDeriv
    rw [negLogDerivZZBar_apply, wirtingerMixedDeriv_apply, hdz.planarWirtingerDerivBar,
      ← wirtingerMixedDeriv_apply, ← negLogDerivZZBar_apply]
    exact negLogDerivZZBar_complexJacobian hf hsp hz
  · rintro ⟨ω, hω, hω_lt, hode⟩
    let u : ℂ → ℝ := fun z ↦ Real.log (J z) - Real.log (1 - ‖ω z‖ ^ 2)
    have hlogJ_c2 : ContDiffOn ℝ 2 (fun z ↦ Real.log (J z)) (ball (0 : ℂ) 1) := by
      have hJ_c2 : ContDiffOn ℝ 2 J (ball (0 : ℂ) 1) := hJ_smooth.of_le (by simp)
      exact hJ_c2.log (fun z hz ↦ (hJ_pos z hz).ne')
    have hlogω_c2 : ContDiffOn ℝ 2 (fun z ↦ Real.log (1 - ‖ω z‖ ^ 2)) (ball (0 : ℂ) 1) := by
      have hω_smooth : ContDiffOn ℝ 2 ω (ball (0 : ℂ) 1) :=
        ContDiffOn.restrict_scalars ℝ (hω.contDiffOn isOpen_ball.uniqueDiffOn)
      have hnsq : ContDiffOn ℝ 2 (fun z ↦ 1 - ‖ω z‖ ^ 2) (ball (0 : ℂ) 1) := by
        have h1 : ContDiffOn ℝ 2 (fun z ↦ ‖ω z‖ ^ 2) (ball (0 : ℂ) 1) := by
          have : (fun z ↦ ‖ω z‖ ^ 2) = fun z ↦ @inner ℝ ℂ _ (ω z) (ω z) := by
            ext z; rw [real_inner_self_eq_norm_sq]
          rw [this]
          exact ContDiffOn.inner ℝ hω_smooth hω_smooth
        exact contDiffOn_const.sub h1
      exact hnsq.log (fun z hz ↦ by
        have := hω_lt z hz
        nlinarith [norm_nonneg (ω z)])
    have hu_c2 : ContDiffOn ℝ 2 u (ball (0 : ℂ) 1) := hlogJ_c2.sub hlogω_c2
    have hu_harm : HarmonicOnNhd u (ball (0 : ℂ) 1) := by
      rw [harmonicOnNhd_iff_wirtingerMixedDeriv_eq_zero isOpen_ball hu_c2]
      intro z hz
      have h1 : ContDiffAt ℝ 2 (fun w ↦ Real.log (J w)) z :=
        hlogJ_c2.contDiffAt (isOpen_ball.mem_nhds hz)
      have h2 : ContDiffAt ℝ 2 (fun w ↦ -Real.log (1 - ‖ω w‖ ^ 2)) z :=
        (hlogω_c2.contDiffAt (isOpen_ball.mem_nhds hz)).neg
      have hu_eq : u = fun w ↦ Real.log (J w) + (-Real.log (1 - ‖ω w‖ ^ 2)) := by
        ext w; simp [u, sub_eq_add_neg]
      rw [hu_eq, wirtingerMixedDeriv_add h1 h2]
      have hneg1 : wirtingerMixedDeriv (fun w ↦ Real.log (J w)) z = -negLogDerivZZBar J z := by
        have hneg := wirtingerMixedDeriv_neg h1
        rw [negLogDerivZZBar_apply, hneg, neg_neg]
      rw [hneg1, hode z hz]
      have hneg2 : wirtingerMixedDeriv (fun w ↦ -Real.log (1 - ‖ω w‖ ^ 2)) z =
          negLogDerivZZBar (fun w ↦ 1 - ‖ω w‖ ^ 2) z := by
        rw [negLogDerivZZBar_apply]
      rw [hneg2, negLogDerivZZBar_one_sub_norm_sq (hω z hz) (hω_lt z hz), neg_add_cancel]
    obtain ⟨Φ, hΦ_an, hΦ_re⟩ := exists_analyticOnNhd_re_eq_of_harmonicOnNhd_ball hu_harm
    let H' : ℂ → ℂ := fun z ↦ Complex.exp (Φ z / 2)
    let G' : ℂ → ℂ := fun z ↦ ω z * H' z
    have hH'_an : AnalyticOnNhd ℂ H' (ball (0 : ℂ) 1) :=
      fun z hz ↦ (hΦ_an z hz).div analyticAt_const (by norm_num) |>.cexp
    have hG'_an : AnalyticOnNhd ℂ G' (ball (0 : ℂ) 1) := hω.mul hH'_an
    obtain ⟨h, hh_deriv⟩ := hH'_an.differentiableOn.isExactOn_ball
    obtain ⟨g, hg_deriv⟩ := hG'_an.differentiableOn.isExactOn_ball
    have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) :=
      fun z hz ↦ (hh_deriv z hz).differentiableAt.differentiableWithinAt
    have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
      fun z hz ↦ (hg_deriv z hz).differentiableAt.differentiableWithinAt
    have hh_an : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) := hh_diff.analyticOnNhd isOpen_ball
    have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) := hg_diff.analyticOnNhd isOpen_ball
    let f : ℂ → ℂ := fun z ↦ h z + conj (g z)
    have hf_harm : HarmonicOnNhd f (ball (0 : ℂ) 1) :=
      harmonicOnNhd_add_conj_of_analyticOnNhd hh_an hg_an
    have hf_jac : EqOn (complexJacobian f) J (ball (0 : ℂ) 1) := by
      intro z hz
      rw [complexJacobian_add_conj (hh_an z hz).differentiableAt (hg_an z hz).differentiableAt,
        (hh_deriv z hz).deriv, (hg_deriv z hz).deriv]
      have h1pos : 0 < 1 - ‖ω z‖ ^ 2 := by
        have := hω_lt z hz
        nlinarith [norm_nonneg (ω z)]
      have hH'_sq : ‖H' z‖ ^ 2 = J z / (1 - ‖ω z‖ ^ 2) := by
        simp only [H', Complex.norm_exp]
        have hre : (Φ z / 2).re = u z / 2 := by
          rw [div_eq_mul_inv, Complex.mul_re]
          simp [hΦ_re z hz, div_eq_mul_inv]
        rw [hre, ← Real.exp_nat_mul]
        have h2 : (2 : ℕ) * (u z / 2) = u z := by ring
        rw [h2]
        simp only [u, Real.exp_sub]
        rw [Real.exp_log (hJ_pos z hz), Real.exp_log h1pos]
      simp only [G', norm_mul, mul_pow]
      calc ‖H' z‖ ^ 2 - ‖ω z‖ ^ 2 * ‖H' z‖ ^ 2
          = ‖H' z‖ ^ 2 * (1 - ‖ω z‖ ^ 2) := by ring
        _ = (J z / (1 - ‖ω z‖ ^ 2)) * (1 - ‖ω z‖ ^ 2) := by rw [hH'_sq]
        _ = J z := div_mul_cancel₀ _ h1pos.ne'
    have hf_sp : IsSensePreservingOn f (ball (0 : ℂ) 1) := by
      rw [isSensePreservingOn_iff_complexJacobian_pos]
      intro z hz
      rw [hf_jac hz]
      exact hJ_pos z hz
    exact ⟨f, hf_harm, hf_sp, hf_jac⟩

/-- **Theorem A (dichotomy, `Nikitin.tex:46-52`)**:
For every sense-preserving harmonic function `f` on $\mathbb{D}$ with Jacobian $J$ and analytic
dilatation $\omega$, either (1) $\ln J$ is harmonic on $\mathbb{D}$ and $\omega$ is constant, or
(2) the zero set $Z = \{z \in \mathbb{D} : (-\ln J)_{z\bar z}(z) = 0\}$ consists of isolated
points, $R = \ln(-J^2 (\ln J)_{z\bar z})$ is harmonic on $\mathbb{D} \setminus Z$, and
$Q = 2(\ln(-\ln J)_{z\bar z})_{zz} - (\ln(-\ln J)_{z\bar z})_z^2$ is holomorphic on
$\mathbb{D} \setminus Z$ and satisfies $Q = 2 S[\omega, z]$ there. -/
theorem theoremA_dichotomy {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1))
    (hsp : IsSensePreservingOn f (ball (0 : ℂ) 1)) :
    (HarmonicOnNhd (fun z ↦ Real.log (complexJacobian f z)) (ball (0 : ℂ) 1) ∧
      ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, harmonicDilatation f z = c) ∨
    (let J := complexJacobian f
     let ω := harmonicDilatation f
     let Z := {z ∈ ball (0 : ℂ) 1 | negLogDerivZZBar J z = 0}
     (Z = {z ∈ ball (0 : ℂ) 1 | deriv ω z = 0}) ∧
     (∀ z ∈ Z, ∃ r > 0, ∀ w ∈ ball z r, w ≠ z → w ∉ Z) ∧
     HarmonicOnNhd (auxHarmonicR J) (ball (0 : ℂ) 1 \ Z) ∧
     AnalyticOnNhd ℂ (auxSchwarzianQ J) (ball (0 : ℂ) 1 \ Z) ∧
     (∀ z ∈ ball (0 : ℂ) 1 \ Z, auxSchwarzianQ J z = 2 * TauCeti.schwarzian ω z)) := by
  by_cases h1 : HarmonicOnNhd (fun z ↦ Real.log (complexJacobian f z)) (ball (0 : ℂ) 1)
  · left
    exact ⟨h1, (harmonicOnNhd_log_complexJacobian_iff_const_dilatation hf hsp).mp h1⟩
  · right
    intro J ω Z
    have hω_an : AnalyticOnNhd ℂ ω (ball (0 : ℂ) 1) :=
      analyticOnNhd_harmonicDilatation isOpen_ball hf hsp
    have hω_lt : ∀ z ∈ ball (0 : ℂ) 1, ‖ω z‖ < 1 :=
      fun z hz ↦ hsp.norm_harmonicDilatation_lt_one hz
    have hZ_eq : Z = {z ∈ ball (0 : ℂ) 1 | deriv ω z = 0} := by
      ext z
      simp only [Z, Set.mem_ofPred_eq, and_congr_right_iff]
      intro hz
      rw [negLogDerivZZBar_complexJacobian hf hsp hz]
      have hden_pos : 0 < (1 - ‖ω z‖ ^ 2) ^ 2 :=
        sq_pos_of_pos (by have := hω_lt z hz; nlinarith [norm_nonneg (ω z)])
      rw [Complex.ofReal_eq_zero, div_eq_zero_iff]
      constructor
      · intro h
        rcases h with h0 | h0
        · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
        · exact absurd h0 hden_pos.ne'
      · intro h
        left
        have h' : deriv (harmonicDilatation f) z = 0 := h
        simp [h']
    have hcompl_eq : ball (0 : ℂ) 1 \ Z = {z ∈ ball (0 : ℂ) 1 | deriv ω z ≠ 0} := by
      ext z
      rw [hZ_eq]
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
      tauto
    have hdω_not_zero : ∃ z₁ ∈ ball (0 : ℂ) 1, deriv ω z₁ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hconst_ω : ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, ω z = c :=
        ⟨ω 0, eq_const_of_deriv_eq_zero_ball hω_an hall⟩
      exact h1 ((harmonicOnNhd_log_complexJacobian_iff_const_dilatation hf hsp).mpr hconst_ω)
    have hZ_isol : ∀ z ∈ Z, ∃ r > 0, ∀ w ∈ ball z r, w ≠ z → w ∉ Z := by
      intro z hz
      have hz_ball : z ∈ ball (0 : ℂ) 1 := hz.1
      have hdω_an : AnalyticOnNhd ℂ (deriv ω) (ball (0 : ℂ) 1) := fun w hw ↦ (hω_an w hw).deriv
      have hnot_ev : ¬ (deriv ω =ᶠ[𝓝 z] 0) := by
        intro hev
        have heq0 : EqOn (deriv ω) 0 (ball (0 : ℂ) 1) :=
          hdω_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
            (convex_ball (0 : ℂ) 1).isPreconnected hz_ball hev
        obtain ⟨z₁, hz₁, hne₁⟩ := hdω_not_zero
        exact hne₁ (heq0 hz₁)
      have hne_punct : ∀ᶠ w in 𝓝[≠] z, deriv ω w ≠ 0 :=
        ((hdω_an z hz_ball).eventually_eq_zero_or_eventually_ne_zero).resolve_left hnot_ev
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne_punct
      obtain ⟨r, hr, hball⟩ := hne_punct
      refine ⟨r, hr, fun w hw hwne hwZ ↦ ?_⟩
      rw [hZ_eq] at hwZ
      exact hball (Metric.mem_ball.mp hw) hwne hwZ.2
    have hR_harm : HarmonicOnNhd (auxHarmonicR J) (ball (0 : ℂ) 1 \ Z) := by
      rw [hcompl_eq]
      exact harmonicOnNhd_auxHarmonicR_of_complexJacobian hf hsp
    have hQ_eq : ∀ z ∈ ball (0 : ℂ) 1 \ Z, auxSchwarzianQ J z = 2 * TauCeti.schwarzian ω z := by
      intro z hz
      rw [hcompl_eq] at hz
      exact auxSchwarzianQ_eq_two_mul_schwarzian isOpen_ball hω_an hω_lt
        (fun w hw ↦ negLogDerivZZBar_complexJacobian hf hsp hw) hz.1 hz.2
    have hcompl_open : IsOpen (ball (0 : ℂ) 1 \ Z) := by
      rw [hcompl_eq]
      have hdω_cont : ContinuousOn (deriv ω) (ball (0 : ℂ) 1) :=
        fun w hw ↦ (hω_an w hw).deriv.continuousAt.continuousWithinAt
      exact hdω_cont.isOpen_inter_preimage isOpen_ball isOpen_ne
    have hQ_an : AnalyticOnNhd ℂ (auxSchwarzianQ J) (ball (0 : ℂ) 1 \ Z) := by
      intro z hz
      have hz' : z ∈ ball (0 : ℂ) 1 ∧ deriv ω z ≠ 0 := by rwa [hcompl_eq] at hz
      have hS_an : AnalyticAt ℂ (fun w ↦ 2 * TauCeti.schwarzian ω w) z := by
        have hdef : (fun w ↦ 2 * TauCeti.schwarzian ω w) =ᶠ[𝓝 z]
            fun w ↦ 2 * (deriv (logDeriv (deriv ω)) w - logDeriv (deriv ω) w ^ 2 / 2) := by
          filter_upwards [hcompl_open.mem_nhds hz] with w hw
          rw [hcompl_eq] at hw
          rw [TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub (hω_an w hw.1) hw.2]
        have hld : AnalyticAt ℂ (logDeriv (deriv ω)) z := by
          have heq : logDeriv (deriv ω) = fun w ↦ deriv (deriv ω) w / deriv ω w := rfl
          rw [heq]
          exact (hω_an z hz'.1).deriv.deriv.div (hω_an z hz'.1).deriv hz'.2
        have hbase : AnalyticAt ℂ
            (fun w ↦ 2 * (deriv (logDeriv (deriv ω)) w - logDeriv (deriv ω) w ^ 2 / 2)) z :=
          analyticAt_const.mul (hld.deriv.sub ((hld.pow 2).div analyticAt_const (by norm_num)))
        exact hbase.congr hdef.symm
      exact hS_an.congr (by
        filter_upwards [hcompl_open.mem_nhds hz] with w hw
        exact (hQ_eq w hw).symm)
    exact ⟨hZ_eq, hZ_isol, hR_harm, hQ_an, hQ_eq⟩

/-! ### Theorem B (`Теорема Б`, `Nikitin.tex:60-61`) -/

/-- **Theorem B (forward direction, `Nikitin.tex:60-61`)**:
If $f_0$ is a sense-preserving harmonic function on $\mathbb{D}$ with Jacobian $J_0$ of the
second type and analytic dilatation $\omega_0$, and $f$ is a harmonic function on $\mathbb{D}$
with the same Jacobian $J_0$, then $f$ is sense-preserving and its analytic dilatation has the
form $\omega_f = T \circ \omega_0$ for some Möbius automorphism $T$ of $\mathbb{D}$. -/
theorem theoremB_forward {f₀ f : ℂ → ℂ}
    (hf₀ : HasSecondTypeJacobian f₀)
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1))
    (hJ : EqOn (complexJacobian f) (complexJacobian f₀) (ball (0 : ℂ) 1)) :
    IsSensePreservingOn f (ball (0 : ℂ) 1) ∧
      ∃ (γ : ℝ) (z₀ : ℂ), z₀ ∈ ball (0 : ℂ) 1 ∧
        EqOn (harmonicDilatation f)
          (fun z ↦ discMobiusAut γ z₀ (harmonicDilatation f₀ z)) (ball (0 : ℂ) 1) := by
  obtain ⟨hf₀_harm, hf₀_sp, hf₀_nlog⟩ := hasSecondTypeJacobian_iff.mp hf₀
  have hsp : IsSensePreservingOn f (ball (0 : ℂ) 1) := by
    rw [isSensePreservingOn_iff_complexJacobian_pos]
    intro z hz
    rw [hJ hz]
    exact (isSensePreservingOn_iff_complexJacobian_pos.mp hf₀_sp) z hz
  refine ⟨hsp, ?_⟩
  let ω₀ := harmonicDilatation f₀
  let ω := harmonicDilatation f
  have hω₀_an : AnalyticOnNhd ℂ ω₀ (ball (0 : ℂ) 1) :=
    analyticOnNhd_harmonicDilatation isOpen_ball hf₀_harm hf₀_sp
  have hω_an : AnalyticOnNhd ℂ ω (ball (0 : ℂ) 1) :=
    analyticOnNhd_harmonicDilatation isOpen_ball hf hsp
  have hω₀_lt : ∀ z ∈ ball (0 : ℂ) 1, ‖ω₀ z‖ < 1 :=
    fun z hz ↦ hf₀_sp.norm_harmonicDilatation_lt_one hz
  have hω_lt : ∀ z ∈ ball (0 : ℂ) 1, ‖ω z‖ < 1 :=
    fun z hz ↦ hsp.norm_harmonicDilatation_lt_one hz
  have hpoinc : ∀ z ∈ ball (0 : ℂ) 1,
      ‖deriv ω z‖ ^ 2 / (1 - ‖ω z‖ ^ 2) ^ 2 =
        ‖deriv ω₀ z‖ ^ 2 / (1 - ‖ω₀ z‖ ^ 2) ^ 2 := by
    intro z hz
    have hdz : planarWirtingerDeriv (fun w ↦ ((-Real.log (complexJacobian f w) : ℝ) : ℂ)) =ᶠ[𝓝 z]
        planarWirtingerDeriv (fun w ↦ ((-Real.log (complexJacobian f₀ w) : ℝ) : ℂ)) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      have hevw : (fun y ↦ ((-Real.log (complexJacobian f y) : ℝ) : ℂ)) =ᶠ[𝓝 w]
          (fun y ↦ ((-Real.log (complexJacobian f₀ y) : ℝ) : ℂ)) := by
        filter_upwards [isOpen_ball.mem_nhds hw] with y hy
        rw [hJ hy]
      exact hevw.planarWirtingerDeriv
    have hzz : negLogDerivZZBar (complexJacobian f) z =
        negLogDerivZZBar (complexJacobian f₀) z := by
      rw [negLogDerivZZBar_apply, negLogDerivZZBar_apply,
        wirtingerMixedDeriv_apply, wirtingerMixedDeriv_apply, hdz.planarWirtingerDerivBar]
    rw [negLogDerivZZBar_complexJacobian hf hsp hz,
      negLogDerivZZBar_complexJacobian hf₀_harm hf₀_sp hz] at hzz
    exact Complex.ofReal_injective hzz
  have hdω₀_ne : ∃ z₁ ∈ ball (0 : ℂ) 1, deriv ω₀ z₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf₀_nlog ((harmonicOnNhd_log_complexJacobian_iff_const_dilatation hf₀_harm hf₀_sp).mpr
      ⟨ω₀ 0, eq_const_of_deriv_eq_zero_ball hω₀_an hall⟩)
  obtain ⟨z₁, hz₁, hdz₁⟩ := hdω₀_ne
  have hopen_ne : IsOpen {z ∈ ball (0 : ℂ) 1 | deriv ω₀ z ≠ 0} := by
    have hdω₀_cont : ContinuousOn (deriv ω₀) (ball (0 : ℂ) 1) :=
      fun w hw ↦ (hω₀_an w hw).deriv.continuousAt.continuousWithinAt
    exact hdω₀_cont.isOpen_inter_preimage isOpen_ball isOpen_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_ne z₁ ⟨hz₁, hdz₁⟩
  have hr_ball : ball z₁ r ⊆ ball (0 : ℂ) 1 := fun z hz ↦ (hr_sub hz).1
  have hr_dω₀ : ∀ z ∈ ball z₁ r, deriv ω₀ z ≠ 0 := fun z hz ↦ (hr_sub hz).2
  have hr_dω : ∀ z ∈ ball z₁ r, deriv ω z ≠ 0 := by
    intro z hz h0
    have hp := hpoinc z (hr_ball hz)
    rw [h0, norm_zero, zero_pow two_ne_zero, zero_div] at hp
    have hden_pos : 0 < (1 - ‖ω₀ z‖ ^ 2) ^ 2 :=
      sq_pos_of_pos (by have := hω₀_lt z (hr_ball hz); nlinarith [norm_nonneg (ω₀ z)])
    have hnum_pos : 0 < ‖deriv ω₀ z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hr_dω₀ z hz))
    have hpos : 0 < ‖deriv ω₀ z‖ ^ 2 / (1 - ‖ω₀ z‖ ^ 2) ^ 2 := div_pos hnum_pos hden_pos
    linarith
  have hS_eq : ∀ z ∈ ball z₁ r, TauCeti.schwarzian ω₀ z = TauCeti.schwarzian ω z := by
    intro z hz
    have hQ₀ := auxSchwarzianQ_eq_two_mul_schwarzian isOpen_ball hω₀_an hω₀_lt
      (fun w hw ↦ negLogDerivZZBar_complexJacobian hf₀_harm hf₀_sp hw) (hr_ball hz) (hr_dω₀ z hz)
    have hQ : auxSchwarzianQ (complexJacobian f₀) z = 2 * TauCeti.schwarzian ω z :=
      auxSchwarzianQ_eq_two_mul_schwarzian isOpen_ball hω_an hω_lt
        (fun w hw ↦ by
          rw [negLogDerivZZBar_complexJacobian hf₀_harm hf₀_sp hw, ← hpoinc w hw])
        (hr_ball hz) (hr_dω z hz)
    have h2 : 2 * TauCeti.schwarzian ω₀ z = 2 * TauCeti.schwarzian ω z := hQ₀.symm.trans hQ
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
  have hconn_r : IsConnected (ball z₁ r) :=
    ⟨⟨z₁, mem_ball_self hr_pos⟩, (convex_ball z₁ r).isPreconnected⟩
  obtain ⟨a, b, c, d, hdet, hmob⟩ :=
    (schwarzian_eqOn_iff_exists_mobius isOpen_ball hconn_r (hω₀_an.mono hr_ball)
      (hω_an.mono hr_ball) hr_dω₀ hr_dω).mp hS_eq
  -- By the open mapping theorem, `ω₀ '' ball z₁ r` contains an open ball around `ω₀ z₁`.
  have hnot_const : ¬ (ω₀ =ᶠ[𝓝 z₁] fun _ ↦ ω₀ z₁) := by
    intro hev
    have hd0 : deriv ω₀ z₁ = 0 := by rw [hev.deriv_eq, deriv_const]
    exact hdz₁ hd0
  have hnhds : 𝓝 (ω₀ z₁) ≤ Filter.map ω₀ (𝓝 z₁) :=
    ((hω₀_an z₁ hz₁).eventually_constant_or_nhds_le_map_nhds).resolve_left hnot_const
  have himg_nhds : ω₀ '' ball z₁ r ∈ 𝓝 (ω₀ z₁) := by
    have hpre : ω₀ ⁻¹' (ω₀ '' ball z₁ r) ∈ 𝓝 z₁ :=
      Filter.mem_of_superset (ball_mem_nhds z₁ hr_pos) (subset_preimage_image ω₀ (ball z₁ r))
    exact hnhds hpre
  have hinter_nhds : ω₀ '' ball z₁ r ∩ ball (0 : ℂ) 1 ∈ 𝓝 (ω₀ z₁) :=
    Filter.inter_mem himg_nhds (isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by
      rw [dist_zero_right]; exact hω₀_lt z₁ hz₁)))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hinter_nhds
  have hδ_ball : ball (ω₀ z₁) δ ⊆ ball (0 : ℂ) 1 := fun w hw ↦ (hδ_sub hw).2
  have hδ_den : ∀ w ∈ ball (ω₀ z₁) δ, c * w + d ≠ 0 := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := (hδ_sub hw).1
    exact (hmob z hz).1
  have hδ_maps : ∀ w ∈ ball (ω₀ z₁) δ, ‖(a * w + b) / (c * w + d)‖ < 1 := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := (hδ_sub hw).1
    rw [← (hmob z hz).2]
    exact hω_lt z (hr_ball hz)
  have hδ_isom : ∀ w ∈ ball (ω₀ z₁) δ,
      ‖(a * d - b * c) / (c * w + d) ^ 2‖ / (1 - ‖(a * w + b) / (c * w + d)‖ ^ 2) =
        1 / (1 - ‖w‖ ^ 2) := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := (hδ_sub hw).1
    have hden_z : c * ω₀ z + d ≠ 0 := (hmob z hz).1
    have hL_deriv : HasDerivAt (fun ζ : ℂ ↦ (a * ζ + b) / (c * ζ + d))
        ((a * d - b * c) / (c * ω₀ z + d) ^ 2) (ω₀ z) := by
      have h1 : HasDerivAt (fun ζ : ℂ ↦ a * ζ + b) a (ω₀ z) := by
        simpa using ((hasDerivAt_id (ω₀ z)).const_mul a).add_const b
      have h2 : HasDerivAt (fun ζ : ℂ ↦ c * ζ + d) c (ω₀ z) := by
        simpa using ((hasDerivAt_id (ω₀ z)).const_mul c).add_const d
      convert h1.div h2 hden_z using 1
      ring
    have hcomp_deriv : HasDerivAt (fun ζ ↦ (a * ω₀ ζ + b) / (c * ω₀ ζ + d))
        (((a * d - b * c) / (c * ω₀ z + d) ^ 2) * deriv ω₀ z) z :=
      hL_deriv.comp z (hω₀_an z (hr_ball hz)).differentiableAt.hasDerivAt
    have hev_ω : ω =ᶠ[𝓝 z] fun ζ ↦ (a * ω₀ ζ + b) / (c * ω₀ ζ + d) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
      exact (hmob ζ hζ).2
    have hdω_eq : deriv ω z = ((a * d - b * c) / (c * ω₀ z + d) ^ 2) * deriv ω₀ z := by
      rw [hev_ω.deriv_eq, hcomp_deriv.deriv]
    have hp := hpoinc z (hr_ball hz)
    have h1_ω : 0 < 1 - ‖ω z‖ ^ 2 := by
      have := hω_lt z (hr_ball hz); nlinarith [norm_nonneg (ω z)]
    have h1_ω₀ : 0 < 1 - ‖ω₀ z‖ ^ 2 := by
      have := hω₀_lt z (hr_ball hz); nlinarith [norm_nonneg (ω₀ z)]
    have hsq_eq : (‖deriv ω z‖ / (1 - ‖ω z‖ ^ 2)) ^ 2 =
        (‖deriv ω₀ z‖ / (1 - ‖ω₀ z‖ ^ 2)) ^ 2 := by
      rw [div_pow, div_pow]; exact hp
    have hlin_eq : ‖deriv ω z‖ / (1 - ‖ω z‖ ^ 2) = ‖deriv ω₀ z‖ / (1 - ‖ω₀ z‖ ^ 2) := by
      have hL_nn : 0 ≤ ‖deriv ω z‖ / (1 - ‖ω z‖ ^ 2) := div_nonneg (norm_nonneg _) h1_ω.le
      have hR_nn : 0 ≤ ‖deriv ω₀ z‖ / (1 - ‖ω₀ z‖ ^ 2) := div_nonneg (norm_nonneg _) h1_ω₀.le
      nlinarith
    rw [hdω_eq, norm_mul, (hmob z hz).2] at hlin_eq
    have hd_pos : 0 < ‖deriv ω₀ z‖ := norm_pos_iff.mpr (hr_dω₀ z hz)
    have hmul_eq : (‖(a * d - b * c) / (c * ω₀ z + d) ^ 2‖ /
        (1 - ‖(a * ω₀ z + b) / (c * ω₀ z + d)‖ ^ 2)) * ‖deriv ω₀ z‖ =
        (1 / (1 - ‖ω₀ z‖ ^ 2)) * ‖deriv ω₀ z‖ := by
      calc (‖(a * d - b * c) / (c * ω₀ z + d) ^ 2‖ /
              (1 - ‖(a * ω₀ z + b) / (c * ω₀ z + d)‖ ^ 2)) * ‖deriv ω₀ z‖
          = (‖(a * d - b * c) / (c * ω₀ z + d) ^ 2‖ * ‖deriv ω₀ z‖) /
              (1 - ‖(a * ω₀ z + b) / (c * ω₀ z + d)‖ ^ 2) := by ring
        _ = ‖deriv ω₀ z‖ / (1 - ‖ω₀ z‖ ^ 2) := hlin_eq
        _ = (1 / (1 - ‖ω₀ z‖ ^ 2)) * ‖deriv ω₀ z‖ := by ring
    exact mul_right_cancel₀ hd_pos.ne' hmul_eq
  obtain ⟨γ, z₀, hz₀_ball, hmob_aut⟩ :=
    mobius_poincare_isometry_eq_discMobiusAut hdet hδ_pos hδ_ball hδ_den hδ_maps hδ_isom
  refine ⟨γ, z₀, hz₀_ball, ?_⟩
  have hcomp_an : AnalyticOnNhd ℂ (fun z ↦ discMobiusAut γ z₀ (ω₀ z)) (ball (0 : ℂ) 1) :=
    fun z hz ↦ (analyticOnNhd_discMobiusAut hz₀_ball (ω₀ z) (by
      rw [Metric.mem_ball, dist_zero_right]; exact hω₀_lt z hz)).comp (hω₀_an z hz)
  have hev_final : ω =ᶠ[𝓝 z₁] fun z ↦ discMobiusAut γ z₀ (ω₀ z) := by
    filter_upwards [ball_mem_nhds z₁ hr_pos] with z hz
    rw [(hmob z hz).2]
    exact (hmob_aut (ω₀ z) (by
      rw [Metric.mem_ball, dist_zero_right]; exact hω₀_lt z (hr_ball hz))).2
  exact hω_an.eqOn_of_preconnected_of_eventuallyEq hcomp_an
    (convex_ball (0 : ℂ) 1).isPreconnected hz₁ hev_final

/-- **Theorem B (sharp iff characterization of dilatations, repairing `Nikitin.tex:60-61`)**:
For a sense-preserving harmonic function $f_0$ on $\mathbb{D}$ with second-type Jacobian $J_0$
and dilatation $\omega_0$, an analytic map $\omega : \mathbb{D} \to \mathbb{D}$ is the analytic
dilatation of some sense-preserving harmonic function on $\mathbb{D}$ with Jacobian $J_0$ if and
only if $\omega = T \circ \omega_0$ for some Möbius automorphism $T$ of $\mathbb{D}$. -/
theorem theoremB_dilatation_iff {f₀ ω : ℂ → ℂ}
    (hf₀ : HasSecondTypeJacobian f₀) :
    (∃ f : ℂ → ℂ, HarmonicOnNhd f (ball (0 : ℂ) 1) ∧
        IsSensePreservingOn f (ball (0 : ℂ) 1) ∧
        EqOn (complexJacobian f) (complexJacobian f₀) (ball (0 : ℂ) 1) ∧
        EqOn (harmonicDilatation f) ω (ball (0 : ℂ) 1)) ↔
      ∃ (γ : ℝ) (z₀ : ℂ), z₀ ∈ ball (0 : ℂ) 1 ∧
        EqOn ω (fun z ↦ discMobiusAut γ z₀ (harmonicDilatation f₀ z)) (ball (0 : ℂ) 1) := by
  obtain ⟨hf₀_harm, hf₀_sp, _⟩ := hasSecondTypeJacobian_iff.mp hf₀
  constructor
  · rintro ⟨f, hf, _, hJ, hω_eq⟩
    obtain ⟨_, γ, z₀, hz₀, hmob⟩ := theoremB_forward hf₀ hf hJ
    refine ⟨γ, z₀, hz₀, fun z hz ↦ ?_⟩
    rw [← hω_eq hz, hmob hz]
  · rintro ⟨γ, z₀, hz₀, hω_eq⟩
    obtain ⟨h₀, g₀, hh₀, hg₀, _, hf₀_eq⟩ :=
      Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf₀_harm
    let F : ℂ → ℂ := jacobianFamilyMember h₀ g₀ 0 (-γ) z₀ 0
    have hz₀' : ‖z₀‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hz₀
    have hs_pos : 0 < Real.sqrt (1 - ‖z₀‖ ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [norm_nonneg z₀])
    let H : ℂ → ℂ := fun z ↦ (1 / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) * (h₀ z + conj z₀ * g₀ z)
    let G : ℂ → ℂ := fun z ↦
      (Complex.exp (I * (γ : ℂ)) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) * (g₀ z + z₀ * h₀ z)
    have hF_eq : F = fun z ↦ H z + conj (G z) := by
      ext z
      simp only [F, H, G, jacobianFamilyMember_apply, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, add_zero, map_mul, map_div₀, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      simp [mul_comm, Complex.conj_I]
    have hH_an : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) :=
      analyticOnNhd_const.mul (hh₀.add (analyticOnNhd_const.mul hg₀))
    have hG_an : AnalyticOnNhd ℂ G (ball (0 : ℂ) 1) :=
      analyticOnNhd_const.mul (hg₀.add (analyticOnNhd_const.mul hh₀))
    have hF_harm : HarmonicOnNhd F (ball (0 : ℂ) 1) := by
      rw [hF_eq]
      exact harmonicOnNhd_add_conj_of_analyticOnNhd hH_an hG_an
    have hF_jac : EqOn (complexJacobian F) (complexJacobian f₀) (ball (0 : ℂ) 1) := by
      intro z hz
      have hF_comp : F = fun w ↦ affineShear 0 (-γ) z₀ 0 (phaseRotate 0 (-γ) h₀ g₀ w) := by
        ext w
        exact jacobianFamilyMember_eq_affineShear_comp_phaseRotate h₀ g₀ 0 (-γ) z₀ 0 w
      rw [hF_comp, complexJacobian_affineShear_comp 0 (-γ) hz₀ 0,
        complexJacobian_phaseRotate (hh₀ z hz).differentiableAt (hg₀ z hz).differentiableAt]
      have hev : f₀ =ᶠ[𝓝 z] fun w ↦ h₀ w + conj (g₀ w) :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hf₀_eq
      rw [complexJacobian_apply, complexJacobian_apply,
        hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar]
    have hF_sp : IsSensePreservingOn F (ball (0 : ℂ) 1) := by
      rw [isSensePreservingOn_iff_complexJacobian_pos]
      intro z hz
      rw [hF_jac hz]
      exact (isSensePreservingOn_iff_complexJacobian_pos.mp hf₀_sp) z hz
    have hF_dil : EqOn (harmonicDilatation F) ω (ball (0 : ℂ) 1) := by
      intro z hz
      rw [hω_eq hz, hF_eq, harmonicDilatation_add_conj (hH_an z hz).differentiableAt
        (hG_an z hz).differentiableAt]
      have hdH : deriv H z =
          (1 / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) * (deriv h₀ z + conj z₀ * deriv g₀ z) := by
        have h1 : HasDerivAt (fun w ↦ h₀ w + conj z₀ * g₀ w)
            (deriv h₀ z + conj z₀ * deriv g₀ z) z :=
          (hh₀ z hz).differentiableAt.hasDerivAt.add
            ((hg₀ z hz).differentiableAt.hasDerivAt.const_mul (conj z₀))
        exact (h1.const_mul _).deriv
      have hdG : deriv G z =
          (Complex.exp (I * (γ : ℂ)) / (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ)) *
            (deriv g₀ z + z₀ * deriv h₀ z) := by
        have h1 : HasDerivAt (fun w ↦ g₀ w + z₀ * h₀ w)
            (deriv g₀ z + z₀ * deriv h₀ z) z :=
          (hg₀ z hz).differentiableAt.hasDerivAt.add
            ((hh₀ z hz).differentiableAt.hasDerivAt.const_mul z₀)
        exact (h1.const_mul _).deriv
      have hω₀_z : harmonicDilatation f₀ z = deriv g₀ z / deriv h₀ z :=
        harmonicDilatation_eq_div_of_eqOn_add_conj isOpen_ball hh₀ hg₀ hf₀_eq hz
      have hdh₀_ne : deriv h₀ z ≠ 0 := by
        have hev : f₀ =ᶠ[𝓝 z] fun w ↦ h₀ w + conj (g₀ w) :=
          Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hf₀_eq
        rw [← planarWirtingerDeriv_add_conj (hh₀ z hz).differentiableAt
          (hg₀ z hz).differentiableAt, ← hev.planarWirtingerDeriv]
        exact hf₀_sp.planarWirtingerDeriv_ne_zero hz
      have hω₀_lt_z : ‖harmonicDilatation f₀ z‖ < 1 :=
        hf₀_sp.norm_harmonicDilatation_lt_one hz
      have hden_ne : 1 + conj z₀ * harmonicDilatation f₀ z ≠ 0 :=
        one_add_conj_mul_ne_zero hz₀' hω₀_lt_z
      have hs_ne : (Real.sqrt (1 - ‖z₀‖ ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      dsimp only
      rw [hdH, hdG, discMobiusAut_apply, hω₀_z]
      rw [hω₀_z] at hden_ne
      field_simp [hs_ne, hdh₀_ne, hden_ne]
    exact ⟨F, hF_harm, hF_sp, hF_jac, hF_dil⟩

/-- **Counterexample to the literal backward implication of Theorem B (`Nikitin.tex:60-61`)**:
Taking $f_0(z) = z + \frac{1}{2}\overline{z^2}$ (a sense-preserving harmonic map on $\mathbb{D}$
with second-type Jacobian $J_0(z) = 1 - |z|^2$) and $f = 2 f_0$, the harmonic function $f$ has
analytic dilatation $\omega_f = \mathrm{id} \circ \omega_0$ yet Jacobian $J_f = 4 J_0 \neq J_0$. -/
theorem theoremB_literal_converse_counterexample :
    ∃ f₀ f : ℂ → ℂ, HasSecondTypeJacobian f₀ ∧
      HarmonicOnNhd f (ball (0 : ℂ) 1) ∧
      IsSensePreservingOn f (ball (0 : ℂ) 1) ∧
      (∃ (γ : ℝ) (z₀ : ℂ), z₀ ∈ ball (0 : ℂ) 1 ∧
        EqOn (harmonicDilatation f)
          (fun z ↦ discMobiusAut γ z₀ (harmonicDilatation f₀ z)) (ball (0 : ℂ) 1)) ∧
      ¬ EqOn (complexJacobian f) (complexJacobian f₀) (ball (0 : ℂ) 1) := by
  have hstd_sp : IsSensePreservingOn stdSecondTypeMap (ball (0 : ℂ) 1) :=
    (hasSecondTypeJacobian_iff.mp hasSecondTypeJacobian_stdSecondTypeMap).2.1
  refine ⟨stdSecondTypeMap, fun z ↦ (2 : ℂ) * stdSecondTypeMap z,
    hasSecondTypeJacobian_stdSecondTypeMap, ?_, ?_, ?_, ?_⟩
  · have hlin : (fun z ↦ (2 : ℂ) * stdSecondTypeMap z) =
        fun z ↦ planarRealLinear 2 0 (stdSecondTypeMap z) := by
      ext z; simp [planarRealLinear_apply]
    rw [hlin]
    exact harmonicOnNhd_planarRealLinear_comp 2 0 harmonicOnNhd_stdSecondTypeMap
  · have hlin : (fun z ↦ (2 : ℂ) * stdSecondTypeMap z) =
        fun z ↦ planarRealLinear 2 0 (stdSecondTypeMap z) := by
      ext z; simp [planarRealLinear_apply]
    rw [hlin]
    exact isSensePreservingOn_planarRealLinear_comp (by norm_num) hstd_sp
  · refine ⟨0, 0, by simp, fun z _ ↦ ?_⟩
    dsimp only
    rw [discMobiusAut_zero, harmonicDilatation_stdSecondTypeMap]
    have heq : (fun w ↦ (2 : ℂ) * stdSecondTypeMap w) =
        fun w ↦ (2 * w) + conj (w ^ 2) := by
      ext w
      rw [stdSecondTypeMap_eq, mul_add]
      congr 1
      simp only [map_mul, map_inv₀, map_ofNat]
      ring
    rw [heq]
    have hh : DifferentiableAt ℂ (fun w : ℂ ↦ (2 : ℂ) * w) z :=
      differentiableAt_id.const_mul 2
    have hg : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ 2) z := differentiableAt_id.pow 2
    rw [harmonicDilatation_add_conj hh hg]
    have hdh : deriv (fun w : ℂ ↦ (2 : ℂ) * w) z = 2 := by
      simp
    have hdg : deriv (fun w : ℂ ↦ w ^ 2) z = 2 * z := by
      simp
    rw [hdh, hdg]
    ring
  · intro heq
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
    have hlin : (fun z ↦ (2 : ℂ) * stdSecondTypeMap z) =
        fun z ↦ planarRealLinear 2 0 (stdSecondTypeMap z) := by
      ext z; simp [planarRealLinear_apply]
    have hjac := heq h0
    rw [hlin, complexJacobian_planarRealLinear_comp, complexJacobian_stdSecondTypeMap] at hjac
    norm_num at hjac

/-! ### Theorem C (`Теорема В`, `Nikitin.tex:68-71`) and entire-plane remark -/

/-- **Theorem C, part 1 (`Nikitin.tex:69`)**:
A function on $\mathbb{D}$ is sense-preserving harmonic with Jacobian of the first type if and
only if it has the form $f(z) = h(z) + a \overline{h(z)} + b$ where $h$ is locally univalent
holomorphic on $\mathbb{D}$, $|a| < 1$, and $b \in \mathbb{C}$. -/
theorem theoremC_part1 {f : ℂ → ℂ} :
    HasFirstTypeJacobian f ↔
      ∃ (h : ℂ → ℂ) (a b : ℂ), AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧
        IsLocallyUnivalentOn h (ball (0 : ℂ) 1) ∧ ‖a‖ < 1 ∧
        EqOn f (fun z ↦ h z + a * conj (h z) + b) (ball (0 : ℂ) 1) := by
  rw [hasFirstTypeJacobian_iff]
  constructor
  · rintro ⟨hf_harm, hf_sp, hlog_harm⟩
    obtain ⟨c, hc⟩ :=
      (harmonicOnNhd_log_complexJacobian_iff_const_dilatation hf_harm hf_sp).mp hlog_harm
    obtain ⟨h, g, hh, hg, _, hdecomp⟩ :=
      Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf_harm
    have hc_lt : ‖c‖ < 1 := by
      have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
      rw [← hc 0 h0]
      exact hf_sp.norm_harmonicDilatation_lt_one h0
    have hdh_ne : ∀ z ∈ ball (0 : ℂ) 1, deriv h z ≠ 0 := by
      intro z hz
      have hev : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hdecomp
      rw [← planarWirtingerDeriv_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt,
        ← hev.planarWirtingerDeriv]
      exact hf_sp.planarWirtingerDeriv_ne_zero hz
    have hdg_eq : EqOn (deriv g) (deriv (fun z ↦ c * h z)) (ball (0 : ℂ) 1) := by
      intro z hz
      have hωz := harmonicDilatation_eq_div_of_eqOn_add_conj isOpen_ball hh hg hdecomp hz
      rw [hc z hz] at hωz
      have h1 : deriv g z = c * deriv h z := ((eq_div_iff (hdh_ne z hz)).mp hωz).symm
      rw [h1, deriv_const_mul c (hh z hz).differentiableAt]
    obtain ⟨C, hC⟩ := eq_add_const_of_deriv_eqOn_ball hg (analyticOnNhd_const.mul hh) hdg_eq
    have hh_lu : IsLocallyUnivalentOn h (ball (0 : ℂ) 1) := by
      have hh_harm : HarmonicOnNhd h (ball (0 : ℂ) 1) := by
        have : h = fun z ↦ h z + conj (0 : ℂ) := by ext z; simp
        rw [this]
        exact harmonicOnNhd_add_conj_of_analyticOnNhd hh analyticOnNhd_const
      rw [isLocallyUnivalentOn_iff_forall_complexJacobian_ne_zero hh_harm]
      intro z hz
      rw [complexJacobian_of_differentiableAt (hh z hz).differentiableAt]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hdh_ne z hz))
    refine ⟨h, conj c, conj C, hh, hh_lu, by rwa [RCLike.norm_conj], fun z hz ↦ ?_⟩
    rw [hdecomp z hz, hC z hz, map_add, map_mul]
    ring
  · rintro ⟨h, a, b, hh, hh_lu, ha_lt, hfeq⟩
    have hh_harm : HarmonicOnNhd h (ball (0 : ℂ) 1) := by
      have : h = fun z ↦ h z + conj (0 : ℂ) := by ext z; simp
      rw [this]
      exact harmonicOnNhd_add_conj_of_analyticOnNhd hh analyticOnNhd_const
    have hdh_ne : ∀ z ∈ ball (0 : ℂ) 1, deriv h z ≠ 0 := by
      intro z hz
      have hJne := (isLocallyUnivalentOn_iff_forall_complexJacobian_ne_zero hh_harm).mp hh_lu z hz
      rw [complexJacobian_of_differentiableAt (hh z hz).differentiableAt] at hJne
      exact norm_ne_zero_iff.mp (fun h0 ↦ hJne (by simp [h0]))
    let hb : ℂ → ℂ := fun z ↦ h z + b
    let g : ℂ → ℂ := fun z ↦ conj a * h z
    have hhb : AnalyticOnNhd ℂ hb (ball (0 : ℂ) 1) := hh.add analyticOnNhd_const
    have hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) := analyticOnNhd_const.mul hh
    have hform : EqOn f (fun z ↦ hb z + conj (g z)) (ball (0 : ℂ) 1) := by
      intro z hz
      rw [hfeq hz]
      simp only [hb, g, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    have hf_harm : HarmonicOnNhd f (ball (0 : ℂ) 1) := by
      intro z hz
      have hev : (fun w ↦ hb w + conj (g w)) =ᶠ[𝓝 z] f :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) (fun w hw ↦ (hform hw).symm)
      have h1 : HarmonicOnNhd (fun w ↦ hb w + conj (g w)) (ball (0 : ℂ) 1) :=
        harmonicOnNhd_add_conj_of_analyticOnNhd hhb hg
      exact harmonicAt_congr (h1 z hz) hev
    have hf_sp : IsSensePreservingOn f (ball (0 : ℂ) 1) := by
      rw [isSensePreservingOn_iff_complexJacobian_pos]
      intro z hz
      have hev : f =ᶠ[𝓝 z] fun w ↦ hb w + conj (g w) :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hform
      rw [complexJacobian_apply, hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar,
        ← complexJacobian_apply,
        complexJacobian_add_conj (hhb z hz).differentiableAt (hg z hz).differentiableAt]
      have hdh1 : deriv hb z = deriv h z := deriv_add_const b
      have hdg1 : deriv g z = conj a * deriv h z :=
        deriv_const_mul (conj a) (hh z hz).differentiableAt
      rw [hdh1, hdg1, norm_mul, RCLike.norm_conj, mul_pow]
      have hpos_h : 0 < ‖deriv h z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hdh_ne z hz))
      have hpos_a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
      nlinarith
    have hlog_harm : HarmonicOnNhd (fun z ↦ Real.log (complexJacobian f z)) (ball (0 : ℂ) 1) := by
      rw [harmonicOnNhd_log_complexJacobian_iff_const_dilatation hf_harm hf_sp]
      refine ⟨conj a, fun z hz ↦ ?_⟩
      rw [harmonicDilatation_eq_div_of_eqOn_add_conj isOpen_ball hhb hg hform hz]
      have hdh1 : deriv hb z = deriv h z := deriv_add_const b
      have hdg1 : deriv g z = conj a * deriv h z :=
        deriv_const_mul (conj a) (hh z hz).differentiableAt
      rw [hdh1, hdg1]
      exact mul_div_cancel_right₀ (conj a) (hdh_ne z hz)
    exact ⟨hf_harm, hf_sp, hlog_harm⟩

/-- **Counterexample to the literal statement of Theorem C, part 2 (`Nikitin.tex:71`)**:
For $f(z) = z$ (which has first-type Jacobian $J \equiv 1$, analytic part $h(z) = z$, and
$a = f_{\bar z}(0)/f_z(0) = 0$), the sense-preserving harmonic map
$\hat f(z) = \frac{2}{\sqrt{3}} z + \frac{1}{\sqrt{3}} \bar z$ has the exact same Jacobian
$J_{\hat f} \equiv 1$, yet cannot be written as
$e^{i\alpha} z + e^{i\beta} \cdot 0 \cdot \bar z + b$. -/
theorem theoremC_part2_counterexample :
    HasFirstTypeJacobian id ∧
      ∃ fHat : ℂ → ℂ, HarmonicOnNhd fHat (ball (0 : ℂ) 1) ∧
        IsSensePreservingOn fHat (ball (0 : ℂ) 1) ∧
        EqOn (complexJacobian fHat) (complexJacobian id) (ball (0 : ℂ) 1) ∧
        ∀ (α β : ℝ) (b : ℂ),
          ¬ EqOn fHat
              (fun z ↦ Complex.exp (I * (α : ℂ)) * id z +
                Complex.exp (I * (β : ℂ)) *
                  (planarWirtingerDerivBar id 0 / planarWirtingerDeriv id 0) * conj (id z) + b)
              (ball (0 : ℂ) 1) := by
  have hid_ft : HasFirstTypeJacobian id := by
    rw [theoremC_part1]
    exact ⟨id, 0, 0, analyticOnNhd_id, isLocallyUnivalentOn_id _, by simp, fun z _ ↦ by simp⟩
  have hid_harm : HarmonicOnNhd id (ball (0 : ℂ) 1) := (hasFirstTypeJacobian_iff.mp hid_ft).1
  refine ⟨hid_ft, fun z ↦ planarRealLinear ((2 / Real.sqrt 3 : ℝ) : ℂ)
      ((1 / Real.sqrt 3 : ℝ) : ℂ) z, ?_, ?_, ?_, ?_⟩
  · exact harmonicOnNhd_planarRealLinear_comp _ _ hid_harm
  · rw [isSensePreservingOn_iff_complexJacobian_pos]
    intro z _
    rw [complexJacobian_planarRealLinear]
    have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    rw [Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  · intro z _
    rw [complexJacobian_planarRealLinear]
    have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    rw [Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hid_jac : complexJacobian id z = 1 := by
      have : (id : ℂ → ℂ) = fun w ↦ w := rfl
      rw [this, complexJacobian_id]
    rw [hid_jac]
    norm_num
  · intro α β b heq
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
    have h0_eq : planarRealLinear ((2 / Real.sqrt 3 : ℝ) : ℂ)
        ((1 / Real.sqrt 3 : ℝ) : ℂ) 0 =
        Complex.exp (I * (α : ℂ)) * 0 +
          Complex.exp (I * (β : ℂ)) *
            (planarWirtingerDerivBar id 0 / planarWirtingerDeriv id 0) * conj (0 : ℂ) + b :=
      heq h0
    have hb : b = 0 := by
      simp only [map_zero, mul_zero, add_zero, zero_add] at h0_eq
      exact h0_eq.symm
    have hhalf_mem : ((2⁻¹ : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real]
      norm_num
    have hhalf := heq hhalf_mem
    simp only [hb, add_zero, planarWirtingerDerivBar_id', zero_div, mul_zero, zero_mul,
      id_eq, planarRealLinear_apply, Complex.conj_ofReal] at hhalf
    have hnorm := congrArg norm hhalf
    have hne : ‖Complex.exp (I * (α : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I α
    rw [norm_mul, hne, one_mul] at hnorm
    have hsum : ((2 / Real.sqrt 3 : ℝ) : ℂ) * ((2⁻¹ : ℝ) : ℂ) +
        ((1 / Real.sqrt 3 : ℝ) : ℂ) * ((2⁻¹ : ℝ) : ℂ) =
        (((3 / (2 * Real.sqrt 3) : ℝ)) : ℂ) := by
      push_cast; ring
    rw [hsum, Complex.norm_real, Complex.norm_real] at hnorm
    have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by norm_num)] at hnorm
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hnorm
    field_simp [h3pos.ne'] at hsq
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hsq
    norm_num at hsq

/-- **Theorem C, part 2 (sharp form, repairing `Nikitin.tex:71`)**:
Given a sense-preserving harmonic function $f(z) = h(z) + a \overline{h(z)} + b$ on $\mathbb{D}$
with first-type Jacobian $J = (1 - |a|^2)|h'|^2$, a sense-preserving harmonic function $\hat f$
on $\mathbb{D}$ has the same Jacobian $J$ if and only if there exist $\alpha \in \mathbb{R}$,
$c \in \mathbb{D}$, and $b' \in \mathbb{C}$ such that
$$\hat f(z) = \sqrt{\frac{1 - |a|^2}{1 - |c|^2}}
  \left(e^{i\alpha} h(z) + c \overline{h(z)}\right) + b'.$$ -/
theorem theoremC_part2_sharp {f h : ℂ → ℂ} {a b : ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1))
    (hh_lu : IsLocallyUnivalentOn h (ball (0 : ℂ) 1))
    (ha : ‖a‖ < 1)
    (hf_eq : EqOn f (fun z ↦ h z + a * conj (h z) + b) (ball (0 : ℂ) 1))
    {fHat : ℂ → ℂ} :
    (HarmonicOnNhd fHat (ball (0 : ℂ) 1) ∧ IsSensePreservingOn fHat (ball (0 : ℂ) 1) ∧
      EqOn (complexJacobian fHat) (complexJacobian f) (ball (0 : ℂ) 1)) ↔
      ∃ (α : ℝ) (c b' : ℂ), ‖c‖ < 1 ∧
        EqOn fHat (fun z ↦
          ((Real.sqrt ((1 - ‖a‖ ^ 2) / (1 - ‖c‖ ^ 2)) : ℝ) : ℂ) *
            (Complex.exp (I * (α : ℂ)) * h z + c * conj (h z)) + b') (ball (0 : ℂ) 1) := by
  have hh_harm : HarmonicOnNhd h (ball (0 : ℂ) 1) := by
    have : h = fun z ↦ h z + conj (0 : ℂ) := by ext z; simp
    rw [this]
    exact harmonicOnNhd_add_conj_of_analyticOnNhd hh analyticOnNhd_const
  have hdh_ne : ∀ z ∈ ball (0 : ℂ) 1, deriv h z ≠ 0 := by
    intro z hz
    have hJne := (isLocallyUnivalentOn_iff_forall_complexJacobian_ne_zero hh_harm).mp hh_lu z hz
    rw [complexJacobian_of_differentiableAt (hh z hz).differentiableAt] at hJne
    exact norm_ne_zero_iff.mp (fun h0 ↦ hJne (by simp [h0]))
  have hJf : ∀ z ∈ ball (0 : ℂ) 1, complexJacobian f z = (1 - ‖a‖ ^ 2) * ‖deriv h z‖ ^ 2 := by
    intro z hz
    have hev : f =ᶠ[𝓝 z] fun w ↦ (h w + b) + conj (conj a * h w) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      rw [hf_eq hw]
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    rw [complexJacobian_apply, hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar,
      ← complexJacobian_apply,
      complexJacobian_add_conj ((hh z hz).differentiableAt.add_const b)
        ((hh z hz).differentiableAt.const_mul (conj a)),
      deriv_add_const b, deriv_const_mul (conj a) (hh z hz).differentiableAt,
      norm_mul, RCLike.norm_conj, mul_pow]
    ring
  have hf_ft : HasFirstTypeJacobian f :=
    theoremC_part1.mpr ⟨h, a, b, hh, hh_lu, ha, hf_eq⟩
  obtain ⟨_, hf_sp, hf_log⟩ := hasFirstTypeJacobian_iff.mp hf_ft
  constructor
  · rintro ⟨hHat_harm, hHat_sp, hHat_jac⟩
    have hHat_ft : HasFirstTypeJacobian fHat := by
      rw [hasFirstTypeJacobian_iff]
      refine ⟨hHat_harm, hHat_sp, ?_⟩
      intro z hz
      have hev : (fun w ↦ Real.log (complexJacobian f w)) =ᶠ[𝓝 z]
          (fun w ↦ Real.log (complexJacobian fHat w)) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        rw [hHat_jac hw]
      exact harmonicAt_congr (hf_log z hz) hev
    obtain ⟨h₁, c₁, b₁, hh₁, hh₁_lu, hc₁_lt, hfHat_eq⟩ := theoremC_part1.mp hHat_ft
    have hpos_a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    have hpos_c₁ : 0 < 1 - ‖c₁‖ ^ 2 := by nlinarith [norm_nonneg c₁]
    let scale : ℝ := Real.sqrt ((1 - ‖a‖ ^ 2) / (1 - ‖c₁‖ ^ 2))
    have hscale_pos : 0 < scale := Real.sqrt_pos.mpr (div_pos hpos_a hpos_c₁)
    have hdh₁_norm : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv h₁ z‖ = ‖(scale : ℂ) * deriv h z‖ := by
      intro z hz
      have hev : fHat =ᶠ[𝓝 z] fun w ↦ (h₁ w + b₁) + conj (conj c₁ * h₁ w) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        rw [hfHat_eq hw]
        simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        ring
      have hJHat : complexJacobian fHat z = (1 - ‖c₁‖ ^ 2) * ‖deriv h₁ z‖ ^ 2 := by
        rw [complexJacobian_apply, hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar,
          ← complexJacobian_apply,
          complexJacobian_add_conj ((hh₁ z hz).differentiableAt.add_const b₁)
            ((hh₁ z hz).differentiableAt.const_mul (conj c₁)),
          deriv_add_const b₁, deriv_const_mul (conj c₁) (hh₁ z hz).differentiableAt,
          norm_mul, RCLike.norm_conj, mul_pow]
        ring
      have hjeq := hHat_jac hz
      rw [hJHat, hJf z hz] at hjeq
      have hsq : ‖deriv h₁ z‖ ^ 2 = (scale * ‖deriv h z‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hpos_a.le hpos_c₁.le)]
        field_simp [hpos_c₁.ne']
        linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hscale_pos.le]
      have hprod_nn : 0 ≤ scale * ‖deriv h z‖ := mul_nonneg hscale_pos.le (norm_nonneg _)
      nlinarith [norm_nonneg (deriv h₁ z)]
    have hconn : IsConnected (ball (0 : ℂ) 1) :=
      ⟨⟨0, by simp⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩
    have hpsi_an : AnalyticOnNhd ℂ (fun z ↦ (scale : ℂ) * deriv h z) (ball (0 : ℂ) 1) :=
      fun z hz ↦ analyticAt_const.mul (hh z hz).deriv
    obtain ⟨α, hα⟩ := exists_exp_mul_of_norm_eq_of_analyticOnNhd isOpen_ball hconn
      (fun z hz ↦ (hh₁ z hz).deriv) hpsi_an
      (fun z hz ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr hscale_pos.ne') (hdh_ne z hz))
      hdh₁_norm
    have hderiv_eq : EqOn (deriv h₁)
        (deriv (fun z ↦ (scale : ℂ) * Complex.exp (I * (α : ℂ)) * h z)) (ball (0 : ℂ) 1) := by
      intro z hz
      rw [hα z hz, deriv_const_mul _ (hh z hz).differentiableAt]
      ring
    obtain ⟨C, hC⟩ := eq_add_const_of_deriv_eqOn_ball hh₁
      (analyticOnNhd_const.mul hh) hderiv_eq
    let c : ℂ := c₁ * Complex.exp (-(I * (α : ℂ)))
    have hne_neg : ‖Complex.exp (-(I * (α : ℂ)))‖ = 1 := by
      have : -(I * (α : ℂ)) = ((-α : ℝ) : ℂ) * I := by push_cast; ring
      rw [this]; exact Complex.norm_exp_ofReal_mul_I (-α)
    have hc_norm : ‖c‖ = ‖c₁‖ := by
      simp [c, hne_neg]
    have hc_lt : ‖c‖ < 1 := by rwa [hc_norm]
    refine ⟨α, c, C + c₁ * conj C + b₁, hc_lt, fun z hz ↦ ?_⟩
    rw [hfHat_eq hz]
    dsimp only
    rw [hC z hz, hc_norm]
    have hconj_exp : conj (Complex.exp (I * (α : ℂ))) = Complex.exp (-(I * (α : ℂ))) := by
      rw [← Complex.exp_conj]; simp [mul_comm]
    simp only [map_add, map_mul, Complex.conj_ofReal, hconj_exp, c, scale]
    ring
  · rintro ⟨α, c, b', hc_lt, hfHat_eq⟩
    have hpos_a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    have hpos_c : 0 < 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
    let scale : ℝ := Real.sqrt ((1 - ‖a‖ ^ 2) / (1 - ‖c‖ ^ 2))
    have hscale_pos : 0 < scale := Real.sqrt_pos.mpr (div_pos hpos_a hpos_c)
    let H : ℂ → ℂ := fun z ↦ (scale : ℂ) * Complex.exp (I * (α : ℂ)) * h z + b'
    let G : ℂ → ℂ := fun z ↦ (scale : ℂ) * conj c * h z
    have hH_an : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) :=
      (analyticOnNhd_const.mul hh).add analyticOnNhd_const
    have hG_an : AnalyticOnNhd ℂ G (ball (0 : ℂ) 1) := analyticOnNhd_const.mul hh
    have hdecomp : EqOn fHat (fun z ↦ H z + conj (G z)) (ball (0 : ℂ) 1) := by
      intro z hz
      rw [hfHat_eq hz]
      simp only [H, G, scale, map_mul, Complex.conj_ofReal,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    have hHat_harm : HarmonicOnNhd fHat (ball (0 : ℂ) 1) := by
      intro z hz
      have hev : (fun w ↦ H w + conj (G w)) =ᶠ[𝓝 z] fHat :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) (fun w hw ↦ (hdecomp hw).symm)
      exact harmonicAt_congr
        (harmonicOnNhd_add_conj_of_analyticOnNhd hH_an hG_an z hz) hev
    have hHat_jac : EqOn (complexJacobian fHat) (complexJacobian f) (ball (0 : ℂ) 1) := by
      intro z hz
      have hev : fHat =ᶠ[𝓝 z] fun w ↦ H w + conj (G w) :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hdecomp
      rw [complexJacobian_apply, hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar,
        ← complexJacobian_apply,
        complexJacobian_add_conj (hH_an z hz).differentiableAt (hG_an z hz).differentiableAt,
        hJf z hz]
      have hdH : deriv H z = (scale : ℂ) * Complex.exp (I * (α : ℂ)) * deriv h z := by
        simp only [H]
        rw [deriv_add_const b', deriv_const_mul _ (hh z hz).differentiableAt]
      have hdG : deriv G z = (scale : ℂ) * conj c * deriv h z := by
        simp only [G]
        rw [deriv_const_mul _ (hh z hz).differentiableAt]
      have hne : ‖Complex.exp (I * (α : ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I α
      rw [hdH, hdG, norm_mul, norm_mul, norm_mul, norm_mul, hne, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hscale_pos.le, RCLike.norm_conj,
        mul_pow, mul_pow, mul_pow]
      have hsq : scale ^ 2 = (1 - ‖a‖ ^ 2) / (1 - ‖c‖ ^ 2) :=
        Real.sq_sqrt (div_nonneg hpos_a.le hpos_c.le)
      calc scale ^ 2 * ‖deriv h z‖ ^ 2 - scale ^ 2 * ‖c‖ ^ 2 * ‖deriv h z‖ ^ 2
          = scale ^ 2 * (1 - ‖c‖ ^ 2) * ‖deriv h z‖ ^ 2 := by ring
        _ = ((1 - ‖a‖ ^ 2) / (1 - ‖c‖ ^ 2)) * (1 - ‖c‖ ^ 2) * ‖deriv h z‖ ^ 2 := by rw [hsq]
        _ = (1 - ‖a‖ ^ 2) * ‖deriv h z‖ ^ 2 := by rw [div_mul_cancel₀ _ hpos_c.ne']
    have hHat_sp : IsSensePreservingOn fHat (ball (0 : ℂ) 1) := by
      rw [isSensePreservingOn_iff_complexJacobian_pos]
      intro z hz
      rw [hHat_jac hz]
      exact (isSensePreservingOn_iff_complexJacobian_pos.mp hf_sp) z hz
    exact ⟨hHat_harm, hHat_sp, hHat_jac⟩

/-- **Entire-plane remark (`Nikitin.tex:74`)**:
Every sense-preserving harmonic function defined on the whole complex plane $\mathbb{C}$ has
Jacobian of the first type (its analytic dilatation is constant and $\ln J$ is harmonic on
$\mathbb{D}$). -/
theorem entire_sensePreserving_harmonic_hasFirstTypeJacobian {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f Set.univ)
    (hsp : IsSensePreservingOn f Set.univ) :
    HasFirstTypeJacobian f := by
  rw [hasFirstTypeJacobian_iff]
  obtain ⟨c, _, hc⟩ := entire_sensePreserving_harmonic_const_dilatation hf hsp
  have hf_ball : HarmonicOnNhd f (ball (0 : ℂ) 1) := hf.mono (subset_univ _)
  have hsp_ball : IsSensePreservingOn f (ball (0 : ℂ) 1) :=
    fun z _ ↦ hsp z (mem_univ z)
  refine ⟨hf_ball, hsp_ball, ?_⟩
  exact (harmonicOnNhd_log_complexJacobian_iff_const_dilatation hf_ball hsp_ball).mpr
    ⟨c, fun z _ ↦ hc z⟩

end Papers.arxiv_2509_08922
