module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Li, Wenjun Ying, Yulin Zhang, "A
   structure-preserving parametric finite element method with optimal energy stability condition
   for anisotropic surface diffusion", arXiv:2501.16660 (v1), https://arxiv.org/abs/2501.16660,
   DOI: https://doi.org/10.1007/s10915-025-02996-w. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16660.WeakFormulation

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Wulff Envelope Equilibria and Generalized Winterbottom Construction (`arXiv:2501.16660v1`)

This module formalizes the Cahn–Hoffman Wulff envelope (`wulffEnvelope`), orientation stability and
strong-anisotropy thresholds (`IsStableWulffOrientation`,
`exists_mFoldAnisotropy_add_iteratedDeriv_two_neg_iff`), closed Wulff stationary weak solutions of
anisotropic surface diffusion (`wulffClosedCurve`,
`freeEnergy_wulffClosedCurve_eq_two_mul_enclosedArea`, `isWeakSolution_wulffClosedCurve`,
`threeFoldAnisotropy_one_ninth_weakSolution_witness`), the generalized Winterbottom substrate
truncation and multiple-branch witness (`IsWinterbottomAdmissibleOrientation`,
`fourFold_winterbottom_multi_branch_witness`), and the Wulff-envelope coordinate sign check
(`printedWulffEnvelope`, `printedWulffEnvelope_threeFold_one_ninth_discrepancy`)
(`arXiv:2501.16660v1`, Section 6) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_16660.wulffEnvelope`, `Papers.arxiv_2501_16660.hasDerivAt_wulffEnvelope`,
  `Papers.arxiv_2501_16660.inner_wulffEnvelope_unitNormal`,
  `Papers.arxiv_2501_16660.inner_deriv_wulffEnvelope_unitNormal`: Cahn–Hoffman Wulff envelope and
  support-line tangency identities.
* `Papers.arxiv_2501_16660.IsStableWulffOrientation`,
  `Papers.arxiv_2501_16660.exists_mFoldAnisotropy_add_iteratedDeriv_two_neg_iff`: Wulff
  orientation stability and sharp strong-anisotropy threshold `|β| > 1 / (m² - 1)`.
* `Papers.arxiv_2501_16660.wulffClosedCurve`,
  `Papers.arxiv_2501_16660.freeEnergy_wulffClosedCurve_eq_two_mul_enclosedArea`,
  `Papers.arxiv_2501_16660.isWeakSolution_wulffClosedCurve`,
  `Papers.arxiv_2501_16660.threeFoldAnisotropy_one_ninth_weakSolution_witness`: stationary Wulff
  weak solutions and asymmetric 3-fold intended-domain witness.
* `Papers.arxiv_2501_16660.IsWinterbottomAdmissibleOrientation`,
  `Papers.arxiv_2501_16660.fourFold_winterbottom_multi_branch_witness`: generalized Winterbottom
  substrate truncation and strongly anisotropic 4-fold multiple-branch witness.
* `Papers.arxiv_2501_16660.printedWulffEnvelope`,
  `Papers.arxiv_2501_16660.inner_printedWulffEnvelope_unitNormal`,
  `Papers.arxiv_2501_16660.printedWulffEnvelope_threeFold_one_ninth_discrepancy`: verification
  recording the sign convention in printed Eq. (6.5) (see `README.md#formalization-notes`).

## Source correspondence (`arXiv:2501.16660v1`, `SymPFEM.tex`)

* `\label{sec:numer}` (Section 6.2–6.3, Figs. 8–10): `Papers.arxiv_2501_16660.wulffEnvelope`,
  `Papers.arxiv_2501_16660.IsStableWulffOrientation`,
  `Papers.arxiv_2501_16660.exists_mFoldAnisotropy_add_iteratedDeriv_two_neg_iff`,
  `Papers.arxiv_2501_16660.wulffClosedCurve`,
  `Papers.arxiv_2501_16660.isWeakSolution_wulffClosedCurve`,
  `Papers.arxiv_2501_16660.threeFoldAnisotropy_one_ninth_weakSolution_witness`,
  `Papers.arxiv_2501_16660.IsWinterbottomAdmissibleOrientation`,
  `Papers.arxiv_2501_16660.fourFold_winterbottom_multi_branch_witness`.
-/

public section

namespace Papers.arxiv_2501_16660

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff InnerProductSpace Topology

/-! ### 1. Local Measure and Regularity Helpers -/

private noncomputable abbrev unitIooMeasure : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)

private lemma intervalIntegral_zero_one_eq_integral_unitIoo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ ρ in (0 : ℝ)..1, f ρ) = ∫ ρ, f ρ ∂unitIooMeasure := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma intervalIntegral_congr_ae_unitIoo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : ℝ → E} (h : f =ᵐ[unitIooMeasure] g) :
    (∫ ρ in (0 : ℝ)..1, f ρ) = ∫ ρ in (0 : ℝ)..1, g ρ := by
  rw [intervalIntegral_zero_one_eq_integral_unitIoo, intervalIntegral_zero_one_eq_integral_unitIoo]
  exact MeasureTheory.integral_congr_ae h

private lemma integral_zero_of_ae {f : ℝ → ℝ} (h : ∀ᵐ ρ ∂unitIooMeasure, f ρ = 0) :
    (∫ ρ in (0 : ℝ)..1, f ρ) = 0 :=
  (intervalIntegral_congr_ae_unitIoo h).trans intervalIntegral.integral_zero

private lemma contDiff_one_deriv_of_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (_root_.deriv f) :=
  (contDiff_succ_iff_deriv.mp hf).2.2

private lemma contDiff_unitTangent : ContDiff ℝ 1 unitTangent := by
  have heq : unitTangent = fun θ : ℝ ↦
      Real.cos θ • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) +
        Real.sin θ • (!₂[0, (1 : ℝ)] : EuclideanSpace ℝ (Fin 2)) := by
    funext θ; ext i; fin_cases i <;> simp
  rw [heq]; fun_prop

private lemma contDiff_unitNormal : ContDiff ℝ 1 unitNormal := by
  have heq : unitNormal = fun θ : ℝ ↦
      (-Real.sin θ) • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) +
        Real.cos θ • (!₂[0, (1 : ℝ)] : EuclideanSpace ℝ (Fin 2)) := by
    funext θ; ext i; fin_cases i <;> simp
  rw [heq]; fun_prop

private noncomputable def surfaceEnergyFlux (γ : ℝ → ℝ) (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  γ θ • unitTangent θ + _root_.deriv γ θ • unitNormal θ

private lemma contDiff_surfaceEnergyFlux {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ) :
    ContDiff ℝ 1 (surfaceEnergyFlux γ) :=
  ((hγ.of_le one_le_two).smul contDiff_unitTangent).add
    ((contDiff_one_deriv_of_two hγ).smul contDiff_unitNormal)

private lemma periodic_surfaceEnergyFlux {γ : ℝ → ℝ} (hper : Function.Periodic γ (2 * Real.pi)) :
    Function.Periodic (surfaceEnergyFlux γ) (2 * Real.pi) := fun θ ↦ by
  simp only [surfaceEnergyFlux, hper θ, hper.deriv θ, periodic_unitTangent θ, periodic_unitNormal θ]

/-! ### 2. Cahn–Hoffman Wulff Envelope and Orientation Stability -/

/-- The Cahn–Hoffman Wulff envelope `W_γ(θ) = γ(θ) • unitNormal θ - deriv γ θ • unitTangent θ`. -/
noncomputable def wulffEnvelope (γ : ℝ → ℝ) (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  γ θ • unitNormal θ - _root_.deriv γ θ • unitTangent θ

/-- Definitional expansion of `wulffEnvelope`. -/
theorem wulffEnvelope_def (γ : ℝ → ℝ) (θ : ℝ) :
    wulffEnvelope γ θ = γ θ • unitNormal θ - _root_.deriv γ θ • unitTangent θ := by rfl

@[simp, grind =] theorem wulffEnvelope_apply_zero (γ : ℝ → ℝ) (θ : ℝ) :
    wulffEnvelope γ θ 0 = -γ θ * Real.sin θ - _root_.deriv γ θ * Real.cos θ := by
  rw [wulffEnvelope_def]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, unitNormal_apply_zero,
    unitTangent_apply_zero]
  ring

@[simp, grind =] theorem wulffEnvelope_apply_one (γ : ℝ → ℝ) (θ : ℝ) :
    wulffEnvelope γ θ 1 = γ θ * Real.cos θ - _root_.deriv γ θ * Real.sin θ := by
  rw [wulffEnvelope_def]; simp

/-- When `γ` is `2π`-periodic, `wulffEnvelope γ` is `2π`-periodic. -/
theorem periodic_wulffEnvelope {γ : ℝ → ℝ} (hper : Function.Periodic γ (2 * Real.pi)) :
    Function.Periodic (wulffEnvelope γ) (2 * Real.pi) := fun θ ↦ by
  rw [wulffEnvelope_def, wulffEnvelope_def, hper θ, hper.deriv θ, periodic_unitNormal θ,
    periodic_unitTangent θ]

/-- Support-line identity `⟪wulffEnvelope γ θ, unitNormal θ⟫ = γ θ`. -/
@[simp, grind =] theorem inner_wulffEnvelope_unitNormal (γ : ℝ → ℝ) (θ : ℝ) :
    ⟪wulffEnvelope γ θ, unitNormal θ⟫_ℝ = γ θ := by
  rw [wulffEnvelope_def, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    inner_unitNormal_self, inner_unitTangent_unitNormal]; ring

private lemma hasDerivAt_deriv_of_two {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ) (θ : ℝ) :
    HasDerivAt γ (_root_.deriv γ θ) θ ∧ HasDerivAt (_root_.deriv γ) (iteratedDeriv 2 γ θ) θ := by
  refine ⟨((hγ.differentiable (by norm_num)) θ).hasDerivAt, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h1 : Differentiable ℝ (_root_.deriv γ) := by
    simpa only [iteratedDeriv_one] using hγ.differentiable_iteratedDeriv 1 (by norm_num)
  exact (h1 θ).hasDerivAt

/-- Tangential derivative `∂_θ W_γ(θ) = -(γ(θ) + γ''(θ)) • unitTangent θ` for `ContDiff ℝ 2 γ`. -/
theorem hasDerivAt_wulffEnvelope {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ) (θ : ℝ) :
    HasDerivAt (wulffEnvelope γ) (-(γ θ + iteratedDeriv 2 γ θ) • unitTangent θ) θ := by
  obtain ⟨hdγ, hdγ'⟩ := hasDerivAt_deriv_of_two hγ θ
  refine ((hdγ.smul (hasDerivAt_unitNormal θ)).sub
    (hdγ'.smul (hasDerivAt_unitTangent θ))).congr_deriv ?_
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.neg_apply, smul_eq_mul, unitTangent_apply_zero, unitTangent_apply_one,
      unitNormal_apply_zero, unitNormal_apply_one] <;> ring

/-- Envelope tangency identity `⟪∂_θ W_γ(θ), unitNormal θ⟫ = 0` for `ContDiff ℝ 2 γ`. -/
theorem inner_deriv_wulffEnvelope_unitNormal {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ) (θ : ℝ) :
    ⟪_root_.deriv (wulffEnvelope γ) θ, unitNormal θ⟫_ℝ = 0 := by
  rw [(hasDerivAt_wulffEnvelope hγ θ).deriv, real_inner_smul_left, inner_unitTangent_unitNormal,
    mul_zero]

/-- Orientation stability condition `0 ≤ γ(θ) + γ''(θ)` on the Wulff envelope. -/
def IsStableWulffOrientation (γ : ℝ → ℝ) (θ : ℝ) : Prop := 0 ≤ γ θ + iteratedDeriv 2 γ θ

@[simp, grind =] theorem isStableWulffOrientation_iff (γ : ℝ → ℝ) (θ : ℝ) :
    IsStableWulffOrientation γ θ ↔ 0 ≤ γ θ + iteratedDeriv 2 γ θ := by rfl

/-- Sharp strong-anisotropy threshold for `mFoldAnisotropy` when `2 ≤ m`: unstable Wulff
orientations `γ(θ) + γ''(θ) < 0` exist if and only if `1 / (m² - 1) < |β|`. -/
theorem exists_mFoldAnisotropy_add_iteratedDeriv_two_neg_iff {m : ℕ} (hm : 2 ≤ m) (β θ₀ : ℝ) :
    (∃ θ : ℝ, mFoldAnisotropy m β θ₀ θ + iteratedDeriv 2 (mFoldAnisotropy m β θ₀) θ < 0) ↔
      1 / ((m : ℝ) ^ 2 - 1) < |β| := by
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hm_sq : 0 < (m : ℝ) ^ 2 - 1 := by nlinarith
  have hstiff : ∀ θ : ℝ,
      mFoldAnisotropy m β θ₀ θ + iteratedDeriv 2 (mFoldAnisotropy m β θ₀) θ =
        1 - β * ((m : ℝ) ^ 2 - 1) * Real.cos ((m : ℝ) * (θ - θ₀)) := fun θ ↦ by
    rw [mFoldAnisotropy_def, iteratedDeriv_two_mFoldAnisotropy]; ring
  simp_rw [hstiff]
  constructor
  · rintro ⟨θ, hθ⟩
    have hgt : 1 < β * ((m : ℝ) ^ 2 - 1) * Real.cos ((m : ℝ) * (θ - θ₀)) := by linarith
    have habs : 1 < |β| * ((m : ℝ) ^ 2 - 1) := by
      have hle : β * ((m : ℝ) ^ 2 - 1) * Real.cos ((m : ℝ) * (θ - θ₀)) ≤
          |β * ((m : ℝ) ^ 2 - 1) * Real.cos ((m : ℝ) * (θ - θ₀))| := le_abs_self _
      rw [abs_mul, abs_mul, abs_of_pos hm_sq] at hle
      exact hgt.trans_le
        (hle.trans (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)))
    exact (div_lt_iff₀ hm_sq).mpr habs
  · intro hβ
    have habs : 1 < |β| * ((m : ℝ) ^ 2 - 1) := (div_lt_iff₀ hm_sq).mp hβ
    rcases le_or_gt 0 β with hβ0 | hβ0
    · refine ⟨θ₀, ?_⟩
      rw [abs_of_nonneg hβ0] at habs
      rw [sub_self, mul_zero, Real.cos_zero, mul_one]; linarith
    · refine ⟨θ₀ + Real.pi / (m : ℝ), ?_⟩
      rw [abs_of_neg hβ0] at habs
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hm_ne, Real.cos_pi]; linarith

/-! ### 3. Closed Wulff Curve Stationary Weak Solutions -/

/-- For `ContDiff ℝ 2 γ`, the parametrization `ρ ↦ wulffEnvelope γ (-2 * π * ρ)` is `C¹`. -/
theorem contDiff_wulffParam {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ) :
    ContDiff ℝ 1 (fun ρ : ℝ ↦ wulffEnvelope γ (-2 * Real.pi * ρ)) := by
  have hw : ContDiff ℝ 1 (wulffEnvelope γ) := by
    rw [funext (wulffEnvelope_def γ)]
    exact ((hγ.of_le one_le_two).smul contDiff_unitNormal).sub
      ((contDiff_one_deriv_of_two hγ).smul contDiff_unitTangent)
  exact hw.comp (by fun_prop)

/-- Periodicity `W_γ(-2π · 0) = W_γ(-2π · 1)` of the clockwise Wulff parametrization. -/
theorem wulffParam_zero_eq_one {γ : ℝ → ℝ} (hper : Function.Periodic γ (2 * Real.pi)) :
    wulffEnvelope γ (-2 * Real.pi * (0 : ℝ)) = wulffEnvelope γ (-2 * Real.pi * (1 : ℝ)) := by
  rw [show -2 * Real.pi * (0 : ℝ) = 0 by ring,
    show -2 * Real.pi * (1 : ℝ) = 0 - 2 * Real.pi by ring, (periodic_wulffEnvelope hper).sub_eq]

private lemma deriv_wulffParam {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ) (ρ : ℝ) :
    _root_.deriv (fun r : ℝ ↦ wulffEnvelope γ (-2 * Real.pi * r)) ρ =
      (2 * Real.pi * (γ (-2 * Real.pi * ρ) + iteratedDeriv 2 γ (-2 * Real.pi * ρ))) •
        unitTangent (-2 * Real.pi * ρ) := by
  have hlin : HasDerivAt (fun r : ℝ ↦ -2 * Real.pi * r) (-2 * Real.pi) ρ := by
    simpa only [mul_one] using (hasDerivAt_id' ρ).const_mul (-2 * Real.pi)
  refine ((hasDerivAt_wulffEnvelope hγ (-2 * Real.pi * ρ)).scomp ρ hlin).deriv.trans ?_
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, smul_eq_mul,
      unitTangent_apply_zero, unitTangent_apply_one] <;> ring

/-- The closed Wulff curve `ρ ↦ wulffEnvelope γ (-2 * π * ρ)` lifted to `PeriodicH1Vec`. -/
noncomputable def wulffClosedCurve {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) : PeriodicH1Vec :=
  PeriodicH1Vec.ofContDiff (contDiff_wulffParam hγ) (wulffParam_zero_eq_one hper)

/-- Definitional expansion of `wulffClosedCurve`. -/
theorem wulffClosedCurve_def {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) :
    wulffClosedCurve hγ hper =
      PeriodicH1Vec.ofContDiff (contDiff_wulffParam hγ) (wulffParam_zero_eq_one hper) := by rfl

@[simp, grind =] theorem eval_wulffClosedCurve {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    PeriodicH1Vec.eval (wulffClosedCurve hγ hper) ρ = wulffEnvelope γ (-2 * Real.pi * ρ) :=
  PeriodicH1Vec.eval_ofContDiff (contDiff_wulffParam hγ) (wulffParam_zero_eq_one hper) hρ

/-- Under strict Wulff orientation stability `∀ θ, 0 < γ θ + iteratedDeriv 2 γ θ`,
`wulffClosedCurve hγ hper` is an `IsImmersedCurve`. -/
theorem isImmersedCurve_wulffClosedCurve {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi))
    (hconv : ∀ θ : ℝ, 0 < γ θ + iteratedDeriv 2 γ θ) :
    IsImmersedCurve (wulffClosedCurve hγ hper) := by
  apply isImmersedCurve_ofContDiff (contDiff_wulffParam hγ) (wulffParam_zero_eq_one hper)
  intro ρ _; rw [deriv_wulffParam hγ ρ]
  exact smul_ne_zero (mul_pos Real.two_pi_pos (hconv _)).ne' (unitTangent_ne_zero _)

private lemma ae_wulffClosedCurve_frenet {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hconv : ∀ θ : ℝ, 0 < γ θ + iteratedDeriv 2 γ θ) :
    ∀ᵐ ρ ∂unitIooMeasure,
      let θ := -2 * Real.pi * ρ
      let r := 2 * Real.pi * (γ θ + iteratedDeriv 2 γ θ)
      PeriodicH1Vec.deriv (wulffClosedCurve hγ hper) ρ = r • unitTangent θ ∧
        ‖PeriodicH1Vec.deriv (wulffClosedCurve hγ hper) ρ‖ = r ∧
        curveNormal (wulffClosedCurve hγ hper) ρ = unitNormal θ := by
  filter_upwards [PeriodicH1Vec.deriv_ofContDiff_ae (contDiff_wulffParam hγ)
    (wulffParam_zero_eq_one hper)] with ρ hdX
  let θ : ℝ := -2 * Real.pi * ρ; let r : ℝ := 2 * Real.pi * (γ θ + iteratedDeriv 2 γ θ)
  have hr : 0 < r := mul_pos Real.two_pi_pos (hconv θ)
  have hd_eq : PeriodicH1Vec.deriv (wulffClosedCurve hγ hper) ρ = r • unitTangent θ :=
    hdX.trans (deriv_wulffParam hγ ρ)
  refine ⟨hd_eq, ?_, ?_⟩
  · rw [hd_eq, norm_smul, norm_unitTangent, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  · rw [curveNormal_def, curveAngle_def]
    exact periodic_apply_vecAngle_of_pos_smul periodic_unitNormal hr hd_eq

/-- Two-dimensional Wulff–Minkowski identity `W_c = 2 A_c` on `wulffClosedCurve hγ hper`. -/
theorem freeEnergy_wulffClosedCurve_eq_two_mul_enclosedArea {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi))
    (hconv : ∀ θ : ℝ, 0 < γ θ + iteratedDeriv 2 γ θ) :
    freeEnergy γ (wulffClosedCurve hγ hper) = 2 * enclosedArea (wulffClosedCurve hγ hper) := by
  rw [enclosedArea_eq_half_integral, ← mul_assoc,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, freeEnergy_def]
  apply intervalIntegral_congr_ae_unitIoo
  filter_upwards [ae_wulffClosedCurve_frenet hγ hper hconv,
    ae_restrict_mem isOpen_Ioo.measurableSet] with ρ hfren hmem
  obtain ⟨hd_eq, hnorm, _⟩ := hfren
  let θ : ℝ := -2 * Real.pi * ρ
  have hr : 0 < 2 * Real.pi * (γ θ + iteratedDeriv 2 γ θ) := mul_pos Real.two_pi_pos (hconv θ)
  have hev : PeriodicH1Vec.eval (wulffClosedCurve hγ hper) ρ = wulffEnvelope γ θ :=
    eval_wulffClosedCurve hγ hper (Set.Ioo_subset_Icc_self hmem)
  rw [hnorm, hd_eq, hev, periodic_apply_vecAngle_of_pos_smul hper hr rfl, perpVec_smul,
    ← smul_neg, neg_perpVec_unitTangent, real_inner_smul_left,
    real_inner_comm (wulffEnvelope γ θ) (unitNormal θ), inner_wulffEnvelope_unitNormal]; ring

/-- Whenever `∀ θ, 0 < γ θ + iteratedDeriv 2 γ θ`, `(wulffClosedCurve hγ hper, 0, const 1)`
satisfies `IsWeakSolutionAt γ k` for every stabilizing function `k : ℝ → ℝ`. -/
theorem isWeakSolutionAt_wulffClosedCurve {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (k : ℝ → ℝ)
    (hconv : ∀ θ : ℝ, 0 < γ θ + iteratedDeriv 2 γ θ) :
    IsWeakSolutionAt γ k (wulffClosedCurve hγ hper) 0 (PeriodicH1.const 1) := by
  set X := wulffClosedCurve hγ hper
  rw [isWeakSolutionAt_iff]
  refine ⟨isImmersedCurve_wulffClosedCurve hγ hper hconv, fun φ ↦ ?_, fun W ↦ ?_⟩
  · have h1 : curveInner X (fun ρ ↦ ⟪curveNormal X ρ, PeriodicH1Vec.eval 0 ρ⟫_ℝ)
        (PeriodicH1.eval φ) = 0 := by simp [curveInner_def]
    have h2 : curveInner X (arclengthDeriv X (PeriodicH1.const 1)) (arclengthDeriv X φ) = 0 := by
      rw [curveInner_def]
      exact integral_zero_of_ae ((PeriodicH1.deriv_const_ae 1).mono fun ρ hρ ↦ by
        simp [arclengthDeriv_def, hρ])
    rw [h1, h2, add_zero]
  · let Z : ℝ → EuclideanSpace ℝ (Fin 2) := fun ρ ↦ surfaceEnergyFlux γ (-2 * Real.pi * ρ)
    have hZ_c1 : ContDiff ℝ 1 Z := (contDiff_surfaceEnergyFlux hγ).comp (by fun_prop)
    have hZ_per : Z 0 = Z 1 := by
      dsimp only [Z]; rw [show -2 * Real.pi * (0 : ℝ) = 0 by ring,
        show -2 * Real.pi * (1 : ℝ) = 0 - 2 * Real.pi by ring,
        (periodic_surfaceEnergyFlux hper).sub_eq]
    have hdZ : ∀ ρ : ℝ, _root_.deriv Z ρ =
        -(2 * Real.pi * (γ (-2 * Real.pi * ρ) + iteratedDeriv 2 γ (-2 * Real.pi * ρ))) •
          unitNormal (-2 * Real.pi * ρ) := fun ρ ↦ by
      let θ : ℝ := -2 * Real.pi * ρ
      have hlin : HasDerivAt (fun r : ℝ ↦ -2 * Real.pi * r) (-2 * Real.pi) ρ := by
        simpa only [mul_one] using (hasDerivAt_id' ρ).const_mul (-2 * Real.pi)
      obtain ⟨hdγ, hdγ'⟩ := hasDerivAt_deriv_of_two hγ θ
      have hdG : HasDerivAt (surfaceEnergyFlux γ)
          ((γ θ + iteratedDeriv 2 γ θ) • unitNormal θ) θ := by
        refine ((hdγ.smul (hasDerivAt_unitTangent θ)).add
          (hdγ'.smul (hasDerivAt_unitNormal θ))).congr_deriv ?_
        ext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
            smul_eq_mul, unitTangent_apply_zero, unitTangent_apply_one, unitNormal_apply_zero,
            unitNormal_apply_one] <;> ring
      refine (hdG.scomp ρ hlin).deriv.trans ?_
      ext i; fin_cases i <;>
        simp only [θ, Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, smul_eq_mul,
          unitNormal_apply_zero, unitNormal_apply_one] <;> ring
    let ZH1 : PeriodicH1Vec := PeriodicH1Vec.ofContDiff hZ_c1 hZ_per
    have hterm2 : curveInnerVec X
        (fun ρ ↦ surfaceEnergyLin γ k (curveAngle X ρ) (arclengthDerivVec X X ρ))
        (arclengthDerivVec X W) =
          ∫ ρ in (0 : ℝ)..1, ⟪PeriodicH1Vec.eval ZH1 ρ, PeriodicH1Vec.deriv W ρ⟫_ℝ := by
      rw [curveInnerVec_def]; apply intervalIntegral_congr_ae_unitIoo
      filter_upwards [ae_wulffClosedCurve_frenet hγ hper hconv,
        ae_restrict_mem isOpen_Ioo.measurableSet] with ρ hfren hmem
      obtain ⟨hd_eq, hnorm, _⟩ := hfren
      let θ : ℝ := -2 * Real.pi * ρ; let r : ℝ := 2 * Real.pi * (γ θ + iteratedDeriv 2 γ θ)
      have hr : 0 < r := mul_pos Real.two_pi_pos (hconv θ)
      have hne : PeriodicH1Vec.deriv X ρ ≠ 0 :=
        hd_eq ▸ smul_ne_zero hr.ne' (unitTangent_ne_zero θ)
      have hZ_eval : surfaceEnergyLin γ k (curveAngle X ρ) (arclengthDerivVec X X ρ) = Z ρ := by
        rw [arclengthDerivVec_self_eq_curveTangent hne, curveTangent_def,
          surfaceEnergyLin_unitTangent, curveAngle_def]
        exact periodic_apply_vecAngle_of_pos_smul (periodic_surfaceEnergyFlux hper) hr hd_eq
      rw [hZ_eval, PeriodicH1Vec.eval_ofContDiff hZ_c1 hZ_per (Set.Ioo_subset_Icc_self hmem),
        arclengthDerivVec_def, hnorm, real_inner_smul_right, mul_right_comm,
        inv_mul_cancel₀ hr.ne', one_mul]
    have hterm1 : curveInnerVec X
        (fun ρ ↦ PeriodicH1.eval (PeriodicH1.const 1) ρ • curveNormal X ρ) (PeriodicH1Vec.eval W) =
          -∫ ρ in (0 : ℝ)..1, ⟪PeriodicH1Vec.deriv ZH1 ρ, PeriodicH1Vec.eval W ρ⟫_ℝ := by
      rw [curveInnerVec_def, ← intervalIntegral.integral_neg]
      apply intervalIntegral_congr_ae_unitIoo
      filter_upwards [ae_wulffClosedCurve_frenet hγ hper hconv,
        PeriodicH1Vec.deriv_ofContDiff_ae hZ_c1 hZ_per] with ρ hfren hdZH1
      obtain ⟨_, hnorm, hnor_eq⟩ := hfren
      rw [PeriodicH1.eval_const, one_smul, hnor_eq, hnorm, hdZH1, hdZ ρ,
        neg_smul, inner_neg_left, neg_neg, real_inner_smul_left]; ring
    rw [hterm1, hterm2, PeriodicH1Vec.integral_inner_eval_deriv_eq_neg ZH1 W, sub_self]

/-- **Stationary Wulff weak solution**: for any `2π`-periodic `C²` surface energy density `γ`
satisfying `∀ θ, 0 < γ θ + iteratedDeriv 2 γ θ`, `(fun _ ↦ wulffClosedCurve hγ hper, const 1)`
satisfies `IsWeakSolution γ k` for every `k : ℝ → ℝ`. -/
theorem isWeakSolution_wulffClosedCurve {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (k : ℝ → ℝ)
    (hconv : ∀ θ : ℝ, 0 < γ θ + iteratedDeriv 2 γ θ) :
    IsWeakSolution γ k (fun _ ↦ wulffClosedCurve hγ hper) (fun _ ↦ PeriodicH1.const 1) := by
  rw [isWeakSolution_iff]
  intro t _; refine ⟨differentiableAt_const _, ?_⟩
  have hd : _root_.deriv (fun _ : ℝ ↦ wulffClosedCurve hγ hper) t = 0 := by
    change fderiv ℝ (fun _ : ℝ ↦ wulffClosedCurve hγ hper) t 1 = 0
    rw [(hasFDerivAt_const (wulffClosedCurve hγ hper) t).fderiv]; rfl
  rw [hd]; exact isWeakSolutionAt_wulffClosedCurve hγ hper k hconv

/-- Positive enclosed area `0 < enclosedArea (wulffClosedCurve hγ hper)` for any strictly positive
`2π`-periodic `C²` surface energy density `γ` with `∀ θ, 0 < γ θ + iteratedDeriv 2 γ θ`. -/
theorem enclosedArea_wulffClosedCurve_pos {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ θ : ℝ, 0 < γ θ)
    (hconv : ∀ θ : ℝ, 0 < γ θ + iteratedDeriv 2 γ θ) :
    0 < enclosedArea (wulffClosedCurve hγ hper) := by
  have hW := freeEnergy_pos_of_isImmersedCurve hγ.continuous hpos
    (isImmersedCurve_wulffClosedCurve hγ hper hconv)
  rw [freeEnergy_wulffClosedCurve_eq_two_mul_enclosedArea hγ hper hconv] at hW; linarith

/-- Positive free energy `0 < freeEnergy γ (wulffClosedCurve hγ hper)` for any strictly positive
`2π`-periodic `C²` surface energy density `γ` with `∀ θ, 0 < γ θ + iteratedDeriv 2 γ θ`. -/
theorem freeEnergy_wulffClosedCurve_pos {γ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hpos : ∀ θ : ℝ, 0 < γ θ)
    (hconv : ∀ θ : ℝ, 0 < γ θ + iteratedDeriv 2 γ θ) :
    0 < freeEnergy γ (wulffClosedCurve hγ hper) :=
  freeEnergy_pos_of_isImmersedCurve hγ.continuous hpos
    (isImmersedCurve_wulffClosedCurve hγ hper hconv)

/-- **Asymmetric anisotropic intended-domain witness**: `γ = threeFoldAnisotropy (1 / 9)` is `C²`,
`2π`-periodic, strictly positive, antipodally asymmetric (`γ(-π) ≠ γ(0)`), satisfies both
`3 γ(θ) - γ(θ - π) ≥ 0` and `γ(θ) + γ''(θ) > 0`, and its Wulff closed curve yields a stationary
weak solution with strictly positive enclosed area and free energy for every `k : ℝ → ℝ`. -/
theorem threeFoldAnisotropy_one_ninth_weakSolution_witness :
    let γ : ℝ → ℝ := threeFoldAnisotropy (1 / 9)
    ∃ (hγ : ContDiff ℝ 2 γ) (hper : Function.Periodic γ (2 * Real.pi)),
      (∀ θ : ℝ, 0 < γ θ) ∧
      γ (0 - Real.pi) ≠ γ 0 ∧
      (∀ θ : ℝ, 0 ≤ 3 * γ θ - γ (θ - Real.pi)) ∧
      (∀ θ : ℝ, 0 < γ θ + iteratedDeriv 2 γ θ) ∧
      0 < enclosedArea (wulffClosedCurve hγ hper) ∧
      0 < freeEnergy γ (wulffClosedCurve hγ hper) ∧
      ∀ k : ℝ → ℝ,
        IsWeakSolution γ k (fun _ ↦ wulffClosedCurve hγ hper) (fun _ ↦ PeriodicH1.const 1) := by
  intro γ
  have hγ_eq : γ = mFoldAnisotropy 3 (1 / 9) 0 := funext (threeFoldAnisotropy_def (1 / 9))
  have hγ : ContDiff ℝ 2 γ := hγ_eq ▸ contDiff_mFoldAnisotropy 3 (1 / 9) 0
  have hper : Function.Periodic γ (2 * Real.pi) := hγ_eq ▸ periodic_mFoldAnisotropy 3 (1 / 9) 0
  have hpos : ∀ θ : ℝ, 0 < γ θ := fun θ ↦ by
    rw [hγ_eq]; exact mFoldAnisotropy_pos_of_abs_lt_one (by norm_num) 0 θ
  have hasym : γ (0 - Real.pi) ≠ γ 0 := by
    dsimp only [γ]; rw [threeFoldAnisotropy_apply, threeFoldAnisotropy_apply]
    have hc : Real.cos (3 * (0 - Real.pi)) = -1 := by
      rw [show 3 * (0 - Real.pi) = -(Real.pi + 2 * Real.pi) by ring,
        Real.cos_neg, Real.cos_add_two_pi, Real.cos_pi]
    rw [hc, mul_zero, Real.cos_zero]; norm_num
  have hstab : ∀ θ : ℝ, 0 ≤ 3 * γ θ - γ (θ - Real.pi) :=
    (forall_three_mul_threeFoldAnisotropy_sub_shift_pi_nonneg_iff (1 / 9)).mpr (by norm_num)
  have hconv : ∀ θ : ℝ, 0 < γ θ + iteratedDeriv 2 γ θ := by
    rw [hγ_eq]; exact (forall_mFoldAnisotropy_add_iteratedDeriv_two_pos_iff
      (by norm_num : 2 ≤ 3) (1 / 9) 0).mpr (by norm_num)
  exact ⟨hγ, hper, hpos, hasym, hstab, hconv,
    enclosedArea_wulffClosedCurve_pos hγ hper hpos hconv,
    freeEnergy_wulffClosedCurve_pos hγ hper hpos hconv,
    fun k ↦ isWeakSolution_wulffClosedCurve hγ hper k hconv⟩

/-! ### 4. Generalized Winterbottom Construction and Eq. (6.5) Sign Correction -/

/-- Admissible orientation in the generalized Winterbottom construction above flat substrate
`y = σ`: orientation `θ` is Wulff-stable (`0 ≤ γ(θ) + γ''(θ)`) and satisfies
`σ ≤ wulffEnvelope γ θ 1`. -/
def IsWinterbottomAdmissibleOrientation (γ : ℝ → ℝ) (σ θ : ℝ) : Prop :=
  IsStableWulffOrientation γ θ ∧ σ ≤ wulffEnvelope γ θ 1

@[simp, grind =] theorem isWinterbottomAdmissibleOrientation_iff (γ : ℝ → ℝ) (σ θ : ℝ) :
    IsWinterbottomAdmissibleOrientation γ σ θ ↔
      IsStableWulffOrientation γ θ ∧ σ ≤ wulffEnvelope γ θ 1 := by rfl

/-- **Generalized Winterbottom multi-branch witness**: for the strongly anisotropic 4-fold surface
energy `γ(θ) = 1 + (2 / 5) cos(4 θ)` and flat substrate `σ = cos(5 π / 6)`, `γ` satisfies
`3 γ(θ) - γ(θ - π) ≥ 0`, has `1 / (4² - 1) < |2 / 5|`, and admits distinct Winterbottom-admissible
orientations `-π / 4`, `π / 4`, and `3 π / 4` separated by unstable ears at `0` and `π / 2`. -/
theorem fourFold_winterbottom_multi_branch_witness :
    let γ : ℝ → ℝ := mFoldAnisotropy 4 (2 / 5) 0
    let σ : ℝ := Real.cos (5 * Real.pi / 6)
    ContDiff ℝ 2 γ ∧
      Function.Periodic γ (2 * Real.pi) ∧
      (∀ θ : ℝ, 0 < γ θ) ∧
      (∀ θ : ℝ, 0 ≤ 3 * γ θ - γ (θ - Real.pi)) ∧
      1 / ((4 : ℝ) ^ 2 - 1) < |(2 / 5 : ℝ)| ∧
      IsWinterbottomAdmissibleOrientation γ σ (-Real.pi / 4) ∧
      ¬ IsWinterbottomAdmissibleOrientation γ σ 0 ∧
      IsWinterbottomAdmissibleOrientation γ σ (Real.pi / 4) ∧
      ¬ IsWinterbottomAdmissibleOrientation γ σ (Real.pi / 2) ∧
      IsWinterbottomAdmissibleOrientation γ σ (3 * Real.pi / 4) := by
  intro γ σ
  have hpos : ∀ θ : ℝ, 0 < γ θ := mFoldAnisotropy_pos_of_abs_lt_one (by norm_num) 0
  have hstab : ∀ θ : ℝ, 0 ≤ 3 * γ θ - γ (θ - Real.pi) := fun θ ↦ by
    have heven : γ (θ - Real.pi) = γ θ := mFoldAnisotropy_two_mul_sub_pi 2 (2 / 5) 0 θ
    linarith [hpos θ]
  have hσ_eq : σ = -Real.sqrt 3 / 2 := by
    dsimp only [σ]
    rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]
    ring
  have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsqrt3_ge : 3 / 2 ≤ Real.sqrt 3 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hσ_neg : σ ≤ 0 := by rw [hσ_eq]; linarith
  have hstiff : ∀ θ : ℝ, γ θ + iteratedDeriv 2 γ θ = 1 - 6 * Real.cos (4 * θ) := fun θ ↦ by
    dsimp only [γ]
    rw [mFoldAnisotropy_def, iteratedDeriv_two_mFoldAnisotropy]
    push_cast; rw [sub_zero]; ring
  have hadm_neg_pi4 : IsWinterbottomAdmissibleOrientation γ σ (-Real.pi / 4) := by
    rw [isWinterbottomAdmissibleOrientation_iff, isStableWulffOrientation_iff, hstiff,
      wulffEnvelope_apply_one]
    dsimp only [γ]
    rw [mFoldAnisotropy_def, deriv_mFoldAnisotropy]; push_cast
    have h4 : (4 : ℝ) * (-Real.pi / 4 - 0) = -Real.pi := by ring
    have h4' : 4 * (-Real.pi / 4) = -Real.pi := by ring
    rw [h4, h4', Real.cos_neg, Real.cos_pi, Real.sin_neg, Real.sin_pi,
      show -Real.pi / 4 = -(Real.pi / 4) by ring, Real.cos_neg, Real.cos_pi_div_four]
    exact ⟨by norm_num, hσ_neg.trans (by linarith [Real.sqrt_nonneg 2])⟩
  have hnot_zero : ¬ IsWinterbottomAdmissibleOrientation γ σ 0 := by
    rw [isWinterbottomAdmissibleOrientation_iff, isStableWulffOrientation_iff, hstiff,
      mul_zero, Real.cos_zero]
    intro h; linarith [h.1]
  have hadm_pi4 : IsWinterbottomAdmissibleOrientation γ σ (Real.pi / 4) := by
    rw [isWinterbottomAdmissibleOrientation_iff, isStableWulffOrientation_iff, hstiff,
      wulffEnvelope_apply_one]
    dsimp only [γ]
    rw [mFoldAnisotropy_def, deriv_mFoldAnisotropy]; push_cast
    have h4 : (4 : ℝ) * (Real.pi / 4 - 0) = Real.pi := by ring
    have h4' : 4 * (Real.pi / 4) = Real.pi := by ring
    rw [h4, h4', Real.cos_pi, Real.sin_pi, Real.cos_pi_div_four]
    exact ⟨by norm_num, hσ_neg.trans (by linarith [Real.sqrt_nonneg 2])⟩
  have hnot_pi2 : ¬ IsWinterbottomAdmissibleOrientation γ σ (Real.pi / 2) := by
    rw [isWinterbottomAdmissibleOrientation_iff, isStableWulffOrientation_iff, hstiff,
      show 4 * (Real.pi / 2) = 2 * Real.pi by ring, Real.cos_two_pi]
    intro h; linarith [h.1]
  have hadm_3pi4 : IsWinterbottomAdmissibleOrientation γ σ (3 * Real.pi / 4) := by
    rw [isWinterbottomAdmissibleOrientation_iff, isStableWulffOrientation_iff, hstiff,
      wulffEnvelope_apply_one]
    dsimp only [γ]
    rw [mFoldAnisotropy_def, deriv_mFoldAnisotropy]; push_cast
    have h4 : (4 : ℝ) * (3 * Real.pi / 4 - 0) = Real.pi + 2 * Real.pi := by ring
    have h4' : 4 * (3 * Real.pi / 4) = Real.pi + 2 * Real.pi := by ring
    have hc3 : Real.cos (3 * Real.pi / 4) = -Real.sqrt 2 / 2 := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four]; ring
    rw [h4, h4', Real.cos_add_two_pi, Real.cos_pi, Real.sin_add_two_pi, Real.sin_pi, hc3, hσ_eq]
    exact ⟨by norm_num, by linarith⟩
  exact ⟨contDiff_mFoldAnisotropy 4 (2 / 5) 0, periodic_mFoldAnisotropy 4 (2 / 5) 0,
    hpos, hstab, by norm_num, hadm_neg_pi4, hnot_zero, hadm_pi4, hnot_pi2, hadm_3pi4⟩

/-- Planar curve `(-γ(θ) sin θ - γ'(θ) cos θ, γ(θ) cos θ + γ'(θ) sin θ)^T` with `+ γ'(θ) sin θ`
in place of `- γ'(θ) sin θ` in the second coordinate. -/
noncomputable def printedWulffEnvelope (γ : ℝ → ℝ) (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-γ θ * Real.sin θ - _root_.deriv γ θ * Real.cos θ,
    γ θ * Real.cos θ + _root_.deriv γ θ * Real.sin θ]

/-- Definitional expansion of `printedWulffEnvelope`. -/
theorem printedWulffEnvelope_def (γ : ℝ → ℝ) (θ : ℝ) :
    printedWulffEnvelope γ θ =
      !₂[-γ θ * Real.sin θ - _root_.deriv γ θ * Real.cos θ,
        γ θ * Real.cos θ + _root_.deriv γ θ * Real.sin θ] := by rfl

/-- Inner product of `printedWulffEnvelope γ θ` with `unitNormal θ`: an extra term
`deriv γ θ * sin(2 θ)` appears relative to the support-line equation `⟪x, n(θ)⟫ = γ(θ)`. -/
theorem inner_printedWulffEnvelope_unitNormal (γ : ℝ → ℝ) (θ : ℝ) :
    ⟪printedWulffEnvelope γ θ, unitNormal θ⟫_ℝ =
      γ θ + _root_.deriv γ θ * Real.sin (2 * θ) := by
  rw [printedWulffEnvelope_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  simp only [star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, unitNormal_apply_zero, unitNormal_apply_one]
  have hs2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  linear_combination γ θ * hsc - _root_.deriv γ θ * hs2

/-- **Wulff support-line sign-discrepancy witness**: for `γ = threeFoldAnisotropy (1 / 9)` (which
is `C²`, `2π`-periodic, strictly positive, strictly Wulff-stable, and satisfies
`3 γ(θ) - γ(θ - π) ≥ 0`), at `θ = π / 4` the vector `printedWulffEnvelope γ (π / 4)` violates
`⟪x, n(θ)⟫ = γ(θ)` and differs from `wulffEnvelope γ (π / 4)`. -/
theorem printedWulffEnvelope_threeFold_one_ninth_discrepancy :
    let γ : ℝ → ℝ := threeFoldAnisotropy (1 / 9)
    ContDiff ℝ 2 γ ∧
      Function.Periodic γ (2 * Real.pi) ∧
      (∀ θ : ℝ, 0 < γ θ) ∧
      (∀ θ : ℝ, 0 ≤ 3 * γ θ - γ (θ - Real.pi)) ∧
      (∀ θ : ℝ, 0 < γ θ + iteratedDeriv 2 γ θ) ∧
      ⟪printedWulffEnvelope γ (Real.pi / 4), unitNormal (Real.pi / 4)⟫_ℝ ≠ γ (Real.pi / 4) ∧
      printedWulffEnvelope γ (Real.pi / 4) ≠ wulffEnvelope γ (Real.pi / 4) := by
  intro γ
  have hγ_eq : γ = mFoldAnisotropy 3 (1 / 9) 0 := funext (threeFoldAnisotropy_def (1 / 9))
  have hγ : ContDiff ℝ 2 γ := hγ_eq ▸ contDiff_mFoldAnisotropy 3 (1 / 9) 0
  have hper : Function.Periodic γ (2 * Real.pi) := hγ_eq ▸ periodic_mFoldAnisotropy 3 (1 / 9) 0
  have hpos : ∀ θ : ℝ, 0 < γ θ := fun θ ↦ by
    rw [hγ_eq]; exact mFoldAnisotropy_pos_of_abs_lt_one (by norm_num) 0 θ
  have hstab : ∀ θ : ℝ, 0 ≤ 3 * γ θ - γ (θ - Real.pi) :=
    (forall_three_mul_threeFoldAnisotropy_sub_shift_pi_nonneg_iff (1 / 9)).mpr (by norm_num)
  have hconv : ∀ θ : ℝ, 0 < γ θ + iteratedDeriv 2 γ θ := by
    rw [hγ_eq]; exact (forall_mFoldAnisotropy_add_iteratedDeriv_two_pos_iff
      (by norm_num : 2 ≤ 3) (1 / 9) 0).mpr (by norm_num)
  have hd_ne : _root_.deriv γ (Real.pi / 4) ≠ 0 := by
    rw [hγ_eq, deriv_mFoldAnisotropy]; push_cast
    have hs : Real.sin ((3 : ℝ) * (Real.pi / 4 - 0)) = Real.sqrt 2 / 2 := by
      rw [show (3 : ℝ) * (Real.pi / 4 - 0) = Real.pi - Real.pi / 4 by ring,
        Real.sin_pi_sub, Real.sin_pi_div_four]
    rw [hs]
    have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hsup_ne :
      ⟪printedWulffEnvelope γ (Real.pi / 4), unitNormal (Real.pi / 4)⟫_ℝ ≠ γ (Real.pi / 4) := by
    rw [inner_printedWulffEnvelope_unitNormal,
      show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
    exact fun h ↦ hd_ne (by linarith)
  have hvec_ne : printedWulffEnvelope γ (Real.pi / 4) ≠ wulffEnvelope γ (Real.pi / 4) := by
    intro heq
    apply hsup_ne
    rw [heq, inner_wulffEnvelope_unitNormal]
  exact ⟨hγ, hper, hpos, hstab, hconv, hsup_ne, hvec_ne⟩

end Papers.arxiv_2501_16660
