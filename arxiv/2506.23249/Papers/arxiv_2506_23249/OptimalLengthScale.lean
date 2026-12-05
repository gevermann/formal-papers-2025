/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria P. Fernando, S. M. Mallikarjunaiah,
   "An \textsf{AT1} phase-field framework for quasi-static anti-plane shear fracture: Unifying
   $\xi$-based adaptivity and nonlinear strain energy density function", arXiv:2506.23249 (v1),
   https://arxiv.org/abs/2506.23249. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23249.WeakVariations

/-!
# Optimal Global and Spatially Varying Length-Scale Selection

Formalization of the closed-form optimal constant length-scale parameter `\xi^*_{\mathrm{glob}}`
and spatially adaptive length-scale field `\xi^*_{\mathrm{loc}}(\mathbf{x})`, their stationarity,
critical-point uniqueness, exact quadratic energy-excess identities, global energy minimization,
upper and lower regularity bounds, gradient-norm localization, and closed-form evaluation
witnesses on `unitSquareOpen` of Fernando and Mallikarjunaiah (`arXiv:2506.23249v1`,
`P2-MPF-SMM.tex`).

## Main declarations

- **Optimal global length scale (`\xi^*_{\mathrm{glob}}`)**: `optimalGlobalXi`,
  `optimalGlobalXi_pos`, `globalXiDeriv_optimalGlobalXi_eq_zero`,
  `eq_optimalGlobalXi_of_globalXiDeriv_eq_zero`, `threeFieldTotalEnergy_const_xi_sub`,
  `threeFieldTotalEnergy_optimalGlobalXi_le`, `threeFieldTotalEnergy_optimalGlobalXi_lt`,
  `optimalGlobalXi_le_upper`, `lower_le_optimalGlobalXi`.
- **Spatially varying optimal length scale (`\xi^*_{\mathrm{loc}}(\mathbf{x})`)**:
  `optimalLocalXi`, `optimalLocalXi_pos`, `localXiDerivDensity_optimalLocalXi_eq_zero`,
  `localXiVariation_optimalLocalXi_eq_zero`, `localXiDirVariation_optimalLocalXi_eq_zero`,
  `eq_optimalLocalXi_of_localXiDerivDensity_eq_zero`,
  `eq_optimalLocalXi_of_localXiDerivDensity_eq_zero_of_delta_pos`, `threeFieldXiIntegrand_sub`,
  `threeFieldXiIntegrand_optimalLocalXi_le`, `threeFieldXiIntegrand_optimalLocalXi_lt`,
  `optimalLocalXi_le_upper`, `lower_le_optimalLocalXi`, `threeFieldTotalEnergy_optimalLocalXi_le`,
  `threeFieldTotalEnergy_optimalLocalXi_le_const`, `optimalLocalXi_anti_gradNorm`,
  `optimalLocalXi_anti_gradNorm_same_phi`.
- **Closed-form evaluation witnesses on `unitSquareOpen`**:
  `optimalGlobalXi_unitSquareOpen_const_one`,
  `threeFieldTotalEnergy_unitSquareOpen_optimalGlobalXi_const_one`,
  `optimalLocalXi_unitSquareOpen_const_one`.

## Source correspondence

Read against `P2-MPF-SMM.tex`:
- `\eqref{eq:Exi_const_xi}`–`\eqref{eq:xi_const_xi}` (lines 458–471) and boundedness discussion
  (line 449): `optimalGlobalXi`, `globalXiDeriv_optimalGlobalXi_eq_zero`,
  `eq_optimalGlobalXi_of_globalXiDeriv_eq_zero`, `threeFieldTotalEnergy_const_xi_sub`,
  `threeFieldTotalEnergy_optimalGlobalXi_le`, `threeFieldTotalEnergy_optimalGlobalXi_lt`,
  `optimalGlobalXi_le_upper`, `lower_le_optimalGlobalXi`.
- `\eqref{eq:Exi_field_xi}`–`\eqref{eq:xi_field_xi}` (lines 473–493) and crack-tip localization
  (lines 449, 456): `optimalLocalXi`, `localXiDerivDensity_optimalLocalXi_eq_zero`,
  `localXiVariation_optimalLocalXi_eq_zero`, `localXiDirVariation_optimalLocalXi_eq_zero`,
  `eq_optimalLocalXi_of_localXiDerivDensity_eq_zero`, `threeFieldXiIntegrand_sub`,
  `threeFieldTotalEnergy_optimalLocalXi_le`, `optimalLocalXi_le_upper`,
  `lower_le_optimalLocalXi`, `optimalLocalXi_anti_gradNorm`,
  `optimalLocalXi_anti_gradNorm_same_phi`.
-/

namespace Papers.arxiv_2506_23249

@[expose] public section

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal InnerProductSpace Topology

private lemma finiteMeasure_restrict_of_ne_top {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) :
    IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2)) :=
  ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hΩ⟩

private lemma integrable_w1p_value {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) (φ : H1Space Ω) :
    Integrable (TauCeti.W1p.value φ) (volume.restrict (Ω : Set PlanarE2)) := by
  let _ := finiteMeasure_restrict_of_ne_top hΩ
  exact ((Lp.memLp (TauCeti.W1p.value φ)).mono_exponent one_le_two).integrable le_rfl

private lemma integrable_one_sub_add_eta {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) (eta : ℝ) (φ : H1Space Ω) :
    Integrable (fun x ↦ 1 - TauCeti.W1p.value φ x + eta) (volume.restrict (Ω : Set PlanarE2)) :=
  ((integrableOn_const hΩ).sub (integrable_w1p_value hΩ φ)).add (integrableOn_const hΩ)

/-! ### Optimal Global Length Scale -/

section OptimalGlobalLengthScale

/-- Closed-form optimal global length-scale parameter minimizing the three-field fracture energy
over spatially constant positive length scales. -/
noncomputable def optimalGlobalXi (Ω : Opens PlanarE2) (Gc cw eta delta : ℝ)
    (φ : H1Space Ω) : ℝ :=
  Real.sqrt (((Gc / cw) * ∫ x in (Ω : Set PlanarE2), (1 - TauCeti.W1p.value φ x + eta)) /
    ((Gc / cw) * (∫ x in (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient φ x‖ ^ 2) +
      ∫ _ in (Ω : Set PlanarE2), delta))

/-- Defining formula for `optimalGlobalXi`. -/
theorem optimalGlobalXi_def (Ω : Opens PlanarE2) (Gc cw eta delta : ℝ) (φ : H1Space Ω) :
    optimalGlobalXi Ω Gc cw eta delta φ =
      Real.sqrt (((Gc / cw) * ∫ x in (Ω : Set PlanarE2), (1 - TauCeti.W1p.value φ x + eta)) /
        ((Gc / cw) * (∫ x in (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient φ x‖ ^ 2) +
          ∫ _ in (Ω : Set PlanarE2), delta)) := rfl

/-- Nonnegativity of `optimalGlobalXi`. -/
theorem optimalGlobalXi_nonneg (Ω : Opens PlanarE2) (Gc cw eta delta : ℝ) (φ : H1Space Ω) :
    0 ≤ optimalGlobalXi Ω Gc cw eta delta φ := Real.sqrt_nonneg _

/-- Strict positivity of `optimalGlobalXi` when both numerator and denominator integrals are
strictly positive and `Gc > 0`, `cw > 0`. -/
theorem optimalGlobalXi_pos {Ω : Opens PlanarE2} {Gc cw eta delta : ℝ}
    (hGc : 0 < Gc) (hcw : 0 < cw) {φ : H1Space Ω}
    (hnum : 0 < ∫ x in (Ω : Set PlanarE2), (1 - TauCeti.W1p.value φ x + eta))
    (hden : 0 < (Gc / cw) * (∫ x in (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient φ x‖ ^ 2) +
      ∫ _ in (Ω : Set PlanarE2), delta) :
    0 < optimalGlobalXi Ω Gc cw eta delta φ :=
  Real.sqrt_pos.mpr (div_pos (mul_pos (div_pos hGc hcw) hnum) hden)

/-- Stationarity of the constant-length-scale derivative `globalXiDeriv` at `optimalGlobalXi`
on a finite-volume domain. -/
theorem globalXiDeriv_optimalGlobalXi_eq_zero {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) {Gc cw eta delta : ℝ}
    (hGc : 0 < Gc) (hcw : 0 < cw) {φ : H1Space Ω}
    (hnum : 0 < ∫ x in (Ω : Set PlanarE2), (1 - TauCeti.W1p.value φ x + eta))
    (hden : 0 < (Gc / cw) * (∫ x in (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient φ x‖ ^ 2) +
      ∫ _ in (Ω : Set PlanarE2), delta) :
    globalXiDeriv Ω Gc cw eta delta φ (optimalGlobalXi Ω Gc cw eta delta φ) = 0 := by
  let N : ℝ := (Gc / cw) * ∫ x in (Ω : Set PlanarE2), (1 - TauCeti.W1p.value φ x + eta)
  let D : ℝ := (Gc / cw) * (∫ x in (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient φ x‖ ^ 2) +
    ∫ _ in (Ω : Set PlanarE2), delta
  have hN : 0 < N := mul_pos (div_pos hGc hcw) hnum
  have hsq : optimalGlobalXi Ω Gc cw eta delta φ ^ 2 = N / D :=
    Real.sq_sqrt (div_nonneg hN.le hden.le)
  rw [globalXiDeriv_eq_add hΩ]; change -N / optimalGlobalXi Ω Gc cw eta delta φ ^ 2 + D = 0
  rw [hsq, neg_div, div_div_eq_mul_div, mul_div_cancel_left₀ D hN.ne', neg_add_cancel]

/-- Uniqueness of the positive critical point of `globalXiDeriv` on a finite-volume domain. -/
theorem eq_optimalGlobalXi_of_globalXiDeriv_eq_zero {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) {Gc cw eta delta ξ : ℝ} (hξ : 0 < ξ) {φ : H1Space Ω}
    (hden : 0 < (Gc / cw) * (∫ x in (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient φ x‖ ^ 2) +
      ∫ _ in (Ω : Set PlanarE2), delta)
    (hcrit : globalXiDeriv Ω Gc cw eta delta φ ξ = 0) :
    ξ = optimalGlobalXi Ω Gc cw eta delta φ := by
  let N : ℝ := (Gc / cw) * ∫ x in (Ω : Set PlanarE2), (1 - TauCeti.W1p.value φ x + eta)
  let D : ℝ := (Gc / cw) * (∫ x in (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient φ x‖ ^ 2) +
    ∫ _ in (Ω : Set PlanarE2), delta
  rw [globalXiDeriv_eq_add hΩ] at hcrit; change -N / ξ ^ 2 + D = 0 at hcrit
  have h1 : N / ξ ^ 2 = D := by linarith [show -N / ξ ^ 2 = -(N / ξ ^ 2) by ring]
  have h2 : N = D * ξ ^ 2 := (div_eq_iff (sq_pos_of_pos hξ).ne').mp h1
  have hsq : ξ ^ 2 = N / D := (eq_div_iff hden.ne').mpr (by linarith [h2])
  rw [optimalGlobalXi_def, ← hsq, Real.sqrt_sq hξ.le]

/-- Exact quadratic energy-excess identity comparing any constant `ξ > 0` against
`optimalGlobalXi` on a finite-volume domain. -/
theorem threeFieldTotalEnergy_const_xi_sub {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) (μ α β κ : ℝ) {Gc cw eta delta ξ : ℝ}
    (hGc : 0 < Gc) (hcw : 0 < cw) (hξ : 0 < ξ) (Φ φ : H1Space Ω)
    (hnum : 0 < ∫ x in (Ω : Set PlanarE2), (1 - TauCeti.W1p.value φ x + eta))
    (hden : 0 < (Gc / cw) * (∫ x in (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient φ x‖ ^ 2) +
      ∫ _ in (Ω : Set PlanarE2), delta) :
    threeFieldTotalEnergy μ α β κ Gc cw eta delta Φ φ (fun _ ↦ ξ) -
      threeFieldTotalEnergy μ α β κ Gc cw eta delta Φ φ
        (fun _ ↦ optimalGlobalXi Ω Gc cw eta delta φ) =
      ((Gc / cw) * (∫ x in (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient φ x‖ ^ 2) +
        ∫ _ in (Ω : Set PlanarE2), delta) *
        (ξ - optimalGlobalXi Ω Gc cw eta delta φ) ^ 2 / ξ := by
  let _ := finiteMeasure_restrict_of_ne_top hΩ
  let N : ℝ := (Gc / cw) * ∫ x in (Ω : Set PlanarE2), (1 - TauCeti.W1p.value φ x + eta)
  let D : ℝ := (Gc / cw) * (∫ x in (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient φ x‖ ^ 2) +
    ∫ _ in (Ω : Set PlanarE2), delta
  let ξs : ℝ := optimalGlobalXi Ω Gc cw eta delta φ
  have hopt : 0 < ξs := optimalGlobalXi_pos hGc hcw hnum hden
  have hsq : ξs ^ 2 = N / D :=
    Real.sq_sqrt (div_nonneg (mul_pos (div_pos hGc hcw) hnum).le hden.le)
  have hND : N = D * ξs ^ 2 := by have := (eq_div_iff hden.ne').mp hsq; linarith
  have hexpand (r : ℝ) :
      threeFieldTotalEnergy μ α β κ Gc cw eta delta Φ φ (fun _ ↦ r) =
        regElasticEnergy μ α β κ Φ φ + N / r + D * r := by
    rw [threeFieldTotalEnergy_def]; simp_rw [threeFieldSurfaceIntegrand_def]
    rw [integral_const_mul,
      integral_add ((integrable_one_sub_add_eta hΩ eta φ).div_const r)
        ((Lp.memLp (TauCeti.W1p.gradient φ)).norm.integrable_sq.const_mul r),
      integral_div, integral_const_mul, integral_mul_const r (fun _ ↦ delta)]
    simp only [N, D]; ring
  change threeFieldTotalEnergy μ α β κ Gc cw eta delta Φ φ (fun _ ↦ ξ) -
    threeFieldTotalEnergy μ α β κ Gc cw eta delta Φ φ (fun _ ↦ ξs) = D * (ξ - ξs) ^ 2 / ξ
  rw [hexpand ξ, hexpand ξs, hND]; field_simp [hξ.ne', hopt.ne']; ring

/-- Global optimality of `optimalGlobalXi` among all constant length scales `ξ > 0`. -/
theorem threeFieldTotalEnergy_optimalGlobalXi_le {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) (μ α β κ : ℝ) {Gc cw eta delta ξ : ℝ}
    (hGc : 0 < Gc) (hcw : 0 < cw) (hξ : 0 < ξ) (Φ φ : H1Space Ω)
    (hnum : 0 < ∫ x in (Ω : Set PlanarE2), (1 - TauCeti.W1p.value φ x + eta))
    (hden : 0 < (Gc / cw) * (∫ x in (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient φ x‖ ^ 2) +
      ∫ _ in (Ω : Set PlanarE2), delta) :
    threeFieldTotalEnergy μ α β κ Gc cw eta delta Φ φ
        (fun _ ↦ optimalGlobalXi Ω Gc cw eta delta φ) ≤
      threeFieldTotalEnergy μ α β κ Gc cw eta delta Φ φ (fun _ ↦ ξ) := by
  have hsub := threeFieldTotalEnergy_const_xi_sub hΩ μ α β κ hGc hcw hξ Φ φ hnum hden
  have hnn : 0 ≤ ((Gc / cw) * (∫ x in (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient φ x‖ ^ 2) +
      ∫ _ in (Ω : Set PlanarE2), delta) *
      (ξ - optimalGlobalXi Ω Gc cw eta delta φ) ^ 2 / ξ :=
    div_nonneg (mul_nonneg hden.le (sq_nonneg _)) hξ.le
  linarith

/-- Strict global optimality of `optimalGlobalXi` among all constant length scales `ξ > 0`
distinct from `optimalGlobalXi`. -/
theorem threeFieldTotalEnergy_optimalGlobalXi_lt {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) (μ α β κ : ℝ) {Gc cw eta delta ξ : ℝ}
    (hGc : 0 < Gc) (hcw : 0 < cw) (hξ : 0 < ξ) (Φ φ : H1Space Ω)
    (hnum : 0 < ∫ x in (Ω : Set PlanarE2), (1 - TauCeti.W1p.value φ x + eta))
    (hden : 0 < (Gc / cw) * (∫ x in (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient φ x‖ ^ 2) +
      ∫ _ in (Ω : Set PlanarE2), delta)
    (hne : ξ ≠ optimalGlobalXi Ω Gc cw eta delta φ) :
    threeFieldTotalEnergy μ α β κ Gc cw eta delta Φ φ
        (fun _ ↦ optimalGlobalXi Ω Gc cw eta delta φ) <
      threeFieldTotalEnergy μ α β κ Gc cw eta delta Φ φ (fun _ ↦ ξ) := by
  have hsub := threeFieldTotalEnergy_const_xi_sub hΩ μ α β κ hGc hcw hξ Φ φ hnum hden
  have hpos : 0 < ((Gc / cw) * (∫ x in (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient φ x‖ ^ 2) +
      ∫ _ in (Ω : Set PlanarE2), delta) *
      (ξ - optimalGlobalXi Ω Gc cw eta delta φ) ^ 2 / ξ :=
    div_pos (mul_pos hden (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) hξ
  linarith

/-- Uniform upper bound `optimalGlobalXi ≤ √(Gc * (1 + eta) / (cw * delta))` when `0 ≤ φ`
almost everywhere on a positive finite-volume domain. -/
theorem optimalGlobalXi_le_upper {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) (hΩ_pos : 0 < volume (Ω : Set PlanarE2))
    {Gc cw eta delta : ℝ} (hGc : 0 ≤ Gc) (hcw : 0 < cw) (heta : 0 ≤ eta) (hdelta : 0 < delta)
    {φ : H1Space Ω}
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), 0 ≤ TauCeti.W1p.value φ x) :
    optimalGlobalXi Ω Gc cw eta delta φ ≤ Real.sqrt (Gc * (1 + eta) / (cw * delta)) := by
  let _ := finiteMeasure_restrict_of_ne_top hΩ
  have hV_pos : 0 < (volume : Measure PlanarE2).real (Ω : Set PlanarE2) :=
    ENNReal.toReal_pos hΩ_pos.ne' hΩ
  have hnum_le : ∫ x in (Ω : Set PlanarE2), (1 - TauCeti.W1p.value φ x + eta) ≤
      (1 + eta) * (volume : Measure PlanarE2).real (Ω : Set PlanarE2) := by
    calc _ ≤ ∫ _ in (Ω : Set PlanarE2), (1 + eta) :=
          integral_mono_ae (integrable_one_sub_add_eta hΩ eta φ) (integrableOn_const hΩ)
            (hφ.mono fun _ hx ↦ by linarith)
      _ = (1 + eta) * (volume : Measure PlanarE2).real (Ω : Set PlanarE2) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hden_ge : delta * (volume : Measure PlanarE2).real (Ω : Set PlanarE2) ≤
      (Gc / cw) * (∫ x in (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient φ x‖ ^ 2) +
        ∫ _ in (Ω : Set PlanarE2), delta := by
    have hg_nn : 0 ≤ (Gc / cw) * ∫ x in (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient φ x‖ ^ 2 :=
      mul_nonneg (div_nonneg hGc hcw.le) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hdel : ∫ _ in (Ω : Set PlanarE2), delta =
        delta * (volume : Measure PlanarE2).real (Ω : Set PlanarE2) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    linarith
  rw [optimalGlobalXi_def]; apply Real.sqrt_le_sqrt
  calc ((Gc / cw) * ∫ x in (Ω : Set PlanarE2), (1 - TauCeti.W1p.value φ x + eta)) /
        ((Gc / cw) * (∫ x in (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient φ x‖ ^ 2) +
          ∫ _ in (Ω : Set PlanarE2), delta)
      ≤ ((Gc / cw) * ((1 + eta) * (volume : Measure PlanarE2).real (Ω : Set PlanarE2))) /
          (delta * (volume : Measure PlanarE2).real (Ω : Set PlanarE2)) :=
        div_le_div₀ (mul_nonneg (div_nonneg hGc hcw.le) (mul_nonneg (by linarith) hV_pos.le))
          (mul_le_mul_of_nonneg_left hnum_le (div_nonneg hGc hcw.le))
          (mul_pos hdelta hV_pos) hden_ge
    _ = Gc * (1 + eta) / (cw * delta) := by field_simp [hcw.ne', hdelta.ne', hV_pos.ne']

/-- Lower bound on `optimalGlobalXi` when `φ ≤ 1` almost everywhere and `∫_Ω ‖∇φ‖² ≤ G` on a
positive finite-volume domain. -/
theorem lower_le_optimalGlobalXi {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) (hΩ_pos : 0 < volume (Ω : Set PlanarE2))
    {Gc cw eta delta G : ℝ} (hGc : 0 ≤ Gc) (hcw : 0 < cw) (heta : 0 ≤ eta) (hdelta : 0 < delta)
    {φ : H1Space Ω}
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), TauCeti.W1p.value φ x ≤ 1)
    (hG : ∫ x in (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient φ x‖ ^ 2 ≤ G) :
    Real.sqrt (((Gc / cw) * eta * (volume : Measure PlanarE2).real (Ω : Set PlanarE2)) /
        ((Gc / cw) * G + delta * (volume : Measure PlanarE2).real (Ω : Set PlanarE2))) ≤
      optimalGlobalXi Ω Gc cw eta delta φ := by
  let _ := finiteMeasure_restrict_of_ne_top hΩ
  have hV_pos : 0 < (volume : Measure PlanarE2).real (Ω : Set PlanarE2) :=
    ENNReal.toReal_pos hΩ_pos.ne' hΩ
  have hnum_ge : eta * (volume : Measure PlanarE2).real (Ω : Set PlanarE2) ≤
      ∫ x in (Ω : Set PlanarE2), (1 - TauCeti.W1p.value φ x + eta) := by
    calc _ = ∫ _ in (Ω : Set PlanarE2), eta := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in (Ω : Set PlanarE2), (1 - TauCeti.W1p.value φ x + eta) :=
          integral_mono_ae (integrableOn_const hΩ) (integrable_one_sub_add_eta hΩ eta φ)
            (hφ.mono fun _ hx ↦ by linarith)
  have hdel : ∫ _ in (Ω : Set PlanarE2), delta =
      delta * (volume : Measure PlanarE2).real (Ω : Set PlanarE2) := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hden_le : (Gc / cw) * (∫ x in (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient φ x‖ ^ 2) +
      ∫ _ in (Ω : Set PlanarE2), delta ≤
      (Gc / cw) * G + delta * (volume : Measure PlanarE2).real (Ω : Set PlanarE2) := by
    have hmul := mul_le_mul_of_nonneg_left hG (div_nonneg hGc hcw.le); linarith
  have hden_pos : 0 < (Gc / cw) * (∫ x in (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient φ x‖ ^ 2) +
      ∫ _ in (Ω : Set PlanarE2), delta := by
    have hg_nn : 0 ≤ (Gc / cw) * ∫ x in (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient φ x‖ ^ 2 :=
      mul_nonneg (div_nonneg hGc hcw.le) (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith [mul_pos hdelta hV_pos]
  rw [optimalGlobalXi_def]; apply Real.sqrt_le_sqrt
  have hnum_mul : (Gc / cw) * eta * (volume : Measure PlanarE2).real (Ω : Set PlanarE2) ≤
      (Gc / cw) * ∫ x in (Ω : Set PlanarE2), (1 - TauCeti.W1p.value φ x + eta) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnum_ge (div_nonneg hGc hcw.le)
  have hnum_nn : 0 ≤ (Gc / cw) * ∫ x in (Ω : Set PlanarE2), (1 - TauCeti.W1p.value φ x + eta) :=
    (mul_nonneg (mul_nonneg (div_nonneg hGc hcw.le) heta) ENNReal.toReal_nonneg).trans hnum_mul
  exact div_le_div₀ hnum_nn hnum_mul hden_pos hden_le

end OptimalGlobalLengthScale

/-! ### Spatially Dependent Optimal Length Scale -/

section OptimalLocalLengthScale

/-- Spatially varying closed-form optimal length-scale field minimizing the three-field energy
density pointwise. -/
noncomputable def optimalLocalXi {Ω : Opens PlanarE2} (Gc cw eta : ℝ)
    (deltaField : PlanarE2 → ℝ) (φ : H1Space Ω) (x : PlanarE2) : ℝ :=
  Real.sqrt (((Gc / cw) * (1 - TauCeti.W1p.value φ x + eta)) /
    ((Gc / cw) * ‖TauCeti.W1p.gradient φ x‖ ^ 2 + deltaField x))

/-- Defining formula for `optimalLocalXi`. -/
theorem optimalLocalXi_def {Ω : Opens PlanarE2} (Gc cw eta : ℝ)
    (deltaField : PlanarE2 → ℝ) (φ : H1Space Ω) (x : PlanarE2) :
    optimalLocalXi Gc cw eta deltaField φ x =
      Real.sqrt (((Gc / cw) * (1 - TauCeti.W1p.value φ x + eta)) /
        ((Gc / cw) * ‖TauCeti.W1p.gradient φ x‖ ^ 2 + deltaField x)) := rfl

/-- Pointwise nonnegativity of `optimalLocalXi`. -/
theorem optimalLocalXi_nonneg {Ω : Opens PlanarE2} (Gc cw eta : ℝ)
    (deltaField : PlanarE2 → ℝ) (φ : H1Space Ω) (x : PlanarE2) :
    0 ≤ optimalLocalXi Gc cw eta deltaField φ x := Real.sqrt_nonneg _

/-- Pointwise strict positivity of `optimalLocalXi` when `Gc > 0`, `cw > 0`, `deltaField x > 0`,
and `φ x < 1 + eta`. -/
theorem optimalLocalXi_pos {Ω : Opens PlanarE2} {Gc cw eta : ℝ}
    (hGc : 0 < Gc) (hcw : 0 < cw) {deltaField : PlanarE2 → ℝ} {φ : H1Space Ω} {x : PlanarE2}
    (hdelta : 0 < deltaField x) (hφ : TauCeti.W1p.value φ x < 1 + eta) :
    0 < optimalLocalXi Gc cw eta deltaField φ x := by
  rw [optimalLocalXi_def]
  exact Real.sqrt_pos.mpr (div_pos (mul_pos (div_pos hGc hcw) (by linarith))
    (add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg hGc.le hcw.le) (sq_nonneg _)) hdelta))

/-- Pointwise stationarity `localXiDerivDensity = 0` at `optimalLocalXi`. -/
theorem localXiDerivDensity_optimalLocalXi_eq_zero {Ω : Opens PlanarE2} {Gc cw eta : ℝ}
    (hGc : 0 < Gc) (hcw : 0 < cw) {deltaField : PlanarE2 → ℝ} {φ : H1Space Ω} {x : PlanarE2}
    (hdelta : 0 < deltaField x) (hφ : TauCeti.W1p.value φ x < 1 + eta) :
    localXiDerivDensity Gc cw eta (deltaField x)
      (optimalLocalXi Gc cw eta deltaField φ x)
      (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x) = 0 := by
  let n : ℝ := (Gc / cw) * (1 - TauCeti.W1p.value φ x + eta)
  let d : ℝ := (Gc / cw) * ‖TauCeti.W1p.gradient φ x‖ ^ 2 + deltaField x
  have hn : 0 < n := mul_pos (div_pos hGc hcw) (by linarith)
  have hd : 0 < d :=
    add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg hGc.le hcw.le) (sq_nonneg _)) hdelta
  have hsq : optimalLocalXi Gc cw eta deltaField φ x ^ 2 = n / d :=
    Real.sq_sqrt (div_nonneg hn.le hd.le)
  rw [localXiDerivDensity_def]
  have hrew : (Gc / cw) * (-(1 - TauCeti.W1p.value φ x + eta) /
      optimalLocalXi Gc cw eta deltaField φ x ^ 2 + ‖TauCeti.W1p.gradient φ x‖ ^ 2) +
      deltaField x = -n / optimalLocalXi Gc cw eta deltaField φ x ^ 2 + d := by
    simp only [n, d]; ring
  rw [hrew, hsq, neg_div, div_div_eq_mul_div, mul_div_cancel_left₀ d hn.ne', neg_add_cancel]

/-- Vanishing of the integrated variation `localXiVariation` at `optimalLocalXi` when
`deltaField > 0` and `φ < 1 + eta` almost everywhere on `Ω`. -/
theorem localXiVariation_optimalLocalXi_eq_zero {Ω : Opens PlanarE2} {Gc cw eta : ℝ}
    (hGc : 0 < Gc) (hcw : 0 < cw) {deltaField : PlanarE2 → ℝ} {φ : H1Space Ω}
    (hdelta : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), 0 < deltaField x)
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), TauCeti.W1p.value φ x < 1 + eta) :
    localXiVariation Gc cw eta deltaField (optimalLocalXi Gc cw eta deltaField φ) φ = 0 := by
  rw [localXiVariation_def]
  have h0 : (fun x ↦ localXiDerivDensity Gc cw eta (deltaField x)
      (optimalLocalXi Gc cw eta deltaField φ x)
      (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x)) =ᵐ[volume.restrict
      (Ω : Set PlanarE2)] fun _ ↦ 0 :=
    hdelta.mp (hφ.mono fun _ hφx hdx ↦ localXiDerivDensity_optimalLocalXi_eq_zero hGc hcw hdx hφx)
  rw [integral_congr_ae h0, integral_zero]

/-- Vanishing of the directional Gateaux variation `localXiDirVariation` at `optimalLocalXi`
along every perturbation field `ζ` when `deltaField > 0` and `φ < 1 + eta` almost everywhere. -/
theorem localXiDirVariation_optimalLocalXi_eq_zero {Ω : Opens PlanarE2} {Gc cw eta : ℝ}
    (hGc : 0 < Gc) (hcw : 0 < cw) {deltaField : PlanarE2 → ℝ} (ζ : PlanarE2 → ℝ) {φ : H1Space Ω}
    (hdelta : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), 0 < deltaField x)
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), TauCeti.W1p.value φ x < 1 + eta) :
    localXiDirVariation Gc cw eta deltaField (optimalLocalXi Gc cw eta deltaField φ) ζ φ = 0 := by
  rw [localXiDirVariation_def]
  have h0 : (fun x ↦ localXiDerivDensity Gc cw eta (deltaField x)
      (optimalLocalXi Gc cw eta deltaField φ x)
      (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x) * ζ x) =ᵐ[volume.restrict
      (Ω : Set PlanarE2)] fun _ ↦ 0 :=
    hdelta.mp (hφ.mono fun x hφx hdx ↦
      mul_eq_zero_of_left (localXiDerivDensity_optimalLocalXi_eq_zero hGc hcw hdx hφx) (ζ x))
  rw [integral_congr_ae h0, integral_zero]

/-- Pointwise uniqueness of the positive critical point of `localXiDerivDensity`: any `xi > 0`
satisfying `localXiDerivDensity = 0` at `x` coincides with `optimalLocalXi` whenever either
`φ x < 1 + eta` or `(Gc / cw) * ‖∇φ x‖² + deltaField x > 0`. -/
theorem eq_optimalLocalXi_of_localXiDerivDensity_eq_zero {Ω : Opens PlanarE2}
    {Gc cw eta xi : ℝ} (hGc : 0 < Gc) (hcw : 0 < cw) (hxi : 0 < xi)
    {deltaField : PlanarE2 → ℝ} {φ : H1Space Ω} {x : PlanarE2}
    (hpos : TauCeti.W1p.value φ x < 1 + eta ∨
      0 < (Gc / cw) * ‖TauCeti.W1p.gradient φ x‖ ^ 2 + deltaField x)
    (hcrit : localXiDerivDensity Gc cw eta (deltaField x) xi
      (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x) = 0) :
    xi = optimalLocalXi Gc cw eta deltaField φ x := by
  let n : ℝ := (Gc / cw) * (1 - TauCeti.W1p.value φ x + eta)
  let d : ℝ := (Gc / cw) * ‖TauCeti.W1p.gradient φ x‖ ^ 2 + deltaField x
  have hrew : localXiDerivDensity Gc cw eta (deltaField x) xi
      (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x) = -n / xi ^ 2 + d := by
    rw [localXiDerivDensity_def]; simp only [n, d]; ring
  rw [hrew] at hcrit
  have h1 : n / xi ^ 2 = d := by linarith [show -n / xi ^ 2 = -(n / xi ^ 2) by ring]
  have hd : 0 < d := by
    rcases hpos with hφ | hd
    · rw [← h1]
      exact div_pos (mul_pos (div_pos hGc hcw) (by linarith)) (sq_pos_of_pos hxi)
    · exact hd
  have h2 : n = d * xi ^ 2 := (div_eq_iff (sq_pos_of_pos hxi).ne').mp h1
  have hsq : xi ^ 2 = n / d := (eq_div_iff hd.ne').mpr (by linarith [h2])
  rw [optimalLocalXi_def, ← hsq, Real.sqrt_sq hxi.le]

/-- Specialization of `eq_optimalLocalXi_of_localXiDerivDensity_eq_zero` to the positive-penalty
regime `deltaField x > 0` with `Gc > 0` and `cw > 0`. -/
theorem eq_optimalLocalXi_of_localXiDerivDensity_eq_zero_of_delta_pos {Ω : Opens PlanarE2}
    {Gc cw eta xi : ℝ} (hGc : 0 < Gc) (hcw : 0 < cw) (hxi : 0 < xi)
    {deltaField : PlanarE2 → ℝ} {φ : H1Space Ω} {x : PlanarE2} (hdelta : 0 < deltaField x)
    (hcrit : localXiDerivDensity Gc cw eta (deltaField x) xi
      (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x) = 0) :
    xi = optimalLocalXi Gc cw eta deltaField φ x :=
  eq_optimalLocalXi_of_localXiDerivDensity_eq_zero hGc hcw hxi
    (Or.inr (add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg hGc.le hcw.le) (sq_nonneg _))
      hdelta)) hcrit

/-- Exact pointwise quadratic energy-excess identity for the local length-scale integrand. -/
theorem threeFieldXiIntegrand_sub {Ω : Opens PlanarE2} {Gc cw eta xi : ℝ}
    (hGc : 0 < Gc) (hcw : 0 < cw) (hxi : 0 < xi) {deltaField : PlanarE2 → ℝ}
    {φ : H1Space Ω} {x : PlanarE2} (hdelta : 0 < deltaField x)
    (hφ : TauCeti.W1p.value φ x < 1 + eta) :
    (threeFieldSurfaceIntegrand Gc cw eta xi
        (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x) + deltaField x * xi) -
      (threeFieldSurfaceIntegrand Gc cw eta (optimalLocalXi Gc cw eta deltaField φ x)
        (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x) +
        deltaField x * optimalLocalXi Gc cw eta deltaField φ x) =
      ((Gc / cw) * ‖TauCeti.W1p.gradient φ x‖ ^ 2 + deltaField x) *
        (xi - optimalLocalXi Gc cw eta deltaField φ x) ^ 2 / xi := by
  let n : ℝ := (Gc / cw) * (1 - TauCeti.W1p.value φ x + eta)
  let d : ℝ := (Gc / cw) * ‖TauCeti.W1p.gradient φ x‖ ^ 2 + deltaField x
  let ξs : ℝ := optimalLocalXi Gc cw eta deltaField φ x
  have hopt : 0 < ξs := optimalLocalXi_pos hGc hcw hdelta hφ
  have hd : 0 < d :=
    add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg hGc.le hcw.le) (sq_nonneg _)) hdelta
  have hsq : ξs ^ 2 = n / d :=
    Real.sq_sqrt (div_nonneg (mul_pos (div_pos hGc hcw) (by linarith)).le hd.le)
  have hnd : n = d * ξs ^ 2 := by have := (eq_div_iff hd.ne').mp hsq; linarith
  have hexpand (r : ℝ) :
      threeFieldSurfaceIntegrand Gc cw eta r (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x) +
        deltaField x * r = n / r + d * r := by
    rw [threeFieldSurfaceIntegrand_def]; simp only [n, d]; ring
  change (threeFieldSurfaceIntegrand Gc cw eta xi
      (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x) + deltaField x * xi) -
    (threeFieldSurfaceIntegrand Gc cw eta ξs
      (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x) + deltaField x * ξs) =
    d * (xi - ξs) ^ 2 / xi
  rw [hexpand xi, hexpand ξs, hnd]; field_simp [hxi.ne', hopt.ne']; ring

/-- Pointwise global minimization of the three-field surface and penalty integrand at
`optimalLocalXi` over all `xi > 0`. -/
theorem threeFieldXiIntegrand_optimalLocalXi_le {Ω : Opens PlanarE2} {Gc cw eta xi : ℝ}
    (hGc : 0 < Gc) (hcw : 0 < cw) (hxi : 0 < xi) {deltaField : PlanarE2 → ℝ}
    {φ : H1Space Ω} {x : PlanarE2} (hdelta : 0 < deltaField x)
    (hφ : TauCeti.W1p.value φ x < 1 + eta) :
    threeFieldSurfaceIntegrand Gc cw eta (optimalLocalXi Gc cw eta deltaField φ x)
        (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x) +
      deltaField x * optimalLocalXi Gc cw eta deltaField φ x ≤
      threeFieldSurfaceIntegrand Gc cw eta xi
        (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x) + deltaField x * xi := by
  have hsub := threeFieldXiIntegrand_sub hGc hcw hxi hdelta hφ
  have hd : 0 < (Gc / cw) * ‖TauCeti.W1p.gradient φ x‖ ^ 2 + deltaField x :=
    add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg hGc.le hcw.le) (sq_nonneg _)) hdelta
  have hnn : 0 ≤ ((Gc / cw) * ‖TauCeti.W1p.gradient φ x‖ ^ 2 + deltaField x) *
      (xi - optimalLocalXi Gc cw eta deltaField φ x) ^ 2 / xi :=
    div_nonneg (mul_nonneg hd.le (sq_nonneg _)) hxi.le
  linarith

/-- Strict pointwise minimization of the three-field surface and penalty integrand at
`optimalLocalXi` over all `xi > 0` distinct from `optimalLocalXi`. -/
theorem threeFieldXiIntegrand_optimalLocalXi_lt {Ω : Opens PlanarE2} {Gc cw eta xi : ℝ}
    (hGc : 0 < Gc) (hcw : 0 < cw) (hxi : 0 < xi) {deltaField : PlanarE2 → ℝ}
    {φ : H1Space Ω} {x : PlanarE2} (hdelta : 0 < deltaField x)
    (hφ : TauCeti.W1p.value φ x < 1 + eta)
    (hne : xi ≠ optimalLocalXi Gc cw eta deltaField φ x) :
    threeFieldSurfaceIntegrand Gc cw eta (optimalLocalXi Gc cw eta deltaField φ x)
        (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x) +
      deltaField x * optimalLocalXi Gc cw eta deltaField φ x <
      threeFieldSurfaceIntegrand Gc cw eta xi
        (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x) + deltaField x * xi := by
  have hsub := threeFieldXiIntegrand_sub hGc hcw hxi hdelta hφ
  have hd : 0 < (Gc / cw) * ‖TauCeti.W1p.gradient φ x‖ ^ 2 + deltaField x :=
    add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg hGc.le hcw.le) (sq_nonneg _)) hdelta
  have hpos : 0 < ((Gc / cw) * ‖TauCeti.W1p.gradient φ x‖ ^ 2 + deltaField x) *
      (xi - optimalLocalXi Gc cw eta deltaField φ x) ^ 2 / xi :=
    div_pos (mul_pos hd (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) hxi
  linarith

/-- Pointwise upper bound `optimalLocalXi ≤ √(Gc * (1 + eta) / (cw * deltaField x))`
when `0 ≤ φ x`. -/
theorem optimalLocalXi_le_upper {Ω : Opens PlanarE2} {Gc cw eta : ℝ}
    (hGc : 0 ≤ Gc) (hcw : 0 < cw) (heta : 0 ≤ eta) {deltaField : PlanarE2 → ℝ}
    {φ : H1Space Ω} {x : PlanarE2} (hdelta : 0 < deltaField x)
    (hφ : 0 ≤ TauCeti.W1p.value φ x) :
    optimalLocalXi Gc cw eta deltaField φ x ≤
      Real.sqrt (Gc * (1 + eta) / (cw * deltaField x)) := by
  rw [optimalLocalXi_def]; apply Real.sqrt_le_sqrt
  have hd_ge : deltaField x ≤ (Gc / cw) * ‖TauCeti.W1p.gradient φ x‖ ^ 2 + deltaField x := by
    linarith [mul_nonneg (div_nonneg hGc hcw.le) (sq_nonneg (‖TauCeti.W1p.gradient φ x‖))]
  calc ((Gc / cw) * (1 - TauCeti.W1p.value φ x + eta)) /
        ((Gc / cw) * ‖TauCeti.W1p.gradient φ x‖ ^ 2 + deltaField x)
      ≤ ((Gc / cw) * (1 + eta)) / deltaField x :=
        div_le_div₀ (mul_nonneg (div_nonneg hGc hcw.le) (by linarith))
          (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hGc hcw.le)) hdelta hd_ge
    _ = Gc * (1 + eta) / (cw * deltaField x) := by field_simp [hcw.ne', hdelta.ne']

/-- Pointwise lower bound on `optimalLocalXi` when `φ x ≤ 1` and `deltaField x > 0`. -/
theorem lower_le_optimalLocalXi {Ω : Opens PlanarE2} {Gc cw eta : ℝ}
    (hGc : 0 ≤ Gc) (hcw : 0 < cw) {deltaField : PlanarE2 → ℝ}
    {φ : H1Space Ω} {x : PlanarE2} (hdelta : 0 < deltaField x)
    (hφ : TauCeti.W1p.value φ x ≤ 1) :
    Real.sqrt (((Gc / cw) * eta) /
        ((Gc / cw) * ‖TauCeti.W1p.gradient φ x‖ ^ 2 + deltaField x)) ≤
      optimalLocalXi Gc cw eta deltaField φ x := by
  rw [optimalLocalXi_def]; apply Real.sqrt_le_sqrt
  have hd_pos : 0 < (Gc / cw) * ‖TauCeti.W1p.gradient φ x‖ ^ 2 + deltaField x :=
    add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg hGc hcw.le) (sq_nonneg _)) hdelta
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hGc hcw.le)) hd_pos.le

/-- Global energy minimization by `optimalLocalXi`: for `0 ≤ φ ≤ 1` almost everywhere on a
finite-volume domain, `optimalLocalXi` yields lower or equal total energy than any measurable
length-scale field `xiField` bounded in `[m, M]` (`0 < m`). -/
theorem threeFieldTotalEnergy_optimalLocalXi_le {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) (μ α β κ : ℝ) {Gc cw eta delta m M : ℝ}
    (hGc : 0 < Gc) (hcw : 0 < cw) (heta : 0 < eta) (hdelta : 0 < delta) (hm : 0 < m)
    (Φ φ : H1Space Ω) {xiField : PlanarE2 → ℝ}
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), TauCeti.W1p.value φ x ∈ Set.Icc 0 1)
    (hxi_meas : AEStronglyMeasurable xiField (volume.restrict (Ω : Set PlanarE2)))
    (hxi_bounds : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), xiField x ∈ Set.Icc m M) :
    threeFieldTotalEnergy μ α β κ Gc cw eta delta Φ φ
        (optimalLocalXi Gc cw eta (fun _ ↦ delta) φ) ≤
      threeFieldTotalEnergy μ α β κ Gc cw eta delta Φ φ xiField := by
  let ν : Measure PlanarE2 := volume.restrict (Ω : Set PlanarE2)
  let _ := finiteMeasure_restrict_of_ne_top hΩ
  let ξs : PlanarE2 → ℝ := optimalLocalXi Gc cw eta (fun _ ↦ delta) φ
  let U : ℝ := Real.sqrt (Gc * (1 + eta) / (cw * delta))
  have hφm := (Lp.memLp (TauCeti.W1p.value φ)).aestronglyMeasurable.aemeasurable
  have hgm := ((Lp.memLp (TauCeti.W1p.gradient φ)).aestronglyMeasurable.norm.pow 2).aemeasurable
  have hξs_meas : AEStronglyMeasurable ξs ν :=
    (((aemeasurable_const.mul ((aemeasurable_const.sub hφm).add
      aemeasurable_const)).div ((aemeasurable_const.mul hgm).add
      aemeasurable_const)).sqrt).aestronglyMeasurable
  have hP_lhs : Integrable (fun x ↦ delta * ξs x) ν := by
    refine (integrableOn_const hΩ : Integrable (fun _ : PlanarE2 ↦ delta * U) ν).mono'
      (hξs_meas.const_mul delta) ?_
    filter_upwards [hφ] with x hxφ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hdelta.le (optimalLocalXi_nonneg _ _ _ _ _ _))]
    exact mul_le_mul_of_nonneg_left
      (optimalLocalXi_le_upper hGc.le hcw heta.le hdelta hxφ.1) hdelta.le
  have hS_lhs : Integrable (fun x ↦ threeFieldSurfaceIntegrand Gc cw eta (ξs x)
      (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x)) ν := by
    have h1 : Integrable (fun x ↦ (Gc / cw) * ((1 - TauCeti.W1p.value φ x + eta) / ξs x)) ν := by
      have hae_eq : (fun x ↦ (Gc / cw) * ((1 - TauCeti.W1p.value φ x + eta) / ξs x)) =ᵐ[ν]
          fun x ↦ Real.sqrt (((Gc / cw) * (1 - TauCeti.W1p.value φ x + eta)) *
            ((Gc / cw) * ‖TauCeti.W1p.gradient φ x‖ ^ 2 + delta)) := by
        filter_upwards [hφ] with x hxφ
        have hpos := optimalLocalXi_pos hGc hcw hdelta (by linarith [hxφ.2] :
          TauCeti.W1p.value φ x < 1 + eta) (deltaField := fun _ ↦ delta)
        let n : ℝ := (Gc / cw) * (1 - TauCeti.W1p.value φ x + eta)
        let d : ℝ := (Gc / cw) * ‖TauCeti.W1p.gradient φ x‖ ^ 2 + delta
        have hn : 0 < n := mul_pos (div_pos hGc hcw) (by linarith [hxφ.2])
        have hd : 0 < d :=
          add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg hGc.le hcw.le) (sq_nonneg _)) hdelta
        have hξs_sq : ξs x ^ 2 = n / d := Real.sq_sqrt (div_nonneg hn.le hd.le)
        have hsq_eq : (n / ξs x) ^ 2 = (Real.sqrt (n * d)) ^ 2 := by
          rw [div_pow, hξs_sq, Real.sq_sqrt (mul_nonneg hn.le hd.le)]; field_simp [hd.ne']
        have hrew : (Gc / cw) * ((1 - TauCeti.W1p.value φ x + eta) / ξs x) = n / ξs x := by
          simp only [n]; ring
        rw [hrew]
        exact (sq_eq_sq₀ (div_nonneg hn.le hpos.le) (Real.sqrt_nonneg _)).mp hsq_eq
      have hsq_int : Integrable (fun x ↦ ((Gc / cw) * (1 + eta)) *
          ((Gc / cw) * ‖TauCeti.W1p.gradient φ x‖ ^ 2 + delta)) ν :=
        (((Lp.memLp (TauCeti.W1p.gradient φ)).norm.integrable_sq.const_mul (Gc / cw)).add
          (integrableOn_const hΩ)).const_mul ((Gc / cw) * (1 + eta))
      have hdom_int : Integrable (fun x ↦ Real.sqrt (((Gc / cw) * (1 + eta)) *
          ((Gc / cw) * ‖TauCeti.W1p.gradient φ x‖ ^ 2 + delta))) ν := by
        refine (hsq_int.add
          (integrableOn_const hΩ : Integrable (fun _ : PlanarE2 ↦ (1 : ℝ)) ν)).mono'
          ((aemeasurable_const.mul ((aemeasurable_const.mul hgm).add
            aemeasurable_const)).sqrt).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        set y : ℝ := Real.sqrt (((Gc / cw) * (1 + eta)) *
          ((Gc / cw) * ‖TauCeti.W1p.gradient φ x‖ ^ 2 + delta))
        nlinarith [sq_nonneg (y - 1),
          (Real.sq_sqrt (by positivity) : y ^ 2 =
            ((Gc / cw) * (1 + eta)) * ((Gc / cw) * ‖TauCeti.W1p.gradient φ x‖ ^ 2 + delta))]
      refine hdom_int.mono' ((((aemeasurable_const.sub hφm).add aemeasurable_const).div
        hξs_meas.aemeasurable).const_mul (Gc / cw)).aestronglyMeasurable ?_
      filter_upwards [hae_eq, hφ] with x hxeq hxφ
      rw [hxeq, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith [hxφ.1]) (div_nonneg hGc.le hcw.le))
        (by positivity))
    have h2 : Integrable (fun x ↦ (Gc / cw) * (ξs x * ‖TauCeti.W1p.gradient φ x‖ ^ 2)) ν := by
      refine ((Lp.memLp (TauCeti.W1p.gradient φ)).norm.integrable_sq.const_mul
          ((Gc / cw) * U)).mono'
        (aemeasurable_const.mul (hξs_meas.aemeasurable.mul hgm)).aestronglyMeasurable ?_
      filter_upwards [hφ] with x hxφ
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg hGc.le hcw.le)
        (mul_nonneg (optimalLocalXi_nonneg _ _ _ _ _ _) (sq_nonneg _))), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (optimalLocalXi_le_upper hGc.le hcw heta.le hdelta hxφ.1) (sq_nonneg _))
        (div_nonneg hGc.le hcw.le)
    refine (h1.add h2).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, threeFieldSurfaceIntegrand_def]; ring
  have hP_rhs : Integrable (fun x ↦ delta * xiField x) ν := by
    refine Integrable.of_bound (hxi_meas.const_mul delta) (delta * max M 0) ?_
    filter_upwards [hxi_bounds] with x hxxi
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hdelta.le (hm.le.trans hxxi.1))]
    exact mul_le_mul_of_nonneg_left (hxxi.2.trans (le_max_left M 0)) hdelta.le
  have hS_rhs : Integrable (fun x ↦ threeFieldSurfaceIntegrand Gc cw eta (xiField x)
      (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x)) ν := by
    have hS1 : Integrable (fun x ↦ (Gc / cw) *
        ((1 - TauCeti.W1p.value φ x + eta) / xiField x)) ν := by
      refine Integrable.of_bound ((aemeasurable_const.mul (((aemeasurable_const.sub hφm).add
        aemeasurable_const).div hxi_meas.aemeasurable)).aestronglyMeasurable)
        ((Gc / cw) * ((1 + eta) / m)) ?_
      filter_upwards [hφ, hxi_bounds] with x hxφ hxxi
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg hGc.le hcw.le)
        (div_nonneg (by linarith [hxφ.2]) (hm.trans_le hxxi.1).le))]
      exact mul_le_mul_of_nonneg_left
        (div_le_div₀ (by linarith) (by linarith [hxφ.1]) hm hxxi.1) (div_nonneg hGc.le hcw.le)
    have hS2 : Integrable (fun x ↦ (Gc / cw) *
        (xiField x * ‖TauCeti.W1p.gradient φ x‖ ^ 2)) ν := by
      refine ((Lp.memLp (TauCeti.W1p.gradient φ)).norm.integrable_sq.const_mul
        ((Gc / cw) * max M 0)).mono'
        (aemeasurable_const.mul (hxi_meas.aemeasurable.mul hgm)).aestronglyMeasurable ?_
      filter_upwards [hxi_bounds] with x hxxi
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg hGc.le hcw.le)
        (mul_nonneg (hm.le.trans hxxi.1) (sq_nonneg _))), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hxxi.2.trans (le_max_left M 0)) (sq_nonneg _))
        (div_nonneg hGc.le hcw.le)
    refine (hS1.add hS2).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, threeFieldSurfaceIntegrand_def]; ring
  have hae_le : (fun x ↦ threeFieldSurfaceIntegrand Gc cw eta (ξs x)
      (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x) + delta * ξs x) ≤ᵐ[ν]
      fun x ↦ threeFieldSurfaceIntegrand Gc cw eta (xiField x)
        (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x) + delta * xiField x := by
    filter_upwards [hφ, hxi_bounds] with x hxφ hxxi
    exact threeFieldXiIntegrand_optimalLocalXi_le hGc hcw (hm.trans_le hxxi.1)
      (deltaField := fun _ ↦ delta) hdelta (by linarith [hxφ.2])
  rw [threeFieldTotalEnergy_def, threeFieldTotalEnergy_def, add_assoc, add_assoc,
    ← integral_add hS_lhs hP_lhs, ← integral_add hS_rhs hP_rhs]
  exact add_le_add_right (integral_mono_ae (hS_lhs.add hP_lhs) (hS_rhs.add hP_rhs) hae_le) _

/-- The spatially adaptive field `optimalLocalXi` achieves lower or equal total energy than any
spatially constant length scale `ξ > 0` when `0 ≤ φ ≤ 1` almost everywhere on a finite-volume
domain. -/
theorem threeFieldTotalEnergy_optimalLocalXi_le_const {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) (μ α β κ : ℝ) {Gc cw eta delta ξ : ℝ}
    (hGc : 0 < Gc) (hcw : 0 < cw) (heta : 0 < eta) (hdelta : 0 < delta) (hξ : 0 < ξ)
    (Φ φ : H1Space Ω)
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), TauCeti.W1p.value φ x ∈ Set.Icc 0 1) :
    threeFieldTotalEnergy μ α β κ Gc cw eta delta Φ φ
        (optimalLocalXi Gc cw eta (fun _ ↦ delta) φ) ≤
      threeFieldTotalEnergy μ α β κ Gc cw eta delta Φ φ (fun _ ↦ ξ) :=
  threeFieldTotalEnergy_optimalLocalXi_le hΩ μ α β κ hGc hcw heta hdelta hξ Φ φ hφ
    aestronglyMeasurable_const (ae_of_all _ fun _ ↦ ⟨le_rfl, le_rfl⟩)

/-- Antitonicity of `optimalLocalXi` with respect to the phase-field gradient norm `‖∇φ‖` and
value `φ`: larger gradient norm or larger `φ ≤ 1` yields a smaller local length scale. -/
theorem optimalLocalXi_anti_gradNorm {Ω : Opens PlanarE2} {Gc cw eta : ℝ}
    (hGc : 0 ≤ Gc) (hcw : 0 < cw) (heta : 0 ≤ eta) {deltaField : PlanarE2 → ℝ}
    {φ₁ φ₂ : H1Space Ω} {x : PlanarE2} (hdelta : 0 < deltaField x)
    (hφ₂ : TauCeti.W1p.value φ₂ x ≤ 1)
    (hφ_le : TauCeti.W1p.value φ₁ x ≤ TauCeti.W1p.value φ₂ x)
    (hg_le : ‖TauCeti.W1p.gradient φ₁ x‖ ≤ ‖TauCeti.W1p.gradient φ₂ x‖) :
    optimalLocalXi Gc cw eta deltaField φ₂ x ≤ optimalLocalXi Gc cw eta deltaField φ₁ x := by
  rw [optimalLocalXi_def, optimalLocalXi_def]; apply Real.sqrt_le_sqrt
  have hden1 : 0 < (Gc / cw) * ‖TauCeti.W1p.gradient φ₁ x‖ ^ 2 + deltaField x :=
    add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg hGc hcw.le) (sq_nonneg _)) hdelta
  have hsq : ‖TauCeti.W1p.gradient φ₁ x‖ ^ 2 ≤ ‖TauCeti.W1p.gradient φ₂ x‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (TauCeti.W1p.gradient φ₁ x)]) hg_le
  exact div_le_div₀ (mul_nonneg (div_nonneg hGc hcw.le) (by linarith))
    (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hGc hcw.le)) hden1
    (by nlinarith [div_nonneg hGc hcw.le])

/-- Spatial localization of `optimalLocalXi` across two points `x₁, x₂` with equal phase-field
value and penalty parameter: larger gradient norm at `x₂` yields a smaller local length scale. -/
theorem optimalLocalXi_anti_gradNorm_same_phi {Ω : Opens PlanarE2} {Gc cw eta : ℝ}
    (hGc : 0 ≤ Gc) (hcw : 0 < cw) (heta : 0 ≤ eta) {deltaField : PlanarE2 → ℝ}
    {φ : H1Space Ω} {x₁ x₂ : PlanarE2} (hdelta : 0 < deltaField x₁)
    (hdelta_eq : deltaField x₁ = deltaField x₂)
    (hφ_eq : TauCeti.W1p.value φ x₁ = TauCeti.W1p.value φ x₂)
    (hφ₂ : TauCeti.W1p.value φ x₂ ≤ 1)
    (hg_le : ‖TauCeti.W1p.gradient φ x₁‖ ≤ ‖TauCeti.W1p.gradient φ x₂‖) :
    optimalLocalXi Gc cw eta deltaField φ x₂ ≤ optimalLocalXi Gc cw eta deltaField φ x₁ := by
  rw [optimalLocalXi_def, optimalLocalXi_def]; apply Real.sqrt_le_sqrt; rw [← hdelta_eq, ← hφ_eq]
  have hden1 : 0 < (Gc / cw) * ‖TauCeti.W1p.gradient φ x₁‖ ^ 2 + deltaField x₁ :=
    add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg hGc hcw.le) (sq_nonneg _)) hdelta
  have hsq : ‖TauCeti.W1p.gradient φ x₁‖ ^ 2 ≤ ‖TauCeti.W1p.gradient φ x₂‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (TauCeti.W1p.gradient φ x₁)]) hg_le
  exact div_le_div_of_nonneg_left
    (mul_nonneg (div_nonneg hGc hcw.le) (by linarith [hφ_eq ▸ hφ₂])) hden1
    (by nlinarith [div_nonneg hGc hcw.le])

end OptimalLocalLengthScale

/-! ### Closed-Form Evaluation Witnesses on `unitSquareOpen` -/

section UnitSquareWitnesses

/-- Closed-form evaluation of `optimalGlobalXi` on `unitSquareOpen` for the undamaged phase
field `φ = 1`. -/
theorem optimalGlobalXi_unitSquareOpen_const_one {Gc cw eta delta : ℝ}
    (hcw : 0 < cw) (hdelta : 0 < delta) :
    let _ : IsFiniteMeasure (volume.restrict (unitSquareOpen : Set PlanarE2)) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_unitSquareOpen_eq_one]; exact ENNReal.one_lt_top⟩
    optimalGlobalXi unitSquareOpen Gc cw eta delta (TauCeti.W1p.const 1) =
      Real.sqrt (Gc * eta / (cw * delta)) := by
  intro _
  have hreal_vol : (volume : Measure PlanarE2).real (unitSquareOpen : Set PlanarE2) = 1 := by
    rw [Measure.real_def, volume_unitSquareOpen_eq_one, ENNReal.toReal_one]
  have hconst1 : (TauCeti.W1p.value (TauCeti.W1p.const 1 : H1Space unitSquareOpen) :
      PlanarE2 → ℝ) =ᵐ[volume.restrict (unitSquareOpen : Set PlanarE2)] fun _ ↦ 1 := by
    rw [TauCeti.W1p.value_const]
    exact Lp.coeFn_const 2 (volume.restrict (unitSquareOpen : Set PlanarE2)) (1 : ℝ)
  have hgrad0 : (TauCeti.W1p.gradient (TauCeti.W1p.const 1 : H1Space unitSquareOpen) :
      PlanarE2 → PlanarE2) =ᵐ[volume.restrict (unitSquareOpen : Set PlanarE2)] fun _ ↦ 0 := by
    rw [TauCeti.W1p.gradient_const]
    exact Lp.coeFn_zero PlanarE2 2 (volume.restrict (unitSquareOpen : Set PlanarE2))
  have hnum : ∫ x in (unitSquareOpen : Set PlanarE2),
      (1 - (TauCeti.W1p.value (TauCeti.W1p.const 1 : H1Space unitSquareOpen)) x + eta) = eta := by
    have hae : (fun x ↦ 1 - (TauCeti.W1p.value (TauCeti.W1p.const 1 :
        H1Space unitSquareOpen)) x + eta) =ᵐ[volume.restrict (unitSquareOpen : Set PlanarE2)]
        fun _ ↦ eta := hconst1.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx]; ring
    rw [integral_congr_ae hae, setIntegral_const, hreal_vol, smul_eq_mul, one_mul]
  have hgrad_int : ∫ x in (unitSquareOpen : Set PlanarE2),
      ‖(TauCeti.W1p.gradient (TauCeti.W1p.const 1 : H1Space unitSquareOpen)) x‖ ^ 2 = 0 := by
    have hae : (fun x ↦ ‖(TauCeti.W1p.gradient (TauCeti.W1p.const 1 :
        H1Space unitSquareOpen)) x‖ ^ 2) =ᵐ[volume.restrict (unitSquareOpen : Set PlanarE2)]
        fun _ ↦ (0 : ℝ) :=
      hgrad0.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx, norm_zero, zero_pow two_ne_zero]
    rw [integral_congr_ae hae, integral_zero]
  have hdel : ∫ _ in (unitSquareOpen : Set PlanarE2), delta = delta := by
    rw [setIntegral_const, hreal_vol, smul_eq_mul, one_mul]
  rw [optimalGlobalXi_def, hnum, hgrad_int, hdel, mul_zero, zero_add]
  congr 1; field_simp [hcw.ne', hdelta.ne']

/-- Almost-everywhere closed-form evaluation of `optimalLocalXi` on `unitSquareOpen` for the
undamaged phase field `φ = 1` with constant penalty `delta`. -/
theorem optimalLocalXi_unitSquareOpen_const_one {Gc cw eta delta : ℝ}
    (hcw : 0 < cw) (hdelta : 0 < delta) :
    let _ : IsFiniteMeasure (volume.restrict (unitSquareOpen : Set PlanarE2)) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_unitSquareOpen_eq_one]; exact ENNReal.one_lt_top⟩
    optimalLocalXi Gc cw eta (fun _ ↦ delta) (TauCeti.W1p.const 1 : H1Space unitSquareOpen) =ᵐ[
      volume.restrict (unitSquareOpen : Set PlanarE2)]
      fun _ ↦ Real.sqrt (Gc * eta / (cw * delta)) := by
  intro _
  have hconst1 : (TauCeti.W1p.value (TauCeti.W1p.const 1 : H1Space unitSquareOpen) :
      PlanarE2 → ℝ) =ᵐ[volume.restrict (unitSquareOpen : Set PlanarE2)] fun _ ↦ 1 := by
    rw [TauCeti.W1p.value_const]
    exact Lp.coeFn_const 2 (volume.restrict (unitSquareOpen : Set PlanarE2)) (1 : ℝ)
  have hgrad0 : (TauCeti.W1p.gradient (TauCeti.W1p.const 1 : H1Space unitSquareOpen) :
      PlanarE2 → PlanarE2) =ᵐ[volume.restrict (unitSquareOpen : Set PlanarE2)] fun _ ↦ 0 := by
    rw [TauCeti.W1p.gradient_const]
    exact Lp.coeFn_zero PlanarE2 2 (volume.restrict (unitSquareOpen : Set PlanarE2))
  filter_upwards [hconst1, hgrad0] with x hx1 hxg0
  rw [optimalLocalXi_def, hx1, hxg0, sub_self, zero_add, norm_zero, zero_pow two_ne_zero, mul_zero,
    zero_add]
  congr 1; field_simp [hcw.ne', hdelta.ne']

/-- Exact closed-form evaluation of `threeFieldTotalEnergy` at `optimalGlobalXi` on
`unitSquareOpen` for undamaged `φ = 1` and constant weak gradient `∇Φ = v₀` almost everywhere. -/
theorem threeFieldTotalEnergy_unitSquareOpen_optimalGlobalXi_const_one
    (μ α β κ : ℝ) {Gc cw eta delta : ℝ} (hGc : 0 < Gc) (hcw : 0 < cw) (heta : 0 < eta)
    (hdelta : 0 < delta) (v₀ : PlanarE2) {Φ : H1Space unitSquareOpen}
    (hgrad : TauCeti.W1p.gradient Φ =ᵐ[volume.restrict (unitSquareOpen : Set PlanarE2)]
      fun _ ↦ v₀) :
    let _ : IsFiniteMeasure (volume.restrict (unitSquareOpen : Set PlanarE2)) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_unitSquareOpen_eq_one]; exact ENNReal.one_lt_top⟩
    threeFieldTotalEnergy μ α β κ Gc cw eta delta Φ (TauCeti.W1p.const 1)
        (fun _ ↦ optimalGlobalXi unitSquareOpen Gc cw eta delta (TauCeti.W1p.const 1)) =
      (μ / 2) * sharpStrainDensity α β v₀ + 2 * Real.sqrt (Gc * eta * delta / cw) := by
  intro _
  have heval := (constXiTotalEnergy_unitSquareOpen_const_one_of_grad_ae_eq μ α β κ Gc cw
    (optimalGlobalXi unitSquareOpen Gc cw eta delta (TauCeti.W1p.const 1)) eta delta v₀ hgrad).2.2.1
  rw [heval, optimalGlobalXi_unitSquareOpen_const_one hcw hdelta, add_assoc]
  congr 1
  set r : ℝ := Real.sqrt (Gc * eta / (cw * delta))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = Gc * eta / (cw * delta) := Real.sq_sqrt (by positivity)
  have h1 : (Gc / cw) * (eta / r) = delta * r := by
    have : Gc * eta = cw * delta * r ^ 2 := by
      have := (eq_div_iff (by positivity : cw * delta ≠ 0)).mp hr_sq; linarith
    calc (Gc / cw) * (eta / r) = (Gc * eta) / (cw * r) := by ring
      _ = (cw * delta * r ^ 2) / (cw * r) := by rw [this]
      _ = delta * r := by field_simp [hcw.ne', hr_pos.ne']
  rw [h1, ← two_mul]
  have h2 : (delta * r) ^ 2 = (Real.sqrt (Gc * eta * delta / cw)) ^ 2 := by
    rw [mul_pow, hr_sq, Real.sq_sqrt (by positivity)]; field_simp [hcw.ne', hdelta.ne']
  congr 1
  exact (sq_eq_sq₀ (mul_nonneg hdelta.le hr_pos.le) (Real.sqrt_nonneg _)).mp h2

end UnitSquareWitnesses

end

end Papers.arxiv_2506_23249
