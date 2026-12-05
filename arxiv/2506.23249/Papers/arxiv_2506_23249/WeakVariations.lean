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

public import Papers.arxiv_2506_23249.EnergyFunctionals

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Euler–Lagrange Weak Variations and Gateaux Directional Derivatives

Formalization of the continuous Euler–Lagrange first variations and Gateaux directional
derivatives of the regularized and three-field fracture energy functionals with respect to the
Airy stress potential `\Phi`, the phase-field variable `\varphi`, a constant length-scale
parameter `\xi`, and a spatially varying length-scale field `\xi(\mathbf{x})` of Fernando and
Mallikarjunaiah (`arXiv:2506.23249v1`, `P2-MPF-SMM.tex`).

## Main declarations

- **Pointwise strain-density derivatives**: `regStrainFlux`, `norm_regStrainFlux_le`,
  `degrad_mul_norm_regStrainFlux_le`, `hasDerivAt_regStrainDensity_line`, `regStrainDegradDeriv`,
  `regStrainDegradDeriv_nonneg`, `abs_regStrainDegradDeriv_le`,
  `hasDerivAt_degrad_mul_regStrainDensity`.
- **Mechanical Gateaux variation (`\partial_\Phi E_\xi`)**: `mechVariation`,
  `hasDerivAt_regElasticEnergy_of_ae_bdd`, `hasDerivAt_regElasticEnergy_of_ae_mem_Icc`,
  `hasDerivAt_regElasticEnergy_of_beta_pos`, `hasDerivAt_threeFieldTotalEnergy_phi_of_ae_bdd`,
  `hasDerivAt_threeFieldTotalEnergy_phi_of_beta_pos`.
- **Phase-field Gateaux variation (`\partial_\varphi E_\xi`)**: `phaseFieldVariation`,
  `phaseFieldVariation_const_xi`, `hasDerivAt_regElasticEnergy_varphi_of_ae_bdd`,
  `hasDerivAt_threeFieldTotalEnergy_varphi_of_ae_bdd`,
  `hasDerivAt_constXiTotalEnergy_varphi_of_ae_bdd`.
- **Length-scale Gateaux variations (`\partial_\xi E_\xi`)**: `globalXiDeriv`,
  `globalXiDeriv_eq_add`, `localXiDerivDensity`, `localXiVariation`, `localXiDirVariation`,
  `hasDerivAt_threeFieldXiIntegrand`, `hasDerivAt_threeFieldTotalEnergy_const_xi`,
  `hasDerivAt_threeFieldTotalEnergy_xiField`,
  `hasDerivAt_threeFieldTotalEnergy_xiField_const_one`.

## Source correspondence

Read against `P2-MPF-SMM.tex`:
- `\eqref{eq:Eu_const_xi}` (lines 462, 478): `regStrainFlux`, `hasDerivAt_regStrainDensity_line`,
  `mechVariation`, `hasDerivAt_regElasticEnergy_of_ae_bdd`,
  `hasDerivAt_regElasticEnergy_of_beta_pos`, `hasDerivAt_threeFieldTotalEnergy_phi_of_ae_bdd`,
  `hasDerivAt_threeFieldTotalEnergy_phi_of_beta_pos`.
- `\eqref{eq:Ev_const_xi}` (lines 463–464, 480–481): `regStrainDegradDeriv`,
  `hasDerivAt_degrad_mul_regStrainDensity`, `phaseFieldVariation`,
  `phaseFieldVariation_const_xi`, `hasDerivAt_regElasticEnergy_varphi_of_ae_bdd`,
  `hasDerivAt_threeFieldTotalEnergy_varphi_of_ae_bdd`,
  `hasDerivAt_constXiTotalEnergy_varphi_of_ae_bdd`.
- `\eqref{eq:Exi_const_xi}` (lines 465–466): `globalXiDeriv`, `globalXiDeriv_eq_add`,
  `hasDerivAt_threeFieldTotalEnergy_const_xi`.
- `\eqref{eq:Exi_field_xi}` (line 483): `localXiDerivDensity`, `localXiVariation`,
  `localXiDirVariation`, `hasDerivAt_threeFieldXiIntegrand`,
  `hasDerivAt_threeFieldTotalEnergy_xiField`,
  `hasDerivAt_threeFieldTotalEnergy_xiField_const_one`.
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

/-! ### Pointwise Derivatives of the Regularized Strain-Energy Density -/

section PointwiseStrainVariations

/-- Gradient of the regularized strain-energy density with respect to the spatial gradient vector
`g = ∇Φ`, given by `2 g / (1 + β^α (degrad κ φ)^α ‖g‖^{2α})^{1 + 1/α}`. -/
noncomputable def regStrainFlux (α β κ : ℝ) (φ : ℝ) (g : PlanarE2) : PlanarE2 :=
  (2 / (1 + β ^ α * (degrad κ φ) ^ α * ‖g‖ ^ (2 * α)) ^ (1 + 1 / α)) • g

/-- Defining formula for `regStrainFlux`. -/
theorem regStrainFlux_def (α β κ : ℝ) (φ : ℝ) (g : PlanarE2) :
    regStrainFlux α β κ φ g =
      (2 / (1 + β ^ α * (degrad κ φ) ^ α * ‖g‖ ^ (2 * α)) ^ (1 + 1 / α)) • g := rfl

/-- Vanishing of `regStrainFlux` at zero gradient. -/
@[simp] theorem regStrainFlux_zero (α β κ φ : ℝ) : regStrainFlux α β κ φ 0 = 0 := by
  simp [regStrainFlux_def]

/-- Linear-elastic limit `β = 0` of `regStrainFlux` for `α ≠ 0`. -/
@[simp] theorem regStrainFlux_beta_zero {α : ℝ} (hα : α ≠ 0) (κ φ : ℝ) (g : PlanarE2) :
    regStrainFlux α 0 κ φ g = (2 : ℝ) • g := by
  rw [regStrainFlux_def, Real.zero_rpow hα, zero_mul, zero_mul, add_zero, Real.one_rpow, div_one]

/-- Inner product of `regStrainFlux α β κ φ g` with `g`. -/
theorem inner_regStrainFlux_self (α β κ φ : ℝ) (g : PlanarE2) :
    ⟪regStrainFlux α β κ φ g, g⟫_ℝ =
      2 * ‖g‖ ^ 2 / (1 + β ^ α * (degrad κ φ) ^ α * ‖g‖ ^ (2 * α)) ^ (1 + 1 / α) := by
  rw [regStrainFlux_def, real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_eq_mul_div]

/-- Linear growth bound `‖regStrainFlux α β κ φ g‖ ≤ 2 * ‖g‖` for `α > 0`, `β ≥ 0`,
and `0 ≤ κ ≤ 1`. -/
theorem norm_regStrainFlux_le {α β κ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ)
    (hκ₁ : κ ≤ 1) (φ : ℝ) (g : PlanarE2) : ‖regStrainFlux α β κ φ g‖ ≤ 2 * ‖g‖ := by
  rw [regStrainFlux_def, norm_smul, Real.norm_eq_abs]
  have hden1 : 1 ≤ 1 + β ^ α * (degrad κ φ) ^ α * ‖g‖ ^ (2 * α) := by
    linarith [mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ α)
      (Real.rpow_nonneg (degrad_nonneg hκ₀ hκ₁ φ) α)) (Real.rpow_nonneg (norm_nonneg g) (2 * α))]
  have hden_ge : 1 ≤ (1 + β ^ α * (degrad κ φ) ^ α * ‖g‖ ^ (2 * α)) ^ (1 + 1 / α) :=
    Real.one_le_rpow hden1 (by positivity)
  rw [abs_of_nonneg (div_nonneg (by norm_num) (zero_le_one.trans hden_ge))]
  exact mul_le_mul_of_nonneg_right (div_le_self (by norm_num) hden_ge) (norm_nonneg g)

/-- Uniform gradient-independent bound `degrad κ φ * ‖regStrainFlux α β κ φ g‖ ≤ 2 / β +
2 * degrad κ φ` in the strain-limiting regime `α > 0`, `β > 0`, `0 < κ ≤ 1`. -/
theorem degrad_mul_norm_regStrainFlux_le {α β κ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) (φ : ℝ) (g : PlanarE2) :
    degrad κ φ * ‖regStrainFlux α β κ φ g‖ ≤ 2 / β + 2 * degrad κ φ := by
  have hq : 0 < degrad κ φ := degrad_pos hκ₀ hκ₁ φ
  rcases lt_or_ge ‖g‖ 1 with hg1 | hg1
  · have h1 := mul_le_mul_of_nonneg_left (norm_regStrainFlux_le hα hβ.le hκ₀.le hκ₁ φ g) hq.le
    nlinarith [show (0 : ℝ) ≤ 2 / β by positivity]
  · have hn : 0 < ‖g‖ := zero_lt_one.trans_le hg1
    rw [regStrainFlux_def, norm_smul, Real.norm_eq_abs]
    have hbase : 1 ≤ 1 + β ^ α * (degrad κ φ) ^ α * ‖g‖ ^ (2 * α) := by
      linarith [mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ.le α)
        (Real.rpow_nonneg hq.le α)) (Real.rpow_nonneg hn.le (2 * α))]
    rw [abs_of_nonneg (div_nonneg (by norm_num) (Real.rpow_pos_of_pos (by positivity) _).le)]
    have hprod : (β ^ α * (degrad κ φ) ^ α * ‖g‖ ^ (2 * α)) ^ (1 / α) =
        β * degrad κ φ * ‖g‖ ^ 2 := by
      rw [Real.mul_rpow (mul_pos (Real.rpow_pos_of_pos hβ α) (Real.rpow_pos_of_pos hq α)).le
        (Real.rpow_pos_of_pos hn (2 * α)).le,
        Real.mul_rpow (Real.rpow_pos_of_pos hβ α).le (Real.rpow_pos_of_pos hq α).le,
        ← Real.rpow_mul hβ.le, ← Real.rpow_mul hq.le, ← Real.rpow_mul hn.le]
      simp only [mul_one_div_cancel hα.ne', Real.rpow_one]
      rw [show 2 * α * (1 / α) = ((2 : ℕ) : ℝ) by field_simp; norm_num, Real.rpow_natCast]
    have hlower : β * degrad κ φ * ‖g‖ ^ 2 ≤
        (1 + β ^ α * (degrad κ φ) ^ α * ‖g‖ ^ (2 * α)) ^ (1 + 1 / α) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one]
      have h1 : β * degrad κ φ * ‖g‖ ^ 2 ≤
          (1 + β ^ α * (degrad κ φ) ^ α * ‖g‖ ^ (2 * α)) ^ (1 / α) :=
        hprod ▸ Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      nlinarith [mul_pos (mul_pos hβ hq) (sq_pos_of_pos hn),
        Real.rpow_pos_of_pos (show 0 < 1 + β ^ α * (degrad κ φ) ^ α * ‖g‖ ^ (2 * α) by positivity)
          (1 / α)]
    calc degrad κ φ * (2 / (1 + β ^ α * (degrad κ φ) ^ α * ‖g‖ ^ (2 * α)) ^ (1 + 1 / α) * ‖g‖)
        = 2 * (degrad κ φ * ‖g‖) /
            (1 + β ^ α * (degrad κ φ) ^ α * ‖g‖ ^ (2 * α)) ^ (1 + 1 / α) := by ring
      _ ≤ 2 * (degrad κ φ * ‖g‖) / (β * degrad κ φ * ‖g‖ ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlower
      _ = 2 / (β * ‖g‖) := by field_simp [hq.ne', hn.ne', hβ.ne']
      _ ≤ 2 / β := div_le_div_of_nonneg_left (by norm_num) hβ (le_mul_of_one_le_right hβ.le hg1)
      _ ≤ 2 / β + 2 * degrad κ φ := by linarith [hq.le]

/-- Directional derivative of `g ↦ regStrainDensity α β κ g φ` along `h` at `g` for `α > 0`,
`β ≥ 0`, and `0 ≤ κ ≤ 1`. -/
theorem hasDerivAt_regStrainDensity_line {α β κ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (φ : ℝ) (g h : PlanarE2) :
    HasDerivAt (fun t : ℝ ↦ regStrainDensity α β κ (g + t • h) φ)
      (⟪regStrainFlux α β κ φ g, h⟫_ℝ) 0 := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp only [zero_add, regStrainFlux_zero, inner_zero_left]
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
    have ht : Tendsto (fun t : ℝ ↦ ‖h‖ ^ 2 * |t|) (𝓝 (0 : ℝ)) (𝓝 (‖h‖ ^ 2 * |(0 : ℝ)|)) :=
      tendsto_const_nhds.mul (continuous_abs.tendsto (0 : ℝ))
    rw [abs_zero, mul_zero] at ht
    filter_upwards [(ht.eventually (gt_mem_nhds hc)).mono fun _ ht' ↦ ht'.le] with t ht'
    have h0 : regStrainDensity α β κ ((0 : ℝ) • h) φ = 0 := by simp [regStrainDensity_def]
    rw [zero_add, smul_zero, sub_zero, h0, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (regStrainDensity_nonneg hβ hκ₀ hκ₁ _ _), Real.norm_eq_abs]
    calc regStrainDensity α β κ (t • h) φ
        ≤ ‖t • h‖ ^ 2 := regStrainDensity_le_norm_sq hα hβ hκ₀ hκ₁ _ _
      _ = ‖h‖ ^ 2 * |t| * |t| := by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq]; ring
      _ ≤ c * |t| := mul_le_mul_of_nonneg_right ht' (abs_nonneg t)
  · have hnsq_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
    have hnsq : HasDerivAt (fun t : ℝ ↦ ‖g + t • h‖ ^ 2) (2 * ⟪g, h⟫_ℝ) 0 := by
      have heq : (fun t : ℝ ↦ ‖g + t • h‖ ^ 2) =
          fun t ↦ ‖g‖ ^ 2 + 2 * ⟪g, h⟫_ℝ * t + ‖h‖ ^ 2 * t ^ 2 := by
        ext t; rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right]
        have : (|t| * ‖h‖) ^ 2 = ‖h‖ ^ 2 * t ^ 2 := by rw [mul_pow, sq_abs, mul_comm]
        linarith
      rw [heq]
      convert (((hasDerivAt_id (0 : ℝ)).const_mul (2 * ⟪g, h⟫_ℝ)).const_add
        (‖g‖ ^ 2)).add (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).const_mul (‖h‖ ^ 2))
        using 1
      · ext t; simp [sq]
      · simp [id]
    let c : ℝ := β ^ α * (degrad κ φ) ^ α
    let D : ℝ := 1 + c * (‖g‖ ^ 2) ^ α
    have hD_pos : 0 < D := by
      dsimp only [D, c]
      linarith [mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ α)
        (Real.rpow_nonneg (degrad_nonneg hκ₀ hκ₁ φ) α)) (Real.rpow_nonneg hnsq_pos.le α)]
    have hden : HasDerivAt (fun t : ℝ ↦ 1 + c * (‖g + t • h‖ ^ 2) ^ α)
        (c * (2 * ⟪g, h⟫_ℝ * α * (‖g‖ ^ 2) ^ (α - 1))) 0 := by
      simpa using ((hnsq.rpow_const (p := α) (Or.inl (by simpa using hnsq_pos.ne'))).const_mul
        c).const_add 1
    have hquot := hnsq.div (hden.rpow_const (p := 1 / α) (Or.inl (by simpa [D] using hD_pos.ne')))
      (by simpa [D] using (Real.rpow_pos_of_pos hD_pos (1 / α)).ne')
    have hfun : (fun t : ℝ ↦ regStrainDensity α β κ (g + t • h) φ) =
        fun t ↦ ‖g + t • h‖ ^ 2 / (1 + c * (‖g + t • h‖ ^ 2) ^ α) ^ (1 / α) := by
      ext t; have hr : (‖g + t • h‖ ^ 2) ^ α = ‖g + t • h‖ ^ (2 * α) := by
        rw [← Real.rpow_natCast ‖g + t • h‖ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
      simp [regStrainDensity_def, c, hr]
    rw [hfun]; convert hquot using 1; simp only [zero_smul, add_zero]
    have hD_eq : 1 + β ^ α * (degrad κ φ) ^ α * ‖g‖ ^ (2 * α) = D := by
      have hr : (‖g‖ ^ 2) ^ α = ‖g‖ ^ (2 * α) := by
        rw [← Real.rpow_natCast ‖g‖ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
      simp [D, c, hr]
    rw [regStrainFlux_def, real_inner_smul_left, hD_eq]
    change 2 / D ^ (1 + 1 / α) * ⟪g, h⟫_ℝ = (2 * ⟪g, h⟫_ℝ * D ^ (1 / α) -
      ‖g‖ ^ 2 * (c * (2 * ⟪g, h⟫_ℝ * α * (‖g‖ ^ 2) ^ (α - 1)) * (1 / α) *
        D ^ (1 / α - 1))) / (D ^ (1 / α)) ^ 2
    have hD_split : D ^ (1 / α) = D * D ^ (1 / α - 1) := by
      conv_lhs => rw [show (1 / α : ℝ) = 1 + (1 / α - 1) by ring]
      rw [Real.rpow_add hD_pos, Real.rpow_one]
    have hg_split : ‖g‖ ^ 2 * (‖g‖ ^ 2) ^ (α - 1) = (‖g‖ ^ 2) ^ α := by
      conv_rhs => rw [show α = 1 + (α - 1) by ring]
      rw [Real.rpow_add hnsq_pos, Real.rpow_one]
    have hD_pow_sq : (D ^ (1 / α)) ^ 2 = D ^ (1 + 1 / α) * D ^ (1 / α - 1) := by
      rw [sq, ← Real.rpow_add hD_pos, ← Real.rpow_add hD_pos]; congr 1; ring
    have hDp1 : D ^ (1 / α - 1) ≠ 0 := (Real.rpow_pos_of_pos hD_pos _).ne'
    have hDp2 : D ^ (1 + 1 / α) ≠ 0 := (Real.rpow_pos_of_pos hD_pos _).ne'
    rw [hD_pow_sq, hD_split]
    have hterm : ‖g‖ ^ 2 * (c * (2 * ⟪g, h⟫_ℝ * α * (‖g‖ ^ 2) ^ (α - 1)) * (1 / α) *
        D ^ (1 / α - 1)) = 2 * ⟪g, h⟫_ℝ * (c * (‖g‖ ^ 2) ^ α) * D ^ (1 / α - 1) := by
      calc _ = 2 * ⟪g, h⟫_ℝ * (c * (‖g‖ ^ 2 * (‖g‖ ^ 2) ^ (α - 1))) * (α * (1 / α)) *
              D ^ (1 / α - 1) := by ring
        _ = 2 * ⟪g, h⟫_ℝ * (c * (‖g‖ ^ 2) ^ α) * D ^ (1 / α - 1) := by
              rw [hg_split, mul_one_div_cancel hα.ne', mul_one]
    have hD_sub : D - c * (‖g‖ ^ 2) ^ α = 1 := by simp [D]
    rw [hterm, show 2 * ⟪g, h⟫_ℝ * (D * D ^ (1 / α - 1)) -
        2 * ⟪g, h⟫_ℝ * (c * (‖g‖ ^ 2) ^ α) * D ^ (1 / α - 1) =
        2 * ⟪g, h⟫_ℝ * (D - c * (‖g‖ ^ 2) ^ α) * D ^ (1 / α - 1) by ring, hD_sub, mul_one]
    field_simp [hDp1, hDp2]

/-- Partial derivative of the degraded nonlinear strain-energy kernel
`v ↦ degrad κ v * regStrainDensity α β κ g v` with respect to the phase-field scalar `v` at `φ`. -/
noncomputable def regStrainDegradDeriv (α β κ : ℝ) (φ : ℝ) (g : PlanarE2) : ℝ :=
  2 * (1 - κ) * φ * ‖g‖ ^ 2 / (1 + β ^ α * (degrad κ φ) ^ α * ‖g‖ ^ (2 * α)) ^ (1 + 1 / α)

/-- Defining formula for `regStrainDegradDeriv`. -/
theorem regStrainDegradDeriv_def (α β κ : ℝ) (φ : ℝ) (g : PlanarE2) :
    regStrainDegradDeriv α β κ φ g =
      2 * (1 - κ) * φ * ‖g‖ ^ 2 /
        (1 + β ^ α * (degrad κ φ) ^ α * ‖g‖ ^ (2 * α)) ^ (1 + 1 / α) := rfl

/-- Vanishing of `regStrainDegradDeriv` at zero spatial gradient. -/
@[simp] theorem regStrainDegradDeriv_zero_grad (α β κ φ : ℝ) :
    regStrainDegradDeriv α β κ φ 0 = 0 := by simp [regStrainDegradDeriv_def]

/-- Vanishing of `regStrainDegradDeriv` at `φ = 0`. -/
@[simp] theorem regStrainDegradDeriv_zero_phi (α β κ : ℝ) (g : PlanarE2) :
    regStrainDegradDeriv α β κ 0 g = 0 := by simp [regStrainDegradDeriv_def]

/-- Nonnegativity of `regStrainDegradDeriv` for `β ≥ 0`, `0 ≤ κ ≤ 1`, and `φ ≥ 0`. -/
theorem regStrainDegradDeriv_nonneg {α β κ : ℝ} (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    {φ : ℝ} (hφ : 0 ≤ φ) (g : PlanarE2) : 0 ≤ regStrainDegradDeriv α β κ φ g := by
  rw [regStrainDegradDeriv_def]
  have hbase : 0 ≤ 1 + β ^ α * (degrad κ φ) ^ α * ‖g‖ ^ (2 * α) := by
    linarith [mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ α)
      (Real.rpow_nonneg (degrad_nonneg hκ₀ hκ₁ φ) α)) (Real.rpow_nonneg (norm_nonneg g) (2 * α))]
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hκ₁)) hφ)
    (sq_nonneg _)) (Real.rpow_nonneg hbase _)

/-- Pointwise upper bound `|regStrainDegradDeriv α β κ φ g| ≤ 2 * (1 - κ) * |φ| * ‖g‖ ^ 2`
for `α > 0`, `β ≥ 0`, and `0 ≤ κ ≤ 1`. -/
theorem abs_regStrainDegradDeriv_le {α β κ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (φ : ℝ) (g : PlanarE2) :
    |regStrainDegradDeriv α β κ φ g| ≤ 2 * (1 - κ) * |φ| * ‖g‖ ^ 2 := by
  rw [regStrainDegradDeriv_def, abs_div]
  have hden1 : 1 ≤ 1 + β ^ α * (degrad κ φ) ^ α * ‖g‖ ^ (2 * α) := by
    linarith [mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ α)
      (Real.rpow_nonneg (degrad_nonneg hκ₀ hκ₁ φ) α)) (Real.rpow_nonneg (norm_nonneg g) (2 * α))]
  have hden_ge : 1 ≤ (1 + β ^ α * (degrad κ φ) ^ α * ‖g‖ ^ (2 * α)) ^ (1 + 1 / α) :=
    Real.one_le_rpow hden1 (by positivity)
  have hnum : |2 * (1 - κ) * φ * ‖g‖ ^ 2| = 2 * (1 - κ) * |φ| * ‖g‖ ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hκ₁)),
      abs_of_nonneg (sq_nonneg (‖g‖))]
  rw [hnum, abs_of_nonneg (zero_le_one.trans hden_ge)]
  exact div_le_self (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hκ₁))
    (abs_nonneg φ)) (sq_nonneg _)) hden_ge

/-- Exact derivative of `v ↦ degrad κ v * regStrainDensity α β κ g v` at `φ` for `α > 0`,
`β ≥ 0`, and `0 < κ ≤ 1`. -/
theorem hasDerivAt_degrad_mul_regStrainDensity {α β κ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) (φ : ℝ) (g : PlanarE2) :
    HasDerivAt (fun v ↦ degrad κ v * regStrainDensity α β κ g v)
      (regStrainDegradDeriv α β κ φ g) φ := by
  have hdeg : HasDerivAt (degrad κ) (2 * (1 - κ) * φ) φ := by
    have h1 : HasDerivAt (fun v : ℝ ↦ κ + (1 - κ) * (v * v)) ((1 - κ) * (1 * φ + φ * 1)) φ :=
      (((hasDerivAt_id φ).mul (hasDerivAt_id φ)).const_mul (1 - κ)).const_add κ
    convert h1 using 1; · ext v; simp [degrad_def, sq, add_comm]
    · ring
  have hq : 0 < degrad κ φ := degrad_pos hκ₀ hκ₁ φ
  let k : ℝ := β ^ α * ‖g‖ ^ (2 * α)
  let D : ℝ := 1 + k * (degrad κ φ) ^ α
  have hD_pos : 0 < D := by
    dsimp only [D, k]
    linarith [mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ α)
      (Real.rpow_nonneg (norm_nonneg g) (2 * α))) (Real.rpow_nonneg hq.le α)]
  have hden : HasDerivAt (fun v : ℝ ↦ 1 + k * (degrad κ v) ^ α)
      (k * (2 * (1 - κ) * φ * α * (degrad κ φ) ^ (α - 1))) φ :=
    ((hdeg.rpow_const (p := α) (Or.inl hq.ne')).const_mul k).const_add 1
  have hprod := hdeg.mul ((hasDerivAt_const φ (‖g‖ ^ 2)).div
    (hden.rpow_const (p := 1 / α) (Or.inl (by simpa [D] using hD_pos.ne')))
    (by simpa [D] using (Real.rpow_pos_of_pos hD_pos (1 / α)).ne'))
  have hfun : (fun v ↦ degrad κ v * regStrainDensity α β κ g v) =
      fun v ↦ degrad κ v * (‖g‖ ^ 2 / (1 + k * (degrad κ v) ^ α) ^ (1 / α)) := by
    ext v; simp [regStrainDensity_def, k, mul_assoc, mul_comm (‖g‖ ^ (2 * α))]
  rw [hfun]; convert hprod using 1
  have hD_eq : 1 + β ^ α * (degrad κ φ) ^ α * ‖g‖ ^ (2 * α) = D := by
    simp [D, k, mul_assoc, mul_comm (‖g‖ ^ (2 * α))]
  rw [regStrainDegradDeriv_def, hD_eq]
  change 2 * (1 - κ) * φ * ‖g‖ ^ 2 / D ^ (1 + 1 / α) = 2 * (1 - κ) * φ * (‖g‖ ^ 2 / D ^ (1 / α)) +
    degrad κ φ * ((0 * D ^ (1 / α) - ‖g‖ ^ 2 * (k * (2 * (1 - κ) * φ * α *
      (degrad κ φ) ^ (α - 1)) * (1 / α) * D ^ (1 / α - 1))) / (D ^ (1 / α)) ^ 2)
  have hD_succ : D ^ (1 + 1 / α) = D * D ^ (1 / α) := by rw [Real.rpow_add hD_pos, Real.rpow_one]
  have hq_split : degrad κ φ * (degrad κ φ) ^ (α - 1) = (degrad κ φ) ^ α := by
    conv_rhs => rw [show α = 1 + (α - 1) by ring]; rw [Real.rpow_add hq, Real.rpow_one]
  have hD_pow_sq : (D ^ (1 / α)) ^ 2 = D ^ (1 + 1 / α) * D ^ (1 / α - 1) := by
    rw [sq, ← Real.rpow_add hD_pos, ← Real.rpow_add hD_pos]; congr 1; ring
  have hDp1 : D ^ (1 / α - 1) ≠ 0 := (Real.rpow_pos_of_pos hD_pos _).ne'
  have h1 : degrad κ φ * (k * (2 * (1 - κ) * φ * α * (degrad κ φ) ^ (α - 1)) * (1 / α)) =
      2 * (1 - κ) * φ * (k * (degrad κ φ) ^ α) := by
    calc _ = 2 * (1 - κ) * φ * (k * (degrad κ φ * (degrad κ φ) ^ (α - 1))) * (α * (1 / α)) := by
            ring
      _ = 2 * (1 - κ) * φ * (k * (degrad κ φ) ^ α) := by
            rw [hq_split, mul_one_div_cancel hα.ne', mul_one]
  have hterm1 : 2 * (1 - κ) * φ * (‖g‖ ^ 2 / D ^ (1 / α)) =
      (2 * (1 - κ) * φ * ‖g‖ ^ 2 * D) / D ^ (1 + 1 / α) := by
    rw [hD_succ, ← mul_div_mul_left (‖g‖ ^ 2) (D ^ (1 / α)) hD_pos.ne']; ring
  have hterm2 : degrad κ φ * ((0 * D ^ (1 / α) - ‖g‖ ^ 2 * (k * (2 * (1 - κ) * φ * α *
      (degrad κ φ) ^ (α - 1)) * (1 / α) * D ^ (1 / α - 1))) / (D ^ (1 / α)) ^ 2) =
      -(2 * (1 - κ) * φ * ‖g‖ ^ 2 * (k * (degrad κ φ) ^ α)) / D ^ (1 + 1 / α) := by
    calc _ = (-(‖g‖ ^ 2 * (degrad κ φ * (k * (2 * (1 - κ) * φ * α *
            (degrad κ φ) ^ (α - 1)) * (1 / α)))) * D ^ (1 / α - 1)) /
          (D ^ (1 + 1 / α) * D ^ (1 / α - 1)) := by rw [hD_pow_sq]; ring
      _ = -(2 * (1 - κ) * φ * ‖g‖ ^ 2 * (k * (degrad κ φ) ^ α)) / D ^ (1 + 1 / α) := by
          rw [h1, mul_div_mul_right _ _ hDp1]; ring
  rw [hterm1, hterm2, ← add_div]; congr 1
  have hD_sub : D - k * (degrad κ φ) ^ α = 1 := by simp [D]
  linear_combination 2 * (1 - κ) * φ * ‖g‖ ^ 2 * hD_sub

end PointwiseStrainVariations

/-! ### Mechanical Weak Variation and Gateaux Derivatives in `Φ` -/

section MechanicalVariations

/-- Mechanical weak first variation of the regularized elastic energy with respect to the Airy
stress potential `Φ` along a test function `ψ ∈ H¹(Ω)`. -/
noncomputable def mechVariation {Ω : Opens PlanarE2} (μ α β κ : ℝ)
    (Φ φ ψ : H1Space Ω) : ℝ :=
  (μ / 2) * ∫ x in (Ω : Set PlanarE2),
    degrad κ (TauCeti.W1p.value φ x) *
      ⟪regStrainFlux α β κ (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient Φ x),
        TauCeti.W1p.gradient ψ x⟫_ℝ

/-- Defining formula for `mechVariation`. -/
theorem mechVariation_def {Ω : Opens PlanarE2} (μ α β κ : ℝ) (Φ φ ψ : H1Space Ω) :
    mechVariation μ α β κ Φ φ ψ = (μ / 2) * ∫ x in (Ω : Set PlanarE2),
      degrad κ (TauCeti.W1p.value φ x) *
        ⟪regStrainFlux α β κ (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient Φ x),
          TauCeti.W1p.gradient ψ x⟫_ℝ := rfl

/-- Vanishing of `mechVariation` at the zero test function `ψ = 0`. -/
@[simp] theorem mechVariation_zero_test {Ω : Opens PlanarE2} (μ α β κ : ℝ) (Φ φ : H1Space Ω) :
    mechVariation μ α β κ Φ φ 0 = 0 := by
  rw [mechVariation_def]
  have h0g : TauCeti.W1p.gradient (0 : H1Space Ω) = 0 := by
    rw [← TauCeti.W1p.gradientL_apply, map_zero]
  have h0 : (fun x ↦ degrad κ (TauCeti.W1p.value φ x) *
      ⟪regStrainFlux α β κ (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient Φ x),
        TauCeti.W1p.gradient (0 : H1Space Ω) x⟫_ℝ) =ᵐ[volume.restrict
      (Ω : Set PlanarE2)] fun _ ↦ 0 := by
    rw [h0g]
    filter_upwards [Lp.coeFn_zero PlanarE2 2 (volume.restrict (Ω : Set PlanarE2))] with x hx
    rw [hx, Pi.zero_apply, inner_zero_right, mul_zero]
  rw [integral_congr_ae h0, integral_zero, mul_zero]

private lemma aestronglyMeasurable_mechIntegrand {Ω : Opens PlanarE2} (μ α β κ : ℝ)
    (Φ φ ψ : H1Space Ω) (t : ℝ) :
    AEStronglyMeasurable (fun x ↦ (μ / 2) * degrad κ (TauCeti.W1p.value φ x) *
      ⟪regStrainFlux α β κ (TauCeti.W1p.value φ x)
        (TauCeti.W1p.gradient Φ x + t • TauCeti.W1p.gradient ψ x),
        TauCeti.W1p.gradient ψ x⟫_ℝ) (volume.restrict (Ω : Set PlanarE2)) := by
  have hm : Measurable (fun z : (PlanarE2 × PlanarE2) × ℝ ↦
      (μ / 2) * degrad κ z.2 * ⟪regStrainFlux α β κ z.2 (z.1.1 + t • z.1.2), z.1.2⟫_ℝ) := by
    simp only [regStrainFlux_def, degrad_def, real_inner_smul_left]
    have hdeg : Measurable (fun z : (PlanarE2 × PlanarE2) × ℝ ↦ (1 - κ) * z.2 ^ 2 + κ) :=
      (measurable_const.mul (measurable_snd.pow_const 2)).add measurable_const
    have hg : Measurable (fun z : (PlanarE2 × PlanarE2) × ℝ ↦ z.1.1 + t • z.1.2) :=
      measurable_fst.fst.add ((measurable_const_smul t).comp measurable_fst.snd)
    have hden : Measurable (fun z : (PlanarE2 × PlanarE2) × ℝ ↦
        (1 + β ^ α * ((1 - κ) * z.2 ^ 2 + κ) ^ α * ‖z.1.1 + t • z.1.2‖ ^ (2 * α)) ^
          (1 + 1 / α)) :=
      (measurable_const.add ((measurable_const.mul (hdeg.pow_const α)).mul
        ((measurable_norm.comp hg).pow_const _))).pow_const _
    exact ((measurable_const.mul hdeg).mul ((measurable_const.div hden).mul
      (continuous_inner.measurable.comp (hg.prodMk measurable_fst.snd))))
  exact (hm.comp_aemeasurable ((((Lp.memLp (TauCeti.W1p.gradient Φ)).aestronglyMeasurable.prodMk
    (Lp.memLp (TauCeti.W1p.gradient ψ)).aestronglyMeasurable).prodMk
    (Lp.memLp (TauCeti.W1p.value φ)).aestronglyMeasurable).aemeasurable)).aestronglyMeasurable

private lemma aestronglyMeasurable_regElasticShift {Ω : Opens PlanarE2} (μ α β κ : ℝ)
    (Φ φ ψ : H1Space Ω) (t : ℝ) :
    AEStronglyMeasurable (fun x ↦ regElasticIntegrand μ α β κ
      (TauCeti.W1p.gradient Φ x + t • TauCeti.W1p.gradient ψ x) (TauCeti.W1p.value φ x))
      (volume.restrict (Ω : Set PlanarE2)) := by
  have hm : Measurable (fun z : PlanarE2 × ℝ ↦ regElasticIntegrand μ α β κ z.1 z.2) := by
    simp only [regElasticIntegrand_def, regStrainDensity_def, degrad_def]
    have hdeg : Measurable (fun z : PlanarE2 × ℝ ↦ (1 - κ) * z.2 ^ 2 + κ) :=
      (measurable_const.mul (measurable_snd.pow_const 2)).add measurable_const
    exact (measurable_const.mul hdeg).mul (((measurable_norm.comp measurable_fst).pow_const 2).div
      ((measurable_const.add ((measurable_const.mul (hdeg.pow_const α)).mul
        ((measurable_norm.comp measurable_fst).pow_const _))).pow_const _))
  exact (hm.comp_aemeasurable (((Lp.memLp (TauCeti.W1p.gradient Φ)).aestronglyMeasurable.add
    ((Lp.memLp (TauCeti.W1p.gradient ψ)).aestronglyMeasurable.const_smul t)).prodMk
    (Lp.memLp (TauCeti.W1p.value φ)).aestronglyMeasurable).aemeasurable).aestronglyMeasurable

private lemma integrable_regElasticIntegrand_of_ae_bdd_any_mu {Ω : Opens PlanarE2}
    {μ α β κ M : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (Φ φ : H1Space Ω)
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), |TauCeti.W1p.value φ x| ≤ M) :
    Integrable (fun x ↦ regElasticIntegrand μ α β κ
      (TauCeti.W1p.gradient Φ x) (TauCeti.W1p.value φ x))
      (volume.restrict (Ω : Set PlanarE2)) := by
  rcases le_total 0 μ with hμ | hμ
  · exact integrable_regElasticIntegrand_of_ae_bdd hμ hα hβ hκ₀ hκ₁ Φ φ hφ
  · exact (integrable_regElasticIntegrand_of_ae_bdd (neg_nonneg.mpr hμ) hα hβ hκ₀ hκ₁
      Φ φ hφ).neg.congr (ae_of_all _ fun x ↦ by simp [regElasticIntegrand_def]; ring)

private lemma hasDerivAt_regElasticEnergy_of_dom {Ω : Opens PlanarE2} {μ α β κ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (Φ φ ψ : H1Space Ω)
    (hF0_int : Integrable (fun x ↦ regElasticIntegrand μ α β κ
      (TauCeti.W1p.gradient Φ x) (TauCeti.W1p.value φ x)) (volume.restrict (Ω : Set PlanarE2)))
    {bound : PlanarE2 → ℝ}
    (hbound_int : Integrable bound (volume.restrict (Ω : Set PlanarE2)))
    (h_bound : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      ‖(μ / 2) * degrad κ (TauCeti.W1p.value φ x) *
        ⟪regStrainFlux α β κ (TauCeti.W1p.value φ x)
          (TauCeti.W1p.gradient Φ x + t • TauCeti.W1p.gradient ψ x),
          TauCeti.W1p.gradient ψ x⟫_ℝ‖ ≤ bound x) :
    HasDerivAt (fun t : ℝ ↦ regElasticEnergy μ α β κ (Φ + t • ψ) φ)
      (mechVariation μ α β κ Φ φ ψ) 0 := by
  let ν : Measure PlanarE2 := volume.restrict (Ω : Set PlanarE2)
  let F : ℝ → PlanarE2 → ℝ := fun t x ↦ regElasticIntegrand μ α β κ
    (TauCeti.W1p.gradient Φ x + t • TauCeti.W1p.gradient ψ x) (TauCeti.W1p.value φ x)
  let F' : ℝ → PlanarE2 → ℝ := fun t x ↦ (μ / 2) * degrad κ (TauCeti.W1p.value φ x) *
    ⟪regStrainFlux α β κ (TauCeti.W1p.value φ x)
      (TauCeti.W1p.gradient Φ x + t • TauCeti.W1p.gradient ψ x),
      TauCeti.W1p.gradient ψ x⟫_ℝ
  have hF_eq (t : ℝ) :
      regElasticEnergy μ α β κ (Φ + t • ψ) φ = ∫ x in (Ω : Set PlanarE2), F t x := by
    rw [regElasticEnergy_def]; refine integral_congr_ae ?_
    have hsmul_g : TauCeti.W1p.gradient (t • ψ) = t • TauCeti.W1p.gradient ψ := by
      rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
    rw [TauCeti.W1p.gradient_add, hsmul_g]
    filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient Φ) (t • TauCeti.W1p.gradient ψ),
      Lp.coeFn_smul t (TauCeti.W1p.gradient ψ)] with x hadd hsmul
    simp only [F]; rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply]
  have hF_int : Integrable (F 0) ν := by
    have h0 : F 0 = fun x ↦ regElasticIntegrand μ α β κ
        (TauCeti.W1p.gradient Φ x) (TauCeti.W1p.value φ x) := by ext x; simp [F]
    rwa [h0]
  have h_diff : ∀ᵐ x ∂ν, ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt (F · x) (F' t x) t := by
    refine ae_of_all _ fun x t _ ↦ ?_
    have hline := hasDerivAt_regStrainDensity_line hα hβ hκ₀ hκ₁ (TauCeti.W1p.value φ x)
      (TauCeti.W1p.gradient Φ x + t • TauCeti.W1p.gradient ψ x) (TauCeti.W1p.gradient ψ x)
    have hsub : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := by simpa using (hasDerivAt_id t).sub_const t
    have hcomp : HasDerivAt (fun s : ℝ ↦ regStrainDensity α β κ
        ((TauCeti.W1p.gradient Φ x + t • TauCeti.W1p.gradient ψ x) +
          (s - t) • TauCeti.W1p.gradient ψ x) (TauCeti.W1p.value φ x))
        ⟪regStrainFlux α β κ (TauCeti.W1p.value φ x)
          (TauCeti.W1p.gradient Φ x + t • TauCeti.W1p.gradient ψ x),
          TauCeti.W1p.gradient ψ x⟫_ℝ t := by
      convert HasDerivAt.comp_of_eq t hline hsub (sub_self t).symm using 1; · rfl
      · exact (mul_one _).symm
    have hcomp_eq : (fun s : ℝ ↦ regStrainDensity α β κ
        ((TauCeti.W1p.gradient Φ x + t • TauCeti.W1p.gradient ψ x) +
          (s - t) • TauCeti.W1p.gradient ψ x) (TauCeti.W1p.value φ x)) =
        fun s : ℝ ↦ regStrainDensity α β κ
          (TauCeti.W1p.gradient Φ x + s • TauCeti.W1p.gradient ψ x) (TauCeti.W1p.value φ x) := by
      ext s; congr 1; module
    rw [hcomp_eq] at hcomp
    simpa [F, F', regElasticIntegrand_def, mul_assoc] using
      hcomp.const_mul ((μ / 2) * degrad κ (TauCeti.W1p.value φ x))
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun t ↦ aestronglyMeasurable_regElasticShift μ α β κ Φ φ ψ t)
    hF_int (aestronglyMeasurable_mechIntegrand μ α β κ Φ φ ψ 0) h_bound hbound_int h_diff
  simp_rw [hF_eq]; convert hderiv.2 using 1
  rw [mechVariation_def, ← integral_const_mul]; congr 1 with x; simp [mul_assoc]

/-- Gateaux directional derivative of `regElasticEnergy` with respect to `Φ` along `ψ`
when `|φ| ≤ M` almost everywhere on `Ω`. -/
theorem hasDerivAt_regElasticEnergy_of_ae_bdd {Ω : Opens PlanarE2} {μ α β κ M : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (Φ φ ψ : H1Space Ω)
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), |TauCeti.W1p.value φ x| ≤ M) :
    HasDerivAt (fun t : ℝ ↦ regElasticEnergy μ α β κ (Φ + t • ψ) φ)
      (mechVariation μ α β κ Φ φ ψ) 0 := by
  let Cφ : ℝ := |μ / 2| * ((1 - κ) * M ^ 2 + κ)
  have hF0 := integrable_regElasticIntegrand_of_ae_bdd_any_mu (μ := μ) hα hβ hκ₀ hκ₁ Φ φ hφ
  refine hasDerivAt_regElasticEnergy_of_dom hα hβ hκ₀ hκ₁ Φ φ ψ hF0
    ((((Lp.memLp (TauCeti.W1p.gradient Φ)).norm.add
      (Lp.memLp (TauCeti.W1p.gradient ψ)).norm).const_mul 2).integrable_mul
      (Lp.memLp (TauCeti.W1p.gradient ψ)).norm |>.const_mul Cφ) ?_
  filter_upwards [hφ] with x hx t ht
  rw [Real.norm_eq_abs]
  have hdeg_le : degrad κ (TauCeti.W1p.value φ x) ≤ (1 - κ) * M ^ 2 + κ := by
    rw [degrad_def]; have hsq : TauCeti.W1p.value φ x ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (TauCeti.W1p.value φ x)]
      exact sq_le_sq' (by linarith [abs_nonneg (TauCeti.W1p.value φ x)]) hx
    nlinarith [sub_nonneg.mpr hκ₁]
  have hflux : ‖regStrainFlux α β κ (TauCeti.W1p.value φ x)
      (TauCeti.W1p.gradient Φ x + t • TauCeti.W1p.gradient ψ x)‖ ≤
      2 * (‖TauCeti.W1p.gradient Φ x‖ + ‖TauCeti.W1p.gradient ψ x‖) := by
    calc _ ≤ 2 * ‖TauCeti.W1p.gradient Φ x + t • TauCeti.W1p.gradient ψ x‖ :=
          norm_regStrainFlux_le hα hβ hκ₀ hκ₁ _ _
      _ ≤ 2 * (‖TauCeti.W1p.gradient Φ x‖ + ‖t • TauCeti.W1p.gradient ψ x‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ ≤ 2 * (‖TauCeti.W1p.gradient Φ x‖ + ‖TauCeti.W1p.gradient ψ x‖) := by
          rw [norm_smul, Real.norm_eq_abs]
          have habs : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
          nlinarith [norm_nonneg (TauCeti.W1p.gradient ψ x)]
  calc |μ / 2 * degrad κ (TauCeti.W1p.value φ x) *
          ⟪regStrainFlux α β κ (TauCeti.W1p.value φ x)
            (TauCeti.W1p.gradient Φ x + t • TauCeti.W1p.gradient ψ x),
            TauCeti.W1p.gradient ψ x⟫_ℝ|
      = |μ / 2| * degrad κ (TauCeti.W1p.value φ x) *
          |⟪regStrainFlux α β κ (TauCeti.W1p.value φ x)
            (TauCeti.W1p.gradient Φ x + t • TauCeti.W1p.gradient ψ x),
            TauCeti.W1p.gradient ψ x⟫_ℝ| := by
        simp only [abs_mul, abs_of_nonneg (degrad_nonneg hκ₀ hκ₁ _)]
    _ ≤ Cφ * (2 * (‖TauCeti.W1p.gradient Φ x‖ + ‖TauCeti.W1p.gradient ψ x‖) *
          ‖TauCeti.W1p.gradient ψ x‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdeg_le (abs_nonneg _))
          ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hflux (norm_nonneg _)))
          (abs_nonneg _) (mul_nonneg (abs_nonneg _) (by positivity))

/-- Gateaux directional derivative of `regElasticEnergy` with respect to `Φ` along `ψ` when
`0 ≤ φ ≤ 1` almost everywhere on `Ω`. -/
theorem hasDerivAt_regElasticEnergy_of_ae_mem_Icc {Ω : Opens PlanarE2} {μ α β κ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (Φ φ ψ : H1Space Ω)
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), TauCeti.W1p.value φ x ∈ Set.Icc 0 1) :
    HasDerivAt (fun t : ℝ ↦ regElasticEnergy μ α β κ (Φ + t • ψ) φ)
      (mechVariation μ α β κ Φ φ ψ) 0 :=
  hasDerivAt_regElasticEnergy_of_ae_bdd hα hβ hκ₀ hκ₁ Φ φ ψ (M := 1)
    (hφ.mono fun _ hx ↦ abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)

/-- Gateaux directional derivative of `regElasticEnergy` with respect to `Φ` along a
bounded-gradient test function `ψ` without any `L^\infty` bound on `φ` when `β > 0` and
`0 < κ ≤ 1`. -/
theorem hasDerivAt_regElasticEnergy_of_beta_pos {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) {μ α β κ M : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) (Φ φ ψ : H1Space Ω)
    (hψ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient ψ x‖ ≤ M) :
    HasDerivAt (fun t : ℝ ↦ regElasticEnergy μ α β κ (Φ + t • ψ) φ)
      (mechVariation μ α β κ Φ φ ψ) 0 := by
  let ν : Measure PlanarE2 := volume.restrict (Ω : Set PlanarE2)
  let _ := finiteMeasure_restrict_of_ne_top hΩ
  have hdeg_int : Integrable (fun x ↦ 2 / β + 2 * degrad κ (TauCeti.W1p.value φ x)) ν := by
    simp_rw [degrad_def]
    exact (integrableOn_const hΩ).add
      ((((Lp.memLp (TauCeti.W1p.value φ)).integrable_sq.const_mul (1 - κ)).add
        (integrableOn_const hΩ)).const_mul 2)
  have hF0 : Integrable (fun x ↦ regElasticIntegrand μ α β κ
      (TauCeti.W1p.gradient Φ x) (TauCeti.W1p.value φ x)) ν := by
    rcases le_total 0 μ with hμ | hμ
    · exact integrable_regElasticIntegrand_of_beta_pos hΩ hμ hα hβ hκ₀.le hκ₁ Φ φ
    · exact (integrable_regElasticIntegrand_of_beta_pos hΩ (neg_nonneg.mpr hμ) hα hβ hκ₀.le hκ₁
        Φ φ).neg.congr (ae_of_all _ fun x ↦ by simp [regElasticIntegrand_def]; ring)
  refine hasDerivAt_regElasticEnergy_of_dom hα hβ.le hκ₀.le hκ₁ Φ φ ψ hF0
    ((hdeg_int.const_mul |μ / 2|).mul_const (max M 0)) ?_
  filter_upwards [hψ] with x hx t _
  rw [Real.norm_eq_abs]
  have hdeg_nonneg : 0 ≤ degrad κ (TauCeti.W1p.value φ x) := degrad_nonneg hκ₀.le hκ₁ _
  have hflux_deg := degrad_mul_norm_regStrainFlux_le hα hβ hκ₀ hκ₁ (TauCeti.W1p.value φ x)
    (TauCeti.W1p.gradient Φ x + t • TauCeti.W1p.gradient ψ x)
  calc |μ / 2 * degrad κ (TauCeti.W1p.value φ x) *
          ⟪regStrainFlux α β κ (TauCeti.W1p.value φ x)
            (TauCeti.W1p.gradient Φ x + t • TauCeti.W1p.gradient ψ x),
            TauCeti.W1p.gradient ψ x⟫_ℝ|
      = |μ / 2| * (degrad κ (TauCeti.W1p.value φ x) *
          |⟪regStrainFlux α β κ (TauCeti.W1p.value φ x)
            (TauCeti.W1p.gradient Φ x + t • TauCeti.W1p.gradient ψ x),
            TauCeti.W1p.gradient ψ x⟫_ℝ|) := by
        simp only [abs_mul, abs_of_nonneg hdeg_nonneg, mul_assoc]
    _ ≤ |μ / 2| * (degrad κ (TauCeti.W1p.value φ x) *
          (‖regStrainFlux α β κ (TauCeti.W1p.value φ x)
            (TauCeti.W1p.gradient Φ x + t • TauCeti.W1p.gradient ψ x)‖ *
            ‖TauCeti.W1p.gradient ψ x‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hdeg_nonneg) (abs_nonneg _)
    _ ≤ |μ / 2| * (2 / β + 2 * degrad κ (TauCeti.W1p.value φ x)) * max M 0 := by
        rw [mul_assoc |μ / 2|]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← mul_assoc]
        exact mul_le_mul hflux_deg (hx.trans (le_max_left M 0)) (norm_nonneg _) (by positivity)

/-- Gateaux directional derivative of `threeFieldTotalEnergy` with respect to `Φ` along `ψ`
when `|φ| ≤ M` almost everywhere on `Ω`. -/
theorem hasDerivAt_threeFieldTotalEnergy_phi_of_ae_bdd {Ω : Opens PlanarE2}
    {μ α β κ Gc cw eta delta M : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (Φ φ ψ : H1Space Ω) (xiField : PlanarE2 → ℝ)
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), |TauCeti.W1p.value φ x| ≤ M) :
    HasDerivAt (fun t : ℝ ↦ threeFieldTotalEnergy μ α β κ Gc cw eta delta (Φ + t • ψ) φ xiField)
      (mechVariation μ α β κ Φ φ ψ) 0 := by
  simp only [threeFieldTotalEnergy_def]
  exact ((hasDerivAt_regElasticEnergy_of_ae_bdd hα hβ hκ₀ hκ₁ Φ φ ψ hφ).add_const _).add_const _

/-- Gateaux directional derivative of `threeFieldTotalEnergy` with respect to `Φ` along a
bounded-gradient test function `ψ` without any `L^\infty` bound on `φ` when `β > 0` and
`0 < κ ≤ 1` on a finite-volume domain. -/
theorem hasDerivAt_threeFieldTotalEnergy_phi_of_beta_pos {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) {μ α β κ Gc cw eta delta M : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    (Φ φ ψ : H1Space Ω) (xiField : PlanarE2 → ℝ)
    (hψ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient ψ x‖ ≤ M) :
    HasDerivAt (fun t : ℝ ↦ threeFieldTotalEnergy μ α β κ Gc cw eta delta (Φ + t • ψ) φ xiField)
      (mechVariation μ α β κ Φ φ ψ) 0 := by
  simp only [threeFieldTotalEnergy_def]
  exact ((hasDerivAt_regElasticEnergy_of_beta_pos hΩ hα hβ hκ₀ hκ₁ Φ φ ψ hψ).add_const
    _).add_const _

end MechanicalVariations

/-! ### Phase-Field Weak Variation and Gateaux Derivatives in `φ` -/

section PhaseFieldVariations

/-- Phase-field weak first variation of the three-field fracture energy with respect to `φ`
along a test function `ψ ∈ H¹(Ω)`. -/
noncomputable def phaseFieldVariation {Ω : Opens PlanarE2} (μ α β κ Gc cw : ℝ)
    (xiField : PlanarE2 → ℝ) (Φ φ ψ : H1Space Ω) : ℝ :=
  (μ / 2) * (∫ x in (Ω : Set PlanarE2),
    regStrainDegradDeriv α β κ (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient Φ x) *
      TauCeti.W1p.value ψ x) -
  (Gc / cw) * (∫ x in (Ω : Set PlanarE2), TauCeti.W1p.value ψ x / xiField x) +
  (2 * Gc / cw) * ∫ x in (Ω : Set PlanarE2),
    xiField x * ⟪TauCeti.W1p.gradient φ x, TauCeti.W1p.gradient ψ x⟫_ℝ

/-- Defining formula for `phaseFieldVariation`. -/
theorem phaseFieldVariation_def {Ω : Opens PlanarE2} (μ α β κ Gc cw : ℝ)
    (xiField : PlanarE2 → ℝ) (Φ φ ψ : H1Space Ω) :
    phaseFieldVariation μ α β κ Gc cw xiField Φ φ ψ =
      (μ / 2) * (∫ x in (Ω : Set PlanarE2),
        regStrainDegradDeriv α β κ (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient Φ x) *
          TauCeti.W1p.value ψ x) -
      (Gc / cw) * (∫ x in (Ω : Set PlanarE2), TauCeti.W1p.value ψ x / xiField x) +
      (2 * Gc / cw) * ∫ x in (Ω : Set PlanarE2),
        xiField x * ⟪TauCeti.W1p.gradient φ x, TauCeti.W1p.gradient ψ x⟫_ℝ := rfl

/-- Specialization of `phaseFieldVariation` to a spatially constant length-scale parameter `ξ`. -/
theorem phaseFieldVariation_const_xi {Ω : Opens PlanarE2} (μ α β κ Gc cw ξ : ℝ)
    (Φ φ ψ : H1Space Ω) :
    phaseFieldVariation μ α β κ Gc cw (fun _ ↦ ξ) Φ φ ψ =
      (μ / 2) * (∫ x in (Ω : Set PlanarE2),
        regStrainDegradDeriv α β κ (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient Φ x) *
          TauCeti.W1p.value ψ x) -
      (Gc / (cw * ξ)) * (∫ x in (Ω : Set PlanarE2), TauCeti.W1p.value ψ x) +
      (2 * Gc * ξ / cw) * ∫ x in (Ω : Set PlanarE2),
        ⟪TauCeti.W1p.gradient φ x, TauCeti.W1p.gradient ψ x⟫_ℝ := by
  rw [phaseFieldVariation_def]
  simp_rw [div_eq_mul_inv, integral_mul_const, integral_const_mul]; ring

private lemma aestronglyMeasurable_regElasticVarphiShift {Ω : Opens PlanarE2} (μ α β κ : ℝ)
    (Φ φ ψ : H1Space Ω) (t : ℝ) :
    AEStronglyMeasurable (fun x ↦ regElasticIntegrand μ α β κ (TauCeti.W1p.gradient Φ x)
      (TauCeti.W1p.value φ x + t * TauCeti.W1p.value ψ x))
      (volume.restrict (Ω : Set PlanarE2)) := by
  have hm : Measurable (fun z : PlanarE2 × ℝ ↦ regElasticIntegrand μ α β κ z.1 z.2) := by
    simp only [regElasticIntegrand_def, regStrainDensity_def, degrad_def]
    have hdeg : Measurable (fun z : PlanarE2 × ℝ ↦ (1 - κ) * z.2 ^ 2 + κ) :=
      (measurable_const.mul (measurable_snd.pow_const 2)).add measurable_const
    exact (measurable_const.mul hdeg).mul (((measurable_norm.comp measurable_fst).pow_const 2).div
      ((measurable_const.add ((measurable_const.mul (hdeg.pow_const α)).mul
        ((measurable_norm.comp measurable_fst).pow_const _))).pow_const _))
  have hv : AEStronglyMeasurable
      (fun x ↦ TauCeti.W1p.value φ x + t * TauCeti.W1p.value ψ x)
      (volume.restrict (Ω : Set PlanarE2)) :=
    (Lp.memLp (TauCeti.W1p.value φ)).aestronglyMeasurable.add
      ((Lp.memLp (TauCeti.W1p.value ψ)).aestronglyMeasurable.const_mul t)
  exact (hm.comp_aemeasurable ((Lp.memLp (TauCeti.W1p.gradient Φ)).aestronglyMeasurable.prodMk
    hv).aemeasurable).aestronglyMeasurable

private lemma aestronglyMeasurable_phaseElasticIntegrand {Ω : Opens PlanarE2} (μ α β κ : ℝ)
    (Φ φ ψ : H1Space Ω) :
    AEStronglyMeasurable (fun x ↦ (μ / 2) *
      regStrainDegradDeriv α β κ (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient Φ x) *
      TauCeti.W1p.value ψ x) (volume.restrict (Ω : Set PlanarE2)) := by
  have hm : Measurable (fun z : (PlanarE2 × ℝ) × ℝ ↦
      (μ / 2) * regStrainDegradDeriv α β κ z.1.2 z.1.1 * z.2) := by
    simp only [regStrainDegradDeriv_def, degrad_def]
    have hdeg : Measurable (fun z : (PlanarE2 × ℝ) × ℝ ↦ (1 - κ) * z.1.2 ^ 2 + κ) :=
      (measurable_const.mul (measurable_fst.snd.pow_const 2)).add measurable_const
    have hnum : Measurable (fun z : (PlanarE2 × ℝ) × ℝ ↦
        2 * (1 - κ) * z.1.2 * ‖z.1.1‖ ^ 2) :=
      (measurable_const.mul measurable_fst.snd).mul
        ((measurable_norm.comp measurable_fst.fst).pow_const 2)
    have hden : Measurable (fun z : (PlanarE2 × ℝ) × ℝ ↦
        (1 + β ^ α * ((1 - κ) * z.1.2 ^ 2 + κ) ^ α * ‖z.1.1‖ ^ (2 * α)) ^ (1 + 1 / α)) :=
      (measurable_const.add ((measurable_const.mul (hdeg.pow_const α)).mul
        ((measurable_norm.comp measurable_fst.fst).pow_const _))).pow_const _
    exact (measurable_const.mul (hnum.div hden)).mul measurable_snd
  exact (hm.comp_aemeasurable ((((Lp.memLp (TauCeti.W1p.gradient Φ)).aestronglyMeasurable.prodMk
    (Lp.memLp (TauCeti.W1p.value φ)).aestronglyMeasurable).prodMk
    (Lp.memLp (TauCeti.W1p.value ψ)).aestronglyMeasurable).aemeasurable)).aestronglyMeasurable

/-- Gateaux directional derivative of `regElasticEnergy` with respect to the phase-field
variable `φ` along `ψ` when `|φ| ≤ Mφ` and `|ψ| ≤ Mψ` almost everywhere on `Ω`
and `0 < κ ≤ 1`. -/
theorem hasDerivAt_regElasticEnergy_varphi_of_ae_bdd {Ω : Opens PlanarE2}
    {μ α β κ Mφ Mψ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1)
    (Φ φ ψ : H1Space Ω)
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), |TauCeti.W1p.value φ x| ≤ Mφ)
    (hψ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), |TauCeti.W1p.value ψ x| ≤ Mψ) :
    HasDerivAt (fun t : ℝ ↦ regElasticEnergy μ α β κ Φ (φ + t • ψ))
      ((μ / 2) * ∫ x in (Ω : Set PlanarE2),
        regStrainDegradDeriv α β κ (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient Φ x) *
          TauCeti.W1p.value ψ x) 0 := by
  let ν : Measure PlanarE2 := volume.restrict (Ω : Set PlanarE2)
  let M₀ : ℝ := max Mφ 0
  let M₁ : ℝ := max Mψ 0
  let C : ℝ := |μ / 2| * (2 * (1 - κ) * (M₀ + M₁)) * M₁
  let F : ℝ → PlanarE2 → ℝ := fun t x ↦ regElasticIntegrand μ α β κ
    (TauCeti.W1p.gradient Φ x) (TauCeti.W1p.value φ x + t * TauCeti.W1p.value ψ x)
  let F' : ℝ → PlanarE2 → ℝ := fun t x ↦ (μ / 2) *
    regStrainDegradDeriv α β κ (TauCeti.W1p.value φ x + t * TauCeti.W1p.value ψ x)
      (TauCeti.W1p.gradient Φ x) * TauCeti.W1p.value ψ x
  have hF_eq (t : ℝ) :
      regElasticEnergy μ α β κ Φ (φ + t • ψ) = ∫ x in (Ω : Set PlanarE2), F t x := by
    rw [regElasticEnergy_def]; refine integral_congr_ae ?_
    have hval : TauCeti.W1p.value (φ + t • ψ) =
        TauCeti.W1p.value φ + t • TauCeti.W1p.value ψ := by
      rw [← TauCeti.W1p.valueL_apply, map_add, map_smul, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.valueL_apply]
    rw [hval]
    filter_upwards [Lp.coeFn_add (TauCeti.W1p.value φ) (t • TauCeti.W1p.value ψ),
      Lp.coeFn_smul t (TauCeti.W1p.value ψ)] with x hadd hsmul
    simp only [F]; rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul]
  have hF_int : Integrable (F 0) ν := by
    have h0 : F 0 = fun x ↦ regElasticIntegrand μ α β κ
        (TauCeti.W1p.gradient Φ x) (TauCeti.W1p.value φ x) := by ext x; simp [F]
    rw [h0]
    exact integrable_regElasticIntegrand_of_ae_bdd_any_mu hα hβ hκ₀.le hκ₁ Φ φ hφ
  have hbound_int : Integrable (fun x ↦ C * ‖TauCeti.W1p.gradient Φ x‖ ^ 2) ν :=
    (Lp.memLp (TauCeti.W1p.gradient Φ)).norm.integrable_sq.const_mul C
  have h_bound : ∀ᵐ x ∂ν, ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      ‖F' t x‖ ≤ C * ‖TauCeti.W1p.gradient Φ x‖ ^ 2 := by
    filter_upwards [hφ, hψ] with x hxφ hxψ t ht
    rw [Real.norm_eq_abs]
    have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    have hxφ' : |TauCeti.W1p.value φ x| ≤ M₀ := hxφ.trans (le_max_left Mφ 0)
    have hxψ' : |TauCeti.W1p.value ψ x| ≤ M₁ := hxψ.trans (le_max_left Mψ 0)
    have hv_abs : |TauCeti.W1p.value φ x + t * TauCeti.W1p.value ψ x| ≤ M₀ + M₁ := by
      calc |TauCeti.W1p.value φ x + t * TauCeti.W1p.value ψ x|
          ≤ |TauCeti.W1p.value φ x| + |t| * |TauCeti.W1p.value ψ x| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ M₀ + 1 * M₁ :=
            add_le_add hxφ' (mul_le_mul ht_abs hxψ' (abs_nonneg _) zero_le_one)
        _ = M₀ + M₁ := by ring
    have hder := abs_regStrainDegradDeriv_le hα hβ hκ₀.le hκ₁
      (TauCeti.W1p.value φ x + t * TauCeti.W1p.value ψ x) (TauCeti.W1p.gradient Φ x)
    have hder_le : |regStrainDegradDeriv α β κ
        (TauCeti.W1p.value φ x + t * TauCeti.W1p.value ψ x) (TauCeti.W1p.gradient Φ x)| ≤
        2 * (1 - κ) * (M₀ + M₁) * ‖TauCeti.W1p.gradient Φ x‖ ^ 2 :=
      hder.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hv_abs (mul_nonneg (by norm_num) (sub_nonneg.mpr hκ₁)))
        (sq_nonneg _))
    calc |F' t x|
        = |μ / 2| * |regStrainDegradDeriv α β κ
            (TauCeti.W1p.value φ x + t * TauCeti.W1p.value ψ x) (TauCeti.W1p.gradient Φ x)| *
            |TauCeti.W1p.value ψ x| := by simp only [F', abs_mul]
      _ ≤ |μ / 2| * (2 * (1 - κ) * (M₀ + M₁) * ‖TauCeti.W1p.gradient Φ x‖ ^ 2) * M₁ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hder_le (abs_nonneg _)) hxψ'
            (abs_nonneg _) (mul_nonneg (abs_nonneg _) (by positivity))
      _ = C * ‖TauCeti.W1p.gradient Φ x‖ ^ 2 := by simp only [C]; ring
  have h_diff : ∀ᵐ x ∂ν, ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt (F · x) (F' t x) t := by
    refine ae_of_all _ fun x t _ ↦ ?_
    have hlin : HasDerivAt (fun s : ℝ ↦ TauCeti.W1p.value φ x + s * TauCeti.W1p.value ψ x)
        (TauCeti.W1p.value ψ x) t := by
      simpa using ((hasDerivAt_id t).mul_const (TauCeti.W1p.value ψ x)).const_add
        (TauCeti.W1p.value φ x)
    have hcomp := (hasDerivAt_degrad_mul_regStrainDensity hα hβ hκ₀ hκ₁
      (TauCeti.W1p.value φ x + t * TauCeti.W1p.value ψ x) (TauCeti.W1p.gradient Φ x)).comp t hlin
    simpa [F, F', regElasticIntegrand_def, mul_assoc] using hcomp.const_mul (μ / 2)
  have hmeas0 : AEStronglyMeasurable (F' 0) ν := by
    simpa [F'] using aestronglyMeasurable_phaseElasticIntegrand μ α β κ Φ φ ψ
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun t ↦ aestronglyMeasurable_regElasticVarphiShift μ α β κ Φ φ ψ t)
    hF_int hmeas0 h_bound hbound_int h_diff
  simp_rw [hF_eq]; convert hderiv.2 using 1
  rw [← integral_const_mul]; congr 1 with x; simp [F', mul_assoc]

private lemma hasDerivAt_threeFieldSurface_varphi {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) {Gc cw eta m M_xi : ℝ} (hm : 0 < m)
    (φ ψ : H1Space Ω) {xiField : PlanarE2 → ℝ}
    (hxi_meas : AEStronglyMeasurable xiField (volume.restrict (Ω : Set PlanarE2)))
    (hxi_bounds : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), xiField x ∈ Set.Icc m M_xi) :
    HasDerivAt (fun t : ℝ ↦ ∫ x in (Ω : Set PlanarE2),
        threeFieldSurfaceIntegrand Gc cw eta (xiField x)
          (TauCeti.W1p.value (φ + t • ψ) x) (TauCeti.W1p.gradient (φ + t • ψ) x))
      (-(Gc / cw) * (∫ x in (Ω : Set PlanarE2), TauCeti.W1p.value ψ x / xiField x) +
        (2 * Gc / cw) * ∫ x in (Ω : Set PlanarE2),
          xiField x * ⟪TauCeti.W1p.gradient φ x, TauCeti.W1p.gradient ψ x⟫_ℝ) 0 := by
  let ν : Measure PlanarE2 := volume.restrict (Ω : Set PlanarE2)
  let _ := finiteMeasure_restrict_of_ne_top hΩ
  let Mxi' : ℝ := max M_xi 0
  have hφm := (Lp.memLp (TauCeti.W1p.value φ)).aestronglyMeasurable.aemeasurable
  have hψm := (Lp.memLp (TauCeti.W1p.value ψ)).aestronglyMeasurable.aemeasurable
  have hgφm := ((Lp.memLp (TauCeti.W1p.gradient φ)).aestronglyMeasurable.norm.pow 2).aemeasurable
  have hA1 : Integrable (fun x ↦ (1 - TauCeti.W1p.value φ x + eta) / xiField x) ν := by
    refine ((integrable_one_sub_add_eta hΩ eta φ).norm.div_const m).mono'
      (((aemeasurable_const.sub hφm).add aemeasurable_const).div
        hxi_meas.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [hxi_bounds] with x hxxi
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hm.trans_le hxxi.1), Real.norm_eq_abs]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hm hxxi.1
  have hA2 : Integrable (fun x ↦ xiField x * ‖TauCeti.W1p.gradient φ x‖ ^ 2) ν := by
    refine ((Lp.memLp (TauCeti.W1p.gradient φ)).norm.integrable_sq.const_mul Mxi').mono'
      (hxi_meas.aemeasurable.mul hgφm).aestronglyMeasurable ?_
    filter_upwards [hxi_bounds] with x hxxi
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hm.trans_le hxxi.1), abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hxxi.2.trans (le_max_left M_xi 0)) (sq_nonneg _)
  have hA : Integrable (fun x ↦ threeFieldSurfaceIntegrand Gc cw eta (xiField x)
      (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x)) ν :=
    ((hA1.add hA2).const_mul (Gc / cw)).congr (ae_of_all _ fun x ↦ by
      simp [threeFieldSurfaceIntegrand_def])
  have hB1 : Integrable (fun x ↦ TauCeti.W1p.value ψ x / xiField x) ν := by
    refine ((integrable_w1p_value hΩ ψ).norm.div_const m).mono'
      (hψm.div hxi_meas.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [hxi_bounds] with x hxxi
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hm.trans_le hxxi.1), Real.norm_eq_abs]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hm hxxi.1
  have hB2 : Integrable (fun x ↦ xiField x *
      ⟪TauCeti.W1p.gradient φ x, TauCeti.W1p.gradient ψ x⟫_ℝ) ν := by
    have hgp := (Lp.memLp (TauCeti.W1p.gradient φ)).aestronglyMeasurable.prodMk
      (Lp.memLp (TauCeti.W1p.gradient ψ)).aestronglyMeasurable
    have hinner_meas : AEStronglyMeasurable
        (fun x ↦ ⟪TauCeti.W1p.gradient φ x, TauCeti.W1p.gradient ψ x⟫_ℝ) ν :=
      (continuous_inner.measurable.comp_aemeasurable hgp.aemeasurable).aestronglyMeasurable
    refine (((Lp.memLp (TauCeti.W1p.gradient φ)).norm.integrable_mul
        (Lp.memLp (TauCeti.W1p.gradient ψ)).norm).const_mul Mxi').mono'
      (hxi_meas.aemeasurable.mul hinner_meas.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [hxi_bounds] with x hxxi
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hm.trans_le hxxi.1)]
    exact mul_le_mul (hxxi.2.trans (le_max_left M_xi 0)) (abs_real_inner_le_norm _ _)
      (abs_nonneg _) (le_max_right M_xi 0)
  have hC0 : Integrable (fun x ↦ xiField x * ‖TauCeti.W1p.gradient ψ x‖ ^ 2) ν := by
    refine ((Lp.memLp (TauCeti.W1p.gradient ψ)).norm.integrable_sq.const_mul Mxi').mono'
      (hxi_meas.mul
        (Lp.memLp (TauCeti.W1p.gradient ψ)).norm.integrable_sq.aestronglyMeasurable) ?_
    filter_upwards [hxi_bounds] with x hxxi
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hm.trans_le hxxi.1), abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hxxi.2.trans (le_max_left M_xi 0)) (sq_nonneg _)
  have hC : Integrable (fun x ↦ (Gc / cw) * (xiField x * ‖TauCeti.W1p.gradient ψ x‖ ^ 2)) ν :=
    hC0.const_mul (Gc / cw)
  let I₀ : ℝ := ∫ x in (Ω : Set PlanarE2), threeFieldSurfaceIntegrand Gc cw eta (xiField x)
    (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x)
  let I₁ : ℝ := -(Gc / cw) * (∫ x in (Ω : Set PlanarE2), TauCeti.W1p.value ψ x / xiField x) +
    (2 * Gc / cw) * ∫ x in (Ω : Set PlanarE2),
      xiField x * ⟪TauCeti.W1p.gradient φ x, TauCeti.W1p.gradient ψ x⟫_ℝ
  let I₂ : ℝ := ∫ x in (Ω : Set PlanarE2),
    (Gc / cw) * (xiField x * ‖TauCeti.W1p.gradient ψ x‖ ^ 2)
  have hquad (t : ℝ) : (∫ x in (Ω : Set PlanarE2),
      threeFieldSurfaceIntegrand Gc cw eta (xiField x)
        (TauCeti.W1p.value (φ + t • ψ) x) (TauCeti.W1p.gradient (φ + t • ψ) x)) =
      I₀ + t * I₁ + t ^ 2 * I₂ := by
    have hval : TauCeti.W1p.value (φ + t • ψ) =
        TauCeti.W1p.value φ + t • TauCeti.W1p.value ψ := by
      rw [← TauCeti.W1p.valueL_apply, map_add, map_smul, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.valueL_apply]
    have hgrad : TauCeti.W1p.gradient (φ + t • ψ) =
        TauCeti.W1p.gradient φ + t • TauCeti.W1p.gradient ψ := by
      rw [← TauCeti.W1p.gradientL_apply, map_add, map_smul, TauCeti.W1p.gradientL_apply,
        TauCeti.W1p.gradientL_apply]
    let fA : PlanarE2 → ℝ := fun x ↦ threeFieldSurfaceIntegrand Gc cw eta (xiField x)
      (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x)
    let fB1 : PlanarE2 → ℝ := fun x ↦ -(Gc / cw) * (TauCeti.W1p.value ψ x / xiField x)
    let fB2 : PlanarE2 → ℝ := fun x ↦
      (2 * Gc / cw) * (xiField x * ⟪TauCeti.W1p.gradient φ x, TauCeti.W1p.gradient ψ x⟫_ℝ)
    let fC : PlanarE2 → ℝ := fun x ↦ (Gc / cw) * (xiField x * ‖TauCeti.W1p.gradient ψ x‖ ^ 2)
    have hae : (fun x ↦ threeFieldSurfaceIntegrand Gc cw eta (xiField x)
        (TauCeti.W1p.value (φ + t • ψ) x) (TauCeti.W1p.gradient (φ + t • ψ) x)) =ᵐ[ν]
        fun x ↦ (fA x + t * (fB1 x + fB2 x)) + t ^ 2 * fC x := by
      rw [hval, hgrad]
      filter_upwards [Lp.coeFn_add (TauCeti.W1p.value φ) (t • TauCeti.W1p.value ψ),
        Lp.coeFn_smul t (TauCeti.W1p.value ψ),
        Lp.coeFn_add (TauCeti.W1p.gradient φ) (t • TauCeti.W1p.gradient ψ),
        Lp.coeFn_smul t (TauCeti.W1p.gradient ψ)] with x hva hvs hga hgs
      dsimp only [fA, fB1, fB2, fC]
      rw [hva, Pi.add_apply, hvs, Pi.smul_apply, smul_eq_mul, hga, Pi.add_apply, hgs,
        Pi.smul_apply, threeFieldSurfaceIntegrand_def, threeFieldSurfaceIntegrand_def,
        norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      simp only [div_eq_mul_inv]; ring
    have hfB1 : Integrable fB1 ν := hB1.const_mul (-(Gc / cw))
    have hfB2 : Integrable fB2 ν := hB2.const_mul (2 * Gc / cw)
    have hfB : Integrable (fun x ↦ fB1 x + fB2 x) ν := hfB1.add hfB2
    have hfAB : Integrable (fun x ↦ fA x + t * (fB1 x + fB2 x)) ν := hA.add (hfB.const_mul t)
    rw [integral_congr_ae hae, integral_add hfAB (hC.const_mul (t ^ 2)),
      integral_add hA (hfB.const_mul t), integral_const_mul t, integral_const_mul (t ^ 2),
      integral_add hfB1 hfB2]
    dsimp only [fB1, fB2, I₀, I₁, I₂, fA, fC, ν]
    rw [integral_const_mul (-(Gc / cw)), integral_const_mul (2 * Gc / cw)]
  simp_rw [hquad]
  have hd1 : HasDerivAt (fun t : ℝ ↦ I₀ + t * I₁) I₁ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const I₁).const_add I₀
  have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * I₂) 0 0 := by
    simpa [sq] using ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).mul_const I₂
  convert hd1.add hd2 using 1
  simp [I₁]

/-- Gateaux directional derivative of `threeFieldTotalEnergy` with respect to the phase-field
variable `φ` along `ψ` on a finite-volume domain when `|φ| ≤ Mφ` and `|ψ| ≤ Mψ` almost
everywhere, `0 < κ ≤ 1`, and `xiField` takes values in `[m, M_xi]` (`0 < m`) almost everywhere. -/
theorem hasDerivAt_threeFieldTotalEnergy_varphi_of_ae_bdd {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) {μ α β κ Gc cw eta delta m M_xi Mφ Mψ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) (hm : 0 < m)
    (Φ φ ψ : H1Space Ω) {xiField : PlanarE2 → ℝ}
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), |TauCeti.W1p.value φ x| ≤ Mφ)
    (hψ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), |TauCeti.W1p.value ψ x| ≤ Mψ)
    (hxi_meas : AEStronglyMeasurable xiField (volume.restrict (Ω : Set PlanarE2)))
    (hxi_bounds : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), xiField x ∈ Set.Icc m M_xi) :
    HasDerivAt (fun t : ℝ ↦ threeFieldTotalEnergy μ α β κ Gc cw eta delta Φ (φ + t • ψ) xiField)
      (phaseFieldVariation μ α β κ Gc cw xiField Φ φ ψ) 0 := by
  simp only [threeFieldTotalEnergy_def]
  have hel := hasDerivAt_regElasticEnergy_varphi_of_ae_bdd (μ := μ) hα hβ hκ₀ hκ₁ Φ φ ψ hφ hψ
  have hsurf := hasDerivAt_threeFieldSurface_varphi hΩ hm φ ψ hxi_meas hxi_bounds
    (Gc := Gc) (cw := cw) (eta := eta)
  convert (hel.add hsurf).add_const (∫ x in (Ω : Set PlanarE2), delta * xiField x) using 1
  rw [phaseFieldVariation_def]; ring

/-- Gateaux directional derivative of the constant-length-scale total energy `constXiTotalEnergy`
with respect to the phase-field variable `φ` along `ψ` on a finite-volume domain when `ξ > 0`,
`0 < κ ≤ 1`, and `|φ| ≤ Mφ`, `|ψ| ≤ Mψ` almost everywhere. -/
theorem hasDerivAt_constXiTotalEnergy_varphi_of_ae_bdd {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) {μ α β κ Gc cw ξ Mφ Mψ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) (hξ : 0 < ξ)
    (Φ φ ψ : H1Space Ω)
    (hφ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), |TauCeti.W1p.value φ x| ≤ Mφ)
    (hψ : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), |TauCeti.W1p.value ψ x| ≤ Mψ) :
    HasDerivAt (fun t : ℝ ↦ constXiTotalEnergy μ α β κ Gc cw ξ Φ (φ + t • ψ))
      (phaseFieldVariation μ α β κ Gc cw (fun _ ↦ ξ) Φ φ ψ) 0 := by
  simp_rw [← threeFieldTotalEnergy_const_eq μ α β κ Gc cw ξ Φ]
  exact hasDerivAt_threeFieldTotalEnergy_varphi_of_ae_bdd hΩ hα hβ hκ₀ hκ₁ hξ Φ φ ψ hφ hψ
    aestronglyMeasurable_const (ae_of_all _ fun _ ↦ ⟨le_rfl, le_rfl⟩)

end PhaseFieldVariations

/-! ### Length-Scale Variations and Gateaux Derivatives in `ξ` and `ξ(x)` -/

section LengthScaleVariations

/-- Global variation of the three-field energy with respect to a spatially constant length-scale
parameter `ξ`. -/
noncomputable def globalXiDeriv (Ω : Opens PlanarE2) (Gc cw eta delta : ℝ)
    (φ : H1Space Ω) (ξ : ℝ) : ℝ :=
  (Gc / cw) * (∫ x in (Ω : Set PlanarE2),
    (-(1 - TauCeti.W1p.value φ x + eta) / ξ ^ 2 + ‖TauCeti.W1p.gradient φ x‖ ^ 2)) +
  ∫ _ in (Ω : Set PlanarE2), delta

/-- Defining formula for `globalXiDeriv`. -/
theorem globalXiDeriv_def (Ω : Opens PlanarE2) (Gc cw eta delta : ℝ)
    (φ : H1Space Ω) (ξ : ℝ) :
    globalXiDeriv Ω Gc cw eta delta φ ξ =
      (Gc / cw) * (∫ x in (Ω : Set PlanarE2),
        (-(1 - TauCeti.W1p.value φ x + eta) / ξ ^ 2 + ‖TauCeti.W1p.gradient φ x‖ ^ 2)) +
      ∫ _ in (Ω : Set PlanarE2), delta := rfl

/-- Pointwise partial derivative of the three-field surface and length-scale penalty integrand
with respect to the local length scale `xi`. -/
noncomputable def localXiDerivDensity (Gc cw eta delta xi v : ℝ) (g : PlanarE2) : ℝ :=
  (Gc / cw) * (-(1 - v + eta) / xi ^ 2 + ‖g‖ ^ 2) + delta

/-- Defining formula for `localXiDerivDensity`. -/
theorem localXiDerivDensity_def (Gc cw eta delta xi v : ℝ) (g : PlanarE2) :
    localXiDerivDensity Gc cw eta delta xi v g =
      (Gc / cw) * (-(1 - v + eta) / xi ^ 2 + ‖g‖ ^ 2) + delta := rfl

/-- Integrated length-scale variation over `Ω` for a spatially varying length-scale field
`xiField` (corresponding to a uniform unit perturbation). -/
noncomputable def localXiVariation {Ω : Opens PlanarE2} (Gc cw eta : ℝ)
    (deltaField xiField : PlanarE2 → ℝ) (φ : H1Space Ω) : ℝ :=
  ∫ x in (Ω : Set PlanarE2),
    localXiDerivDensity Gc cw eta (deltaField x) (xiField x)
      (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x)

/-- Defining formula for `localXiVariation`. -/
theorem localXiVariation_def {Ω : Opens PlanarE2} (Gc cw eta : ℝ)
    (deltaField xiField : PlanarE2 → ℝ) (φ : H1Space Ω) :
    localXiVariation Gc cw eta deltaField xiField φ = ∫ x in (Ω : Set PlanarE2),
      localXiDerivDensity Gc cw eta (deltaField x) (xiField x)
        (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x) := rfl

/-- Directional Gateaux first variation of the three-field energy with respect to a spatially
varying length-scale field `xiField` along a perturbation field `ζ`. -/
noncomputable def localXiDirVariation {Ω : Opens PlanarE2} (Gc cw eta : ℝ)
    (deltaField xiField ζ : PlanarE2 → ℝ) (φ : H1Space Ω) : ℝ :=
  ∫ x in (Ω : Set PlanarE2),
    localXiDerivDensity Gc cw eta (deltaField x) (xiField x)
      (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x) * ζ x

/-- Defining formula for `localXiDirVariation`. -/
theorem localXiDirVariation_def {Ω : Opens PlanarE2} (Gc cw eta : ℝ)
    (deltaField xiField ζ : PlanarE2 → ℝ) (φ : H1Space Ω) :
    localXiDirVariation Gc cw eta deltaField xiField ζ φ = ∫ x in (Ω : Set PlanarE2),
      localXiDerivDensity Gc cw eta (deltaField x) (xiField x)
        (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x) * ζ x := rfl

/-- Evaluating `localXiDirVariation` along the constant perturbation `ζ = 1` recovers
`localXiVariation`. -/
@[simp] theorem localXiDirVariation_const_one {Ω : Opens PlanarE2} (Gc cw eta : ℝ)
    (deltaField xiField : PlanarE2 → ℝ) (φ : H1Space Ω) :
    localXiDirVariation Gc cw eta deltaField xiField (fun _ ↦ 1) φ =
      localXiVariation Gc cw eta deltaField xiField φ := by
  simp [localXiDirVariation_def, localXiVariation_def]

/-- Exact derivative of the pointwise surface and penalty integrand
`r ↦ threeFieldSurfaceIntegrand Gc cw eta r v g + delta * r` at `xi > 0`. -/
theorem hasDerivAt_threeFieldXiIntegrand {Gc cw eta delta xi v : ℝ} (hxi : 0 < xi)
    (g : PlanarE2) :
    HasDerivAt (fun r ↦ threeFieldSurfaceIntegrand Gc cw eta r v g + delta * r)
      (localXiDerivDensity Gc cw eta delta xi v g) xi := by
  have hinv : HasDerivAt (fun r : ℝ ↦ (1 - v + eta) / r) (-(1 - v + eta) / xi ^ 2) xi := by
    convert (hasDerivAt_inv hxi.ne').const_mul (1 - v + eta) using 1 <;> [ext r; skip] <;> ring
  have hlin : HasDerivAt (fun r : ℝ ↦ r * ‖g‖ ^ 2) (‖g‖ ^ 2) xi := by
    simpa using (hasDerivAt_id xi).mul_const (‖g‖ ^ 2)
  have hpen : HasDerivAt (fun r : ℝ ↦ delta * r) delta xi := by
    simpa using (hasDerivAt_id xi).const_mul delta
  convert ((hinv.add hlin).const_mul (Gc / cw)).add hpen using 1 <;> [ext r; skip] <;>
    simp [threeFieldSurfaceIntegrand_def, localXiDerivDensity_def]

/-- Decomposition of `globalXiDeriv` on a finite-volume domain into its `-1 / ξ²` and constant
components. -/
theorem globalXiDeriv_eq_add {Ω : Opens PlanarE2} (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤)
    (Gc cw eta delta : ℝ) (φ : H1Space Ω) (ξ : ℝ) :
    globalXiDeriv Ω Gc cw eta delta φ ξ =
      -((Gc / cw) * ∫ x in (Ω : Set PlanarE2), (1 - TauCeti.W1p.value φ x + eta)) / ξ ^ 2 +
      ((Gc / cw) * (∫ x in (Ω : Set PlanarE2), ‖TauCeti.W1p.gradient φ x‖ ^ 2) +
        ∫ _ in (Ω : Set PlanarE2), delta) := by
  let _ := finiteMeasure_restrict_of_ne_top hΩ
  have h1 : Integrable (fun x ↦ -(1 - TauCeti.W1p.value φ x + eta) / ξ ^ 2)
      (volume.restrict (Ω : Set PlanarE2)) :=
    (integrable_one_sub_add_eta hΩ eta φ).neg.div_const (ξ ^ 2)
  rw [globalXiDeriv_def, integral_add h1 (Lp.memLp (TauCeti.W1p.gradient φ)).norm.integrable_sq]
  simp_rw [div_eq_mul_inv]; rw [integral_mul_const, integral_neg]; ring

/-- Exact derivative of the three-field energy with respect to a spatially constant length scale
`ξ > 0` on a finite-volume domain. -/
theorem hasDerivAt_threeFieldTotalEnergy_const_xi {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) (μ α β κ Gc cw eta delta : ℝ)
    (Φ φ : H1Space Ω) {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (fun r : ℝ ↦ threeFieldTotalEnergy μ α β κ Gc cw eta delta Φ φ (fun _ ↦ r))
      (globalXiDeriv Ω Gc cw eta delta φ ξ) ξ := by
  let ν : Measure PlanarE2 := volume.restrict (Ω : Set PlanarE2)
  let _ := finiteMeasure_restrict_of_ne_top hΩ
  let F : ℝ → PlanarE2 → ℝ := fun r x ↦
    threeFieldSurfaceIntegrand Gc cw eta r (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x) +
      delta * r
  let F' : ℝ → PlanarE2 → ℝ := fun r x ↦
    localXiDerivDensity Gc cw eta delta r (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x)
  let bound : PlanarE2 → ℝ := fun x ↦
    |Gc / cw| * (|1 - TauCeti.W1p.value φ x + eta| / (ξ / 2) ^ 2 +
      ‖TauCeti.W1p.gradient φ x‖ ^ 2) + |delta|
  have h1_int := integrable_one_sub_add_eta hΩ eta φ
  have hS_int (r : ℝ) : Integrable (fun x ↦ threeFieldSurfaceIntegrand Gc cw eta r
      (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x)) ν := by
    simp only [threeFieldSurfaceIntegrand_def]
    exact ((h1_int.div_const r).add
      ((Lp.memLp (TauCeti.W1p.gradient φ)).norm.integrable_sq.const_mul r)).const_mul (Gc / cw)
  have hmeas' : AEStronglyMeasurable (F' ξ) ν := by
    simp only [F', localXiDerivDensity_def, div_eq_mul_inv]
    exact (((h1_int.aestronglyMeasurable.neg.mul_const ((ξ ^ 2)⁻¹)).add
      (Lp.memLp (TauCeti.W1p.gradient φ)).norm.integrable_sq.aestronglyMeasurable).const_mul
      (Gc / cw)).add aestronglyMeasurable_const
  have hbound_int : Integrable bound ν :=
    (((h1_int.norm.div_const ((ξ / 2) ^ 2)).add
      (Lp.memLp (TauCeti.W1p.gradient φ)).norm.integrable_sq).const_mul |Gc / cw|).add
      (integrableOn_const hΩ)
  have h_bound : ∀ᵐ x ∂ν, ∀ r ∈ Set.Ioo (ξ / 2) (2 * ξ), ‖F' r x‖ ≤ bound x := by
    refine ae_of_all _ fun x r hr ↦ ?_
    rw [Real.norm_eq_abs]
    have hr_pos : 0 < r := (by positivity : 0 < ξ / 2).trans hr.1
    have hsq : (ξ / 2) ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [hr.1]) hr.1.le
    calc |F' r x|
        ≤ |Gc / cw| * |-(1 - TauCeti.W1p.value φ x + eta) / r ^ 2 +
            ‖TauCeti.W1p.gradient φ x‖ ^ 2| + |delta| := by
          simp only [F', localXiDerivDensity_def]
          exact (abs_add_le _ _).trans_eq (by rw [abs_mul])
      _ ≤ |Gc / cw| * (|1 - TauCeti.W1p.value φ x + eta| / r ^ 2 +
            ‖TauCeti.W1p.gradient φ x‖ ^ 2) + |delta| := by
          have hab : |-(1 - TauCeti.W1p.value φ x + eta) / r ^ 2 +
              ‖TauCeti.W1p.gradient φ x‖ ^ 2| ≤
              |1 - TauCeti.W1p.value φ x + eta| / r ^ 2 + ‖TauCeti.W1p.gradient φ x‖ ^ 2 :=
            (abs_add_le _ _).trans_eq (by rw [abs_div, abs_neg,
              abs_of_pos (sq_pos_of_pos hr_pos),
              abs_of_nonneg (sq_nonneg (‖TauCeti.W1p.gradient φ x‖))])
          gcongr
      _ ≤ bound x := by
          dsimp only [bound]
          have hdiv : |1 - TauCeti.W1p.value φ x + eta| / r ^ 2 ≤
              |1 - TauCeti.W1p.value φ x + eta| / (ξ / 2) ^ 2 :=
            div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos (by positivity)) hsq
          gcongr
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun r ↦ ((hS_int r).add (integrableOn_const hΩ)).aestronglyMeasurable)
    ((hS_int ξ).add (integrableOn_const hΩ)) hmeas' h_bound hbound_int
    (ae_of_all _ fun _ _ hr ↦
      hasDerivAt_threeFieldXiIntegrand ((by positivity : 0 < ξ / 2).trans hr.1) _)
  have hE_eq (r : ℝ) :
      threeFieldTotalEnergy μ α β κ Gc cw eta delta Φ φ (fun _ ↦ r) =
        regElasticEnergy μ α β κ Φ φ + ∫ x in (Ω : Set PlanarE2), F r x := by
    rw [threeFieldTotalEnergy_def, add_assoc, ← integral_add (hS_int r) (integrableOn_const hΩ)]
  simp_rw [hE_eq]; convert hderiv.2.const_add (regElasticEnergy μ α β κ Φ φ) using 1
  have h1 : Integrable (fun x ↦ (Gc / cw) *
      (-(1 - TauCeti.W1p.value φ x + eta) / ξ ^ 2 + ‖TauCeti.W1p.gradient φ x‖ ^ 2)) ν :=
    ((h1_int.neg.div_const (ξ ^ 2)).add
      (Lp.memLp (TauCeti.W1p.gradient φ)).norm.integrable_sq).const_mul (Gc / cw)
  rw [globalXiDeriv_def, ← integral_const_mul, ← integral_add h1 (integrableOn_const hΩ)]; rfl

/-- Gateaux directional derivative of `threeFieldTotalEnergy` with respect to a spatially
varying length-scale field `xiField` bounded in `[m, M_xi]` (`0 < m`) along a bounded measurable
perturbation field `ζ` (`|ζ| ≤ M_zeta` almost everywhere) on a finite-volume domain. -/
theorem hasDerivAt_threeFieldTotalEnergy_xiField {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) {μ α β κ Gc cw eta delta m M_xi M_zeta : ℝ}
    (hm : 0 < m) (Φ φ : H1Space Ω) {xiField ζ : PlanarE2 → ℝ}
    (hxi_meas : AEStronglyMeasurable xiField (volume.restrict (Ω : Set PlanarE2)))
    (hζ_meas : AEStronglyMeasurable ζ (volume.restrict (Ω : Set PlanarE2)))
    (hxi_bounds : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), xiField x ∈ Set.Icc m M_xi)
    (hζ_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), |ζ x| ≤ M_zeta) :
    HasDerivAt (fun t : ℝ ↦
        threeFieldTotalEnergy μ α β κ Gc cw eta delta Φ φ (fun x ↦ xiField x + t * ζ x))
      (localXiDirVariation Gc cw eta (fun _ ↦ delta) xiField ζ φ) 0 := by
  let ν : Measure PlanarE2 := volume.restrict (Ω : Set PlanarE2)
  let _ := finiteMeasure_restrict_of_ne_top hΩ
  let Mζ' : ℝ := max M_zeta 0
  let Mxi' : ℝ := max M_xi m
  let rad : ℝ := m / (2 * (Mζ' + 1))
  have hrad_pos : 0 < rad := div_pos hm (by positivity)
  have hrad_mul : rad * Mζ' ≤ m / 2 := by
    dsimp only [rad]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [le_max_right M_zeta 0]
  have hprod_le_half {t z : ℝ} (ht : t ∈ Set.Ioo (-rad) rad) (hz : |z| ≤ M_zeta) :
      |t * z| ≤ m / 2 := by
    rw [abs_mul]
    exact (mul_le_mul (abs_le.mpr ⟨ht.1.le, ht.2.le⟩) (hz.trans (le_max_left M_zeta 0))
      (abs_nonneg z) hrad_pos.le).trans hrad_mul
  have h1_int := integrable_one_sub_add_eta hΩ eta φ
  have hφm := (Lp.memLp (TauCeti.W1p.value φ)).aestronglyMeasurable.aemeasurable
  have hgm := ((Lp.memLp (TauCeti.W1p.gradient φ)).aestronglyMeasurable.norm.pow 2).aemeasurable
  let F : ℝ → PlanarE2 → ℝ := fun t x ↦
    threeFieldSurfaceIntegrand Gc cw eta (xiField x + t * ζ x)
      (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x) + delta * (xiField x + t * ζ x)
  let F' : ℝ → PlanarE2 → ℝ := fun t x ↦
    localXiDerivDensity Gc cw eta delta (xiField x + t * ζ x)
      (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x) * ζ x
  let bound : PlanarE2 → ℝ := fun x ↦
    (|Gc / cw| * (|1 - TauCeti.W1p.value φ x + eta| / (m / 2) ^ 2 +
      ‖TauCeti.W1p.gradient φ x‖ ^ 2) + |delta|) * Mζ'
  have hxi_shift_bounds {t : ℝ} (ht : t ∈ Set.Ioo (-rad) rad) :
      ∀ᵐ x ∂ν, m / 2 ≤ xiField x + t * ζ x ∧ xiField x + t * ζ x ≤ Mxi' + m / 2 := by
    filter_upwards [hxi_bounds, hζ_bdd] with x hxxi hxζ
    have hb := abs_le.mp (hprod_le_half ht hxζ)
    exact ⟨by linarith [hxxi.1, hb.1],
      by linarith [hxxi.2.trans (le_max_left M_xi m), hb.2]⟩
  have hSP_int {t : ℝ} (ht : t ∈ Set.Ioo (-rad) rad) :
      Integrable (fun x ↦ threeFieldSurfaceIntegrand Gc cw eta (xiField x + t * ζ x)
        (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x)) ν ∧
      Integrable (fun x ↦ delta * (xiField x + t * ζ x)) ν := by
    have hsh_meas : AEStronglyMeasurable (fun x ↦ xiField x + t * ζ x) ν :=
      hxi_meas.add (hζ_meas.const_mul t)
    have hbds := hxi_shift_bounds ht
    have hS1 : Integrable (fun x ↦ (1 - TauCeti.W1p.value φ x + eta) /
        (xiField x + t * ζ x)) ν := by
      refine (h1_int.norm.div_const (m / 2)).mono'
        (((aemeasurable_const.sub hφm).add aemeasurable_const).div
          hsh_meas.aemeasurable).aestronglyMeasurable ?_
      filter_upwards [hbds] with x hxb
      have hpos : 0 < xiField x + t * ζ x := (half_pos hm).trans_le hxb.1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, Real.norm_eq_abs]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hm) hxb.1
    have hS2 : Integrable (fun x ↦ (xiField x + t * ζ x) *
        ‖TauCeti.W1p.gradient φ x‖ ^ 2) ν := by
      refine ((Lp.memLp (TauCeti.W1p.gradient φ)).norm.integrable_sq.const_mul
          (Mxi' + m / 2)).mono'
        (hsh_meas.aemeasurable.mul hgm).aestronglyMeasurable ?_
      filter_upwards [hbds] with x hxb
      have hpos : 0 < xiField x + t * ζ x := (half_pos hm).trans_le hxb.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right hxb.2 (sq_nonneg _)
    have hP : Integrable (fun x ↦ delta * (xiField x + t * ζ x)) ν := by
      refine Integrable.of_bound (hsh_meas.const_mul delta) (|delta| * (Mxi' + m / 2)) ?_
      filter_upwards [hbds] with x hxb
      have hpos : 0 < xiField x + t * ζ x := (half_pos hm).trans_le hxb.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_left hxb.2 (abs_nonneg delta)
    exact ⟨((hS1.add hS2).const_mul (Gc / cw)).congr
      (ae_of_all _ fun x ↦ by simp [threeFieldSurfaceIntegrand_def]), hP⟩
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-rad) rad := ⟨by linarith, hrad_pos⟩
  have hmeas_loc : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) ν := by
    filter_upwards [Ioo_mem_nhds (by linarith : -rad < (0 : ℝ)) hrad_pos] with t ht
    exact ((hSP_int ht).1.add (hSP_int ht).2).aestronglyMeasurable
  have hF0_int : Integrable (F 0) ν := (hSP_int h0_mem).1.add (hSP_int h0_mem).2
  have hmeas0' : AEStronglyMeasurable (F' 0) ν := by
    have hdens : AEStronglyMeasurable (fun x ↦ localXiDerivDensity Gc cw eta delta (xiField x)
        (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x)) ν := by
      simp only [localXiDerivDensity_def]
      exact (((((aemeasurable_const.sub hφm).add aemeasurable_const).neg.div
        (hxi_meas.aemeasurable.pow_const 2)).add hgm).const_mul
        (Gc / cw) |>.add aemeasurable_const).aestronglyMeasurable
    have hF'0 : F' 0 = fun x ↦ localXiDerivDensity Gc cw eta delta (xiField x)
        (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x) * ζ x := by
      ext x; simp [F']
    rw [hF'0]; exact (hdens.aemeasurable.mul hζ_meas.aemeasurable).aestronglyMeasurable
  have hbound_int : Integrable bound ν :=
    ((((h1_int.norm.div_const ((m / 2) ^ 2)).add
      (Lp.memLp (TauCeti.W1p.gradient φ)).norm.integrable_sq).const_mul |Gc / cw|).add
      (integrableOn_const hΩ)).mul_const Mζ'
  have h_bound : ∀ᵐ x ∂ν, ∀ t ∈ Set.Ioo (-rad) rad, ‖F' t x‖ ≤ bound x := by
    filter_upwards [hxi_bounds, hζ_bdd] with x hxxi hxζ t ht
    rw [Real.norm_eq_abs]
    have hxζ' : |ζ x| ≤ Mζ' := hxζ.trans (le_max_left M_zeta 0)
    have hr_ge : m / 2 ≤ xiField x + t * ζ x :=
      by linarith [hxxi.1, (abs_le.mp (hprod_le_half ht hxζ)).1]
    have hr_pos : 0 < xiField x + t * ζ x := (half_pos hm).trans_le hr_ge
    have hsq : (m / 2) ^ 2 ≤ (xiField x + t * ζ x) ^ 2 :=
      sq_le_sq' (by linarith [half_pos hm]) hr_ge
    have hdens_le : |localXiDerivDensity Gc cw eta delta (xiField x + t * ζ x)
        (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x)| ≤
        |Gc / cw| * (|1 - TauCeti.W1p.value φ x + eta| / (m / 2) ^ 2 +
          ‖TauCeti.W1p.gradient φ x‖ ^ 2) + |delta| := by
      calc |localXiDerivDensity Gc cw eta delta (xiField x + t * ζ x)
              (TauCeti.W1p.value φ x) (TauCeti.W1p.gradient φ x)|
          ≤ |Gc / cw| * |-(1 - TauCeti.W1p.value φ x + eta) / (xiField x + t * ζ x) ^ 2 +
              ‖TauCeti.W1p.gradient φ x‖ ^ 2| + |delta| := by
            rw [localXiDerivDensity_def]
            exact (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ |Gc / cw| * (|1 - TauCeti.W1p.value φ x + eta| / (xiField x + t * ζ x) ^ 2 +
              ‖TauCeti.W1p.gradient φ x‖ ^ 2) + |delta| := by
            have hab : |-(1 - TauCeti.W1p.value φ x + eta) / (xiField x + t * ζ x) ^ 2 +
                ‖TauCeti.W1p.gradient φ x‖ ^ 2| ≤
                |1 - TauCeti.W1p.value φ x + eta| / (xiField x + t * ζ x) ^ 2 +
                  ‖TauCeti.W1p.gradient φ x‖ ^ 2 :=
              (abs_add_le _ _).trans_eq (by rw [abs_div, abs_neg,
                abs_of_pos (sq_pos_of_pos hr_pos),
                abs_of_nonneg (sq_nonneg (‖TauCeti.W1p.gradient φ x‖))])
            gcongr
        _ ≤ |Gc / cw| * (|1 - TauCeti.W1p.value φ x + eta| / (m / 2) ^ 2 +
              ‖TauCeti.W1p.gradient φ x‖ ^ 2) + |delta| := by
            have hdiv : |1 - TauCeti.W1p.value φ x + eta| / (xiField x + t * ζ x) ^ 2 ≤
                |1 - TauCeti.W1p.value φ x + eta| / (m / 2) ^ 2 :=
              div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos (half_pos hm)) hsq
            gcongr
    dsimp only [F', bound]; rw [abs_mul]
    exact mul_le_mul hdens_le hxζ' (abs_nonneg _) (by positivity)
  have h_diff : ∀ᵐ x ∂ν, ∀ t ∈ Set.Ioo (-rad) rad, HasDerivAt (F · x) (F' t x) t := by
    filter_upwards [hxi_bounds, hζ_bdd] with x hxxi hxζ t ht
    have hr_pos : 0 < xiField x + t * ζ x :=
      (half_pos hm).trans_le (by linarith [hxxi.1, (abs_le.mp (hprod_le_half ht hxζ)).1])
    have hlin : HasDerivAt (fun s : ℝ ↦ xiField x + s * ζ x) (ζ x) t := by
      simpa using ((hasDerivAt_id t).mul_const (ζ x)).const_add (xiField x)
    exact (hasDerivAt_threeFieldXiIntegrand hr_pos (TauCeti.W1p.gradient φ x)
      (Gc := Gc) (cw := cw) (eta := eta) (delta := delta)
      (v := TauCeti.W1p.value φ x)).comp t hlin
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by linarith : -rad < (0 : ℝ)) hrad_pos)
    hmeas_loc hF0_int hmeas0' h_bound hbound_int h_diff
  have hE_eq : (fun t : ℝ ↦
      threeFieldTotalEnergy μ α β κ Gc cw eta delta Φ φ (fun x ↦ xiField x + t * ζ x)) =ᶠ[𝓝 0]
      fun t : ℝ ↦ regElasticEnergy μ α β κ Φ φ + ∫ x in (Ω : Set PlanarE2), F t x := by
    filter_upwards [Ioo_mem_nhds (by linarith : -rad < (0 : ℝ)) hrad_pos] with t ht
    rw [threeFieldTotalEnergy_def, add_assoc, ← integral_add (hSP_int ht).1 (hSP_int ht).2]
  refine ((hderiv.2.const_add (regElasticEnergy μ α β κ Φ φ)).congr_of_eventuallyEq
    hE_eq).congr_deriv ?_
  simp [F', localXiDirVariation_def, ν]

/-- Gateaux derivative of `threeFieldTotalEnergy` along a uniform unit shift `xiField + t`
of a spatially varying length-scale field `xiField` bounded in `[m, M_xi]` (`0 < m`) on a
finite-volume domain, recovering `localXiVariation`. -/
theorem hasDerivAt_threeFieldTotalEnergy_xiField_const_one {Ω : Opens PlanarE2}
    (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤) {μ α β κ Gc cw eta delta m M_xi : ℝ}
    (hm : 0 < m) (Φ φ : H1Space Ω) {xiField : PlanarE2 → ℝ}
    (hxi_meas : AEStronglyMeasurable xiField (volume.restrict (Ω : Set PlanarE2)))
    (hxi_bounds : ∀ᵐ x ∂volume.restrict (Ω : Set PlanarE2), xiField x ∈ Set.Icc m M_xi) :
    HasDerivAt (fun t : ℝ ↦
        threeFieldTotalEnergy μ α β κ Gc cw eta delta Φ φ (fun x ↦ xiField x + t))
      (localXiVariation Gc cw eta (fun _ ↦ delta) xiField φ) 0 := by
  have hd := hasDerivAt_threeFieldTotalEnergy_xiField hΩ hm Φ φ (ζ := fun _ ↦ 1) hxi_meas
    aestronglyMeasurable_const hxi_bounds
    (M_zeta := 1) (ae_of_all _ fun _ ↦ by norm_num)
    (μ := μ) (α := α) (β := β) (κ := κ) (Gc := Gc) (cw := cw) (eta := eta) (delta := delta)
  simpa [mul_one] using hd

end LengthScaleVariations

end

end Papers.arxiv_2506_23249
