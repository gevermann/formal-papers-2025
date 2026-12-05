module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyukpyo Hong, Diego Rojas La Luz, Gheorghe
   Craciun, "Asymptotic Robustness in Biochemical Systems", arXiv:2505.21900,
   https://arxiv.org/abs/2505.21900. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21900.EnvZOmpRDefs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Unmodified E. coli EnvZ-OmpR System: ACR, Dose-Response, and Table 1

This module formalizes the steady-state, absolute concentration robustness (ACR), dose-response,
leading-coefficient polynomial, and complete 49-entry Table 1 asymptotic response analysis of the
unmodified nine-reaction *E. coli* EnvZ--OmpR osmoregulation network from Hong, Rojas La Luz,
and Craciun, *Asymptotic Robustness in Biochemical Systems* (`arXiv:2505.21900`), under standard
Lean axioms.

## Main declarations

- `envZUnmodified_positiveEquilibrium_iff`, `envZUnmodified_Yp_admitsACR`: steady-state
  parameterization and exact ACR of $Y_\mathrm{P}$ at concentration `envZc r`.
- `envZUnmodified_unique_posEquilibrium_of_pos`,
  `envZUnmodified_hasWellDefinedDoseResponseAt_of_mem_X`,
  `envZUnmodified_hasWellDefinedDoseResponseAt_of_mem_Y`,
  `envZUnmodified_hasWellDefinedDoseResponseAt`: existence and uniqueness of positive equilibria
  and well-definedness of dose-response curves on `T₂ > envZc r` (for inputs `{X, XT, X_P}`) and
  unconditionally (for inputs `{Y, Y_P, X_PY, XTY_P}`).
- `envZUnmodified_exists_admitsAACRAt_X`, `envZUnmodified_exists_admitsAACRAt_Y`: unconditional
  conservation-law aACR corollaries discharging the dose-response well-definedness hypothesis.
- `envZUnmodified_XPY_poly_eq`, `envZUnmodified_XPY_admitsAACRAt_of_X_via_poly`,
  `envZUnmodified_XPY_admitsAACRAt_of_Y_via_poly`,
  `envZUnmodified_XPY_divergesAt_of_XY_via_poly`, `envZUnmodified_Y_divergesAt_of_XY_via_poly`:
  explicit annihilating polynomials $P(x, \lambda)$ and algebraic aACR/divergence proofs.
- `envZUnmodified_table1_classification`, `envZUnmodified_intended_domain_witness`: complete
  49-entry Table 1 characterization and concrete non-degenerate intended-domain witness.

## Source correspondence

- `main_arXiv_251031.tex`: Section 4.2 (`\label{tab:SF-2B-unmodified}`, Table 1), Section 5.3
  (Example 5.9, lines 562--579), Section 5.4 (`\label{ex:analysis-biochem-unmod}`, Example 5.10,
  lines 586--736).

## Formalization Notes

- `main_arXiv_251031.tex:588-596`: printed ODEs repeat several rate-constant subscripts;
  `envZUnmodifiedCRN` matches the steady-state formulas (lines 615--621), and positive equilibria
  require `T₂ > envZc r` when varying `X`, `XT`, or `X_P`. See `Errata.lean`.
-/

public section

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace Papers.arxiv_2505_21900

attribute [local simp] ChemicalReactionNetwork.mem_complexes_source
/-! ### 1. Positive steady states and exact ACR of Y_P -/

/-- Characterization of positive equilibria of `envZUnmodifiedSys r` in terms of `x 5` (`[X_PY]`)
and `x 3` (`[Y]`). -/
theorem envZUnmodified_positiveEquilibrium_iff
    {r : EnvZRates} (hr : r.IsPositiveUnmodified) (x : EuclideanSpace ℝ (Fin 7)) :
    (envZUnmodifiedSys r).IsPositiveEquilibrium x ↔
      0 < x 5 ∧ 0 < x 3 ∧ x 0 = (r.km1 + r.k2) * r.k4 / (r.k1 * r.k2) * x 5 ∧
        x 1 = r.k4 / r.k2 * x 5 ∧ x 4 = envZc r ∧ x 2 = envZb r * (x 5 / x 3) ∧
        x 6 = r.k4 / r.k6 * x 5 := by
  have hr' : r.IsPositiveUnmodified := hr
  obtain ⟨hk1, hkm1, hk2, hk3, hkm3, hk4, hk5, hkm5, hk6⟩ := hr'
  rw [envZUnmodifiedSys_def,
    ChemicalReactionNetwork.isPositiveEquilibrium_toRationalReactionSystem_iff]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := envZUnmodifiedCRN_massActionRHS_coords r x
  dsimp only at h0 h1 h2 h3 h4 h5 h6
  constructor
  · rintro ⟨hx_pos, hx_rhs⟩
    have hc : ∀ j : Fin 7, envZUnmodifiedCRN.massActionRHS (envZUnmodifiedRate r) x j = 0 :=
      fun j ↦ congr_arg (fun v : EuclideanSpace ℝ (Fin 7) ↦ v j) hx_rhs
    rw [hc 0] at h0; rw [hc 2] at h2; rw [hc 4] at h4; rw [hc 5] at h5; rw [hc 6] at h6
    have hx6_mul : r.k6 * x 6 = r.k4 * x 5 := by linarith
    have hx6 : x 6 = r.k4 / r.k6 * x 5 := by field_simp [hk6.ne']; linarith
    have hx1_mul : r.k2 * x 1 = r.k4 * x 5 := by linarith
    have hx1 : x 1 = r.k4 / r.k2 * x 5 := by field_simp [hk2.ne']; linarith
    have hx0 : x 0 = (r.km1 + r.k2) * r.k4 / (r.k1 * r.k2) * x 5 := by
      rw [hx1] at h0; field_simp [hk1.ne', hk2.ne'] at h0 ⊢; linarith
    have hx2 : x 2 = envZb r * (x 5 / x 3) := by
      rw [envZb_def]; field_simp [hk3.ne', (hx_pos 3).ne']; linarith
    have hx4 : x 4 = envZc r := by
      have h45 : 0 < r.k4 * x 5 := mul_pos hk4 (hx_pos 5)
      have h6' : r.k5 * (x 1 * x 4) = (r.km5 + r.k6) * x 6 := by linarith
      have hmul : r.k5 * r.k6 * x 4 * (r.k4 * x 5) = r.k2 * (r.km5 + r.k6) * (r.k4 * x 5) := by
        calc r.k5 * r.k6 * x 4 * (r.k4 * x 5)
            = r.k5 * (r.k2 * x 1) * r.k6 * x 4 := by rw [hx1_mul]; ring
          _ = r.k2 * r.k6 * ((r.km5 + r.k6) * x 6) := by rw [← h6']; ring
          _ = r.k2 * (r.km5 + r.k6) * (r.k4 * x 5) := by rw [← hx6_mul]; ring
      have hdiv := mul_right_cancel₀ h45.ne' hmul
      rw [envZc_def]; field_simp [hk5.ne', hk6.ne']; linarith
    exact ⟨hx_pos 5, hx_pos 3, hx0, hx1, hx4, hx2, hx6⟩
  · rintro ⟨hx5, hx3, hx0, hx1, hx4, hx2, hx6⟩
    have hc_pos := envZc_pos hr; have hb_pos := envZb_pos hr
    refine ⟨fun k ↦ ?_, ?_⟩
    · fin_cases k <;> dsimp
      · rw [hx0]; positivity
      · rw [hx1]; positivity
      · rw [hx2]; positivity
      · exact hx3
      · rw [hx4]; exact hc_pos
      · exact hx5
      · rw [hx6]; positivity
    · ext j; fin_cases j <;> dsimp
      · rw [h0, hx0, hx1]; field_simp [hk1.ne', hk2.ne']; ring
      · rw [h1, hx0, hx1, hx4, hx6, envZc_def]
        field_simp [hk1.ne', hk2.ne', hk5.ne', hk6.ne']; ring
      · rw [h2, hx1, hx2, envZb_def]; field_simp [hk2.ne', hk3.ne', hx3.ne']; ring
      · rw [h3, hx2, hx6, envZb_def]; field_simp [hk3.ne', hk6.ne', hx3.ne']; ring
      · rw [h4, hx1, hx4, hx6, envZc_def]; field_simp [hk2.ne', hk5.ne', hk6.ne']; ring
      · rw [h5, hx2, envZb_def]; field_simp [hk3.ne', hx3.ne']; ring
      · rw [h6, hx1, hx4, hx6, envZc_def]; field_simp [hk2.ne', hk5.ne', hk6.ne']; ring

/-- Species `4` (`Y_P`) exhibits absolute concentration robustness (ACR) with constant value
`envZc r` in `envZUnmodifiedSys r`. -/
theorem envZUnmodified_Yp_admitsACR {r : EnvZRates} (hr : r.IsPositiveUnmodified) :
    (envZUnmodifiedSys r).AdmitsACR 4 := by
  rw [RationalReactionSystem.admitsACR_iff]
  refine ⟨envZc r, envZc_pos hr, ?_, fun x hx ↦
    ((envZUnmodified_positiveEquilibrium_iff hr x).mp hx).2.2.2.2.1⟩
  let x : EuclideanSpace ℝ (Fin 7) := (WithLp.equiv 2 (Fin 7 → ℝ)).symm
    ![(r.km1 + r.k2) * r.k4 / (r.k1 * r.k2) * 1, r.k4 / r.k2 * 1,
      envZb r * (1 / 1), 1, envZc r, 1, r.k4 / r.k6 * 1]
  exact ⟨x, (envZUnmodified_positiveEquilibrium_iff hr x).mpr
    ⟨by dsimp [x]; norm_num, by dsimp [x]; norm_num, rfl, rfl, rfl, rfl, rfl⟩⟩

/-! ### 2. Uniqueness, dose-response domain, and unconditional Theorem 5.3 corollaries -/

private lemma envZUnmodified_existsUnique_root
    {r : EnvZRates} (hr : r.IsPositiveUnmodified) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : envZc r < T₂) :
    ∃! u : ℝ, u ∈ Set.Ioo 0 ((T₂ - envZc r) / envZd r) ∧
      (envZa r * u - T₁) * (T₂ - envZc r - envZd r * u) + envZb r * u = 0 := by
  have ha := envZa_pos hr; have hb := envZb_pos hr; have hd := envZd_pos hr
  let uMax : ℝ := (T₂ - envZc r) / envZd r
  have huMax_pos : 0 < uMax := div_pos (sub_pos.mpr hT₂) hd
  let f : ℝ → ℝ := fun u ↦ (envZa r * u - T₁) * (T₂ - envZc r - envZd r * u) + envZb r * u
  have hf0 : f 0 < 0 := by
    have : f 0 = -(T₁ * (T₂ - envZc r)) := by dsimp [f]; ring
    rw [this]; exact neg_neg_of_pos (mul_pos hT₁ (sub_pos.mpr hT₂))
  have hfMax : 0 < f uMax := by
    have hden0 : T₂ - envZc r - envZd r * uMax = 0 := by dsimp [uMax]; field_simp [hd.ne']; ring
    have : f uMax = envZb r * uMax := by simp [f, hden0]
    rw [this]; exact mul_pos hb huMax_pos
  obtain ⟨u, hu_mem, hu_root⟩ :=
    intermediate_value_Ioo huMax_pos.le (by fun_prop : Continuous f).continuousOn ⟨hf0, hfMax⟩
  refine ⟨u, ⟨hu_mem, hu_root⟩, fun v ⟨hv_mem, hv_root⟩ ↦ ?_⟩
  have hmono : ∀ w₁ w₂ : ℝ, w₁ ∈ Set.Ioo 0 uMax → w₂ ∈ Set.Ioo 0 uMax →
      w₁ < w₂ → f w₁ = 0 → f w₂ = 0 → False := by
    intro w₁ w₂ ⟨hw₁_pos, hw₁_lt⟩ ⟨hw₂_pos, hw₂_lt⟩ hw₁₂ hfw₁ hfw₂
    have hden₁ : 0 < T₂ - envZc r - envZd r * w₁ := by rw [lt_div_iff₀ hd] at hw₁_lt; linarith
    have hden₂ : 0 < T₂ - envZc r - envZd r * w₂ := by rw [lt_div_iff₀ hd] at hw₂_lt; linarith
    have heq₁ : T₁ / w₁ - envZa r = envZb r / (T₂ - envZc r - envZd r * w₁) := by
      dsimp [f] at hfw₁; rw [div_sub' hw₁_pos.ne', div_eq_div_iff hw₁_pos.ne' hden₁.ne']
      linear_combination -hfw₁
    have heq₂ : T₁ / w₂ - envZa r = envZb r / (T₂ - envZc r - envZd r * w₂) := by
      dsimp [f] at hfw₂; rw [div_sub' hw₂_pos.ne', div_eq_div_iff hw₂_pos.ne' hden₂.ne']
      linear_combination -hfw₂
    have hleft := div_lt_div_of_pos_left hT₁ hw₁_pos hw₁₂
    have hright := div_lt_div_of_pos_left hb hden₂ (by nlinarith :
      T₂ - envZc r - envZd r * w₂ < T₂ - envZc r - envZd r * w₁)
    linarith
  rcases lt_trichotomy v u with hlt | rfl | hgt
  · exact False.elim (hmono v u hv_mem hu_mem hlt hv_root hu_root)
  · rfl
  · exact False.elim (hmono u v hu_mem hv_mem hgt hu_root hv_root)

/-- Existence and uniqueness of a positive steady state in every stoichiometric compatibility class
of `envZUnmodifiedSys r` satisfying `T₁ > 0` and `T₂ > envZc r`. -/
theorem envZUnmodified_unique_posEquilibrium_of_pos
    {r : EnvZRates} (hr : r.IsPositiveUnmodified) {y₀ : EuclideanSpace ℝ (Fin 7)}
    (hT₁ : 0 < ⟪envZAlphaX, y₀⟫_ℝ) (hT₂ : envZc r < ⟪envZAlphaY, y₀⟫_ℝ) :
    ∃! x : EuclideanSpace ℝ (Fin 7), (envZUnmodifiedSys r).IsPositiveEquilibrium x ∧
      x ∈ (envZUnmodifiedSys r).stoichiometricCompatibilityClass y₀ := by
  let T₁ : ℝ := ⟪envZAlphaX, y₀⟫_ℝ; let T₂ : ℝ := ⟪envZAlphaY, y₀⟫_ℝ
  obtain ⟨u, ⟨⟨hu_pos, hu_lt⟩, hu_root⟩, hu_uniq⟩ := envZUnmodified_existsUnique_root hr hT₁ hT₂
  have hd := envZd_pos hr
  have hy_pos : 0 < T₂ - envZc r - envZd r * u := by rw [lt_div_iff₀ hd] at hu_lt; linarith
  let y : ℝ := T₂ - envZc r - envZd r * u
  let x : EuclideanSpace ℝ (Fin 7) := (WithLp.equiv 2 (Fin 7 → ℝ)).symm
    ![(r.km1 + r.k2) * r.k4 / (r.k1 * r.k2) * u, r.k4 / r.k2 * u,
      envZb r * (u / y), y, envZc r, u, r.k4 / r.k6 * u]
  have hx_eq : (envZUnmodifiedSys r).IsPositiveEquilibrium x :=
    (envZUnmodified_positiveEquilibrium_iff hr x).mpr ⟨hu_pos, hy_pos, rfl, rfl, rfl, rfl, rfl⟩
  have hx_X : ⟪envZAlphaX, x⟫_ℝ = T₁ := by
    rw [inner_envZAlphaX]
    change (r.km1 + r.k2) * r.k4 / (r.k1 * r.k2) * u + r.k4 / r.k2 * u +
      envZb r * (u / y) + u + r.k4 / r.k6 * u = T₁
    have hsum : (r.km1 + r.k2) * r.k4 / (r.k1 * r.k2) * u + r.k4 / r.k2 * u +
        envZb r * (u / y) + u + r.k4 / r.k6 * u = envZa r * u + envZb r * (u / y) := by
      rw [envZa_def]; ring
    have hyu : envZb r * (u / y) * y = envZb r * u := by
      rw [mul_assoc, div_mul_cancel₀ _ hy_pos.ne']
    exact mul_right_cancel₀ hy_pos.ne' (by rw [hsum]; linear_combination hu_root + hyu)
  have hx_Y : ⟪envZAlphaY, x⟫_ℝ = T₂ := by
    rw [inner_envZAlphaY]; change y + envZc r + u + r.k4 / r.k6 * u = T₂
    dsimp [y]; rw [envZd_def]; ring
  refine ⟨x, ⟨hx_eq, (envZUnmodified_mem_stoichiometricCompatibilityClass_iff r y₀ x).mpr
    ⟨hx_X, hx_Y⟩⟩, fun z ⟨hz_eq, hz_mem⟩ ↦ ?_⟩
  obtain ⟨hz5, hz3, hz0, hz1, hz4, hz2, hz6⟩ :=
    (envZUnmodified_positiveEquilibrium_iff hr z).mp hz_eq
  obtain ⟨hzX, hzY⟩ := (envZUnmodified_mem_stoichiometricCompatibilityClass_iff r y₀ z).mp hz_mem
  rw [inner_envZAlphaY, hz4, hz6] at hzY
  have hz3_eq : z 3 = T₂ - envZc r - envZd r * z 5 := by rw [envZd_def]; linarith
  have hz5_lt : z 5 < (T₂ - envZc r) / envZd r := by rw [lt_div_iff₀ hd]; linarith
  rw [inner_envZAlphaX, hz0, hz1, hz2, hz6] at hzX
  have hzX' : envZa r * z 5 + envZb r * (z 5 / z 3) = T₁ := by rw [envZa_def]; linarith
  have hz5_root : (envZa r * z 5 - T₁) * (T₂ - envZc r - envZd r * z 5) + envZb r * z 5 = 0 := by
    rw [← hz3_eq]; field_simp [hz3.ne'] at hzX' ⊢; linear_combination hzX'
  have hz5_eq : z 5 = u := hu_uniq (z 5) ⟨⟨hz5, hz5_lt⟩, hz5_root⟩
  have hz3_eq' : z 3 = y := by rw [hz3_eq, hz5_eq]
  ext k; fin_cases k <;> simp [x, hz0, hz1, hz2, hz3_eq', hz4, hz5_eq, hz6]

private lemma envZ_inner_add_eUnit_pos
    {α x₀ : EuclideanSpace ℝ (Fin 7)} (hα_nonneg : ∀ k, 0 ≤ α k) (hα_x₀ : 0 < ⟪α, x₀⟫_ℝ)
    (i : Fin 7) {lam : ℝ} (hlam : 0 ≤ lam) : 0 < ⟪α, x₀ + lam • eUnit i⟫_ℝ := by
  rw [inner_add_right, inner_smul_right, inner_eUnit_right]
  linarith [mul_nonneg hlam (hα_nonneg i)]

/-- Well-definedness of dose-response curves for `envZUnmodifiedSys r` when perturbing an
`X`-species `i ∈ {0, 1, 2}` under the domain condition `envZc r < ⟪envZAlphaY, x₀⟫_ℝ`. -/
theorem envZUnmodified_hasWellDefinedDoseResponseAt_of_mem_X
    {r : EnvZRates} (hr : r.IsPositiveUnmodified) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : ∀ k, 0 < x₀ k) {i : Fin 7} (hi : i ∈ ({0, 1, 2} : Finset (Fin 7)))
    (hT₂ : envZc r < ⟪envZAlphaY, x₀⟫_ℝ) :
    (envZUnmodifiedSys r).HasWellDefinedDoseResponseAt i x₀ := by
  rw [RationalReactionSystem.hasWellDefinedDoseResponseAt_iff]
  refine ⟨0, fun lam hlam ↦ ?_⟩
  have hT₁ := envZ_inner_add_eUnit_pos (envZUnmodifiedSys_isPositiveConservationLaw_X r).2.1
    (inner_pos_of_isPositiveConservationLaw (envZUnmodifiedSys_isPositiveConservationLaw_X r) hx₀)
    i hlam.le
  have hT₂' : envZc r < ⟪envZAlphaY, x₀ + lam • eUnit i⟫_ℝ := by
    have hiY : envZAlphaY i = 0 := by fin_cases i <;> simp_all
    rw [inner_add_right, inner_smul_right, inner_eUnit_right, hiY, mul_zero, add_zero]; exact hT₂
  exact envZUnmodified_unique_posEquilibrium_of_pos hr hT₁ hT₂'

/-- Unconditional well-definedness of dose-response curves for `envZUnmodifiedSys r` for every
positive baseline state `x₀ ∈ ℝ^7_{>0}` when perturbing `i ∈ {3, 4, 5, 6}`. -/
theorem envZUnmodified_hasWellDefinedDoseResponseAt_of_mem_Y
    {r : EnvZRates} (hr : r.IsPositiveUnmodified) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : ∀ k, 0 < x₀ k) {i : Fin 7} (hi : i ∈ ({3, 4, 5, 6} : Finset (Fin 7))) :
    (envZUnmodifiedSys r).HasWellDefinedDoseResponseAt i x₀ := by
  rw [RationalReactionSystem.hasWellDefinedDoseResponseAt_iff]
  refine ⟨max 0 (envZc r - ⟪envZAlphaY, x₀⟫_ℝ), fun lam hlam ↦ ?_⟩
  have hT₁ := envZ_inner_add_eUnit_pos (envZUnmodifiedSys_isPositiveConservationLaw_X r).2.1
    (inner_pos_of_isPositiveConservationLaw (envZUnmodifiedSys_isPositiveConservationLaw_X r) hx₀)
    i ((le_max_left _ _).trans hlam.le)
  have hT₂ : envZc r < ⟪envZAlphaY, x₀ + lam • eUnit i⟫_ℝ := by
    have hiY : envZAlphaY i = 1 := by fin_cases i <;> simp_all
    rw [inner_add_right, inner_smul_right, inner_eUnit_right, hiY, mul_one]
    linarith [lt_of_le_of_lt (le_max_right _ _) hlam]
  exact envZUnmodified_unique_posEquilibrium_of_pos hr hT₁ hT₂

/-- Unified dose-response well-definedness theorem for `envZUnmodifiedSys r`. -/
theorem envZUnmodified_hasWellDefinedDoseResponseAt
    {r : EnvZRates} (hr : r.IsPositiveUnmodified) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : ∀ k, 0 < x₀ k) (i : Fin 7)
    (hT₂ : i ∈ ({0, 1, 2} : Finset (Fin 7)) → envZc r < ⟪envZAlphaY, x₀⟫_ℝ) :
    (envZUnmodifiedSys r).HasWellDefinedDoseResponseAt i x₀ := by
  by_cases hi : i ∈ ({0, 1, 2} : Finset (Fin 7))
  · exact envZUnmodified_hasWellDefinedDoseResponseAt_of_mem_X hr hx₀ hi (hT₂ hi)
  · exact envZUnmodified_hasWellDefinedDoseResponseAt_of_mem_Y hr hx₀ (by fin_cases i <;> simp_all)

/-- Unconditional conservation-law aACR corollary for `envZUnmodifiedSys r`: for input
`i ∈ {Y, Y_P}` (`{3, 4}`), at least one species in `Σ_{T₁} = {0, 1, 2, 5, 6}` admits aACR at any
positive baseline state `x₀ ∈ ℝ^7_{>0}`. -/
theorem envZUnmodified_exists_admitsAACRAt_X
    {r : EnvZRates} (hr : r.IsPositiveUnmodified) {i : Fin 7}
    (hi : i ∈ ({3, 4} : Finset (Fin 7))) {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : ∀ k, 0 < x₀ k) :
    ∃ j ∈ ({0, 1, 2, 5, 6} : Finset (Fin 7)), (envZUnmodifiedSys r).AdmitsAACRAt i j x₀ :=
  envZUnmodified_exists_admitsAACRAt_X_of_input_Y r hi hx₀
    (envZUnmodified_hasWellDefinedDoseResponseAt_of_mem_Y hr hx₀ (by fin_cases i <;> simp_all))

/-- Unconditional conservation-law aACR corollary for `envZUnmodifiedSys r`: for input
`i ∈ {X, XT, X_P}` (`{0, 1, 2}`) and `envZc r < ⟪envZAlphaY, x₀⟫_ℝ`, at least one species in
`Σ_{T₂} = {3, 4, 5, 6}` admits aACR at `x₀`. -/
theorem envZUnmodified_exists_admitsAACRAt_Y
    {r : EnvZRates} (hr : r.IsPositiveUnmodified) {i : Fin 7}
    (hi : i ∈ ({0, 1, 2} : Finset (Fin 7))) {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : ∀ k, 0 < x₀ k)
    (hT₂ : envZc r < ⟪envZAlphaY, x₀⟫_ℝ) :
    ∃ j ∈ ({3, 4, 5, 6} : Finset (Fin 7)), (envZUnmodifiedSys r).AdmitsAACRAt i j x₀ :=
  envZUnmodified_exists_admitsAACRAt_Y_of_input_X r hi hx₀
    (envZUnmodified_hasWellDefinedDoseResponseAt_of_mem_X hr hx₀ hi hT₂)

/-! ### 3. Dose-response algebraic relations and Theorem 5.6 / Remark 5.5 polynomial proofs -/

private lemma envZUnmodified_doseResponse_relations
    {r : EnvZRates} (hr : r.IsPositiveUnmodified) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : ∀ k, 0 < x₀ k) (i : Fin 7)
    (hT₂ : i ∈ ({0, 1, 2} : Finset (Fin 7)) → envZc r < ⟪envZAlphaY, x₀⟫_ℝ) :
    let sys := envZUnmodifiedSys r
    let T₁ : ℝ → ℝ := fun lam ↦ ⟪envZAlphaX, x₀⟫_ℝ + lam * envZAlphaX i
    let T₂ : ℝ → ℝ := fun lam ↦ ⟪envZAlphaY, x₀⟫_ℝ + lam * envZAlphaY i
    ∃ lam₀ : ℝ, ∀ lam > lam₀,
      0 < sys.doseResponseCurve i 5 x₀ lam ∧ 0 < sys.doseResponseCurve i 3 x₀ lam ∧
      sys.doseResponseCurve i 0 x₀ lam =
        (r.km1 + r.k2) * r.k4 / (r.k1 * r.k2) * sys.doseResponseCurve i 5 x₀ lam ∧
      sys.doseResponseCurve i 1 x₀ lam = r.k4 / r.k2 * sys.doseResponseCurve i 5 x₀ lam ∧
      sys.doseResponseCurve i 4 x₀ lam = envZc r ∧
      sys.doseResponseCurve i 2 x₀ lam =
        envZb r * (sys.doseResponseCurve i 5 x₀ lam / sys.doseResponseCurve i 3 x₀ lam) ∧
      sys.doseResponseCurve i 6 x₀ lam = r.k4 / r.k6 * sys.doseResponseCurve i 5 x₀ lam ∧
      sys.doseResponseCurve i 3 x₀ lam =
        T₂ lam - envZc r - envZd r * sys.doseResponseCurve i 5 x₀ lam ∧
      sys.doseResponseCurve i 2 x₀ lam = T₁ lam - envZa r * sys.doseResponseCurve i 5 x₀ lam := by
  have hdose := envZUnmodified_hasWellDefinedDoseResponseAt hr hx₀ i hT₂
  obtain ⟨lam₁, hlam₁⟩ := (envZUnmodifiedSys r).doseResponseVec_spec hdose
  refine ⟨max lam₁ 0, fun lam hlam ↦ ?_⟩
  obtain ⟨hx_eq, hx_mem⟩ := hlam₁ lam (lt_of_le_of_lt (le_max_left _ _) hlam)
  obtain ⟨hx5, hx3, hx0, hx1, hx4, hx2, hx6⟩ :=
    (envZUnmodified_positiveEquilibrium_iff hr _).mp hx_eq
  have hinnerX := (envZUnmodifiedSys r).inner_doseResponseVec_eq_of_mem
    (envZUnmodifiedSys_isPositiveConservationLaw_X r).1 hx_mem
  have hinnerY := (envZUnmodifiedSys r).inner_doseResponseVec_eq_of_mem
    (envZUnmodifiedSys_isPositiveConservationLaw_Y r).1 hx_mem
  have hy_eq : (envZUnmodifiedSys r).doseResponseCurve i 3 x₀ lam =
      (⟪envZAlphaY, x₀⟫_ℝ + lam * envZAlphaY i) - envZc r -
        envZd r * (envZUnmodifiedSys r).doseResponseCurve i 5 x₀ lam := by
    rw [inner_envZAlphaY, hx4, hx6] at hinnerY
    simp only [RationalReactionSystem.doseResponseVec_apply] at hinnerY
    rw [envZd_def]; linarith
  have hx₂_eq : (envZUnmodifiedSys r).doseResponseCurve i 2 x₀ lam =
      (⟪envZAlphaX, x₀⟫_ℝ + lam * envZAlphaX i) -
        envZa r * (envZUnmodifiedSys r).doseResponseCurve i 5 x₀ lam := by
    rw [inner_envZAlphaX, hx0, hx1, hx6] at hinnerX
    simp only [RationalReactionSystem.doseResponseVec_apply] at hinnerX
    rw [envZa_def]; linarith
  exact ⟨hx5, hx3, hx0, hx1, hx4, hx2, hx6, hy_eq, hx₂_eq⟩

/-- Annihilating quadratic steady-state relation
`(a * u - T₁(λ)) * (T₂(λ) - c - d * u) + b * u = 0` satisfied by
`u = doseResponseCurve i 5 x₀ λ` (`[X_PY]`) for all sufficiently large `λ`. -/
theorem envZUnmodified_XPY_poly_eq
    {r : EnvZRates} (hr : r.IsPositiveUnmodified) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : ∀ k, 0 < x₀ k) (i : Fin 7)
    (hT₂ : i ∈ ({0, 1, 2} : Finset (Fin 7)) → envZc r < ⟪envZAlphaY, x₀⟫_ℝ) :
    let sys := envZUnmodifiedSys r
    let T₁ : ℝ → ℝ := fun lam ↦ ⟪envZAlphaX, x₀⟫_ℝ + lam * envZAlphaX i
    let T₂ : ℝ → ℝ := fun lam ↦ ⟪envZAlphaY, x₀⟫_ℝ + lam * envZAlphaY i
    let a := envZa r; let b := envZb r; let c := envZc r; let d := envZd r
    ∃ lam₀ : ℝ, ∀ lam > lam₀,
      let u := sys.doseResponseCurve i 5 x₀ lam
      (a * u - T₁ lam) * (T₂ lam - c - d * u) + b * u = 0 := by
  obtain ⟨lam₀, hrel⟩ := envZUnmodified_doseResponse_relations hr hx₀ i hT₂
  refine ⟨lam₀, fun lam hlam ↦ ?_⟩
  obtain ⟨_, hy_pos, _, _, _, hx₂_rat, _, hy_lin, hx₂_lin⟩ := hrel lam hlam
  dsimp only at hy_lin hx₂_lin ⊢
  rw [← hy_lin]; rw [hx₂_lin] at hx₂_rat
  have hy0 : (envZUnmodifiedSys r).doseResponseCurve i 3 x₀ lam ≠ 0 := hy_pos.ne'
  field_simp [hy0] at hx₂_rat; linear_combination -hx₂_rat

private lemma envZ_leadingCoeff_monomial_add {d : ℕ} {q : Polynomial ℝ} (hq : q ≠ 0)
    {R : Polynomial (Polynomial ℝ)} (hR : R.degree < d) :
    (Polynomial.monomial d q + R) ≠ 0 ∧ (Polynomial.monomial d q + R).leadingCoeff = q := by
  have hdeg : R.degree < (Polynomial.monomial d q).degree := by
    rwa [Polynomial.degree_monomial d hq]
  have hne : Polynomial.monomial d q + R ≠ 0 := by
    intro h; have := congrArg Polynomial.degree h
    rw [Polynomial.degree_add_eq_left_of_degree_lt hdeg,
      Polynomial.degree_monomial d hq, Polynomial.degree_zero] at this
    exact WithBot.coe_ne_bot this
  exact ⟨hne, by
    rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt hdeg, Polynomial.leadingCoeff_monomial]⟩

private lemma envZ_admitsAACRAt_of_linear_poly
    {r : EnvZRates} {α : EuclideanSpace ℝ (Fin 7)}
    (hα : (envZUnmodifiedSys r).IsPositiveConservationLaw α)
    {i j : Fin 7} (hi : i ∉ conservationSupport α) (hj : j ∈ conservationSupport α)
    {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hdose : (envZUnmodifiedSys r).HasWellDefinedDoseResponseAt i x₀)
    (q p₀ : Polynomial ℝ) (hq0 : q.eval 0 ≠ 0)
    (hroot : ∃ lam₀ : ℝ, ∀ lam > lam₀,
      q.eval ((envZUnmodifiedSys r).doseResponseCurve i j x₀ lam) * lam +
        p₀.eval ((envZUnmodifiedSys r).doseResponseCurve i j x₀ lam) = 0) :
    (envZUnmodifiedSys r).AdmitsAACRAt i j x₀ := by
  have hq_ne : q ≠ 0 := fun h ↦ hq0 (by simp [h])
  have hR : (Polynomial.C p₀).degree < ((1 : ℕ) : WithBot ℕ) :=
    Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr zero_lt_one)
  obtain ⟨hP_ne, hlead⟩ := envZ_leadingCoeff_monomial_add hq_ne hR
  obtain ⟨lam₀, hlam₀⟩ := hroot
  refine admitsAACRAt_of_leadingCoeff_eval_zero_ne_zero (envZUnmodifiedSys r) i j x₀ hdose α hα
    hi hj (Polynomial.monomial 1 q + Polynomial.C p₀) hP_ne ⟨lam₀, fun lam hlam ↦ ?_⟩
    (by rw [hlead]; exact hq0)
  rw [bivariateEval_add, bivariateEval_monomial, bivariateEval_C, pow_one]
  exact hlam₀ lam hlam

private lemma envZ_divergesAt_of_linear_poly
    {r : EnvZRates} {i j : Fin 7} {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hdose : (envZUnmodifiedSys r).HasWellDefinedDoseResponseAt i x₀)
    (q p₀ : Polynomial ℝ) (hq_ne : q ≠ 0) (hq : ∀ t : ℝ, 0 ≤ t → q.eval t ≠ 0)
    (hroot : ∃ lam₀ : ℝ, ∀ lam > lam₀,
      q.eval ((envZUnmodifiedSys r).doseResponseCurve i j x₀ lam) * lam +
        p₀.eval ((envZUnmodifiedSys r).doseResponseCurve i j x₀ lam) = 0) :
    (envZUnmodifiedSys r).DivergesAt i j x₀ := by
  have hR : (Polynomial.C p₀).degree < ((1 : ℕ) : WithBot ℕ) :=
    Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr zero_lt_one)
  obtain ⟨hP_ne, hlead⟩ := envZ_leadingCoeff_monomial_add hq_ne hR
  obtain ⟨lam₀, hlam₀⟩ := hroot
  refine doseResponseCurve_divergesAt_of_forall_nonneg_ne_zero (envZUnmodifiedSys r) i j x₀ hdose
    (Polynomial.monomial 1 q + Polynomial.C p₀) hP_ne ⟨lam₀, fun lam hlam ↦ ?_⟩
    (by rw [hlead]; exact hq)
  rw [bivariateEval_add, bivariateEval_monomial, bivariateEval_C, pow_one]
  exact hlam₀ lam hlam

/-- Leading-coefficient polynomial proof that `X_PY` (`5`) admits aACR with respect to input
`i ∈ {X, XT, X_P}` (`{0, 1, 2}`) when `envZc r < ⟪envZAlphaY, x₀⟫_ℝ`, using
`q(u) = -(T₂ - c - d * u)`. -/
theorem envZUnmodified_XPY_admitsAACRAt_of_X_via_poly
    {r : EnvZRates} (hr : r.IsPositiveUnmodified) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : ∀ k, 0 < x₀ k) {i : Fin 7} (hi : i ∈ ({0, 1, 2} : Finset (Fin 7)))
    (hT₂ : envZc r < ⟪envZAlphaY, x₀⟫_ℝ) :
    (envZUnmodifiedSys r).AdmitsAACRAt i 5 x₀ := by
  have hdose := envZUnmodified_hasWellDefinedDoseResponseAt_of_mem_X hr hx₀ hi hT₂
  have hiX : envZAlphaX i = 1 := by fin_cases i <;> simp_all
  have hiY : envZAlphaY i = 0 := by fin_cases i <;> simp_all
  set C₁ := ⟪envZAlphaX, x₀⟫_ℝ; set T₂ := ⟪envZAlphaY, x₀⟫_ℝ
  set a := envZa r; set b := envZb r; set c := envZc r; set d := envZd r
  let q : Polynomial ℝ := -(Polynomial.C (T₂ - c) - Polynomial.C d * Polynomial.X)
  let p₀ : Polynomial ℝ :=
    (Polynomial.C a * Polynomial.X - Polynomial.C C₁) *
      (Polynomial.C (T₂ - c) - Polynomial.C d * Polynomial.X) +
      Polynomial.C b * Polynomial.X
  have hq0 : q.eval 0 ≠ 0 := by
    have hev : q.eval 0 = -(T₂ - c) := by simp [q]
    rw [hev]; exact neg_ne_zero.mpr (sub_pos.mpr hT₂).ne'
  refine envZ_admitsAACRAt_of_linear_poly (envZUnmodifiedSys_isPositiveConservationLaw_Y r)
    (i := i) (j := 5) (by fin_cases i <;> simp_all) (by simp) hdose q p₀ hq0 ?_
  obtain ⟨lam₀, hpoly⟩ := envZUnmodified_XPY_poly_eq hr hx₀ i (fun _ ↦ hT₂)
  refine ⟨lam₀, fun lam hlam ↦ ?_⟩
  have h := hpoly lam hlam; dsimp only at h; rw [hiX, hiY, mul_one, mul_zero, add_zero] at h
  simp only [q, p₀, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  linear_combination h

/-- Leading-coefficient polynomial proof that `X_PY` (`5`) admits aACR with respect to input
`i ∈ {Y, Y_P}` (`{3, 4}`), using `q(u) = a * u - T₁`. -/
theorem envZUnmodified_XPY_admitsAACRAt_of_Y_via_poly
    {r : EnvZRates} (hr : r.IsPositiveUnmodified) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : ∀ k, 0 < x₀ k) {i : Fin 7} (hi : i ∈ ({3, 4} : Finset (Fin 7))) :
    (envZUnmodifiedSys r).AdmitsAACRAt i 5 x₀ := by
  have hiX_not : i ∉ ({0, 1, 2} : Finset (Fin 7)) := by fin_cases i <;> simp_all
  have hdose := envZUnmodified_hasWellDefinedDoseResponseAt hr hx₀ i (fun h ↦ absurd h hiX_not)
  have hiX : envZAlphaX i = 0 := by fin_cases i <;> simp_all
  have hiY : envZAlphaY i = 1 := by fin_cases i <;> simp_all
  set T₁ := ⟪envZAlphaX, x₀⟫_ℝ; set C₂ := ⟪envZAlphaY, x₀⟫_ℝ
  have hT₁ := inner_pos_of_isPositiveConservationLaw
    (envZUnmodifiedSys_isPositiveConservationLaw_X r) hx₀
  set a := envZa r; set b := envZb r; set c := envZc r; set d := envZd r
  let q : Polynomial ℝ := Polynomial.C a * Polynomial.X - Polynomial.C T₁
  let p₀ : Polynomial ℝ :=
    (Polynomial.C a * Polynomial.X - Polynomial.C T₁) *
      (Polynomial.C (C₂ - c) - Polynomial.C d * Polynomial.X) +
      Polynomial.C b * Polynomial.X
  have hq0 : q.eval 0 ≠ 0 := by
    have hev : q.eval 0 = -T₁ := by simp [q]
    rw [hev]; exact neg_ne_zero.mpr hT₁.ne'
  refine envZ_admitsAACRAt_of_linear_poly (envZUnmodifiedSys_isPositiveConservationLaw_X r)
    (i := i) (j := 5) (by fin_cases i <;> simp_all) (by simp) hdose q p₀ hq0 ?_
  obtain ⟨lam₀, hpoly⟩ := envZUnmodified_XPY_poly_eq hr hx₀ i (fun h ↦ absurd h hiX_not)
  refine ⟨lam₀, fun lam hlam ↦ ?_⟩
  have h := hpoly lam hlam; dsimp only at h; rw [hiX, hiY, mul_zero, add_zero, mul_one] at h
  simp only [q, p₀, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X]
  linear_combination h

/-- Explicit polynomial root-exclusion proof that `X_PY` (`5`) diverges to `+∞` with respect to
input `i ∈ {X_PY, XTY_P}` (`{5, 6}`), using quadratic `P(u, λ)` with leading coefficient
`q(u) = -1`. -/
theorem envZUnmodified_XPY_divergesAt_of_XY_via_poly
    {r : EnvZRates} (hr : r.IsPositiveUnmodified) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : ∀ k, 0 < x₀ k) {i : Fin 7} (hi : i ∈ ({5, 6} : Finset (Fin 7))) :
    (envZUnmodifiedSys r).DivergesAt i 5 x₀ := by
  have hiX_not : i ∉ ({0, 1, 2} : Finset (Fin 7)) := by fin_cases i <;> simp_all
  have hdose := envZUnmodified_hasWellDefinedDoseResponseAt hr hx₀ i (fun h ↦ absurd h hiX_not)
  have hiX : envZAlphaX i = 1 := by fin_cases i <;> simp_all
  have hiY : envZAlphaY i = 1 := by fin_cases i <;> simp_all
  set C₁ := ⟪envZAlphaX, x₀⟫_ℝ; set C₂ := ⟪envZAlphaY, x₀⟫_ℝ
  set a := envZa r; set b := envZb r; set c := envZc r; set d := envZd r
  let q : Polynomial ℝ := Polynomial.C (-1)
  let p₁ : Polynomial ℝ := Polynomial.C (a + d) * Polynomial.X + Polynomial.C (c - C₁ - C₂)
  let p₀ : Polynomial ℝ :=
    (Polynomial.C a * Polynomial.X - Polynomial.C C₁) *
      (Polynomial.C (C₂ - c) - Polynomial.C d * Polynomial.X) +
      Polynomial.C b * Polynomial.X
  let R : Polynomial (Polynomial ℝ) := Polynomial.monomial 1 p₁ + Polynomial.C p₀
  have hq_ne : q ≠ 0 := by simp [q]
  have hR : R.degree < ((2 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_add_le _ _).trans_lt (max_lt
      ((Polynomial.degree_monomial_le 1 p₁).trans_lt (by norm_cast))
      (Polynomial.degree_C_le.trans_lt (by norm_cast)))
  obtain ⟨hP_ne, hlead⟩ := envZ_leadingCoeff_monomial_add hq_ne hR
  obtain ⟨lam₀, hpoly⟩ := envZUnmodified_XPY_poly_eq hr hx₀ i (fun h ↦ absurd h hiX_not)
  refine doseResponseCurve_divergesAt_of_forall_nonneg_ne_zero (envZUnmodifiedSys r) i 5 x₀ hdose
    (Polynomial.monomial 2 q + R) hP_ne ⟨lam₀, fun lam hlam ↦ ?_⟩
    (fun t _ ↦ by rw [hlead]; simp [q])
  have h := hpoly lam hlam; dsimp only at h; simp only [hiX, hiY, mul_one] at h
  simp only [R, q, p₁, p₀, bivariateEval_add, bivariateEval_monomial, bivariateEval_C,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, pow_one]
  linear_combination h

/-- Explicit polynomial root-exclusion proof that `Y` (`3`) diverges to `+∞` with respect to input
`i ∈ {X_PY, XTY_P}` (`{5, 6}`), using `q(y) = (a / d - 1) * y + b / d` with `a > d`. -/
theorem envZUnmodified_Y_divergesAt_of_XY_via_poly
    {r : EnvZRates} (hr : r.IsPositiveUnmodified) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : ∀ k, 0 < x₀ k) {i : Fin 7} (hi : i ∈ ({5, 6} : Finset (Fin 7))) :
    (envZUnmodifiedSys r).DivergesAt i 3 x₀ := by
  have hiX_not : i ∉ ({0, 1, 2} : Finset (Fin 7)) := by fin_cases i <;> simp_all
  have hdose := envZUnmodified_hasWellDefinedDoseResponseAt hr hx₀ i (fun h ↦ absurd h hiX_not)
  have hiX : envZAlphaX i = 1 := by fin_cases i <;> simp_all
  have hiY : envZAlphaY i = 1 := by fin_cases i <;> simp_all
  have hb := envZb_pos hr; have hd := envZd_pos hr; have had := envZd_lt_envZa hr
  set C₁ := ⟪envZAlphaX, x₀⟫_ℝ; set C₂ := ⟪envZAlphaY, x₀⟫_ℝ
  set a := envZa r; set b := envZb r; set c := envZc r; set d := envZd r
  let q : Polynomial ℝ := Polynomial.C (a / d - 1) * Polynomial.X + Polynomial.C (b / d)
  let p₀ : Polynomial ℝ :=
    Polynomial.C (a / d) * (Polynomial.C (C₂ - c) - Polynomial.X) * Polynomial.X +
      Polynomial.C (b / d) * (Polynomial.C (C₂ - c) - Polynomial.X) -
      Polynomial.C C₁ * Polynomial.X
  have hq : ∀ t : ℝ, 0 ≤ t → q.eval t ≠ 0 := by
    intro t ht
    have h1 : 0 < a / d - 1 := sub_pos.mpr ((one_lt_div hd).mpr had)
    have h2 : 0 < b / d := div_pos hb hd
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hq_ne : q ≠ 0 := fun h ↦ hq 0 le_rfl (by simp [h])
  refine envZ_divergesAt_of_linear_poly hdose q p₀ hq_ne hq ?_
  obtain ⟨lam₀, hrel⟩ := envZUnmodified_doseResponse_relations hr hx₀ i (fun h ↦ absurd h hiX_not)
  refine ⟨lam₀, fun lam hlam ↦ ?_⟩
  obtain ⟨_, hy_pos, _, _, _, hx₂_rat, _, hy_lin, hx₂_lin⟩ := hrel lam hlam
  dsimp only at hy_lin hx₂_lin; rw [hiY, mul_one] at hy_lin; rw [hiX, mul_one] at hx₂_lin
  have hy0 : (envZUnmodifiedSys r).doseResponseCurve i 3 x₀ lam ≠ 0 := hy_pos.ne'
  rw [hx₂_lin] at hx₂_rat; field_simp [hy0] at hx₂_rat
  have hd_ne : d ≠ 0 := hd.ne'
  simp only [q, p₀, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  set y := (envZUnmodifiedSys r).doseResponseCurve i 3 x₀ lam
  set u := (envZUnmodifiedSys r).doseResponseCurve i 5 x₀ lam
  have hu_eq : d * u = C₂ + lam - c - y := by linarith
  have hid : ((a / d - 1) * y + b / d) * lam +
        (a / d * (C₂ - c - y) * y + b / d * (C₂ - c - y) - C₁ * y) =
      ((a * (d * u) - d * (C₁ + lam)) * y + b * (d * u)) / d := by
    rw [hu_eq]; field_simp [hd_ne]; ring
  rw [hid]
  have hfac : (a * (d * u) - d * (C₁ + lam)) * y + b * (d * u) =
      d * ((a * u - (C₁ + lam)) * y + b * u) := by ring
  rw [hfac, show (a * u - (C₁ + lam)) * y + b * u = 0 by linear_combination -hx₂_rat]
  ring

/-! ### 4. Asymptotic limit helpers and complete 49-entry Table 1 classification -/

private lemma tendsto_linear_atTop {a b : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun lam : ℝ ↦ a * lam + b) Filter.atTop Filter.atTop :=
  (Filter.tendsto_id.const_mul_atTop ha).atTop_add tendsto_const_nhds

private lemma tendsto_nhds_of_eventually_eq_const_mul {f g : ℝ → ℝ} {c L : ℝ}
    (hg : Filter.Tendsto g Filter.atTop (nhds L))
    (heq : ∀ᶠ lam in Filter.atTop, f lam = c * g lam) :
    Filter.Tendsto f Filter.atTop (nhds (c * L)) :=
  (hg.const_mul c).congr' (heq.mono fun _ h ↦ h.symm)

private lemma tendsto_atTop_of_eventually_eq_const_mul {f g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg : Filter.Tendsto g Filter.atTop Filter.atTop)
    (heq : ∀ᶠ lam in Filter.atTop, f lam = c * g lam) :
    Filter.Tendsto f Filter.atTop Filter.atTop :=
  (hg.const_mul_atTop hc).congr' (heq.mono fun _ h ↦ h.symm)

private lemma tendsto_linear_quot_of_tendsto_atTop
    {x numRest denRest : ℝ → ℝ} {a c b₀ d₀ : ℝ} (hc : c ≠ 0)
    (hx : Filter.Tendsto x Filter.atTop Filter.atTop)
    (hnum : Filter.Tendsto numRest Filter.atTop (nhds b₀))
    (hden : Filter.Tendsto denRest Filter.atTop (nhds d₀)) :
    Filter.Tendsto (fun lam ↦ (a * x lam + numRest lam) / (c * x lam + denRest lam))
      Filter.atTop (nhds (a / c)) := by
  have hx_inv : Filter.Tendsto (fun lam ↦ (x lam)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hx
  have hquot : Filter.Tendsto
      (fun lam ↦ (a + numRest lam * (x lam)⁻¹) / (c + denRest lam * (x lam)⁻¹))
      Filter.atTop (nhds ((a + 0) / (c + 0))) :=
    (tendsto_const_nhds.add (by simpa using hnum.mul hx_inv)).div
      (tendsto_const_nhds.add (by simpa using hden.mul hx_inv)) (by simpa using hc)
  rw [add_zero, add_zero] at hquot
  refine hquot.congr' ?_
  filter_upwards [hx (Filter.Ioi_mem_atTop 0)] with lam hlam
  have hx0 : x lam ≠ 0 := hlam.ne'; field_simp [hx0]

private lemma admitsAACRAt_of_tendsto {n : ℕ} {sys : RationalReactionSystem n}
    {i j : Fin n} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hdose : sys.HasWellDefinedDoseResponseAt i x₀) {L : ℝ} (hL : 0 < L)
    (hlim : Filter.Tendsto (sys.doseResponseCurve i j x₀) Filter.atTop (nhds L)) :
    sys.AdmitsAACRAt i j x₀ ∧ Filter.Tendsto (sys.doseResponseCurve i j x₀) Filter.atTop (nhds L) :=
  ⟨(sys.admitsAACRAt_iff i j x₀).mpr ⟨hdose, L, hL, hlim⟩, hlim⟩

private lemma envZUnmodified_pair_asymptotics
    {p q u : ℝ → ℝ} {b P₀ c₁ Q₀ c₂ lam₀ : ℝ}
    (hb : 0 < b) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (_hP₀ : 0 < P₀)
    (hp_pos : ∀ lam > lam₀, 0 < p lam) (_hq_pos : ∀ lam > lam₀, 0 < q lam)
    (hpq : ∀ lam > lam₀, p lam * q lam = b * u lam)
    (hp_eq : ∀ lam > lam₀, p lam = P₀ - c₁ * u lam)
    (hq_eq : ∀ lam > lam₀, q lam = lam + Q₀ - c₂ * u lam) :
    Filter.Tendsto p Filter.atTop (nhds 0) ∧ Filter.Tendsto q Filter.atTop Filter.atTop ∧
      Filter.Tendsto u Filter.atTop (nhds (P₀ / c₁)) := by
  set uStar : ℝ := P₀ / c₁
  have hu_lt : ∀ lam > lam₀, u lam < uStar := fun lam hlam ↦ by
    have := hp_pos lam hlam; have := hp_eq lam hlam; rw [lt_div_iff₀ hc₁]; linarith
  have hq_ge : ∀ lam > lam₀, 1 * lam + (Q₀ - c₂ * uStar) ≤ q lam := fun lam hlam ↦ by
    have := hq_eq lam hlam
    have hmul : c₂ * u lam ≤ c₂ * uStar := mul_le_mul_of_nonneg_left (hu_lt lam hlam).le hc₂
    linarith
  have hq_lim : Filter.Tendsto q Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono' _ ((Filter.eventually_gt_atTop lam₀).mono hq_ge)
      (tendsto_linear_atTop zero_lt_one)
  have hp_lim : Filter.Tendsto p Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ ↦ (0 : ℝ)) (h := fun lam ↦ (b * uStar) / (1 * lam + (Q₀ - c₂ * uStar)))
      tendsto_const_nhds (tendsto_const_nhds.div_atTop (tendsto_linear_atTop zero_lt_one))
      ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ (hp_pos lam hlam).le) ?_
    filter_upwards [Filter.eventually_gt_atTop (max lam₀ (c₂ * uStar - Q₀))] with lam hlam
    have hlam1 : lam₀ < lam := lt_of_le_of_lt (le_max_left _ _) hlam
    have hden : 0 < 1 * lam + (Q₀ - c₂ * uStar) := by
      linarith [lt_of_le_of_lt (le_max_right _ _) hlam]
    rw [le_div_iff₀ hden]
    have h1 := hq_ge lam hlam1; have h2 := hpq lam hlam1; have h3 := hu_lt lam hlam1
    have hle1 : p lam * (1 * lam + (Q₀ - c₂ * uStar)) ≤ p lam * q lam :=
      mul_le_mul_of_nonneg_left h1 (hp_pos lam hlam1).le
    have hle2 : b * u lam ≤ b * uStar := mul_le_mul_of_nonneg_left h3.le hb.le
    linarith
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds uStar) := by
    have hlim' : Filter.Tendsto (fun lam ↦ (P₀ - p lam) / c₁) Filter.atTop (nhds uStar) := by
      simpa [uStar] using (tendsto_const_nhds.sub hp_lim).div_const c₁
    refine hlim'.congr' ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ ?_)
    have := hp_eq lam hlam; rw [div_eq_iff hc₁.ne']
    have hu' : uStar * c₁ = P₀ := div_mul_cancel₀ P₀ hc₁.ne'; linarith
  exact ⟨hp_lim, hq_lim, hu_lim⟩

private lemma envZUnmodified_row_from_u_tendsto_nhds
    {r : EnvZRates} (hr : r.IsPositiveUnmodified) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : ∀ k, 0 < x₀ k) (i : Fin 7)
    (hT₂ : i ∈ ({0, 1, 2} : Finset (Fin 7)) → envZc r < ⟪envZAlphaY, x₀⟫_ℝ)
    {uStar : ℝ} (huStar : 0 < uStar)
    (hu_lim : Filter.Tendsto ((envZUnmodifiedSys r).doseResponseCurve i 5 x₀)
      Filter.atTop (nhds uStar)) :
    let sys := envZUnmodifiedSys r
    (sys.AdmitsAACRAt i 0 x₀ ∧ Filter.Tendsto (sys.doseResponseCurve i 0 x₀) Filter.atTop
      (nhds ((r.km1 + r.k2) * r.k4 / (r.k1 * r.k2) * uStar))) ∧
    (sys.AdmitsAACRAt i 1 x₀ ∧ Filter.Tendsto (sys.doseResponseCurve i 1 x₀) Filter.atTop
      (nhds (r.k4 / r.k2 * uStar))) ∧
    (sys.AdmitsACR 4 ∧ sys.AdmitsAACRAt i 4 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve i 4 x₀) Filter.atTop (nhds (envZc r))) ∧
    (sys.AdmitsAACRAt i 5 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve i 5 x₀) Filter.atTop (nhds uStar)) ∧
    (sys.AdmitsAACRAt i 6 x₀ ∧ Filter.Tendsto (sys.doseResponseCurve i 6 x₀) Filter.atTop
      (nhds (r.k4 / r.k6 * uStar))) := by
  have hdose := envZUnmodified_hasWellDefinedDoseResponseAt hr hx₀ i hT₂
  obtain ⟨lam₀, hrel⟩ := envZUnmodified_doseResponse_relations hr hx₀ i hT₂
  have hr' : r.IsPositiveUnmodified := hr; obtain ⟨hk1, hkm1, hk2, _, _, hk4, _, _, hk6⟩ := hr'
  have hx₀_lim := tendsto_nhds_of_eventually_eq_const_mul hu_lim
    ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ (hrel lam hlam).2.2.1)
  have hx₁_lim := tendsto_nhds_of_eventually_eq_const_mul hu_lim
    ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ (hrel lam hlam).2.2.2.1)
  have hx₆_lim := tendsto_nhds_of_eventually_eq_const_mul hu_lim
    ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ (hrel lam hlam).2.2.2.2.2.2.1)
  have hx₄_lim : Filter.Tendsto ((envZUnmodifiedSys r).doseResponseCurve i 4 x₀)
      Filter.atTop (nhds (envZc r)) := tendsto_const_nhds.congr'
    ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ (hrel lam hlam).2.2.2.2.1.symm)
  exact ⟨admitsAACRAt_of_tendsto hdose (by positivity) hx₀_lim,
    admitsAACRAt_of_tendsto hdose (by positivity) hx₁_lim,
    ⟨envZUnmodified_Yp_admitsACR hr, admitsAACRAt_of_tendsto hdose (envZc_pos hr) hx₄_lim⟩,
    admitsAACRAt_of_tendsto hdose huStar hu_lim,
    admitsAACRAt_of_tendsto hdose (by positivity) hx₆_lim⟩

private lemma envZUnmodified_table1_row_X
    {r : EnvZRates} (hr : r.IsPositiveUnmodified) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : ∀ k, 0 < x₀ k) {i : Fin 7} (hi : i ∈ ({0, 1, 2} : Finset (Fin 7)))
    (hT₂ : envZc r < ⟪envZAlphaY, x₀⟫_ℝ) :
    let sys := envZUnmodifiedSys r
    let T₂ := ⟪envZAlphaY, x₀⟫_ℝ; let c := envZc r; let d := envZd r
    (sys.AdmitsAACRAt i 0 x₀ ∧ Filter.Tendsto (sys.doseResponseCurve i 0 x₀) Filter.atTop
      (nhds ((r.km1 + r.k2) * r.k4 / (r.k1 * r.k2) * ((T₂ - c) / d)))) ∧
    (sys.AdmitsAACRAt i 1 x₀ ∧ Filter.Tendsto (sys.doseResponseCurve i 1 x₀) Filter.atTop
      (nhds (r.k4 / r.k2 * ((T₂ - c) / d)))) ∧
    sys.DivergesAt i 2 x₀ ∧ sys.ExtinctAt i 3 x₀ ∧
    (sys.AdmitsACR 4 ∧ sys.AdmitsAACRAt i 4 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve i 4 x₀) Filter.atTop (nhds c)) ∧
    (sys.AdmitsAACRAt i 5 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve i 5 x₀) Filter.atTop (nhds ((T₂ - c) / d))) ∧
    (sys.AdmitsAACRAt i 6 x₀ ∧ Filter.Tendsto (sys.doseResponseCurve i 6 x₀) Filter.atTop
      (nhds (r.k4 / r.k6 * ((T₂ - c) / d)))) := by
  have hdose := envZUnmodified_hasWellDefinedDoseResponseAt_of_mem_X hr hx₀ hi hT₂
  obtain ⟨lam₀, hrel⟩ := envZUnmodified_doseResponse_relations hr hx₀ i (fun _ ↦ hT₂)
  have hiX : envZAlphaX i = 1 := by fin_cases i <;> simp_all
  have hiY : envZAlphaY i = 0 := by fin_cases i <;> simp_all
  have ha := envZa_pos hr; have hb := envZb_pos hr; have hd := envZd_pos hr
  obtain ⟨hy_lim, hx₂_lim, hu_lim⟩ := envZUnmodified_pair_asymptotics
    (p := (envZUnmodifiedSys r).doseResponseCurve i 3 x₀)
    (q := (envZUnmodifiedSys r).doseResponseCurve i 2 x₀)
    (u := (envZUnmodifiedSys r).doseResponseCurve i 5 x₀)
    hb hd ha.le (sub_pos.mpr hT₂) (fun lam hlam ↦ (hrel lam hlam).2.1)
    (fun lam hlam ↦ by
      obtain ⟨hu_pos, hy_pos, _, _, _, hx₂_rat, _⟩ := hrel lam hlam; rw [hx₂_rat]; positivity)
    (fun lam hlam ↦ by
      obtain ⟨_, hy_pos, _, _, _, hx₂_rat, _⟩ := hrel lam hlam
      rw [hx₂_rat]; field_simp [hy_pos.ne'])
    (fun lam hlam ↦ by
      have h := (hrel lam hlam).2.2.2.2.2.2.2.1; dsimp only at h
      rw [hiY, mul_zero, add_zero] at h; exact h)
    (fun lam hlam ↦ by
      have h := (hrel lam hlam).2.2.2.2.2.2.2.2; dsimp only at h
      rw [hiX, mul_one] at h; linarith)
  obtain ⟨r0, r1, r4, r5, r6⟩ := envZUnmodified_row_from_u_tendsto_nhds hr hx₀ i
    (fun _ ↦ hT₂) (div_pos (sub_pos.mpr hT₂) hd) hu_lim
  exact ⟨r0, r1, (RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, hx₂_lim⟩,
    (RationalReactionSystem.extinctAt_iff _ _ _ _).mpr ⟨hdose, hy_lim⟩, r4, r5, r6⟩

private lemma envZUnmodified_table1_row_Y
    {r : EnvZRates} (hr : r.IsPositiveUnmodified) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : ∀ k, 0 < x₀ k) {i : Fin 7} (hi : i ∈ ({3, 4} : Finset (Fin 7))) :
    let sys := envZUnmodifiedSys r
    let T₁ := ⟪envZAlphaX, x₀⟫_ℝ; let a := envZa r; let c := envZc r
    (sys.AdmitsAACRAt i 0 x₀ ∧ Filter.Tendsto (sys.doseResponseCurve i 0 x₀) Filter.atTop
      (nhds ((r.km1 + r.k2) * r.k4 / (r.k1 * r.k2) * (T₁ / a)))) ∧
    (sys.AdmitsAACRAt i 1 x₀ ∧ Filter.Tendsto (sys.doseResponseCurve i 1 x₀) Filter.atTop
      (nhds (r.k4 / r.k2 * (T₁ / a)))) ∧
    sys.ExtinctAt i 2 x₀ ∧ sys.DivergesAt i 3 x₀ ∧
    (sys.AdmitsACR 4 ∧ sys.AdmitsAACRAt i 4 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve i 4 x₀) Filter.atTop (nhds c)) ∧
    (sys.AdmitsAACRAt i 5 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve i 5 x₀) Filter.atTop (nhds (T₁ / a))) ∧
    (sys.AdmitsAACRAt i 6 x₀ ∧ Filter.Tendsto (sys.doseResponseCurve i 6 x₀) Filter.atTop
      (nhds (r.k4 / r.k6 * (T₁ / a)))) := by
  have hiX_not : i ∉ ({0, 1, 2} : Finset (Fin 7)) := by fin_cases i <;> simp_all
  have hdose := envZUnmodified_hasWellDefinedDoseResponseAt hr hx₀ i (fun h ↦ absurd h hiX_not)
  obtain ⟨lam₀, hrel⟩ := envZUnmodified_doseResponse_relations hr hx₀ i (fun h ↦ absurd h hiX_not)
  have hiX : envZAlphaX i = 0 := by fin_cases i <;> simp_all
  have hiY : envZAlphaY i = 1 := by fin_cases i <;> simp_all
  have ha := envZa_pos hr; have hb := envZb_pos hr; have hd := envZd_pos hr
  have hT₁_pos := inner_pos_of_isPositiveConservationLaw
    (envZUnmodifiedSys_isPositiveConservationLaw_X r) hx₀
  obtain ⟨hx₂_lim, hy_lim, hu_lim⟩ := envZUnmodified_pair_asymptotics
    (p := (envZUnmodifiedSys r).doseResponseCurve i 2 x₀)
    (q := (envZUnmodifiedSys r).doseResponseCurve i 3 x₀)
    (u := (envZUnmodifiedSys r).doseResponseCurve i 5 x₀)
    hb ha hd.le hT₁_pos
    (fun lam hlam ↦ by
      obtain ⟨hu_pos, hy_pos, _, _, _, hx₂_rat, _⟩ := hrel lam hlam; rw [hx₂_rat]; positivity)
    (fun lam hlam ↦ (hrel lam hlam).2.1)
    (fun lam hlam ↦ by
      obtain ⟨_, hy_pos, _, _, _, hx₂_rat, _⟩ := hrel lam hlam
      rw [hx₂_rat]; field_simp [hy_pos.ne'])
    (fun lam hlam ↦ by
      have h := (hrel lam hlam).2.2.2.2.2.2.2.2; dsimp only at h
      rw [hiX, mul_zero, add_zero] at h; exact h)
    (Q₀ := ⟪envZAlphaY, x₀⟫_ℝ - envZc r)
    (fun lam hlam ↦ by
      have h := (hrel lam hlam).2.2.2.2.2.2.2.1; dsimp only at h
      rw [hiY, mul_one] at h; linarith)
  obtain ⟨r0, r1, r4, r5, r6⟩ := envZUnmodified_row_from_u_tendsto_nhds hr hx₀ i
    (fun h ↦ absurd h hiX_not) (div_pos hT₁_pos ha) hu_lim
  exact ⟨r0, r1, (RationalReactionSystem.extinctAt_iff _ _ _ _).mpr ⟨hdose, hx₂_lim⟩,
    (RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, hy_lim⟩, r4, r5, r6⟩

private lemma envZUnmodified_table1_row_XY
    {r : EnvZRates} (hr : r.IsPositiveUnmodified) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : ∀ k, 0 < x₀ k) {i : Fin 7} (hi : i ∈ ({5, 6} : Finset (Fin 7))) :
    let sys := envZUnmodifiedSys r
    let a := envZa r; let b := envZb r; let c := envZc r; let d := envZd r
    sys.DivergesAt i 0 x₀ ∧ sys.DivergesAt i 1 x₀ ∧
    (sys.AdmitsAACRAt i 2 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve i 2 x₀) Filter.atTop (nhds (b / (a - d)))) ∧
    sys.DivergesAt i 3 x₀ ∧
    (sys.AdmitsACR 4 ∧ sys.AdmitsAACRAt i 4 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve i 4 x₀) Filter.atTop (nhds c)) ∧
    sys.DivergesAt i 5 x₀ ∧ sys.DivergesAt i 6 x₀ := by
  have hiX_not : i ∉ ({0, 1, 2} : Finset (Fin 7)) := by fin_cases i <;> simp_all
  have hdose := envZUnmodified_hasWellDefinedDoseResponseAt hr hx₀ i (fun h ↦ absurd h hiX_not)
  obtain ⟨lam₀, hrel⟩ := envZUnmodified_doseResponse_relations hr hx₀ i (fun h ↦ absurd h hiX_not)
  have hiX : envZAlphaX i = 1 := by fin_cases i <;> simp_all
  have hiY : envZAlphaY i = 1 := by fin_cases i <;> simp_all
  set a := envZa r; set b := envZb r; set c := envZc r; set d := envZd r
  have ha := envZa_pos hr; have hb := envZb_pos hr; have hd := envZd_pos hr
  have had : 0 < a - d := sub_pos.mpr (envZd_lt_envZa hr)
  have hu_lim : Filter.Tendsto ((envZUnmodifiedSys r).doseResponseCurve i 5 x₀)
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]; intro M; rw [Filter.eventually_atTop]
    let M' : ℝ := max M 1; have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    refine ⟨max lam₀ (max (a * M' - ⟪envZAlphaX, x₀⟫_ℝ + 1)
      (b * M' + d * M' + c - ⟪envZAlphaY, x₀⟫_ℝ + 1)) + 1, fun lam hlam ↦ ?_⟩
    have hlam' : max lam₀ (max (a * M' - ⟪envZAlphaX, x₀⟫_ℝ + 1)
        (b * M' + d * M' + c - ⟪envZAlphaY, x₀⟫_ℝ + 1)) < lam := by linarith
    obtain ⟨_, hy_pos, _, _, _, hx₂_rat, _, hy_lin, hx₂_lin⟩ :=
      hrel lam (lt_of_le_of_lt (le_max_left _ _) hlam')
    dsimp only at hy_lin hx₂_lin; rw [hiY, mul_one] at hy_lin; rw [hiX, mul_one] at hx₂_lin
    by_contra hlt; push Not at hlt
    have hu_lt : (envZUnmodifiedSys r).doseResponseCurve i 5 x₀ lam < M' :=
      lt_of_lt_of_le hlt (le_max_left M 1)
    have h2 : a * M' - ⟪envZAlphaX, x₀⟫_ℝ + 1 < lam :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hlam'
    have h3 : b * M' + d * M' + c - ⟪envZAlphaY, x₀⟫_ℝ + 1 < lam :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hlam'
    have hprod : (envZUnmodifiedSys r).doseResponseCurve i 2 x₀ lam *
        (envZUnmodifiedSys r).doseResponseCurve i 3 x₀ lam =
        b * (envZUnmodifiedSys r).doseResponseCurve i 5 x₀ lam := by
      rw [hx₂_rat]; field_simp [hy_pos.ne']
    generalize (envZUnmodifiedSys r).doseResponseCurve i 2 x₀ lam = v2 at hx₂_lin hprod
    generalize (envZUnmodifiedSys r).doseResponseCurve i 3 x₀ lam = v3 at hy_lin hprod
    generalize (envZUnmodifiedSys r).doseResponseCurve i 5 x₀ lam = v5 at hu_lt hx₂_lin hy_lin hprod
    have hv2 : 1 < v2 := by nlinarith only [ha, hu_lt, h2, hx₂_lin]
    have hv3 : b * M' + 1 < v3 := by nlinarith only [hd, hu_lt, h3, hy_lin]
    have hbm : 0 < b * M' := mul_pos hb hM'
    nlinarith only [hv2, hv3, hb, hbm, hprod, hu_lt]
  have hr' : r.IsPositiveUnmodified := hr; obtain ⟨hk1, hkm1, hk2, _, _, hk4, _, _, hk6⟩ := hr'
  have hx₀_lim := tendsto_atTop_of_eventually_eq_const_mul (by positivity) hu_lim
    ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ (hrel lam hlam).2.2.1)
  have hx₁_lim := tendsto_atTop_of_eventually_eq_const_mul (by positivity) hu_lim
    ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ (hrel lam hlam).2.2.2.1)
  have hx₆_lim := tendsto_atTop_of_eventually_eq_const_mul (by positivity) hu_lim
    ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ (hrel lam hlam).2.2.2.2.2.2.1)
  have hx₄_lim : Filter.Tendsto ((envZUnmodifiedSys r).doseResponseCurve i 4 x₀)
      Filter.atTop (nhds c) := tendsto_const_nhds.congr'
    ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ (hrel lam hlam).2.2.2.2.1.symm)
  have hy_lim : Filter.Tendsto ((envZUnmodifiedSys r).doseResponseCurve i 3 x₀)
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' _ ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ ?_)
      ((hu_lim.const_mul_atTop had).atTop_add
        (tendsto_const_nhds (x := ⟪envZAlphaY, x₀⟫_ℝ - ⟪envZAlphaX, x₀⟫_ℝ - c)))
    obtain ⟨_, _, _, _, _, hx₂_rat, _, hy_lin, hx₂_lin⟩ := hrel lam hlam
    dsimp only at hy_lin hx₂_lin; rw [hiY, mul_one] at hy_lin; rw [hiX, mul_one] at hx₂_lin
    have hx₂_pos : 0 < (envZUnmodifiedSys r).doseResponseCurve i 2 x₀ lam := by
      rw [hx₂_rat]; positivity
    linarith only [hy_lin, hx₂_lin, hx₂_pos]
  have hx₂_lim : Filter.Tendsto ((envZUnmodifiedSys r).doseResponseCurve i 2 x₀)
      Filter.atTop (nhds (b / (a - d))) := by
    have hquot := tendsto_linear_quot_of_tendsto_atTop
      (x := (envZUnmodifiedSys r).doseResponseCurve i 3 x₀)
      (numRest := fun _ ↦ ⟪envZAlphaX, x₀⟫_ℝ - ⟪envZAlphaY, x₀⟫_ℝ + c) (denRest := fun _ ↦ 1)
      (a := 1) (c := (a - d) / b)
      (b₀ := ⟪envZAlphaX, x₀⟫_ℝ - ⟪envZAlphaY, x₀⟫_ℝ + c) (d₀ := 1)
      (div_pos had hb).ne' hy_lim tendsto_const_nhds tendsto_const_nhds
    have hlim' : Filter.Tendsto
        (fun lam ↦ (1 * (envZUnmodifiedSys r).doseResponseCurve i 3 x₀ lam +
          (⟪envZAlphaX, x₀⟫_ℝ - ⟪envZAlphaY, x₀⟫_ℝ + c)) /
          ((a - d) / b * (envZUnmodifiedSys r).doseResponseCurve i 3 x₀ lam + 1))
        Filter.atTop (nhds (b / (a - d))) := by
      have : (1 : ℝ) / ((a - d) / b) = b / (a - d) := by field_simp
      rwa [this] at hquot
    refine hlim'.congr' ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ ?_)
    obtain ⟨_, hy_pos, _, _, _, hx₂_rat, _, hy_lin, hx₂_lin⟩ := hrel lam hlam
    dsimp only at hy_lin hx₂_lin; rw [hiY, mul_one] at hy_lin; rw [hiX, mul_one] at hx₂_lin
    have hden_pos : 0 < (a - d) / b * (envZUnmodifiedSys r).doseResponseCurve i 3 x₀ lam + 1 := by
      have := mul_nonneg (div_pos had hb).le hy_pos.le; linarith
    have hx₂y : (envZUnmodifiedSys r).doseResponseCurve i 2 x₀ lam *
        (envZUnmodifiedSys r).doseResponseCurve i 3 x₀ lam =
        b * (envZUnmodifiedSys r).doseResponseCurve i 5 x₀ lam := by
      rw [hx₂_rat]; field_simp [hy_pos.ne']
    rw [div_eq_iff hden_pos.ne']
    generalize (envZUnmodifiedSys r).doseResponseCurve i 2 x₀ lam = v2 at hx₂_lin hx₂y ⊢
    generalize (envZUnmodifiedSys r).doseResponseCurve i 3 x₀ lam = v3 at hy_lin hx₂y ⊢
    generalize (envZUnmodifiedSys r).doseResponseCurve i 5 x₀ lam = v5 at hx₂_lin hy_lin hx₂y
    have hdiff : ⟪envZAlphaX, x₀⟫_ℝ - ⟪envZAlphaY, x₀⟫_ℝ + c = v2 - v3 + (a - d) * v5 := by
      linarith only [hx₂_lin, hy_lin]
    have hcancel : (v3 * (a - d) / b + 1) * b = v3 * (a - d) + b := by
      rw [add_mul, div_mul_cancel₀ _ hb.ne', one_mul]
    have hmul : (v3 + (⟪envZAlphaX, x₀⟫_ℝ - ⟪envZAlphaY, x₀⟫_ℝ + c)) * b =
        (v2 * ((a - d) / b * v3 + 1)) * b := by
      rw [hdiff]
      calc (v3 + (v2 - v3 + (a - d) * v5)) * b
          = b * v2 + (a - d) * (v2 * v3) := by rw [hx₂y]; ring
        _ = v2 * (v3 * (a - d) + b) := by ring
        _ = v2 * ((v3 * (a - d) / b + 1) * b) := by rw [hcancel]
        _ = v2 * ((a - d) / b * v3 + 1) * b := by ring
    linarith only [mul_right_cancel₀ hb.ne' hmul]
  refine ⟨(RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, hx₀_lim⟩,
    (RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, hx₁_lim⟩,
    admitsAACRAt_of_tendsto hdose (div_pos hb had) hx₂_lim,
    (RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, hy_lim⟩,
    ⟨envZUnmodified_Yp_admitsACR hr, admitsAACRAt_of_tendsto hdose (envZc_pos hr) hx₄_lim⟩,
    (RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, hu_lim⟩,
    (RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, hx₆_lim⟩⟩

/-- Complete 49-entry steady-state response classification for the unmodified EnvZ--OmpR system
across all `(i, j) : Fin 7 × Fin 7`. -/
theorem envZUnmodified_table1_classification
    {r : EnvZRates} (hr : r.IsPositiveUnmodified)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : ∀ k, 0 < x₀ k) :
    let sys := envZUnmodifiedSys r
    let T₁ := ⟪envZAlphaX, x₀⟫_ℝ; let T₂ := ⟪envZAlphaY, x₀⟫_ℝ
    let a := envZa r; let b := envZb r; let c := envZc r; let d := envZd r
    (∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), c < T₂ →
      (sys.AdmitsAACRAt i 0 x₀ ∧ Filter.Tendsto (sys.doseResponseCurve i 0 x₀) Filter.atTop
        (nhds ((r.km1 + r.k2) * r.k4 / (r.k1 * r.k2) * ((T₂ - c) / d)))) ∧
      (sys.AdmitsAACRAt i 1 x₀ ∧ Filter.Tendsto (sys.doseResponseCurve i 1 x₀) Filter.atTop
        (nhds (r.k4 / r.k2 * ((T₂ - c) / d)))) ∧
      sys.DivergesAt i 2 x₀ ∧ sys.ExtinctAt i 3 x₀ ∧
      (sys.AdmitsACR 4 ∧ sys.AdmitsAACRAt i 4 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i 4 x₀) Filter.atTop (nhds c)) ∧
      (sys.AdmitsAACRAt i 5 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i 5 x₀) Filter.atTop (nhds ((T₂ - c) / d))) ∧
      (sys.AdmitsAACRAt i 6 x₀ ∧ Filter.Tendsto (sys.doseResponseCurve i 6 x₀) Filter.atTop
        (nhds (r.k4 / r.k6 * ((T₂ - c) / d))))) ∧
    (∀ i ∈ ({3, 4} : Finset (Fin 7)),
      (sys.AdmitsAACRAt i 0 x₀ ∧ Filter.Tendsto (sys.doseResponseCurve i 0 x₀) Filter.atTop
        (nhds ((r.km1 + r.k2) * r.k4 / (r.k1 * r.k2) * (T₁ / a)))) ∧
      (sys.AdmitsAACRAt i 1 x₀ ∧ Filter.Tendsto (sys.doseResponseCurve i 1 x₀) Filter.atTop
        (nhds (r.k4 / r.k2 * (T₁ / a)))) ∧
      sys.ExtinctAt i 2 x₀ ∧ sys.DivergesAt i 3 x₀ ∧
      (sys.AdmitsACR 4 ∧ sys.AdmitsAACRAt i 4 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i 4 x₀) Filter.atTop (nhds c)) ∧
      (sys.AdmitsAACRAt i 5 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i 5 x₀) Filter.atTop (nhds (T₁ / a))) ∧
      (sys.AdmitsAACRAt i 6 x₀ ∧ Filter.Tendsto (sys.doseResponseCurve i 6 x₀) Filter.atTop
        (nhds (r.k4 / r.k6 * (T₁ / a))))) ∧
    (∀ i ∈ ({5, 6} : Finset (Fin 7)),
      sys.DivergesAt i 0 x₀ ∧ sys.DivergesAt i 1 x₀ ∧
      (sys.AdmitsAACRAt i 2 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i 2 x₀) Filter.atTop (nhds (b / (a - d)))) ∧
      sys.DivergesAt i 3 x₀ ∧
      (sys.AdmitsACR 4 ∧ sys.AdmitsAACRAt i 4 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i 4 x₀) Filter.atTop (nhds c)) ∧
      sys.DivergesAt i 5 x₀ ∧ sys.DivergesAt i 6 x₀) :=
  ⟨fun _ hi hT₂ ↦ envZUnmodified_table1_row_X hr hx₀ hi hT₂,
   fun _ hi ↦ envZUnmodified_table1_row_Y hr hx₀ hi,
   fun _ hi ↦ envZUnmodified_table1_row_XY hr hx₀ hi⟩

/-! ### 5. Concrete intended-domain witness -/

/-- Non-degenerate intended-domain witness instantiating `EnvZRates.unit` and positive baseline
`x₀ = ![1, 1, 1, 1, 1, 1, 1]` (`T₂ = 4 > c = 2`), verifying positive equilibrium existence,
exact ACR of `Y_P` (`c = 2`), compatibility-class equilibrium uniqueness, and representative
asymptotic response limits across all three input classes. -/
theorem envZUnmodified_intended_domain_witness :
    let r := EnvZRates.unit
    let sys := envZUnmodifiedSys r
    let x₀ : EuclideanSpace ℝ (Fin 7) :=
      (WithLp.equiv 2 (Fin 7 → ℝ)).symm ![1, 1, 1, 1, 1, 1, 1]
    let xEq : EuclideanSpace ℝ (Fin 7) :=
      (WithLp.equiv 2 (Fin 7 → ℝ)).symm ![2, 1, 2, 1, 2, 1, 1]
    r.IsPositiveUnmodified ∧ (∀ k : Fin 7, 0 < x₀ k) ∧ envZc r < ⟪envZAlphaY, x₀⟫_ℝ ∧
      sys.IsPositiveEquilibrium xEq ∧ sys.AdmitsACR 4 ∧
      (∃! x : EuclideanSpace ℝ (Fin 7),
        sys.IsPositiveEquilibrium x ∧ x ∈ sys.stoichiometricCompatibilityClass x₀) ∧
      (sys.AdmitsAACRAt 0 5 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve 0 5 x₀) Filter.atTop (nhds 1)) ∧
      sys.DivergesAt 0 2 x₀ ∧ sys.ExtinctAt 0 3 x₀ ∧
      (sys.AdmitsAACRAt 3 5 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve 3 5 x₀) Filter.atTop (nhds 1)) ∧
      sys.ExtinctAt 3 2 x₀ ∧ sys.DivergesAt 3 3 x₀ ∧
      (sys.AdmitsAACRAt 5 2 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve 5 2 x₀) Filter.atTop (nhds (2 / 3))) ∧
      sys.DivergesAt 5 3 x₀ := by
  intro r sys x₀ xEq
  have hunit : r = ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩ := rfl
  have hr : r.IsPositiveUnmodified := EnvZRates.unit_isPositive.isPositiveUnmodified
  have hx₀ : ∀ k : Fin 7, 0 < x₀ k := fun k ↦ by fin_cases k <;> norm_num [x₀]
  have hc : envZc r = 2 := by simp [hunit, envZc_def]; norm_num
  have hd : envZd r = 2 := by simp [hunit, envZd_def]; norm_num
  have ha : envZa r = 5 := by simp [hunit, envZa_def]; norm_num
  have hb : envZb r = 2 := by simp [hunit, envZb_def]; norm_num
  have hT₁ : ⟪envZAlphaX, x₀⟫_ℝ = 5 := by rw [inner_envZAlphaX]; norm_num [x₀]
  have hT₂ : ⟪envZAlphaY, x₀⟫_ℝ = 4 := by rw [inner_envZAlphaY]; norm_num [x₀]
  have hcT₂ : envZc r < ⟪envZAlphaY, x₀⟫_ℝ := by linarith
  have hxEq_pos : sys.IsPositiveEquilibrium xEq := by
    refine (envZUnmodified_positiveEquilibrium_iff hr xEq).mpr ?_
    simp only [xEq, envZc_def, envZb_def, hunit]; norm_num
  have hT₁_pos : 0 < ⟪envZAlphaX, x₀⟫_ℝ := by linarith
  obtain ⟨hrowX, hrowY, hrowXY⟩ := envZUnmodified_table1_classification hr hx₀
  have r0 := hrowX 0 (by simp) hcT₂
  have r3 := hrowY 3 (by simp)
  have r5 := hrowXY 5 (by simp)
  have hlim05 : (⟪envZAlphaY, x₀⟫_ℝ - envZc r) / envZd r = 1 := by rw [hT₂, hc, hd]; norm_num
  have hlim35 : ⟪envZAlphaX, x₀⟫_ℝ / envZa r = 1 := by rw [hT₁, ha]; norm_num
  have hlim52 : envZb r / (envZa r - envZd r) = 2 / 3 := by rw [hb, ha, hd]; norm_num
  exact ⟨hr, hx₀, hcT₂, hxEq_pos, envZUnmodified_Yp_admitsACR hr,
    envZUnmodified_unique_posEquilibrium_of_pos hr hT₁_pos hcT₂,
    hlim05 ▸ r0.2.2.2.2.2.1, r0.2.2.1, r0.2.2.2.1,
    hlim35 ▸ r3.2.2.2.2.2.1, r3.2.2.1, r3.2.2.2.1,
    hlim52 ▸ r5.2.2.1, r5.2.2.2.1⟩

end Papers.arxiv_2505_21900
