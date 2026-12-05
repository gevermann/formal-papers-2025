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
# Modified E. coli EnvZ-OmpR System: Loss of ACR, Dose-Response, and Table 2

This module formalizes the steady-state, loss of exact ACR, global dose-response existence,
leading-coefficient cubic polynomial, `[Y_P] < c` bound, and complete 49-entry Table 2 asymptotic
response analysis of the modified ten-reaction reversible *E. coli* EnvZ--OmpR osmoregulation
network from Hong, Rojas La Luz, and Craciun, *Asymptotic Robustness in Biochemical Systems*
(`arXiv:2505.21900`), under standard Lean axioms.

## Main declarations

- `envZModified_positiveEquilibrium_iff`, `envZModified_Yp_not_admitsACR`,
  `envZModified_Yp_lt_c_of_isPositiveEquilibrium`, `envZModified_Yp_lt_c`.
- `envZModDelta1`, `envZModA1`, `envZModB1`, `envZModA2`, `envZModB2`, `envZModB4`, `envZModC1`,
  `envZModC2`: steady-state linear-elimination coefficients.
- `envZModified_unique_posEquilibrium_of_pos`, `envZModified_hasWellDefinedDoseResponse`,
  `envZModified_exists_admitsAACRAt_X`, `envZModified_exists_admitsAACRAt_Y`.
- `envZModified_XTYP_poly_eq`, `envZModified_XTYP_admitsAACRAt_of_X_via_poly`,
  `envZModified_XTYP_admitsAACRAt_of_Y_via_poly`, `envZModified_XTYP_divergesAt_of_XY_via_poly`.
- `envZModified_table2_classification`, `envZModified_intended_domain_witness`.

## Source correspondence

- `main_arXiv_251031.tex`: Section 4.2 (`\label{tab:SF-2B-modified-1}`, Table 2), Section 5.3
  (Example 5.9, lines 562--579).
- `supp_arXiv_251031.tex`: Section 2.1 (lines 53--264), including unconditional divergence of `[Y]`
  for all positive rate parameters (`envZModified_table2_classification`) and asymptotic convergence
  of `[X_P]` to `1 / D` when varying `X_PY` or `XTY_P`.
-/

public section

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace Papers.arxiv_2505_21900

attribute [local simp] ChemicalReactionNetwork.mem_complexes_source
/-! ### 1. Positive steady states, loss of ACR, and `[Y_P] < c` -/

/-- Characterization of positive equilibria of `envZModifiedSys r` in terms of `x 1` (`[XT]`)
and `x 6` (`[XTY_P]`). -/
theorem envZModified_positiveEquilibrium_iff
    {r : EnvZRates} (hr : r.IsPositive) (x : EuclideanSpace ℝ (Fin 7)) :
    (envZModifiedSys r).IsPositiveEquilibrium x ↔
      0 < x 1 ∧ 0 < x 6 ∧ r.k6 * x 6 < r.k2 * x 1 ∧
        x 0 = (r.km1 * x 1 + r.k6 * x 6) / r.k1 ∧
        x 2 = (r.k2 * x 1 - r.k6 * x 6) / r.km2 ∧
        x 3 = (r.km3 + r.k4) / r.k3 * (x 5 / x 2) ∧
        x 4 = (r.km5 + r.k6) / r.k5 * (x 6 / x 1) ∧
        x 5 = r.k6 / r.k4 * x 6 := by
  have hr' : r.IsPositive := hr
  obtain ⟨hk1, hkm1, hk2, hkm2, hk3, hkm3, hk4, hk5, hkm5, hk6⟩ := hr'
  rw [envZModifiedSys_def,
    ChemicalReactionNetwork.isPositiveEquilibrium_toRationalReactionSystem_iff]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := envZModifiedCRN_massActionRHS_coords r x
  dsimp only at h0 h1 h2 h3 h4 h5 h6
  constructor
  · rintro ⟨hx_pos, hx_rhs⟩
    have hc : ∀ j : Fin 7, envZModifiedCRN.massActionRHS (envZModifiedRate r) x j = 0 :=
      fun j ↦ congr_arg (fun v : EuclideanSpace ℝ (Fin 7) ↦ v j) hx_rhs
    rw [hc 0] at h0; rw [hc 2] at h2; rw [hc 4] at h4; rw [hc 5] at h5; rw [hc 6] at h6
    have hx5 : x 5 = r.k6 / r.k4 * x 6 := by field_simp [hk4.ne']; linarith
    have hx0 : x 0 = (r.km1 * x 1 + r.k6 * x 6) / r.k1 := by field_simp [hk1.ne']; linarith
    have hlt : r.k6 * x 6 < r.k2 * x 1 := by
      have hpos : 0 < r.km2 * x 2 := mul_pos hkm2 (hx_pos 2); linarith
    have hx2 : x 2 = (r.k2 * x 1 - r.k6 * x 6) / r.km2 := by field_simp [hkm2.ne']; linarith
    have hx3 : x 3 = (r.km3 + r.k4) / r.k3 * (x 5 / x 2) := by
      field_simp [hk3.ne', (hx_pos 2).ne']; linarith
    have hx4 : x 4 = (r.km5 + r.k6) / r.k5 * (x 6 / x 1) := by
      field_simp [hk5.ne', (hx_pos 1).ne']; linarith
    exact ⟨hx_pos 1, hx_pos 6, hlt, hx0, hx2, hx3, hx4, hx5⟩
  · rintro ⟨hx1, hx6, hlt, hx0, hx2, hx3, hx4, hx5⟩
    have hx5_pos : 0 < x 5 := by rw [hx5]; positivity
    have hx2_pos : 0 < x 2 := by rw [hx2]; exact div_pos (sub_pos.mpr hlt) hkm2
    refine ⟨fun k ↦ ?_, ?_⟩
    · fin_cases k <;> dsimp <;> first
        | exact hx1 | exact hx2_pos | exact hx5_pos | exact hx6
        | (rw [hx0]; positivity) | (rw [hx3]; positivity) | (rw [hx4]; positivity)
    · have hx23 : r.k3 * x 2 * x 3 = (r.km3 + r.k4) * x 5 := by
        rw [hx3]; field_simp [hk3.ne', hx2_pos.ne']
      ext j; fin_cases j <;> dsimp
      · rw [h0, hx0, hx5]; field_simp [hk1.ne', hk4.ne']; ring
      · rw [h1, hx0, hx2, hx4]; field_simp [hk1.ne', hkm2.ne', hk5.ne', hx1.ne']; ring
      · rw [h2, hx23, hx2, hx5]; field_simp [hkm2.ne', hk4.ne']; ring
      · rw [h3, hx23, hx5]; field_simp [hk4.ne']; ring
      · rw [h4, hx4, hx5]; field_simp [hk4.ne', hk5.ne', hx1.ne']; ring
      · rw [h5, hx23]; ring
      · rw [h6, hx4]; field_simp [hk5.ne', hx1.ne']; ring

/-- In the modified EnvZ--OmpR network, species `4` (`Y_P`) no longer exhibits ACR. -/
theorem envZModified_Yp_not_admitsACR {r : EnvZRates} (hr : r.IsPositive) :
    ¬ (envZModifiedSys r).AdmitsACR 4 := by
  rw [RationalReactionSystem.admitsACR_iff]
  rintro ⟨c, _, _, hc_eq⟩
  have hr' : r.IsPositive := hr
  obtain ⟨hk1, hkm1, hk2, hkm2, hk3, hkm3, hk4, hk5, hkm5, hk6⟩ := hr'
  let x1A : ℝ := 2 * r.k6 / r.k2; let x1B : ℝ := 3 * r.k6 / r.k2
  let x2A : ℝ := (r.k2 * x1A - r.k6 * 1) / r.km2
  let x2B : ℝ := (r.k2 * x1B - r.k6 * 1) / r.km2
  let x5v : ℝ := r.k6 / r.k4 * 1
  let xA : EuclideanSpace ℝ (Fin 7) := (WithLp.equiv 2 (Fin 7 → ℝ)).symm
    ![(r.km1 * x1A + r.k6 * 1) / r.k1, x1A, x2A, (r.km3 + r.k4) / r.k3 * (x5v / x2A),
      (r.km5 + r.k6) / r.k5 * (1 / x1A), x5v, 1]
  let xB : EuclideanSpace ℝ (Fin 7) := (WithLp.equiv 2 (Fin 7 → ℝ)).symm
    ![(r.km1 * x1B + r.k6 * 1) / r.k1, x1B, x2B, (r.km3 + r.k4) / r.k3 * (x5v / x2B),
      (r.km5 + r.k6) / r.k5 * (1 / x1B), x5v, 1]
  have hltA : r.k6 * 1 < r.k2 * x1A := by dsimp [x1A]; rw [mul_div_cancel₀ _ hk2.ne']; linarith
  have hltB : r.k6 * 1 < r.k2 * x1B := by dsimp [x1B]; rw [mul_div_cancel₀ _ hk2.ne']; linarith
  have hcA := hc_eq xA ((envZModified_positiveEquilibrium_iff hr xA).mpr
    ⟨by change 0 < x1A; dsimp [x1A]; positivity, zero_lt_one, hltA, rfl, rfl, rfl, rfl, rfl⟩)
  have hcB := hc_eq xB ((envZModified_positiveEquilibrium_iff hr xB).mpr
    ⟨by change 0 < x1B; dsimp [x1B]; positivity, zero_lt_one, hltB, rfl, rfl, rfl, rfl, rfl⟩)
  have hxA4 : xA 4 = (r.km5 + r.k6) * r.k2 / (2 * r.k5 * r.k6) := by
    change (r.km5 + r.k6) / r.k5 * (1 / x1A) = _; dsimp [x1A]
    field_simp [hk2.ne', hk5.ne', hk6.ne']
  have hxB4 : xB 4 = (r.km5 + r.k6) * r.k2 / (3 * r.k5 * r.k6) := by
    change (r.km5 + r.k6) / r.k5 * (1 / x1B) = _; dsimp [x1B]
    field_simp [hk2.ne', hk5.ne', hk6.ne']
  have hlt4 := div_lt_div_of_pos_left (by positivity : 0 < (r.km5 + r.k6) * r.k2)
    (by positivity) (by nlinarith : 2 * r.k5 * r.k6 < 3 * r.k5 * r.k6)
  linarith

/-- Every positive equilibrium of `envZModifiedSys r` satisfies the strict upper bound
`[Y_P] < envZc r`. -/
theorem envZModified_Yp_lt_c_of_isPositiveEquilibrium
    {r : EnvZRates} (hr : r.IsPositive) {x : EuclideanSpace ℝ (Fin 7)}
    (hx : (envZModifiedSys r).IsPositiveEquilibrium x) : x 4 < envZc r := by
  obtain ⟨hx1, hx6, hlt, _, _, _, hx4, _⟩ := (envZModified_positiveEquilibrium_iff hr x).mp hx
  have hr' : r.IsPositive := hr; obtain ⟨_, _, hk2, _, _, _, _, hk5, hkm5, hk6⟩ := hr'
  have hdiv : r.k6 / r.k2 * x 6 < x 1 := by rw [div_mul_eq_mul_div, div_lt_iff₀ hk2]; linarith
  have hlt' := div_lt_div_of_pos_left (by positivity : 0 < (r.km5 + r.k6) / r.k5 * x 6)
    (mul_pos (div_pos hk6 hk2) hx6) hdiv
  have heq : (r.km5 + r.k6) / r.k5 * x 6 / (r.k6 / r.k2 * x 6) = envZc r := by
    rw [envZc_def]; field_simp [hx6.ne', hk2.ne', hk5.ne', hk6.ne']
  rw [hx4, ← heq]
  rwa [show (r.km5 + r.k6) / r.k5 * (x 6 / x 1) = (r.km5 + r.k6) / r.k5 * x 6 / x 1 by ring]

/-! ### 2. Linear-elimination parameters and global uniqueness -/

/-- Auxiliary denominator `Δ₁ = km1 / k1 + k2 / km2 + 1` in the modified EnvZ--OmpR network. -/
@[expose] def envZModDelta1 (r : EnvZRates) : ℝ := r.km1 / r.k1 + r.k2 / r.km2 + 1
theorem envZModDelta1_def (r : EnvZRates) : envZModDelta1 r = r.km1 / r.k1 + r.k2 / r.km2 + 1 := rfl

/-- Auxiliary steady-state coefficient `a₁ = 1 / Δ₁` for `XT = a₁ T₁ + b₁ w`. -/
@[expose] def envZModA1 (r : EnvZRates) : ℝ := 1 / envZModDelta1 r
theorem envZModA1_def (r : EnvZRates) : envZModA1 r = 1 / envZModDelta1 r := rfl

/-- Auxiliary steady-state coefficient `b₁` for `XT = a₁ T₁ + b₁ w`. -/
@[expose] def envZModB1 (r : EnvZRates) : ℝ :=
  (r.k6 / r.km2 - 1 - r.k6 / r.k1 - r.k6 / r.k4) / envZModDelta1 r
theorem envZModB1_def (r : EnvZRates) :
    envZModB1 r = (r.k6 / r.km2 - 1 - r.k6 / r.k1 - r.k6 / r.k4) / envZModDelta1 r := rfl

/-- Auxiliary steady-state coefficient `a₂` for `X_P = a₂ T₁ + b₂ w` in the modified network. -/
@[expose] def envZModA2 (r : EnvZRates) : ℝ := r.k2 / (r.km2 * envZModDelta1 r)
theorem envZModA2_def (r : EnvZRates) : envZModA2 r = r.k2 / (r.km2 * envZModDelta1 r) := rfl

/-- Auxiliary steady-state coefficient `b₂` for `X_P = a₂ T₁ + b₂ w` in the modified network. -/
@[expose] def envZModB2 (r : EnvZRates) : ℝ :=
  -(r.k2 + r.k2 * r.k6 / r.k1 + r.k2 * r.k6 / r.k4 + r.k6 * r.km1 / r.k1 + r.k6) /
    (r.km2 * envZModDelta1 r)
theorem envZModB2_def (r : EnvZRates) :
    envZModB2 r =
      -(r.k2 + r.k2 * r.k6 / r.k1 + r.k2 * r.k6 / r.k4 + r.k6 * r.km1 / r.k1 + r.k6) /
        (r.km2 * envZModDelta1 r) := rfl

private def envZModA3 (r : EnvZRates) : ℝ := r.km1 / r.k1 * envZModA1 r
private def envZModB3 (r : EnvZRates) : ℝ := r.km1 / r.k1 * envZModB1 r + r.k6 / r.k1

/-- Auxiliary steady-state ratio `b₄ = k₆ / k₄` for `X_PY = b₄ XTY_P` in the modified network. -/
@[expose] def envZModB4 (r : EnvZRates) : ℝ := r.k6 / r.k4
theorem envZModB4_def (r : EnvZRates) : envZModB4 r = r.k6 / r.k4 := rfl

/-- Auxiliary steady-state coefficient `c₁ = (k_{-5} + k₆) / k₅` for `Y_P = c₁ w / XT`. -/
@[expose] def envZModC1 (r : EnvZRates) : ℝ := (r.km5 + r.k6) / r.k5
theorem envZModC1_def (r : EnvZRates) : envZModC1 r = (r.km5 + r.k6) / r.k5 := rfl

/-- Auxiliary steady-state coefficient `c₂ = (k_{-3} + k₄) k₆ / (k₃ k₄)` for `Y = c₂ w / X_P`. -/
@[expose] def envZModC2 (r : EnvZRates) : ℝ := (r.km3 + r.k4) * r.k6 / (r.k3 * r.k4)
theorem envZModC2_def (r : EnvZRates) : envZModC2 r = (r.km3 + r.k4) * r.k6 / (r.k3 * r.k4) := rfl

private lemma envZModDelta1_pos {r : EnvZRates} (hr : r.IsPositive) : 0 < envZModDelta1 r := by
  obtain ⟨hk1, hkm1, hk2, hkm2, _⟩ := hr; rw [envZModDelta1_def]; positivity
private lemma envZModA1_pos {r : EnvZRates} (hr : r.IsPositive) : 0 < envZModA1 r :=
  div_pos zero_lt_one (envZModDelta1_pos hr)
private lemma envZModA2_pos {r : EnvZRates} (hr : r.IsPositive) : 0 < envZModA2 r := by
  have hD := envZModDelta1_pos hr; obtain ⟨_, _, hk2, hkm2, _⟩ := hr
  rw [envZModA2_def]; positivity
private lemma envZModB2_neg {r : EnvZRates} (hr : r.IsPositive) : envZModB2 r < 0 := by
  have hD := envZModDelta1_pos hr
  obtain ⟨hk1, hkm1, hk2, hkm2, _, _, hk4, _, _, hk6⟩ := hr; rw [envZModB2_def]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (mul_pos hkm2 hD)
private lemma envZModB4_pos {r : EnvZRates} (hr : r.IsPositive) : 0 < envZModB4 r := by
  obtain ⟨_, _, _, _, _, _, hk4, _, _, hk6⟩ := hr; rw [envZModB4_def]; positivity
private lemma envZModC1_pos {r : EnvZRates} (hr : r.IsPositive) : 0 < envZModC1 r := by
  obtain ⟨_, _, _, _, _, _, _, hk5, hkm5, hk6⟩ := hr; rw [envZModC1_def]; positivity
private lemma envZModC2_pos {r : EnvZRates} (hr : r.IsPositive) : 0 < envZModC2 r := by
  obtain ⟨_, _, _, _, hk3, hkm3, hk4, _, _, hk6⟩ := hr; rw [envZModC2_def]; positivity

private lemma envZMod_x2_relation {r : EnvZRates} (hr : r.IsPositive) (T₁ w : ℝ) :
    r.k2 * (envZModA1 r * T₁ + envZModB1 r * w) - r.k6 * w =
      r.km2 * (envZModA2 r * T₁ + envZModB2 r * w) := by
  have hD := (envZModDelta1_pos hr).ne'
  obtain ⟨hk1, hkm1, hk2, hkm2, _, _, hk4, _, _, hk6⟩ := hr
  rw [envZModDelta1_def] at hD
  rw [envZModA1_def, envZModB1_def, envZModA2_def, envZModB2_def, envZModDelta1_def]
  field_simp [hD, hk1.ne', hkm2.ne', hk4.ne']; ring

private lemma envZMod_sumX_eq {r : EnvZRates} (hr : r.IsPositive) (T₁ w : ℝ) :
    (envZModA3 r * T₁ + envZModB3 r * w) + (envZModA1 r * T₁ + envZModB1 r * w) +
      (envZModA2 r * T₁ + envZModB2 r * w) + envZModB4 r * w + w = T₁ := by
  have hD := (envZModDelta1_pos hr).ne'
  obtain ⟨hk1, hkm1, hk2, hkm2, _, _, hk4, _, _, hk6⟩ := hr
  dsimp [envZModA3, envZModB3]; rw [envZModDelta1_def] at hD
  rw [envZModA1_def, envZModB1_def, envZModA2_def, envZModB2_def, envZModB4_def, envZModDelta1_def]
  field_simp [hD, hk1.ne', hkm2.ne', hk4.ne']; ring

private lemma envZMod_x1_pos_of_mem {r : EnvZRates} (hr : r.IsPositive) {T₁ w : ℝ}
    (hw : 0 < w) (hx₂ : 0 < envZModA2 r * T₁ + envZModB2 r * w) :
    0 < envZModA1 r * T₁ + envZModB1 r * w := by
  have hrel := envZMod_x2_relation hr T₁ w
  obtain ⟨_, _, hk2, hkm2, _, _, _, _, _, hk6⟩ := hr
  have : 0 < r.km2 * (envZModA2 r * T₁ + envZModB2 r * w) + r.k6 * w := by positivity
  nlinarith

private lemma div_linear_strictMono {A B w₁ w₂ : ℝ} (hA : 0 < A) (hw : w₁ < w₂)
    (h1 : 0 < A + B * w₁) (h2 : 0 < A + B * w₂) :
    w₁ / (A + B * w₁) < w₂ / (A + B * w₂) := by rw [div_lt_div_iff₀ h1 h2]; nlinarith

private lemma mul_div_lt_mul_of_lt {c w m d : ℝ} (hc : 0 < c) (hw : 0 < w) (hm : 0 < m)
    (hmd : m < d) : c * w / d < (c / m) * w := by
  simpa only [div_mul_eq_mul_div] using div_lt_div_of_pos_left (mul_pos hc hw) hm hmd

private lemma envZModified_existsUnique_root
    {r : EnvZRates} (hr : r.IsPositive) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    ∃! w : ℝ, w ∈ Set.Ioo 0 (-(envZModA2 r * T₁) / envZModB2 r) ∧
      envZModC1 r * w / (envZModA1 r * T₁ + envZModB1 r * w) +
        envZModC2 r * w / (envZModA2 r * T₁ + envZModB2 r * w) +
        (1 + envZModB4 r) * w = T₂ := by
  have hA1 := envZModA1_pos hr; have hA2 := envZModA2_pos hr; have hB2 := envZModB2_neg hr
  have hB4 := envZModB4_pos hr; have hC1 := envZModC1_pos hr; have hC2 := envZModC2_pos hr
  let wMax : ℝ := -(envZModA2 r * T₁) / envZModB2 r
  have hwMax_pos : 0 < wMax := div_pos_of_neg_of_neg (neg_neg_of_pos (mul_pos hA2 hT₁)) hB2
  have hB2_wMax : envZModB2 r * wMax = -(envZModA2 r * T₁) := mul_div_cancel₀ _ hB2.ne
  have hx₂_pos : ∀ w < wMax, 0 < envZModA2 r * T₁ + envZModB2 r * w := fun w hw ↦ by
    have := mul_lt_mul_of_neg_left hw hB2; linarith
  let g : ℝ → ℝ := fun w ↦ envZModC1 r * w / (envZModA1 r * T₁ + envZModB1 r * w) +
    envZModC2 r * w / (envZModA2 r * T₁ + envZModB2 r * w) + (1 + envZModB4 r) * w
  have hg_cont : ContinuousOn g (Set.Ioo 0 wMax) := ContinuousOn.add (ContinuousOn.add
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw ↦
      (envZMod_x1_pos_of_mem hr hw.1 (hx₂_pos w hw.2)).ne')
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw ↦ (hx₂_pos w hw.2).ne')) (by fun_prop)
  have hr' : r.IsPositive := hr; obtain ⟨_, _, hk2, hkm2, _, _, _, _, _, hk6⟩ := hr'
  let m₂ : ℝ := (envZModA2 r * T₁) / 2; have hm₂ : 0 < m₂ := by positivity
  let m₁ : ℝ := (r.km2 / r.k2) * m₂; have hm₁ : 0 < m₁ := by positivity
  let K : ℝ := envZModC1 r / m₁ + envZModC2 r / m₂ + (1 + envZModB4 r)
  let wL : ℝ := min (wMax / 4) (T₂ / (2 * K))
  have hwL_pos : 0 < wL := lt_min (by positivity) (by positivity)
  have hgL_lt : g wL < T₂ := by
    have hx₂_ge : m₂ < envZModA2 r * T₁ + envZModB2 r * wL := by
      have := mul_lt_mul_of_neg_left (show wL < wMax / 2 by
        linarith [min_le_left (wMax / 4) (T₂ / (2 * K))]) hB2
      dsimp [m₂]; linarith
    have hx₁_ge : m₁ < envZModA1 r * T₁ + envZModB1 r * wL := by
      have hrel := envZMod_x2_relation hr T₁ wL
      have : r.km2 * m₂ < r.k2 * (envZModA1 r * T₁ + envZModB1 r * wL) := by
        nlinarith [mul_lt_mul_of_pos_left hx₂_ge hkm2, mul_nonneg hk6.le hwL_pos.le]
      dsimp [m₁]; rw [div_mul_eq_mul_div, div_lt_iff₀ hk2]; linarith
    have ht1 := mul_div_lt_mul_of_lt hC1 hwL_pos hm₁ hx₁_ge
    have ht2 := mul_div_lt_mul_of_lt hC2 hwL_pos hm₂ hx₂_ge
    have hKw : K * wL ≤ T₂ / 2 := by
      have : K * (T₂ / (2 * K)) = T₂ / 2 := by field_simp [(by positivity : 0 < K).ne']
      nlinarith [min_le_right (wMax / 4) (T₂ / (2 * K))]
    dsimp [g, K] at ht1 ht2 hKw ⊢; linarith
  have hB2_pos : 0 < -envZModB2 r := neg_pos.mpr hB2
  let δ : ℝ := min (wMax / 4) (envZModC2 r * wMax / (4 * (-envZModB2 r) * T₂))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  let wR : ℝ := wMax - δ
  have hwR_ge : 3 * wMax / 4 ≤ wR := by
    linarith [min_le_left (wMax / 4) (envZModC2 r * wMax / (4 * (-envZModB2 r) * T₂))]
  have hwR_pos : 0 < wR := by linarith
  have hwR_lt : wR < wMax := by linarith
  have hwLR : wL < wR := by linarith [min_le_left (wMax / 4) (T₂ / (2 * K))]
  have hgR_gt : T₂ < g wR := by
    have hx₁_pos := envZMod_x1_pos_of_mem hr hwR_pos (hx₂_pos wR hwR_lt)
    have h1 : 2 * T₂ * ((-envZModB2 r) * δ) ≤ envZModC2 r * wMax / 2 := by
      have hmul := mul_le_mul_of_nonneg_left
        (min_le_right (wMax / 4) (envZModC2 r * wMax / (4 * (-envZModB2 r) * T₂)))
        (by positivity : 0 ≤ 2 * T₂ * (-envZModB2 r))
      have : 2 * T₂ * (-envZModB2 r) * (envZModC2 r * wMax / (4 * (-envZModB2 r) * T₂)) =
          envZModC2 r * wMax / 2 := by field_simp [hB2.ne, hT₂.ne']; ring
      linarith
    have ht2_gt : 2 * T₂ < envZModC2 r * wR / (envZModA2 r * T₁ + envZModB2 r * wR) := by
      have hden : envZModA2 r * T₁ + envZModB2 r * wR = (-envZModB2 r) * δ := by
        dsimp [wR]; linarith
      have h3 := mul_lt_mul_of_pos_left (by linarith : wMax / 2 < wR) hC2
      rw [hden, lt_div_iff₀ (mul_pos hB2_pos hδ_pos)]; linarith
    dsimp [g] at ht2_gt ⊢
    linarith [show 0 < envZModC1 r * wR / (envZModA1 r * T₁ + envZModB1 r * wR) by positivity,
      show 0 < (1 + envZModB4 r) * wR by positivity]
  have hIcc_sub : Set.Icc wL wR ⊆ Set.Ioo 0 wMax :=
    fun w ⟨h1, h2⟩ ↦ ⟨lt_of_lt_of_le hwL_pos h1, lt_of_le_of_lt h2 hwR_lt⟩
  obtain ⟨w, hw_icc, hw_root⟩ :=
    intermediate_value_Icc hwLR.le (hg_cont.mono hIcc_sub) ⟨hgL_lt.le, hgR_gt.le⟩
  refine ⟨w, ⟨hIcc_sub hw_icc, hw_root⟩, fun v ⟨hv_mem, hv_root⟩ ↦ ?_⟩
  have hstrict : StrictMonoOn g (Set.Ioo 0 wMax) := by
    intro w₁ ⟨hw₁_pos, hw₁_lt⟩ w₂ ⟨hw₂_pos, hw₂_lt⟩ hw₁₂
    have hx₂₁ := hx₂_pos w₁ hw₁_lt; have hx₂₂ := hx₂_pos w₂ hw₂_lt
    have hm1 := mul_lt_mul_of_pos_left (div_linear_strictMono (mul_pos hA1 hT₁) hw₁₂
      (envZMod_x1_pos_of_mem hr hw₁_pos hx₂₁) (envZMod_x1_pos_of_mem hr hw₂_pos hx₂₂)) hC1
    have hm2 := mul_lt_mul_of_pos_left (div_linear_strictMono (mul_pos hA2 hT₁) hw₁₂ hx₂₁ hx₂₂) hC2
    simp only [← mul_div_assoc] at hm1 hm2
    have hm3 := mul_lt_mul_of_pos_left hw₁₂ (by linarith : 0 < 1 + envZModB4 r)
    dsimp [g]; linarith
  exact hstrict.injOn hv_mem (hIcc_sub hw_icc) (hv_root.trans hw_root.symm)

private lemma envZModified_equilibrium_param
    {r : EnvZRates} (hr : r.IsPositive) {x : EuclideanSpace ℝ (Fin 7)}
    (hx : (envZModifiedSys r).IsPositiveEquilibrium x) :
    let T₁ := ⟪envZAlphaX, x⟫_ℝ
    x 1 = envZModA1 r * T₁ + envZModB1 r * x 6 ∧ x 2 = envZModA2 r * T₁ + envZModB2 r * x 6 ∧
    x 3 = envZModC2 r * x 6 / x 2 ∧ x 4 = envZModC1 r * x 6 / x 1 ∧ x 5 = envZModB4 r * x 6 ∧
    r.k2 * x 1 = r.km2 * x 2 + r.k6 * x 6 ∧
    ⟪envZAlphaY, x⟫_ℝ = x 3 + x 4 + (1 + envZModB4 r) * x 6 := by
  obtain ⟨_, _, _, hx0, hx2, hx3, hx4, hx5⟩ := (envZModified_positiveEquilibrium_iff hr x).mp hx
  have hD := (envZModDelta1_pos hr).ne'
  have hr' : r.IsPositive := hr; obtain ⟨hk1, hkm1, hk2, hkm2, _, _, hk4, _⟩ := hr'
  have hx1_eq : x 1 = envZModA1 r * ⟪envZAlphaX, x⟫_ℝ + envZModB1 r * x 6 := by
    rw [envZModDelta1_def] at hD
    rw [inner_envZAlphaX, hx0, hx2, hx5, envZModA1_def, envZModB1_def, envZModDelta1_def]
    field_simp [hD, hk1.ne', hkm2.ne', hk4.ne']; ring
  have hk2_rel : r.k2 * x 1 = r.km2 * x 2 + r.k6 * x 6 := by
    rw [hx2]; field_simp [hkm2.ne']; linarith
  have hx2_eq : x 2 = envZModA2 r * ⟪envZAlphaX, x⟫_ℝ + envZModB2 r * x 6 := by
    have hrel := envZMod_x2_relation hr ⟪envZAlphaX, x⟫_ℝ (x 6)
    rw [← hx1_eq, hk2_rel] at hrel; exact mul_left_cancel₀ hkm2.ne' (by linarith)
  exact ⟨hx1_eq, hx2_eq, by rw [hx3, hx5, envZModC2_def]; ring,
    by rw [hx4, envZModC1_def]; ring, by rw [hx5, envZModB4_def], hk2_rel,
    by rw [inner_envZAlphaY, hx5, envZModB4_def]; ring⟩

/-- Existence and uniqueness of a positive steady state in every stoichiometric compatibility class
of `envZModifiedSys r` with positive conserved quantities `T₁, T₂ > 0`. -/
theorem envZModified_unique_posEquilibrium_of_pos
    {r : EnvZRates} (hr : r.IsPositive) {y₀ : EuclideanSpace ℝ (Fin 7)}
    (hT₁ : 0 < ⟪envZAlphaX, y₀⟫_ℝ) (hT₂ : 0 < ⟪envZAlphaY, y₀⟫_ℝ) :
    ∃! x : EuclideanSpace ℝ (Fin 7), (envZModifiedSys r).IsPositiveEquilibrium x ∧
      x ∈ (envZModifiedSys r).stoichiometricCompatibilityClass y₀ := by
  let T₁ : ℝ := ⟪envZAlphaX, y₀⟫_ℝ; let T₂ : ℝ := ⟪envZAlphaY, y₀⟫_ℝ
  obtain ⟨w, ⟨⟨hw_pos, hw_lt⟩, hw_root⟩, hw_uniq⟩ := envZModified_existsUnique_root hr hT₁ hT₂
  have hB2 := envZModB2_neg hr
  have hx₂_pos : 0 < envZModA2 r * T₁ + envZModB2 r * w := by
    rw [lt_div_iff_of_neg hB2] at hw_lt; linarith
  have hx₁_pos := envZMod_x1_pos_of_mem hr hw_pos hx₂_pos
  let x₁ := envZModA1 r * T₁ + envZModB1 r * w; let x₂ := envZModA2 r * T₁ + envZModB2 r * w
  let x₀ := envZModA3 r * T₁ + envZModB3 r * w; let x₅ := envZModB4 r * w
  let x : EuclideanSpace ℝ (Fin 7) := (WithLp.equiv 2 (Fin 7 → ℝ)).symm
    ![x₀, x₁, x₂, envZModC2 r * w / x₂, envZModC1 r * w / x₁, x₅, w]
  have hr' : r.IsPositive := hr; obtain ⟨hk1, hkm1, hk2, hkm2, _⟩ := hr'
  have hx_eq : (envZModifiedSys r).IsPositiveEquilibrium x := by
    rw [envZModified_positiveEquilibrium_iff hr]
    have hrel := envZMod_x2_relation hr T₁ w; dsimp [x]
    refine ⟨hx₁_pos, hw_pos, by nlinarith, by simp [x₀, x₁, envZModA3, envZModB3]; ring,
      by simp only [x₂]; field_simp [hkm2.ne']; linarith,
      by simp [x₅, envZModC2_def, envZModB4_def]; ring, by simp [envZModC1_def]; ring,
      by simp [x₅, envZModB4_def]⟩
  have hx_X : ⟪envZAlphaX, x⟫_ℝ = T₁ := by
    rw [inner_envZAlphaX]; change x₀ + x₁ + x₂ + x₅ + w = T₁; exact envZMod_sumX_eq hr T₁ w
  have hx_Y : ⟪envZAlphaY, x⟫_ℝ = T₂ := by
    rw [inner_envZAlphaY]; change envZModC2 r * w / x₂ + envZModC1 r * w / x₁ + x₅ + w = T₂
    dsimp [x₁, x₂, x₅] at hw_root ⊢; linarith
  refine ⟨x, ⟨hx_eq, (envZModified_mem_stoichiometricCompatibilityClass_iff r y₀ x).mpr
    ⟨hx_X, hx_Y⟩⟩, fun z ⟨hz_eq, hz_mem⟩ ↦ ?_⟩
  obtain ⟨_, hz6, hlt_z, hz0, hz2, _, _, _⟩ := (envZModified_positiveEquilibrium_iff hr z).mp hz_eq
  obtain ⟨hz1_eq, hz2_eq, hz3_eq, hz4_eq, hz5_eq, _, hzY_eq⟩ :=
    envZModified_equilibrium_param hr hz_eq
  obtain ⟨hzX, hzY⟩ := (envZModified_mem_stoichiometricCompatibilityClass_iff r y₀ z).mp hz_mem
  rw [hzX] at hz1_eq hz2_eq
  have hz6_lt : z 6 < -(envZModA2 r * T₁) / envZModB2 r := by
    have : 0 < z 2 := by rw [hz2]; exact div_pos (sub_pos.mpr hlt_z) hkm2
    rw [lt_div_iff_of_neg hB2]; linarith
  have hzY_root : envZModC1 r * z 6 / (envZModA1 r * T₁ + envZModB1 r * z 6) +
      envZModC2 r * z 6 / (envZModA2 r * T₁ + envZModB2 r * z 6) +
      (1 + envZModB4 r) * z 6 = T₂ := by
    rw [← hz1_eq, ← hz2_eq, ← hz4_eq, ← hz3_eq]; linarith [hzY_eq, hzY]
  have hz6_eq := hw_uniq (z 6) ⟨⟨hz6, hz6_lt⟩, hzY_root⟩
  have hz1' : z 1 = x₁ := hz1_eq.trans (by rw [hz6_eq])
  have hz2' : z 2 = x₂ := hz2_eq.trans (by rw [hz6_eq])
  have hz5' : z 5 = x₅ := hz5_eq.trans (by rw [hz6_eq])
  ext k; fin_cases k <;>
    simp [x, x₀, hz0, hz1', hz2', hz3_eq, hz4_eq, hz5', hz6_eq, envZModA3, envZModB3]; ring

private lemma envZ_inner_add_eUnit_pos
    {α x₀ : EuclideanSpace ℝ (Fin 7)} (hα_nonneg : ∀ k, 0 ≤ α k) (hα_x₀ : 0 < ⟪α, x₀⟫_ℝ)
    (i : Fin 7) {lam : ℝ} (hlam : 0 ≤ lam) : 0 < ⟪α, x₀ + lam • eUnit i⟫_ℝ := by
  rw [inner_add_right, inner_smul_right, inner_eUnit_right]
  linarith [mul_nonneg hlam (hα_nonneg i)]

/-- Unconditional global well-definedness of dose-response curves for `envZModifiedSys r` across
all positive baseline states `x₀ ∈ ℝ^7_{>0}` and all input species `i : Fin 7`. -/
theorem envZModified_hasWellDefinedDoseResponse
    {r : EnvZRates} (hr : r.IsPositive) (i : Fin 7) :
    (envZModifiedSys r).HasWellDefinedDoseResponse i := by
  rw [RationalReactionSystem.hasWellDefinedDoseResponse_iff]; intro x₀ hx₀
  rw [RationalReactionSystem.hasWellDefinedDoseResponseAt_iff]; refine ⟨0, fun lam hlam ↦ ?_⟩
  exact envZModified_unique_posEquilibrium_of_pos hr
    (envZ_inner_add_eUnit_pos (envZModifiedSys_isPositiveConservationLaw_X r).2.1
      (inner_pos_of_isPositiveConservationLaw (envZModifiedSys_isPositiveConservationLaw_X r) hx₀)
      i hlam.le)
    (envZ_inner_add_eUnit_pos (envZModifiedSys_isPositiveConservationLaw_Y r).2.1
      (inner_pos_of_isPositiveConservationLaw (envZModifiedSys_isPositiveConservationLaw_Y r) hx₀)
      i hlam.le)

/-- Unconditional conservation-law aACR corollary for `envZModifiedSys r`: for input `i ∈ {Y, Y_P}`
(`{3, 4}`), at least one species in `Σ_{T₁} = {0, 1, 2, 5, 6}` admits aACR at any positive baseline
state `x₀ ∈ ℝ^7_{>0}`. -/
theorem envZModified_exists_admitsAACRAt_X
    {r : EnvZRates} (hr : r.IsPositive) {i : Fin 7}
    (hi : i ∈ ({3, 4} : Finset (Fin 7))) {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : ∀ k, 0 < x₀ k) :
    ∃ j ∈ ({0, 1, 2, 5, 6} : Finset (Fin 7)), (envZModifiedSys r).AdmitsAACRAt i j x₀ :=
  envZModified_exists_admitsAACRAt_X_of_input_Y_of_hdose r hi hx₀
    (envZModified_hasWellDefinedDoseResponse hr i x₀ hx₀)

/-- Unconditional conservation-law aACR corollary for `envZModifiedSys r`: for input
`i ∈ {X, XT, X_P}` (`{0, 1, 2}`), at least one species in `Σ_{T₂} = {3, 4, 5, 6}` admits aACR at
any positive baseline state `x₀ ∈ ℝ^7_{>0}`. -/
theorem envZModified_exists_admitsAACRAt_Y
    {r : EnvZRates} (hr : r.IsPositive) {i : Fin 7}
    (hi : i ∈ ({0, 1, 2} : Finset (Fin 7))) {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : ∀ k, 0 < x₀ k) :
    ∃ j ∈ ({3, 4, 5, 6} : Finset (Fin 7)), (envZModifiedSys r).AdmitsAACRAt i j x₀ :=
  envZModified_exists_admitsAACRAt_Y_of_input_X_of_hdose r hi hx₀
    (envZModified_hasWellDefinedDoseResponse hr i x₀ hx₀)

/-- Along every dose-response curve of `envZModifiedSys r`, `[Y_P]` remains strictly below
the unmodified ACR value `c = envZc r` for all sufficiently large `λ`. -/
theorem envZModified_Yp_lt_c
    {r : EnvZRates} (hr : r.IsPositive) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : ∀ k, 0 < x₀ k) (i : Fin 7) :
    ∃ lam₀ : ℝ, ∀ lam > lam₀,
      (envZModifiedSys r).doseResponseCurve i 4 x₀ lam < envZc r := by
  obtain ⟨lam₀, hlam₀⟩ := (envZModifiedSys r).doseResponseVec_spec
    (envZModified_hasWellDefinedDoseResponse hr i x₀ hx₀)
  exact ⟨lam₀, fun lam hlam ↦ envZModified_Yp_lt_c_of_isPositiveEquilibrium hr
    (hlam₀ lam hlam).1⟩

/-! ### 3. Dose-response algebraic relations and explicit cubic polynomial proofs -/

private lemma envZModified_doseResponse_relations
    {r : EnvZRates} (hr : r.IsPositive) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : ∀ k, 0 < x₀ k) (i : Fin 7) :
    let sys := envZModifiedSys r
    let T₁ : ℝ → ℝ := fun lam ↦ ⟪envZAlphaX, x₀⟫_ℝ + lam * envZAlphaX i
    let T₂ : ℝ → ℝ := fun lam ↦ ⟪envZAlphaY, x₀⟫_ℝ + lam * envZAlphaY i
    ∃ lam₀ : ℝ, ∀ lam > lam₀,
      0 < sys.doseResponseCurve i 1 x₀ lam ∧ 0 < sys.doseResponseCurve i 2 x₀ lam ∧
      0 < sys.doseResponseCurve i 3 x₀ lam ∧ 0 < sys.doseResponseCurve i 4 x₀ lam ∧
      0 < sys.doseResponseCurve i 6 x₀ lam ∧
      sys.doseResponseCurve i 0 x₀ lam =
        (r.km1 * sys.doseResponseCurve i 1 x₀ lam + r.k6 * sys.doseResponseCurve i 6 x₀ lam) /
          r.k1 ∧
      sys.doseResponseCurve i 1 x₀ lam =
        envZModA1 r * T₁ lam + envZModB1 r * sys.doseResponseCurve i 6 x₀ lam ∧
      sys.doseResponseCurve i 2 x₀ lam =
        envZModA2 r * T₁ lam + envZModB2 r * sys.doseResponseCurve i 6 x₀ lam ∧
      sys.doseResponseCurve i 3 x₀ lam =
        envZModC2 r * sys.doseResponseCurve i 6 x₀ lam / sys.doseResponseCurve i 2 x₀ lam ∧
      sys.doseResponseCurve i 4 x₀ lam =
        envZModC1 r * sys.doseResponseCurve i 6 x₀ lam / sys.doseResponseCurve i 1 x₀ lam ∧
      sys.doseResponseCurve i 5 x₀ lam = envZModB4 r * sys.doseResponseCurve i 6 x₀ lam ∧
      r.k2 * sys.doseResponseCurve i 1 x₀ lam =
        r.km2 * sys.doseResponseCurve i 2 x₀ lam + r.k6 * sys.doseResponseCurve i 6 x₀ lam ∧
      T₂ lam = sys.doseResponseCurve i 3 x₀ lam + sys.doseResponseCurve i 4 x₀ lam +
        (1 + envZModB4 r) * sys.doseResponseCurve i 6 x₀ lam ∧
      T₁ lam - T₂ lam = sys.doseResponseCurve i 0 x₀ lam + sys.doseResponseCurve i 1 x₀ lam +
        sys.doseResponseCurve i 2 x₀ lam - sys.doseResponseCurve i 3 x₀ lam -
        sys.doseResponseCurve i 4 x₀ lam := by
  obtain ⟨lam₁, hlam₁⟩ := (envZModifiedSys r).doseResponseVec_spec
    (envZModified_hasWellDefinedDoseResponse hr i x₀ hx₀)
  refine ⟨max lam₁ 0, fun lam hlam ↦ ?_⟩
  obtain ⟨hx_eq, hx_mem⟩ := hlam₁ lam (lt_of_le_of_lt (le_max_left _ _) hlam)
  obtain ⟨hx1, hx6, _, hx0, _⟩ := (envZModified_positiveEquilibrium_iff hr _).mp hx_eq
  obtain ⟨hx1_eq, hx2_eq, hx3_eq, hx4_eq, hx5_eq, hk2_rel, hY_eq⟩ :=
    envZModified_equilibrium_param hr hx_eq
  have hinnerX := (envZModifiedSys r).inner_doseResponseVec_eq_of_mem
    (envZModifiedSys_isPositiveConservationLaw_X r).1 hx_mem
  have hinnerY := (envZModifiedSys r).inner_doseResponseVec_eq_of_mem
    (envZModifiedSys_isPositiveConservationLaw_Y r).1 hx_mem
  rw [hinnerX] at hx1_eq hx2_eq
  have hT₁₂_eq : (⟪envZAlphaX, x₀⟫_ℝ + lam * envZAlphaX i) -
      (⟪envZAlphaY, x₀⟫_ℝ + lam * envZAlphaY i) =
      (envZModifiedSys r).doseResponseCurve i 0 x₀ lam +
        (envZModifiedSys r).doseResponseCurve i 1 x₀ lam +
        (envZModifiedSys r).doseResponseCurve i 2 x₀ lam -
        (envZModifiedSys r).doseResponseCurve i 3 x₀ lam -
        (envZModifiedSys r).doseResponseCurve i 4 x₀ lam := by
    rw [← hinnerX, ← hinnerY, inner_envZAlphaX, inner_envZAlphaY]
    simp only [RationalReactionSystem.doseResponseVec_apply]; linarith
  exact ⟨hx1, hx_eq.1 2, hx_eq.1 3, hx_eq.1 4, hx6,
    hx0, hx1_eq, hx2_eq, hx3_eq, hx4_eq, hx5_eq, hk2_rel, hinnerY.symm.trans hY_eq, hT₁₂_eq⟩

/-- Cubic steady-state polynomial relation satisfied by `w = doseResponseCurve i 6 x₀ λ`
(`XTY_P`) for all sufficiently large `λ`. -/
theorem envZModified_XTYP_poly_eq
    {r : EnvZRates} (hr : r.IsPositive) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : ∀ k, 0 < x₀ k) (i : Fin 7) :
    let sys := envZModifiedSys r
    let T₁ : ℝ → ℝ := fun lam ↦ ⟪envZAlphaX, x₀⟫_ℝ + lam * envZAlphaX i
    let T₂ : ℝ → ℝ := fun lam ↦ ⟪envZAlphaY, x₀⟫_ℝ + lam * envZAlphaY i
    let a₁ := envZModA1 r; let b₁ := envZModB1 r; let a₂ := envZModA2 r; let b₂ := envZModB2 r
    let b₄ := envZModB4 r; let c₁ := envZModC1 r; let c₂ := envZModC2 r
    ∃ lam₀ : ℝ, ∀ lam > lam₀,
      let w := sys.doseResponseCurve i 6 x₀ lam
      ((1 + b₄) * w - T₂ lam) * (a₁ * T₁ lam + b₁ * w) * (a₂ * T₁ lam + b₂ * w) +
        c₁ * w * (a₂ * T₁ lam + b₂ * w) + c₂ * w * (a₁ * T₁ lam + b₁ * w) = 0 := by
  obtain ⟨lam₀, hrel⟩ := envZModified_doseResponse_relations hr hx₀ i
  refine ⟨lam₀, fun lam hlam ↦ ?_⟩
  obtain ⟨hx1_pos, hx2_pos, _, _, _, _, hx1_eq, hx2_eq, hx3_eq, hx4_eq, _, _, hT₂_eq, _⟩ :=
    hrel lam hlam
  dsimp only at *; rw [← hx1_eq, ← hx2_eq]; rw [hx3_eq, hx4_eq] at hT₂_eq
  field_simp [hx1_pos.ne', hx2_pos.ne'] at hT₂_eq; linear_combination -hT₂_eq

private lemma envZ_leadingCoeff_monomial_add {d : ℕ} {q : Polynomial ℝ} (hq : q ≠ 0)
    {R : Polynomial (Polynomial ℝ)} (hR : R.degree < d) :
    (Polynomial.monomial d q + R) ≠ 0 ∧ (Polynomial.monomial d q + R).leadingCoeff = q := by
  have hdeg : R.degree < (Polynomial.monomial d q).degree := by
    rwa [Polynomial.degree_monomial d hq]
  have hne : Polynomial.monomial d q + R ≠ 0 := fun h ↦ by
    have := congrArg Polynomial.degree h
    rw [Polynomial.degree_add_eq_left_of_degree_lt hdeg,
      Polynomial.degree_monomial d hq, Polynomial.degree_zero] at this
    exact WithBot.coe_ne_bot this
  exact ⟨hne, by
    rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt hdeg, Polynomial.leadingCoeff_monomial]⟩

private lemma envZ_admitsAACRAt_of_poly {r : EnvZRates} {α : EuclideanSpace ℝ (Fin 7)}
    (hα : (envZModifiedSys r).IsPositiveConservationLaw α) {i j : Fin 7}
    (hi : i ∉ conservationSupport α) (hj : j ∈ conservationSupport α)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hdose : (envZModifiedSys r).HasWellDefinedDoseResponseAt i x₀)
    {d : ℕ} (q : Polynomial ℝ) (R : Polynomial (Polynomial ℝ)) (hR : R.degree < d)
    (hq0 : q.eval 0 ≠ 0)
    (hroot : ∃ lam₀ : ℝ, ∀ lam > lam₀,
      bivariateEval (Polynomial.monomial d q + R)
        ((envZModifiedSys r).doseResponseCurve i j x₀ lam) lam = 0) :
    (envZModifiedSys r).AdmitsAACRAt i j x₀ := by
  obtain ⟨hP_ne, hlead⟩ :=
    envZ_leadingCoeff_monomial_add (q := q) (fun h ↦ hq0 (by rw [h, Polynomial.eval_zero])) hR
  exact admitsAACRAt_of_leadingCoeff_eval_zero_ne_zero (envZModifiedSys r) i j x₀ hdose α hα
    hi hj (Polynomial.monomial d q + R) hP_ne hroot (by rw [hlead]; exact hq0)

/-- Leading-coefficient polynomial proof that `XTY_P` (`6`) admits aACR with respect to input
`i ∈ {X, XT, X_P}` (`{0, 1, 2}`), using quadratic `P(w, λ)` with
`q(w) = a₁ * a₂ * ((1 + b₄) * w - T₂)`. -/
theorem envZModified_XTYP_admitsAACRAt_of_X_via_poly
    {r : EnvZRates} (hr : r.IsPositive) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : ∀ k, 0 < x₀ k) {i : Fin 7} (hi : i ∈ ({0, 1, 2} : Finset (Fin 7))) :
    (envZModifiedSys r).AdmitsAACRAt i 6 x₀ := by
  have hdose := envZModified_hasWellDefinedDoseResponse hr i x₀ hx₀
  have hiX : envZAlphaX i = 1 := by fin_cases i <;> simp_all
  have hiY : envZAlphaY i = 0 := by fin_cases i <;> simp_all
  have hA1 := envZModA1_pos hr; have hA2 := envZModA2_pos hr
  have hT₂ := inner_pos_of_isPositiveConservationLaw
    (envZModifiedSys_isPositiveConservationLaw_Y r) hx₀
  set C₁ := ⟪envZAlphaX, x₀⟫_ℝ; set T₂ := ⟪envZAlphaY, x₀⟫_ℝ
  set a₁ := envZModA1 r; set b₁ := envZModB1 r; set a₂ := envZModA2 r; set b₂ := envZModB2 r
  set b₄ := envZModB4 r; set c₁ := envZModC1 r; set c₂ := envZModC2 r
  let u₀ := Polynomial.C (1 + b₄) * Polynomial.X - Polynomial.C T₂
  let u₁ := Polynomial.C (a₁ * C₁) + Polynomial.C b₁ * Polynomial.X
  let u₂ := Polynomial.C (a₂ * C₁) + Polynomial.C b₂ * Polynomial.X
  let q := Polynomial.C (a₁ * a₂) * u₀
  let p₁ := u₀ * (Polynomial.C a₁ * u₂ + Polynomial.C a₂ * u₁) +
    Polynomial.C (c₁ * a₂ + c₂ * a₁) * Polynomial.X
  let p₀ := u₀ * u₁ * u₂ + Polynomial.C c₁ * Polynomial.X * u₂ + Polynomial.C c₂ * Polynomial.X * u₁
  let R : Polynomial (Polynomial ℝ) := Polynomial.monomial 1 p₁ + Polynomial.C p₀
  have hR : R.degree < ((2 : ℕ) : WithBot ℕ) := (Polynomial.degree_add_le _ _).trans_lt (max_lt
    ((Polynomial.degree_monomial_le 1 p₁).trans_lt (by norm_cast))
    (Polynomial.degree_C_le.trans_lt (by norm_cast)))
  have hq0 : q.eval 0 ≠ 0 := by
    rw [show q.eval 0 = -(a₁ * a₂ * T₂) by simp [q, u₀]]; exact neg_ne_zero.mpr (by positivity)
  refine envZ_admitsAACRAt_of_poly (envZModifiedSys_isPositiveConservationLaw_Y r)
    (i := i) (j := 6) (by fin_cases i <;> simp_all) (by simp) hdose q R hR hq0 ?_
  obtain ⟨lam₀, hpoly⟩ := envZModified_XTYP_poly_eq hr hx₀ i
  refine ⟨lam₀, fun lam hlam ↦ ?_⟩
  have h := hpoly lam hlam; dsimp only at h
  simp only [hiX, hiY, mul_one, mul_zero, add_zero] at h
  simp only [R, q, p₁, p₀, u₀, u₁, u₂, bivariateEval_add, bivariateEval_monomial, bivariateEval_C,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, pow_one]; linear_combination h

/-- Leading-coefficient polynomial proof that `XTY_P` (`6`) admits aACR with respect to input
`i ∈ {Y, Y_P}` (`{3, 4}`), using linear `P(w, λ)` with
`q(w) = -(a₁ * T₁ + b₁ * w) * (a₂ * T₁ + b₂ * w)`. -/
theorem envZModified_XTYP_admitsAACRAt_of_Y_via_poly
    {r : EnvZRates} (hr : r.IsPositive) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : ∀ k, 0 < x₀ k) {i : Fin 7} (hi : i ∈ ({3, 4} : Finset (Fin 7))) :
    (envZModifiedSys r).AdmitsAACRAt i 6 x₀ := by
  have hdose := envZModified_hasWellDefinedDoseResponse hr i x₀ hx₀
  have hiX : envZAlphaX i = 0 := by fin_cases i <;> simp_all
  have hiY : envZAlphaY i = 1 := by fin_cases i <;> simp_all
  have hA1 := envZModA1_pos hr; have hA2 := envZModA2_pos hr
  have hT₁ := inner_pos_of_isPositiveConservationLaw
    (envZModifiedSys_isPositiveConservationLaw_X r) hx₀
  set T₁ := ⟪envZAlphaX, x₀⟫_ℝ; set C₂ := ⟪envZAlphaY, x₀⟫_ℝ
  set a₁ := envZModA1 r; set b₁ := envZModB1 r; set a₂ := envZModA2 r; set b₂ := envZModB2 r
  set b₄ := envZModB4 r; set c₁ := envZModC1 r; set c₂ := envZModC2 r
  let u₁ := Polynomial.C (a₁ * T₁) + Polynomial.C b₁ * Polynomial.X
  let u₂ := Polynomial.C (a₂ * T₁) + Polynomial.C b₂ * Polynomial.X
  let q := -(u₁ * u₂)
  let p₀ := (Polynomial.C (1 + b₄) * Polynomial.X - Polynomial.C C₂) * u₁ * u₂ +
    Polynomial.C c₁ * Polynomial.X * u₂ + Polynomial.C c₂ * Polynomial.X * u₁
  have hR : (Polynomial.C p₀).degree < ((1 : ℕ) : WithBot ℕ) :=
    Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr zero_lt_one)
  have hq0 : q.eval 0 ≠ 0 := by
    rw [show q.eval 0 = -(a₁ * T₁ * (a₂ * T₁)) by simp [q, u₁, u₂]]
    exact neg_ne_zero.mpr (by positivity)
  refine envZ_admitsAACRAt_of_poly (envZModifiedSys_isPositiveConservationLaw_X r)
    (i := i) (j := 6) (by fin_cases i <;> simp_all) (by simp) hdose q (Polynomial.C p₀) hR hq0 ?_
  obtain ⟨lam₀, hpoly⟩ := envZModified_XTYP_poly_eq hr hx₀ i
  refine ⟨lam₀, fun lam hlam ↦ ?_⟩
  have h := hpoly lam hlam; dsimp only at h
  simp only [hiX, hiY, mul_zero, add_zero, mul_one] at h
  simp only [q, p₀, u₁, u₂, bivariateEval_add, bivariateEval_monomial, bivariateEval_C,
    Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, pow_one]; linear_combination h

/-- Leading-coefficient polynomial proof that `XTY_P` (`6`) diverges to `+∞` with respect to input
`i ∈ {X_PY, XTY_P}` (`{5, 6}`), using cubic `P(w, λ)` with `q(w) = -a₁ * a₂`. -/
theorem envZModified_XTYP_divergesAt_of_XY_via_poly
    {r : EnvZRates} (hr : r.IsPositive) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : ∀ k, 0 < x₀ k) {i : Fin 7} (hi : i ∈ ({5, 6} : Finset (Fin 7))) :
    (envZModifiedSys r).DivergesAt i 6 x₀ := by
  have hdose := envZModified_hasWellDefinedDoseResponse hr i x₀ hx₀
  have hiX : envZAlphaX i = 1 := by fin_cases i <;> simp_all
  have hiY : envZAlphaY i = 1 := by fin_cases i <;> simp_all
  have hA1 := envZModA1_pos hr; have hA2 := envZModA2_pos hr
  set C₁ := ⟪envZAlphaX, x₀⟫_ℝ; set C₂ := ⟪envZAlphaY, x₀⟫_ℝ
  set a₁ := envZModA1 r; set b₁ := envZModB1 r; set a₂ := envZModA2 r; set b₂ := envZModB2 r
  set b₄ := envZModB4 r; set c₁ := envZModC1 r; set c₂ := envZModC2 r
  let u₀ := Polynomial.C (1 + b₄) * Polynomial.X - Polynomial.C C₂
  let u₁ := Polynomial.C (a₁ * C₁) + Polynomial.C b₁ * Polynomial.X
  let u₂ := Polynomial.C (a₂ * C₁) + Polynomial.C b₂ * Polynomial.X
  let q := Polynomial.C (-(a₁ * a₂))
  let p₂ := Polynomial.C (a₁ * a₂) * u₀ - (Polynomial.C a₁ * u₂ + Polynomial.C a₂ * u₁)
  let p₁ := u₀ * (Polynomial.C a₁ * u₂ + Polynomial.C a₂ * u₁) - u₁ * u₂ +
    Polynomial.C (c₁ * a₂ + c₂ * a₁) * Polynomial.X
  let p₀ := u₀ * u₁ * u₂ + Polynomial.C c₁ * Polynomial.X * u₂ + Polynomial.C c₂ * Polynomial.X * u₁
  let R : Polynomial (Polynomial ℝ) :=
    Polynomial.monomial 2 p₂ + (Polynomial.monomial 1 p₁ + Polynomial.C p₀)
  have hq_ne : q ≠ 0 := by simp [q, hA1.ne', hA2.ne']
  have hR : R.degree < ((3 : ℕ) : WithBot ℕ) := (Polynomial.degree_add_le _ _).trans_lt (max_lt
    ((Polynomial.degree_monomial_le 2 p₂).trans_lt (by norm_cast))
    ((Polynomial.degree_add_le _ _).trans_lt (max_lt
      ((Polynomial.degree_monomial_le 1 p₁).trans_lt (by norm_cast))
      (Polynomial.degree_C_le.trans_lt (by norm_cast)))))
  obtain ⟨hP_ne, hlead⟩ := envZ_leadingCoeff_monomial_add hq_ne hR
  obtain ⟨lam₀, hpoly⟩ := envZModified_XTYP_poly_eq hr hx₀ i
  refine doseResponseCurve_divergesAt_of_forall_nonneg_ne_zero (envZModifiedSys r) i 6 x₀ hdose
    (Polynomial.monomial 3 q + R) hP_ne ⟨lam₀, fun lam hlam ↦ ?_⟩
    (fun t _ ↦ by rw [hlead]; simp [q, hA1.ne', hA2.ne'])
  have h := hpoly lam hlam; dsimp only at h; simp only [hiX, hiY, mul_one] at h
  simp only [R, q, p₂, p₁, p₀, u₀, u₁, u₂, bivariateEval_add, bivariateEval_monomial,
    bivariateEval_C, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, pow_one]; linear_combination h

/-! ### 4. Asymptotic limit helpers and complete 49-entry Table 2 classification -/

private lemma tendsto_linear_atTop {a b : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun lam : ℝ ↦ a * lam + b) Filter.atTop Filter.atTop :=
  (Filter.tendsto_id.const_mul_atTop ha).atTop_add tendsto_const_nhds

private lemma tendsto_nhds_of_eventually_eq_const_mul {f g : ℝ → ℝ} {c L : ℝ}
    (hg : Filter.Tendsto g Filter.atTop (nhds L))
    (heq : ∀ᶠ lam in Filter.atTop, f lam = c * g lam) :
    Filter.Tendsto f Filter.atTop (nhds (c * L)) :=
  (hg.const_mul c).congr' (heq.mono fun _ h ↦ h.symm)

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
  refine hquot.congr' ((hx.eventually_gt_atTop 0).mono fun lam hlam ↦ ?_)
  have hx0 : x lam ≠ 0 := hlam.ne'; field_simp [hx0]

private lemma admitsAACRAt_of_tendsto {n : ℕ} {sys : RationalReactionSystem n}
    {i j : Fin n} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hdose : sys.HasWellDefinedDoseResponseAt i x₀) {L : ℝ} (hL : 0 < L)
    (hlim : Filter.Tendsto (sys.doseResponseCurve i j x₀) Filter.atTop (nhds L)) :
    sys.AdmitsAACRAt i j x₀ ∧ Filter.Tendsto (sys.doseResponseCurve i j x₀) Filter.atTop (nhds L) :=
  ⟨(sys.admitsAACRAt_iff i j x₀).mpr ⟨hdose, L, hL, hlim⟩, hlim⟩

private lemma envZModified_extinct_of_le_div_atTop
    {f g : ℝ → ℝ} {M lam₀ : ℝ} (hpos : ∀ lam > lam₀, 0 < f lam)
    (hle : ∀ lam > lam₀, f lam ≤ M / g lam) (hg : Filter.Tendsto g Filter.atTop Filter.atTop) :
    Filter.Tendsto f Filter.atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_const_nhds.div_atTop hg)
    ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ (hpos lam hlam).le)
    ((Filter.eventually_gt_atTop lam₀).mono hle)

private lemma envZModified_Yp_tendsto_of_Y_diverges
    {r : EnvZRates} (hr : r.IsPositive) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : ∀ k, 0 < x₀ k) (i : Fin 7)
    (hx₃_lim : Filter.Tendsto ((envZModifiedSys r).doseResponseCurve i 3 x₀)
      Filter.atTop Filter.atTop) :
    Filter.Tendsto ((envZModifiedSys r).doseResponseCurve i 4 x₀)
      Filter.atTop (nhds (r.k2 * (r.km5 + r.k6) / (r.k5 * r.k6))) := by
  obtain ⟨lam₀, hrel⟩ := envZModified_doseResponse_relations hr hx₀ i
  have hC2 := envZModC2_pos hr
  have hr' : r.IsPositive := hr; obtain ⟨_, _, hk2, hkm2, _, _, _, hk5, hkm5, hk6⟩ := hr'
  have hquot := tendsto_linear_quot_of_tendsto_atTop
    (x := (envZModifiedSys r).doseResponseCurve i 3 x₀)
    (numRest := fun _ ↦ (0 : ℝ)) (denRest := fun _ ↦ envZModC2 r * r.km2)
    (a := envZModC1 r * r.k2) (c := r.k6) (b₀ := 0) (d₀ := envZModC2 r * r.km2)
    hk6.ne' hx₃_lim tendsto_const_nhds tendsto_const_nhds
  rw [show envZModC1 r * r.k2 / r.k6 = r.k2 * (r.km5 + r.k6) / (r.k5 * r.k6) by
    rw [envZModC1_def]; ring] at hquot
  refine hquot.congr' ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ ?_)
  obtain ⟨hx₁_pos, hx₂_pos, _, _, _, _, _, _, hx₃_eq, hx₄_eq, _, hk2_rel, _, _⟩ :=
    hrel lam hlam
  have hden_pos : 0 < r.k6 * (envZModifiedSys r).doseResponseCurve i 3 x₀ lam +
      envZModC2 r * r.km2 := by positivity
  have hx₂_eq' : (envZModifiedSys r).doseResponseCurve i 2 x₀ lam *
      (envZModifiedSys r).doseResponseCurve i 3 x₀ lam =
      envZModC2 r * (envZModifiedSys r).doseResponseCurve i 6 x₀ lam := by
    rw [hx₃_eq]; field_simp [hx₂_pos.ne']
  rw [hx₄_eq, div_eq_div_iff hden_pos.ne' hx₁_pos.ne']
  linear_combination envZModC1 r * (envZModifiedSys r).doseResponseCurve i 3 x₀ lam * hk2_rel +
    envZModC1 r * r.km2 * hx₂_eq'

private lemma envZModified_x1_x0_diverges_of_lower
    {r : EnvZRates} (hr : r.IsPositive) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : ∀ k, 0 < x₀ k) (i : Fin 7) {g : ℝ → ℝ} {c lam₀ : ℝ} (hc : 0 < c)
    (hg : Filter.Tendsto g Filter.atTop Filter.atTop)
    (hle : ∀ lam > lam₀, c * g lam ≤ (envZModifiedSys r).doseResponseCurve i 1 x₀ lam) :
    Filter.Tendsto ((envZModifiedSys r).doseResponseCurve i 1 x₀) Filter.atTop Filter.atTop ∧
      Filter.Tendsto ((envZModifiedSys r).doseResponseCurve i 0 x₀) Filter.atTop Filter.atTop := by
  have hx₁ := Filter.tendsto_atTop_mono' _
    ((Filter.eventually_gt_atTop lam₀).mono hle) (hg.const_mul_atTop hc)
  obtain ⟨lam₁, hrel⟩ := envZModified_doseResponse_relations hr hx₀ i
  have hr' : r.IsPositive := hr; obtain ⟨hk1, hkm1, _⟩ := hr'
  refine ⟨hx₁, Filter.tendsto_atTop_mono' _
    ((Filter.eventually_gt_atTop lam₁).mono fun lam hlam ↦ ?_)
    (hx₁.const_mul_atTop (div_pos hkm1 hk1))⟩
  obtain ⟨_, _, _, _, _, hx₀_eq, _⟩ := hrel lam hlam
  rw [hx₀_eq, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hk1]; nlinarith

private lemma envZModified_table2_row_X
    {r : EnvZRates} (hr : r.IsPositive) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : ∀ k, 0 < x₀ k) {i : Fin 7} (hi : i ∈ ({0, 1, 2} : Finset (Fin 7))) :
    let sys := envZModifiedSys r; let T₂ := ⟪envZAlphaY, x₀⟫_ℝ; let b₄ := envZModB4 r
    sys.DivergesAt i 0 x₀ ∧ sys.DivergesAt i 1 x₀ ∧ sys.DivergesAt i 2 x₀ ∧
    sys.ExtinctAt i 3 x₀ ∧ sys.ExtinctAt i 4 x₀ ∧ (sys.AdmitsAACRAt i 5 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve i 5 x₀) Filter.atTop (nhds (b₄ * (T₂ / (1 + b₄))))) ∧
    (sys.AdmitsAACRAt i 6 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve i 6 x₀) Filter.atTop (nhds (T₂ / (1 + b₄)))) := by
  have hdose := envZModified_hasWellDefinedDoseResponse hr i x₀ hx₀
  obtain ⟨lam₀, hrel⟩ := envZModified_doseResponse_relations hr hx₀ i
  have hiX : envZAlphaX i = 1 := by fin_cases i <;> simp_all
  have hiY : envZAlphaY i = 0 := by fin_cases i <;> simp_all
  set T₁ := ⟪envZAlphaX, x₀⟫_ℝ; set T₂ := ⟪envZAlphaY, x₀⟫_ℝ
  have hT₂_pos := inner_pos_of_isPositiveConservationLaw
    (envZModifiedSys_isPositiveConservationLaw_Y r) hx₀
  have hA2 := envZModA2_pos hr; have hB2 := envZModB2_neg hr; have hB4 := envZModB4_pos hr
  have hC1 := envZModC1_pos hr; have hC2 := envZModC2_pos hr
  have hr' : r.IsPositive := hr; obtain ⟨_, _, hk2, hkm2, _⟩ := hr'
  set wBound : ℝ := T₂ / (1 + envZModB4 r)
  have hwBound_pos : 0 < wBound := div_pos hT₂_pos (by linarith)
  have hw_lt_bound : ∀ lam > lam₀, (envZModifiedSys r).doseResponseCurve i 6 x₀ lam < wBound := by
    intro lam hlam; obtain ⟨_, _, hx3, hx4, _, _, _, _, _, _, _, _, hT₂_eq, _⟩ := hrel lam hlam
    dsimp only at hT₂_eq; rw [hiY, mul_zero, add_zero] at hT₂_eq
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hx₂_lim : Filter.Tendsto ((envZModifiedSys r).doseResponseCurve i 2 x₀)
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' _ ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ ?_)
      (tendsto_linear_atTop (b := envZModA2 r * T₁ + envZModB2 r * wBound) hA2)
    obtain ⟨_, _, _, _, _, _, _, hx₂_eq, _⟩ := hrel lam hlam
    dsimp only at hx₂_eq; rw [hiX, mul_one] at hx₂_eq
    have := mul_lt_mul_of_neg_left (hw_lt_bound lam hlam) hB2; nlinarith
  obtain ⟨hx₁_lim, hx₀_lim⟩ := envZModified_x1_x0_diverges_of_lower hr hx₀ i
    (c := r.km2 / r.k2) (div_pos hkm2 hk2) hx₂_lim fun lam hlam ↦ by
      obtain ⟨_, _, _, _, hw_pos, _, _, _, _, _, _, hk2_rel, _⟩ := hrel lam hlam
      rw [div_mul_eq_mul_div, div_le_iff₀ hk2]; nlinarith
  have hx₃_lim := envZModified_extinct_of_le_div_atTop (M := envZModC2 r * wBound)
    (fun lam hlam ↦ (hrel lam hlam).2.2.1) (fun lam hlam ↦ by
      obtain ⟨_, hx₂_pos, _, _, _, _, _, _, hx₃_eq, _⟩ := hrel lam hlam; rw [hx₃_eq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hw_lt_bound lam hlam).le hC2.le) hx₂_pos.le) hx₂_lim
  have hx₄_lim := envZModified_extinct_of_le_div_atTop (M := envZModC1 r * wBound)
    (fun lam hlam ↦ (hrel lam hlam).2.2.2.1) (fun lam hlam ↦ by
      obtain ⟨hx₁_pos, _, _, _, _, _, _, _, _, hx₄_eq, _⟩ := hrel lam hlam; rw [hx₄_eq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hw_lt_bound lam hlam).le hC1.le) hx₁_pos.le) hx₁_lim
  have hw_lim : Filter.Tendsto ((envZModifiedSys r).doseResponseCurve i 6 x₀)
      Filter.atTop (nhds wBound) := by
    have h1b4 : 1 + envZModB4 r ≠ 0 := by positivity
    have hlim' : Filter.Tendsto (fun lam ↦
        (T₂ - (envZModifiedSys r).doseResponseCurve i 3 x₀ lam -
          (envZModifiedSys r).doseResponseCurve i 4 x₀ lam) / (1 + envZModB4 r))
        Filter.atTop (nhds wBound) := by
      simpa [wBound] using ((tendsto_const_nhds.sub hx₃_lim).sub hx₄_lim).div_const _
    refine hlim'.congr' ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ ?_)
    have hT₂_eq := (hrel lam hlam).2.2.2.2.2.2.2.2.2.2.2.2.1
    dsimp only at hT₂_eq; rw [hiY, mul_zero, add_zero] at hT₂_eq; field_simp [h1b4]; linarith
  have hx₅_lim := tendsto_nhds_of_eventually_eq_const_mul hw_lim
    ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ (hrel lam hlam).2.2.2.2.2.2.2.2.2.2.1)
  refine ⟨(RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, hx₀_lim⟩,
    (RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, hx₁_lim⟩,
    (RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, hx₂_lim⟩,
    (RationalReactionSystem.extinctAt_iff _ _ _ _).mpr ⟨hdose, hx₃_lim⟩,
    (RationalReactionSystem.extinctAt_iff _ _ _ _).mpr ⟨hdose, hx₄_lim⟩,
    admitsAACRAt_of_tendsto hdose (mul_pos hB4 hwBound_pos) hx₅_lim,
    admitsAACRAt_of_tendsto hdose hwBound_pos hw_lim⟩

private lemma envZModified_table2_row_Y
    {r : EnvZRates} (hr : r.IsPositive) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : ∀ k, 0 < x₀ k) {i : Fin 7} (hi : i ∈ ({3, 4} : Finset (Fin 7))) :
    let sys := envZModifiedSys r; let T₁ := ⟪envZAlphaX, x₀⟫_ℝ
    let wStar := -(envZModA2 r * T₁) / envZModB2 r
    (sys.AdmitsAACRAt i 0 x₀ ∧ Filter.Tendsto (sys.doseResponseCurve i 0 x₀) Filter.atTop
      (nhds ((r.km1 * (r.k6 / r.k2 * wStar) + r.k6 * wStar) / r.k1))) ∧
    (sys.AdmitsAACRAt i 1 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve i 1 x₀) Filter.atTop (nhds (r.k6 / r.k2 * wStar))) ∧
    sys.ExtinctAt i 2 x₀ ∧ sys.DivergesAt i 3 x₀ ∧ (sys.AdmitsAACRAt i 4 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve i 4 x₀) Filter.atTop
        (nhds (r.k2 * (r.km5 + r.k6) / (r.k5 * r.k6)))) ∧
    (sys.AdmitsAACRAt i 5 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve i 5 x₀) Filter.atTop (nhds (envZModB4 r * wStar))) ∧
    (sys.AdmitsAACRAt i 6 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve i 6 x₀) Filter.atTop (nhds wStar)) := by
  have hdose := envZModified_hasWellDefinedDoseResponse hr i x₀ hx₀
  obtain ⟨lam₀, hrel⟩ := envZModified_doseResponse_relations hr hx₀ i
  obtain ⟨lam₁, hx₄_bound⟩ := envZModified_Yp_lt_c hr hx₀ i
  have hiX : envZAlphaX i = 0 := by fin_cases i <;> simp_all
  have hiY : envZAlphaY i = 1 := by fin_cases i <;> simp_all
  have hT₁_pos := inner_pos_of_isPositiveConservationLaw
    (envZModifiedSys_isPositiveConservationLaw_X r) hx₀
  have hA2 := envZModA2_pos hr; have hB2 := envZModB2_neg hr; have hB4 := envZModB4_pos hr
  have hC1 := envZModC1_pos hr; have hC2 := envZModC2_pos hr
  have hr' : r.IsPositive := hr; obtain ⟨hk1, hkm1, hk2, hkm2, _, _, _, hk5, hkm5, hk6⟩ := hr'
  let wStar : ℝ := -(envZModA2 r * ⟪envZAlphaX, x₀⟫_ℝ) / envZModB2 r
  have hwStar_pos : 0 < wStar := div_pos_of_neg_of_neg (neg_neg_of_pos (mul_pos hA2 hT₁_pos)) hB2
  have hB2_wStar : envZModB2 r * wStar = -(envZModA2 r * ⟪envZAlphaX, x₀⟫_ℝ) :=
    mul_div_cancel₀ _ hB2.ne
  have hw_lim : Filter.Tendsto ((envZModifiedSys r).doseResponseCurve i 6 x₀)
      Filter.atTop (nhds wStar) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let ε' : ℝ := min ε (wStar / 2); have hε' : 0 < ε' := lt_min hε (by positivity)
    have hB2p : 0 < -envZModB2 r := neg_pos.mpr hB2
    let M : ℝ := envZModC1 r * wStar / ((r.km2 / r.k2) * ((-envZModB2 r) * ε')) +
      envZModC2 r * wStar / ((-envZModB2 r) * ε') + (1 + envZModB4 r) * wStar
    refine ⟨max lam₀ (M - ⟪envZAlphaY, x₀⟫_ℝ + 1) + 1, fun lam hlam ↦ ?_⟩
    have hlam' : max lam₀ (M - ⟪envZAlphaY, x₀⟫_ℝ + 1) < lam := by linarith
    obtain ⟨_, _, _, _, hw_pos, _, _, hx₂_eq, hx₃_eq, hx₄_eq, _, hk2_rel, hT₂_eq, _⟩ :=
      hrel lam (lt_of_le_of_lt (le_max_left _ _) hlam')
    dsimp only at hx₂_eq hT₂_eq; rw [hiX, mul_zero, add_zero] at hx₂_eq; rw [hiY, mul_one] at hT₂_eq
    have hw_lt : (envZModifiedSys r).doseResponseCurve i 6 x₀ lam < wStar := by
      rw [lt_div_iff_of_neg hB2]; linarith
    have hw_gt : wStar - ε' < (envZModifiedSys r).doseResponseCurve i 6 x₀ lam := by
      by_contra hle; push Not at hle
      have hx₂_ge : (-envZModB2 r) * ε' ≤ (envZModifiedSys r).doseResponseCurve i 2 x₀ lam := by
        nlinarith only [hB2, hB2_wStar, hx₂_eq, hle]
      have hx₁_ge : (r.km2 / r.k2) * ((-envZModB2 r) * ε') ≤
          (envZModifiedSys r).doseResponseCurve i 1 x₀ lam := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hk2]
        nlinarith only [hkm2, hk2_rel, hx₂_ge, hw_pos, hk6]
      have ht4 := div_le_div₀ (by positivity : 0 ≤ envZModC1 r * wStar)
        (mul_le_mul_of_nonneg_left hw_lt.le hC1.le) (by positivity) hx₁_ge
      have ht3 := div_le_div₀ (by positivity : 0 ≤ envZModC2 r * wStar)
        (mul_le_mul_of_nonneg_left hw_lt.le hC2.le) (mul_pos hB2p hε') hx₂_ge
      have ht6 := mul_le_mul_of_nonneg_left hw_lt.le (by positivity : 0 ≤ 1 + envZModB4 r)
      rw [← hx₄_eq] at ht4; rw [← hx₃_eq] at ht3
      have hM_lt : M < ⟪envZAlphaY, x₀⟫_ℝ + lam := by
        linarith [le_max_right lam₀ (M - ⟪envZAlphaY, x₀⟫_ℝ + 1)]
      dsimp only [M] at hM_lt; linarith only [hT₂_eq, ht3, ht4, ht6, hM_lt]
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_left ε (wStar / 2)]
  have hx₅_lim := tendsto_nhds_of_eventually_eq_const_mul hw_lim
    ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ (hrel lam hlam).2.2.2.2.2.2.2.2.2.2.1)
  have hx₂_lim : Filter.Tendsto ((envZModifiedSys r).doseResponseCurve i 2 x₀)
      Filter.atTop (nhds 0) := by
    have h0 : envZModA2 r * ⟪envZAlphaX, x₀⟫_ℝ + envZModB2 r * wStar = 0 := by linarith
    refine (h0 ▸ tendsto_const_nhds.add (hw_lim.const_mul (envZModB2 r))).congr'
      ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ ?_)
    have hx₂_eq := (hrel lam hlam).2.2.2.2.2.2.2.1
    dsimp only at hx₂_eq; rw [hiX, mul_zero, add_zero] at hx₂_eq; exact hx₂_eq.symm
  have hx₁_lim : Filter.Tendsto ((envZModifiedSys r).doseResponseCurve i 1 x₀)
      Filter.atTop (nhds (r.k6 / r.k2 * wStar)) := by
    have h0 : (r.km2 * 0 + r.k6 * wStar) / r.k2 = r.k6 / r.k2 * wStar := by ring
    refine (h0 ▸ ((hx₂_lim.const_mul r.km2).add (hw_lim.const_mul r.k6)).div_const r.k2).congr'
      ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ ?_)
    have hk2_rel := (hrel lam hlam).2.2.2.2.2.2.2.2.2.2.2.1; field_simp [hk2.ne']; linarith
  have hx₀_lim := (((hx₁_lim.const_mul r.km1).add (hw_lim.const_mul r.k6)).div_const r.k1).congr'
    ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ (hrel lam hlam).2.2.2.2.2.1.symm)
  have hx₃_lim : Filter.Tendsto ((envZModifiedSys r).doseResponseCurve i 3 x₀)
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' _
      ((Filter.eventually_gt_atTop (max lam₀ lam₁)).mono fun lam hlam ↦ ?_)
      ((tendsto_linear_atTop (a := 1) (b := ⟪envZAlphaY, x₀⟫_ℝ) zero_lt_one).atTop_add
        ((tendsto_const_nhds (x := envZModC1 r * (r.k2 / r.k6))).add
          (hw_lim.const_mul (1 + envZModB4 r))).neg)
    have hT₂_eq := (hrel lam (lt_of_le_of_lt (le_max_left _ _) hlam)).2.2.2.2.2.2.2.2.2.2.2.2.1
    dsimp only at hT₂_eq; rw [hiY, mul_one] at hT₂_eq
    have hx₄_lt := hx₄_bound lam (lt_of_le_of_lt (le_max_right _ _) hlam)
    rw [show envZc r = envZModC1 r * (r.k2 / r.k6) by rw [envZc_def, envZModC1_def]; ring] at hx₄_lt
    linarith only [hT₂_eq, hx₄_lt]
  have hx₄_lim := envZModified_Yp_tendsto_of_Y_diverges hr hx₀ i hx₃_lim
  refine ⟨admitsAACRAt_of_tendsto hdose (by positivity) hx₀_lim,
    admitsAACRAt_of_tendsto hdose (by positivity) hx₁_lim,
    (RationalReactionSystem.extinctAt_iff _ _ _ _).mpr ⟨hdose, hx₂_lim⟩,
    (RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, hx₃_lim⟩,
    admitsAACRAt_of_tendsto hdose (by positivity) hx₄_lim,
    admitsAACRAt_of_tendsto hdose (mul_pos hB4 hwStar_pos) hx₅_lim,
    admitsAACRAt_of_tendsto hdose hwStar_pos hw_lim⟩

private lemma envZModified_table2_row_XY
    {r : EnvZRates} (hr : r.IsPositive) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : ∀ k, 0 < x₀ k) {i : Fin 7} (hi : i ∈ ({5, 6} : Finset (Fin 7))) :
    let sys := envZModifiedSys r
    sys.DivergesAt i 0 x₀ ∧ sys.DivergesAt i 1 x₀ ∧ (sys.AdmitsAACRAt i 2 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve i 2 x₀) Filter.atTop
        (nhds (r.k1 * r.k2 * (r.km3 + r.k4) / ((r.k1 + r.km1 + r.k2) * r.k3 * r.k4)))) ∧
    sys.DivergesAt i 3 x₀ ∧ (sys.AdmitsAACRAt i 4 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve i 4 x₀) Filter.atTop
        (nhds (r.k2 * (r.km5 + r.k6) / (r.k5 * r.k6)))) ∧
    sys.DivergesAt i 5 x₀ ∧ sys.DivergesAt i 6 x₀ := by
  have hdose := envZModified_hasWellDefinedDoseResponse hr i x₀ hx₀
  obtain ⟨lam₀, hrel⟩ := envZModified_doseResponse_relations hr hx₀ i
  obtain ⟨lam₁, hx₄_bound⟩ := envZModified_Yp_lt_c hr hx₀ i
  have hiX : envZAlphaX i = 1 := by fin_cases i <;> simp_all
  have hiY : envZAlphaY i = 1 := by fin_cases i <;> simp_all
  have hA2 := envZModA2_pos hr; have hB2 := envZModB2_neg hr; have hB4 := envZModB4_pos hr
  have hC1 := envZModC1_pos hr; have hC2 := envZModC2_pos hr
  have hr' : r.IsPositive := hr; obtain ⟨hk1, hkm1, hk2, hkm2, hk3, hkm3, hk4, _, _, hk6⟩ := hr'
  have hw_lim : Filter.Tendsto ((envZModifiedSys r).doseResponseCurve i 6 x₀)
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]; intro M; rw [Filter.eventually_atTop]
    let M' : ℝ := max M 1; have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    let L₁ : ℝ := envZModA2 r * ⟪envZAlphaX, x₀⟫_ℝ + envZModB2 r * M'
    let B : ℝ := envZModC1 r * M' / (r.km2 / r.k2) + envZModC2 r * M' + (1 + envZModB4 r) * M'
    refine ⟨max lam₀ (max ((1 - L₁) / envZModA2 r) (B - ⟪envZAlphaY, x₀⟫_ℝ + 1)) + 1,
      fun lam hlam ↦ ?_⟩
    have hlam' : max lam₀ (max ((1 - L₁) / envZModA2 r) (B - ⟪envZAlphaY, x₀⟫_ℝ + 1)) < lam := by
      linarith
    obtain ⟨_, _, _, _, hw_pos, _, _, hx₂_eq, hx₃_eq, hx₄_eq, _, hk2_rel, hT₂_eq, _⟩ :=
      hrel lam (lt_of_le_of_lt (le_max_left _ _) hlam')
    dsimp only at hx₂_eq hT₂_eq; rw [hiX, mul_one] at hx₂_eq; rw [hiY, mul_one] at hT₂_eq
    by_contra hlt; push Not at hlt
    have hw_lt : (envZModifiedSys r).doseResponseCurve i 6 x₀ lam < M' :=
      lt_of_lt_of_le hlt (le_max_left M 1)
    have h2 := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hlam'
    have h3 := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hlam'
    have hx₂_gt : 1 < (envZModifiedSys r).doseResponseCurve i 2 x₀ lam := by
      have := mul_lt_mul_of_neg_left hw_lt hB2
      rw [div_lt_iff₀ hA2] at h2; dsimp [L₁] at h2; linarith
    have hx₁_gt : r.km2 / r.k2 < (envZModifiedSys r).doseResponseCurve i 1 x₀ lam := by
      rw [div_lt_iff₀ hk2]; nlinarith only [hkm2, hk2_rel, hx₂_gt, hw_pos, hk6]
    have ht4 := div_le_div₀ (by positivity : 0 ≤ envZModC1 r * M')
      (mul_le_mul_of_nonneg_left hw_lt.le hC1.le) (div_pos hkm2 hk2) hx₁_gt.le
    have ht3 := div_le_div₀ (by positivity : 0 ≤ envZModC2 r * M')
      (mul_le_mul_of_nonneg_left hw_lt.le hC2.le) zero_lt_one hx₂_gt.le
    have ht6 := mul_le_mul_of_nonneg_left hw_lt.le (by positivity : 0 ≤ 1 + envZModB4 r)
    rw [← hx₄_eq] at ht4; simp only [div_one, ← hx₃_eq] at ht3
    dsimp only [B] at h3; linarith only [hT₂_eq, ht3, ht4, ht6, h3]
  have hx₅_lim : Filter.Tendsto ((envZModifiedSys r).doseResponseCurve i 5 x₀)
      Filter.atTop Filter.atTop := (hw_lim.const_mul_atTop hB4).congr'
    ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦
      (hrel lam hlam).2.2.2.2.2.2.2.2.2.2.1.symm)
  obtain ⟨hx₁_lim, hx₀_lim⟩ := envZModified_x1_x0_diverges_of_lower hr hx₀ i
    (c := r.k6 / r.k2) (div_pos hk6 hk2) hw_lim fun lam hlam ↦ by
      obtain ⟨_, hx₂_pos, _, _, _, _, _, _, _, _, _, hk2_rel, _⟩ := hrel lam hlam
      rw [div_mul_eq_mul_div, div_le_iff₀ hk2]; nlinarith
  have hx₃_lim : Filter.Tendsto ((envZModifiedSys r).doseResponseCurve i 3 x₀)
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' _
      ((Filter.eventually_gt_atTop (max lam₀ lam₁)).mono fun lam hlam ↦ ?_)
      (hx₁_lim.atTop_add (tendsto_const_nhds (x :=
        -(envZc r + (⟪envZAlphaX, x₀⟫_ℝ - ⟪envZAlphaY, x₀⟫_ℝ)))))
    obtain ⟨_, hx₂_pos, _, _, _, hx₀_eq, _, _, _, _, _, _, _, hT₁₂_eq⟩ :=
      hrel lam (lt_of_le_of_lt (le_max_left _ _) hlam)
    dsimp only at hT₁₂_eq; rw [hiX, hiY] at hT₁₂_eq; simp only [mul_one] at hT₁₂_eq
    have hx₀_pos : 0 < (envZModifiedSys r).doseResponseCurve i 0 x₀ lam := by
      rw [hx₀_eq]; positivity
    have hx₄_lt := hx₄_bound lam (lt_of_le_of_lt (le_max_right _ _) hlam)
    linarith only [hT₁₂_eq, hx₀_pos, hx₂_pos, hx₄_lt]
  have hx₄_lim := envZModified_Yp_tendsto_of_Y_diverges hr hx₀ i hx₃_lim
  let C : ℝ := r.km1 * r.km2 / (r.k1 * r.k2) + r.km2 / r.k2 + 1
  let D : ℝ := (r.k1 + r.km1 + r.k2) * r.k3 * r.k4 / (r.k1 * r.k2 * (r.km3 + r.k4))
  have hC : 0 < C := by positivity
  have hD : 0 < D := by positivity
  have hx₂_lim : Filter.Tendsto ((envZModifiedSys r).doseResponseCurve i 2 x₀) Filter.atTop
      (nhds (r.k1 * r.k2 * (r.km3 + r.k4) / ((r.k1 + r.km1 + r.k2) * r.k3 * r.k4))) := by
    have hquot := tendsto_linear_quot_of_tendsto_atTop
      (x := (envZModifiedSys r).doseResponseCurve i 3 x₀)
      (numRest := fun lam ↦ (envZModifiedSys r).doseResponseCurve i 4 x₀ lam +
        (⟪envZAlphaX, x₀⟫_ℝ - ⟪envZAlphaY, x₀⟫_ℝ))
      (denRest := fun _ ↦ C) (a := 1) (c := D)
      (b₀ := r.k2 * (r.km5 + r.k6) / (r.k5 * r.k6) + (⟪envZAlphaX, x₀⟫_ℝ - ⟪envZAlphaY, x₀⟫_ℝ))
      (d₀ := C) hD.ne' hx₃_lim (hx₄_lim.add tendsto_const_nhds) tendsto_const_nhds
    rw [show (1 : ℝ) / D = r.k1 * r.k2 * (r.km3 + r.k4) /
      ((r.k1 + r.km1 + r.k2) * r.k3 * r.k4) by dsimp [D]; field_simp] at hquot
    refine hquot.congr' ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ ?_)
    obtain ⟨_, hx₂_pos, _, _, _, hx₀_eq, _, _, hx₃_eq, _, _, hk2_rel, _, hT₁₂_eq⟩ := hrel lam hlam
    dsimp only at hT₁₂_eq; rw [hiX, hiY] at hT₁₂_eq; simp only [mul_one] at hT₁₂_eq
    have hden_pos : 0 < D * (envZModifiedSys r).doseResponseCurve i 3 x₀ lam + C := by positivity
    rw [div_eq_iff hden_pos.ne']
    have hkm34 : r.km3 + r.k4 ≠ 0 := by positivity
    have hv3_eq : (envZModifiedSys r).doseResponseCurve i 3 x₀ lam *
        (envZModifiedSys r).doseResponseCurve i 2 x₀ lam =
        envZModC2 r * (envZModifiedSys r).doseResponseCurve i 6 x₀ lam := by
      rw [hx₃_eq]; field_simp [hx₂_pos.ne']
    rw [envZModC2_def] at hv3_eq; field_simp [hk3.ne', hk4.ne'] at hv3_eq
    have hsum : (envZModifiedSys r).doseResponseCurve i 3 x₀ lam +
        ((envZModifiedSys r).doseResponseCurve i 4 x₀ lam +
          (⟪envZAlphaX, x₀⟫_ℝ - ⟪envZAlphaY, x₀⟫_ℝ)) =
        (envZModifiedSys r).doseResponseCurve i 0 x₀ lam +
          (envZModifiedSys r).doseResponseCurve i 1 x₀ lam +
          (envZModifiedSys r).doseResponseCurve i 2 x₀ lam := by linarith only [hT₁₂_eq]
    have h12 : (envZModifiedSys r).doseResponseCurve i 1 x₀ lam =
        (r.km2 * (envZModifiedSys r).doseResponseCurve i 2 x₀ lam +
          r.k6 * (envZModifiedSys r).doseResponseCurve i 6 x₀ lam) / r.k2 := by
      rw [eq_div_iff hk2.ne']; linear_combination hk2_rel
    rw [one_mul, hsum, hx₀_eq, h12]; dsimp [C, D]; field_simp [hk1.ne', hk2.ne', hkm34]
    linear_combination -(r.k1 + r.km1 + r.k2) * hv3_eq
  refine ⟨(RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, hx₀_lim⟩,
    (RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, hx₁_lim⟩,
    admitsAACRAt_of_tendsto hdose (by positivity) hx₂_lim,
    (RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, hx₃_lim⟩,
    admitsAACRAt_of_tendsto hdose (by positivity) hx₄_lim,
    (RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, hx₅_lim⟩,
    (RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, hw_lim⟩⟩

/-- Complete 49-entry steady-state response classification for the modified reversible EnvZ--OmpR
system across all `(i, j) : Fin 7 × Fin 7`. -/
theorem envZModified_table2_classification
    {r : EnvZRates} (hr : r.IsPositive)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : ∀ k, 0 < x₀ k) :
    let sys := envZModifiedSys r
    let T₁ := ⟪envZAlphaX, x₀⟫_ℝ; let T₂ := ⟪envZAlphaY, x₀⟫_ℝ; let b₄ := envZModB4 r
    let wStar := -(envZModA2 r * T₁) / envZModB2 r
    (∀ i ∈ ({0, 1, 2} : Finset (Fin 7)),
      sys.DivergesAt i 0 x₀ ∧ sys.DivergesAt i 1 x₀ ∧ sys.DivergesAt i 2 x₀ ∧
      sys.ExtinctAt i 3 x₀ ∧ sys.ExtinctAt i 4 x₀ ∧ (sys.AdmitsAACRAt i 5 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i 5 x₀) Filter.atTop (nhds (b₄ * (T₂ / (1 + b₄))))) ∧
      (sys.AdmitsAACRAt i 6 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i 6 x₀) Filter.atTop (nhds (T₂ / (1 + b₄))))) ∧
    (∀ i ∈ ({3, 4} : Finset (Fin 7)),
      (sys.AdmitsAACRAt i 0 x₀ ∧ Filter.Tendsto (sys.doseResponseCurve i 0 x₀) Filter.atTop
        (nhds ((r.km1 * (r.k6 / r.k2 * wStar) + r.k6 * wStar) / r.k1))) ∧
      (sys.AdmitsAACRAt i 1 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i 1 x₀) Filter.atTop (nhds (r.k6 / r.k2 * wStar))) ∧
      sys.ExtinctAt i 2 x₀ ∧ sys.DivergesAt i 3 x₀ ∧ (sys.AdmitsAACRAt i 4 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i 4 x₀) Filter.atTop
          (nhds (r.k2 * (r.km5 + r.k6) / (r.k5 * r.k6)))) ∧
      (sys.AdmitsAACRAt i 5 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i 5 x₀) Filter.atTop (nhds (b₄ * wStar))) ∧
      (sys.AdmitsAACRAt i 6 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i 6 x₀) Filter.atTop (nhds wStar))) ∧
    (∀ i ∈ ({5, 6} : Finset (Fin 7)),
      sys.DivergesAt i 0 x₀ ∧ sys.DivergesAt i 1 x₀ ∧ (sys.AdmitsAACRAt i 2 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i 2 x₀) Filter.atTop
          (nhds (r.k1 * r.k2 * (r.km3 + r.k4) / ((r.k1 + r.km1 + r.k2) * r.k3 * r.k4)))) ∧
      sys.DivergesAt i 3 x₀ ∧ (sys.AdmitsAACRAt i 4 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i 4 x₀) Filter.atTop
          (nhds (r.k2 * (r.km5 + r.k6) / (r.k5 * r.k6)))) ∧
      sys.DivergesAt i 5 x₀ ∧ sys.DivergesAt i 6 x₀) :=
  ⟨fun _ hi ↦ envZModified_table2_row_X hr hx₀ hi,
   fun _ hi ↦ envZModified_table2_row_Y hr hx₀ hi,
   fun _ hi ↦ envZModified_table2_row_XY hr hx₀ hi⟩

/-! ### 5. Concrete intended-domain witness -/

/-- Non-degenerate intended-domain witness instantiating `EnvZRates.unit` and positive baseline
`x₀ = ![1, 1, 1, 1, 1, 1, 1]`, verifying positive equilibrium existence, `[Y_P] < envZc r`,
loss of exact ACR for `Y_P`, global dose-response existence, and representative steady-state
response limits across all three input classes. -/
theorem envZModified_intended_domain_witness :
    let r := EnvZRates.unit
    let sys := envZModifiedSys r
    let x₀ : EuclideanSpace ℝ (Fin 7) := (WithLp.equiv 2 (Fin 7 → ℝ)).symm ![1, 1, 1, 1, 1, 1, 1]
    let xEq : EuclideanSpace ℝ (Fin 7) := (WithLp.equiv 2 (Fin 7 → ℝ)).symm ![3, 2, 1, 2, 1, 1, 1]
    r.IsPositive ∧ (∀ k : Fin 7, 0 < x₀ k) ∧
      sys.IsPositiveEquilibrium xEq ∧ xEq 4 < envZc r ∧ ¬ sys.AdmitsACR 4 ∧
      (∃! x : EuclideanSpace ℝ (Fin 7),
        sys.IsPositiveEquilibrium x ∧ x ∈ sys.stoichiometricCompatibilityClass x₀) ∧
      (∀ i : Fin 7, sys.HasWellDefinedDoseResponse i) ∧
      (sys.AdmitsAACRAt 0 6 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve 0 6 x₀) Filter.atTop (nhds 2)) ∧
      sys.DivergesAt 0 2 x₀ ∧ sys.ExtinctAt 0 4 x₀ ∧
      (sys.AdmitsAACRAt 3 6 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve 3 6 x₀) Filter.atTop (nhds 1)) ∧
      (sys.AdmitsAACRAt 3 4 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve 3 4 x₀) Filter.atTop (nhds 2)) ∧
      (sys.AdmitsAACRAt 5 2 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve 5 2 x₀) Filter.atTop (nhds (2 / 3))) ∧
      sys.DivergesAt 5 6 x₀ := by
  intro r sys x₀ xEq
  have hunit : r = ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩ := rfl
  have hr : r.IsPositive := EnvZRates.unit_isPositive
  have hx₀ : ∀ k : Fin 7, 0 < x₀ k := fun k ↦ by fin_cases k <;> norm_num [x₀]
  have hxEq : sys.IsPositiveEquilibrium xEq := by
    refine (envZModified_positiveEquilibrium_iff hr xEq).mpr ?_; simp [xEq, hunit]; norm_num
  have hT₁ : ⟪envZAlphaX, x₀⟫_ℝ = 5 := by rw [inner_envZAlphaX]; norm_num [x₀]
  have hT₂ : ⟪envZAlphaY, x₀⟫_ℝ = 4 := by rw [inner_envZAlphaY]; norm_num [x₀]
  have hc : envZc r = 2 := by simp [hunit, envZc_def]; norm_num
  have hA2 : envZModA2 r = 1 / 3 := by simp [hunit, envZModA2_def, envZModDelta1_def]; norm_num
  have hB2 : envZModB2 r = -(5 / 3) := by simp [hunit, envZModB2_def, envZModDelta1_def]; norm_num
  have hB4 : envZModB4 r = 1 := by simp [hunit, envZModB4_def]
  obtain ⟨hrowX, hrowY, hrowXY⟩ := envZModified_table2_classification hr hx₀
  have r0 := hrowX 0 (by simp); have r3 := hrowY 3 (by simp); have r5 := hrowXY 5 (by simp)
  have hlim06 : ⟪envZAlphaY, x₀⟫_ℝ / (1 + envZModB4 r) = 2 := by rw [hT₂, hB4]; norm_num
  have hlim36 : -(envZModA2 r * ⟪envZAlphaX, x₀⟫_ℝ) / envZModB2 r = 1 := by
    rw [hA2, hT₁, hB2]; norm_num
  have hlim34 : r.k2 * (r.km5 + r.k6) / (r.k5 * r.k6) = 2 := by simp [hunit]; norm_num
  have hlim52 : r.k1 * r.k2 * (r.km3 + r.k4) / ((r.k1 + r.km1 + r.k2) * r.k3 * r.k4) = 2 / 3 := by
    simp [hunit]; norm_num
  exact ⟨hr, hx₀, hxEq, by rw [hc]; norm_num [xEq], envZModified_Yp_not_admitsACR hr,
    envZModified_unique_posEquilibrium_of_pos hr (by linarith) (by linarith),
    fun i ↦ envZModified_hasWellDefinedDoseResponse hr i,
    hlim06 ▸ r0.2.2.2.2.2.2, r0.2.2.1, r0.2.2.2.2.1,
    hlim36 ▸ r3.2.2.2.2.2.2, hlim34 ▸ r3.2.2.2.2.1,
    hlim52 ▸ r5.2.2.1, r5.2.2.2.2.2.2⟩

end Papers.arxiv_2505_21900
