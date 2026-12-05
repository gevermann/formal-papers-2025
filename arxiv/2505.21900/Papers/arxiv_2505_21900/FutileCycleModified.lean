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

public import Papers.arxiv_2505_21900.FutileCycleDefs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Fully Reversible Modified Futile Cycle: Equilibrium, Non-ACR, and Table Classification

This module formalizes the steady-state, global dose-response well-definedness, absence of exact
ACR, and complete 36-entry asymptotic concentration robustness (aACR) response classification
(`tab:FutCyc-modified-3`) for the eight-reaction fully reversible phosphorylation--dephosphorylation
futile cycle (`futileCycleModifiedSys`) from Hong, Rojas La Luz, and Craciun, *Asymptotic
Robustness in Biochemical Systems* (`arXiv:2505.21900`), in Lean with standard Lean axioms.

## Main declarations

- `futileModAlpha1`, `futileModBeta1`, `futileModAlpha2`, `futileModBeta2`, `futileModGamma1`,
  `futileModDelta1`, `futileModGamma2`, `futileModDelta2`, `futileModR1`, `futileModR2`:
  effective steady-state binding ratios, net cycle flux coefficients, and flux-reversal ratios.
- `futileCycleModified_positiveEquilibrium_iff`, `futileCycleModified_ratio_bounds`: steady-state
  flux-balance characterization and sandwich bounds `min r₁ r₂ * P ≤ S ≤ max r₁ r₂ * P`.
- `futileCycleModified_unique_posEquilibrium_of_pos`,
  `futileCycleModified_hasWellDefinedDoseResponse`: quadratic flux-balance root parameterization,
  strictly monotone total-substrate equation, and global existence and uniqueness of positive
  equilibria across all positive conservation totals.
- `futileCycleModified_exists_admitsAACRAt_T1_uncond`,
  `futileCycleModified_exists_admitsAACRAt_T2_uncond`,
  `futileCycleModified_exists_admitsAACRAt_T3_uncond`: unconditional Theorem 5.3 consequences.
- `futileCycleModified_not_admitsACR`: absence of exact ACR for every species `j : Fin 6`.
- `futileCycleModified_table_classification`, `futileCycleModified_intended_domain_witness`:
  complete 36-entry response table matching `tab:FutCyc-modified-3` and concrete witness.

## Source correspondence

- `supp_arXiv_251031.tex`: Section 1.1 (lines 32--46), Table
  `tab:FutCyc-modified-3` (lines 482--502).
- `main_arXiv_251031.tex`: Section 6 (lines 752--762).

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace Papers.arxiv_2505_21900

attribute [local simp] ChemicalReactionNetwork.mem_complexes_source
/-! ### 1. Effective constants and steady-state characterization -/

/-- Effective kinase binding ratio `α₁ = k₁ / (k_{-1} + k₂)` for `S + E → SE`. -/
@[expose] def futileModAlpha1 (r : FutileCycleRates) : ℝ := r.k1 / (r.km1 + r.k2)
theorem futileModAlpha1_def (r : FutileCycleRates) :
    futileModAlpha1 r = r.k1 / (r.km1 + r.k2) := rfl

/-- Effective reverse kinase binding ratio `β₁ = k_{-2} / (k_{-1} + k₂)` for `P + E → SE`. -/
@[expose] def futileModBeta1 (r : FutileCycleRates) : ℝ := r.km2 / (r.km1 + r.k2)
theorem futileModBeta1_def (r : FutileCycleRates) : futileModBeta1 r = r.km2 / (r.km1 + r.k2) := rfl

/-- Effective phosphatase binding ratio `α₂ = k₃ / (k_{-3} + k₄)` for `P + F → PF`. -/
@[expose] def futileModAlpha2 (r : FutileCycleRates) : ℝ := r.k3 / (r.km3 + r.k4)
theorem futileModAlpha2_def (r : FutileCycleRates) :
    futileModAlpha2 r = r.k3 / (r.km3 + r.k4) := rfl

/-- Effective reverse phosphatase binding ratio `β₂ = k_{-4} / (k_{-3} + k₄)` for `S + F → PF`. -/
@[expose] def futileModBeta2 (r : FutileCycleRates) : ℝ := r.km4 / (r.km3 + r.k4)
theorem futileModBeta2_def (r : FutileCycleRates) : futileModBeta2 r = r.km4 / (r.km3 + r.k4) := rfl

/-- Forward kinase catalytic flux coefficient `γ₁ = k₁ k₂ / (k_{-1} + k₂)`. -/
@[expose] def futileModGamma1 (r : FutileCycleRates) : ℝ := r.k1 * r.k2 / (r.km1 + r.k2)
theorem futileModGamma1_def (r : FutileCycleRates) :
    futileModGamma1 r = r.k1 * r.k2 / (r.km1 + r.k2) := rfl

/-- Reverse kinase catalytic flux coefficient `δ₁ = k_{-1} k_{-2} / (k_{-1} + k₂)`. -/
@[expose] def futileModDelta1 (r : FutileCycleRates) : ℝ := r.km1 * r.km2 / (r.km1 + r.k2)
theorem futileModDelta1_def (r : FutileCycleRates) :
    futileModDelta1 r = r.km1 * r.km2 / (r.km1 + r.k2) := rfl

/-- Forward phosphatase catalytic flux coefficient `γ₂ = k₃ k₄ / (k_{-3} + k₄)`. -/
@[expose] def futileModGamma2 (r : FutileCycleRates) : ℝ := r.k3 * r.k4 / (r.km3 + r.k4)
theorem futileModGamma2_def (r : FutileCycleRates) :
    futileModGamma2 r = r.k3 * r.k4 / (r.km3 + r.k4) := rfl

/-- Reverse phosphatase catalytic flux coefficient `δ₂ = k_{-3} k_{-4} / (k_{-3} + k₄)`. -/
@[expose] def futileModDelta2 (r : FutileCycleRates) : ℝ := r.km3 * r.km4 / (r.km3 + r.k4)
theorem futileModDelta2_def (r : FutileCycleRates) :
    futileModDelta2 r = r.km3 * r.km4 / (r.km3 + r.k4) := rfl

/-- Kinase flux-reversal ratio `r₁ = (k_{-1} k_{-2}) / (k₁ k₂) = δ₁ / γ₁`. -/
@[expose] def futileModR1 (r : FutileCycleRates) : ℝ := (r.km1 * r.km2) / (r.k1 * r.k2)
theorem futileModR1_def (r : FutileCycleRates) :
    futileModR1 r = (r.km1 * r.km2) / (r.k1 * r.k2) := rfl

/-- Phosphatase flux-reversal ratio `r₂ = (k₃ k₄) / (k_{-3} k_{-4}) = γ₂ / δ₂`. -/
@[expose] def futileModR2 (r : FutileCycleRates) : ℝ := (r.k3 * r.k4) / (r.km3 * r.km4)
theorem futileModR2_def (r : FutileCycleRates) :
    futileModR2 r = (r.k3 * r.k4) / (r.km3 * r.km4) := rfl

private lemma futileModConstants_pos {r : FutileCycleRates} (hr : r.IsPositive) :
    0 < futileModAlpha1 r ∧ 0 < futileModBeta1 r ∧
    0 < futileModAlpha2 r ∧ 0 < futileModBeta2 r ∧
    0 < futileModGamma1 r ∧ 0 < futileModDelta1 r ∧
    0 < futileModGamma2 r ∧ 0 < futileModDelta2 r ∧
    0 < futileModR1 r ∧ 0 < futileModR2 r := by
  obtain ⟨hk1, hkm1, hk2, hkm2, hk3, hkm3, hk4, hkm4⟩ := hr
  simp only [futileModAlpha1_def, futileModBeta1_def, futileModAlpha2_def, futileModBeta2_def,
    futileModGamma1_def, futileModDelta1_def, futileModGamma2_def, futileModDelta2_def,
    futileModR1_def, futileModR2_def]
  exact ⟨by positivity, by positivity, by positivity, by positivity, by positivity,
    by positivity, by positivity, by positivity, by positivity, by positivity⟩

private lemma futileMod_delta1_eq {r : FutileCycleRates} (hr : r.IsPositive) :
    futileModDelta1 r = futileModGamma1 r * futileModR1 r := by
  obtain ⟨hk1, _, hk2, _, _, _, _, _⟩ := hr
  rw [futileModDelta1_def, futileModGamma1_def, futileModR1_def]; field_simp [hk1.ne', hk2.ne']

private lemma futileMod_gamma2_eq {r : FutileCycleRates} (hr : r.IsPositive) :
    futileModGamma2 r = futileModDelta2 r * futileModR2 r := by
  obtain ⟨_, _, _, _, _, hkm3, _, hkm4⟩ := hr
  rw [futileModGamma2_def, futileModDelta2_def, futileModR2_def]; field_simp [hkm3.ne', hkm4.ne']

/-- Characterization of positive equilibria of `futileCycleModifiedSys r` via quasi-steady-state
complex formulas and net cycle flux balance. -/
theorem futileCycleModified_positiveEquilibrium_iff
    {r : FutileCycleRates} (hr : r.IsPositive) (x : EuclideanSpace ℝ (Fin 6)) :
    (futileCycleModifiedSys r).IsPositiveEquilibrium x ↔
      0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3 ∧
        x 4 = (futileModAlpha1 r * x 0 + futileModBeta1 r * x 1) * x 2 ∧
        x 5 = (futileModAlpha2 r * x 1 + futileModBeta2 r * x 0) * x 3 ∧
        (futileModGamma1 r * x 0 - futileModDelta1 r * x 1) * x 2 =
          (futileModGamma2 r * x 1 - futileModDelta2 r * x 0) * x 3 := by
  obtain ⟨hk1, hkm1, hk2, hkm2, hk3, hkm3, hk4, hkm4⟩ := hr
  have h12_pos : 0 < r.km1 + r.k2 := by positivity
  have h34_pos : 0 < r.km3 + r.k4 := by positivity
  rw [futileCycleModifiedSys_def,
    ChemicalReactionNetwork.isPositiveEquilibrium_toRationalReactionSystem_iff]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := futileCycleModifiedCRN_massActionRHS_coords r x
  dsimp only at h0 h1 h2 h3 h4 h5
  simp only [futileModAlpha1_def, futileModBeta1_def, futileModAlpha2_def, futileModBeta2_def,
    futileModGamma1_def, futileModDelta1_def, futileModGamma2_def, futileModDelta2_def]
  constructor
  · rintro ⟨hx_pos, hx_rhs⟩
    have hc : ∀ j : Fin 6,
        futileCycleModifiedCRN.massActionRHS (futileCycleModifiedRates r) x j = 0 :=
      fun j ↦ congr_arg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v j) hx_rhs
    rw [hc 0] at h0; rw [hc 4] at h4; rw [hc 5] at h5
    have hx4 : x 4 = (r.k1 / (r.km1 + r.k2) * x 0 + r.km2 / (r.km1 + r.k2) * x 1) * x 2 := by
      field_simp [h12_pos.ne']; linarith
    have hx5 : x 5 = (r.k3 / (r.km3 + r.k4) * x 1 + r.km4 / (r.km3 + r.k4) * x 0) * x 3 := by
      field_simp [h34_pos.ne']; linarith
    refine ⟨hx_pos 0, hx_pos 1, hx_pos 2, hx_pos 3, hx4, hx5, ?_⟩
    rw [hx4, hx5] at h0; field_simp [h12_pos.ne', h34_pos.ne'] at h0 ⊢; linarith
  · rintro ⟨hx0, hx1, hx2, hx3, hx4, hx5, hflux⟩
    refine ⟨fun k ↦ ?_, ?_⟩
    · fin_cases k <;> dsimp <;> first
        | exact hx0 | exact hx1 | exact hx2 | exact hx3
        | (rw [hx4]; positivity) | (rw [hx5]; positivity)
    · ext j; fin_cases j <;> dsimp
      · rw [h0, hx4, hx5]; field_simp [h12_pos.ne', h34_pos.ne'] at hflux ⊢; linarith
      · rw [h1, hx4, hx5]; field_simp [h12_pos.ne', h34_pos.ne'] at hflux ⊢; linarith
      · rw [h2, hx4]; field_simp [h12_pos.ne']; ring
      · rw [h3, hx5]; field_simp [h34_pos.ne']; ring
      · rw [h4, hx4]; field_simp [h12_pos.ne']; ring
      · rw [h5, hx5]; field_simp [h34_pos.ne']; ring

private lemma futileMod_flux_sandwich {r : FutileCycleRates} (hr : r.IsPositive)
    {S P E F : ℝ} (hP : 0 < P) (hE : 0 < E) (hF : 0 < F)
    (hflux : (futileModGamma1 r * S - futileModDelta1 r * P) * E =
      (futileModGamma2 r * P - futileModDelta2 r * S) * F) :
    min (futileModR1 r) (futileModR2 r) * P ≤ S ∧
      S ≤ max (futileModR1 r) (futileModR2 r) * P := by
  obtain ⟨_, _, _, _, hg1, _, _, hd2, _, _⟩ := futileModConstants_pos hr
  have hrel : futileModGamma1 r * E * (S - futileModR1 r * P) =
      futileModDelta2 r * F * (futileModR2 r * P - S) := by
    linear_combination hflux + E * P * futileMod_delta1_eq hr + F * P * futileMod_gamma2_eq hr
  refine ⟨?_, ?_⟩ <;> by_contra hlt <;> push Not at hlt
  · have h1 : S - futileModR1 r * P < 0 :=
      sub_neg.mpr (hlt.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hP.le))
    have h2 : 0 < futileModR2 r * P - S :=
      sub_pos.mpr (hlt.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hP.le))
    linarith [mul_neg_of_pos_of_neg (mul_pos hg1 hE) h1, mul_pos (mul_pos hd2 hF) h2]
  · have h1 : 0 < S - futileModR1 r * P :=
      sub_pos.mpr (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hP.le) hlt)
    have h2 : futileModR2 r * P - S < 0 :=
      sub_neg.mpr (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) hP.le) hlt)
    linarith [mul_pos (mul_pos hg1 hE) h1, mul_neg_of_pos_of_neg (mul_pos hd2 hF) h2]

/-- At every positive equilibrium of `futileCycleModifiedSys r`, `[S] / [P]` lies between
`min r₁ r₂` and `max r₁ r₂`. -/
theorem futileCycleModified_ratio_bounds
    {r : FutileCycleRates} (hr : r.IsPositive) {x : EuclideanSpace ℝ (Fin 6)}
    (hx : (futileCycleModifiedSys r).IsPositiveEquilibrium x) :
    min (futileModR1 r) (futileModR2 r) * x 1 ≤ x 0 ∧
      x 0 ≤ max (futileModR1 r) (futileModR2 r) * x 1 := by
  obtain ⟨_, hx1, hx2, hx3, _, _, hflux⟩ :=
    (futileCycleModified_positiveEquilibrium_iff hr x).mp hx
  exact futileMod_flux_sandwich hr hx1 hx2 hx3 hflux

/-! ### 2. Quadratic flux-balance parameterization and unique positive equilibrium -/

private def futileFluxA (r : FutileCycleRates) (T₂ T₃ : ℝ) : ℝ :=
  T₂ * futileModGamma1 r * futileModBeta2 r + T₃ * futileModDelta2 r * futileModAlpha1 r

private def futileFluxB (r : FutileCycleRates) (T₂ T₃ P : ℝ) : ℝ :=
  T₂ * (futileModGamma1 r * (1 + futileModAlpha2 r * P) -
      futileModDelta1 r * futileModBeta2 r * P) +
    T₃ * (futileModDelta2 r * (1 + futileModBeta1 r * P) -
      futileModGamma2 r * futileModAlpha1 r * P)

private def futileFluxC (r : FutileCycleRates) (T₂ T₃ P : ℝ) : ℝ :=
  T₂ * futileModDelta1 r * P * (1 + futileModAlpha2 r * P) +
    T₃ * futileModGamma2 r * P * (1 + futileModBeta1 r * P)

private def futileFluxS (r : FutileCycleRates) (T₂ T₃ P : ℝ) : ℝ :=
  futilePosQuadRoot (futileFluxA r T₂ T₃) (futileFluxB r T₂ T₃ P) (futileFluxC r T₂ T₃ P)

private lemma futileFluxA_pos {r : FutileCycleRates} (hr : r.IsPositive)
    {T₂ T₃ : ℝ} (hT₂ : 0 < T₂) (hT₃ : 0 < T₃) : 0 < futileFluxA r T₂ T₃ := by
  obtain ⟨ha1, _, _, hb2, hg1, _, _, hd2, _⟩ := futileModConstants_pos hr
  dsimp [futileFluxA]; positivity

private lemma futileFluxC_pos {r : FutileCycleRates} (hr : r.IsPositive)
    {T₂ T₃ P : ℝ} (hT₂ : 0 < T₂) (hT₃ : 0 < T₃) (hP : 0 < P) : 0 < futileFluxC r T₂ T₃ P := by
  obtain ⟨_, hb1, ha2, _, _, hd1, hg2, _⟩ := futileModConstants_pos hr
  dsimp [futileFluxC]; positivity

private lemma futileFlux_quad_eq (r : FutileCycleRates) (T₂ T₃ S P : ℝ) :
    T₂ * (futileModGamma1 r * S - futileModDelta1 r * P) *
        (1 + futileModAlpha2 r * P + futileModBeta2 r * S) -
      T₃ * (futileModGamma2 r * P - futileModDelta2 r * S) *
        (1 + futileModAlpha1 r * S + futileModBeta1 r * P) =
      futileFluxA r T₂ T₃ * S ^ 2 + futileFluxB r T₂ T₃ P * S - futileFluxC r T₂ T₃ P := by
  dsimp [futileFluxA, futileFluxB, futileFluxC]; ring

private lemma futileFluxS_pos {r : FutileCycleRates} (hr : r.IsPositive)
    {T₂ T₃ P : ℝ} (hT₂ : 0 < T₂) (hT₃ : 0 < T₃) (hP : 0 < P) : 0 < futileFluxS r T₂ T₃ P :=
  futilePosQuadRoot_pos (futileFluxA_pos hr hT₂ hT₃) (futileFluxC_pos hr hT₂ hT₃ hP) _

private lemma futileFluxS_iff {r : FutileCycleRates} (hr : r.IsPositive)
    {T₂ T₃ S P : ℝ} (hT₂ : 0 < T₂) (hT₃ : 0 < T₃) (hS : 0 < S) (hP : 0 < P) :
    T₂ * (futileModGamma1 r * S - futileModDelta1 r * P) /
        (1 + futileModAlpha1 r * S + futileModBeta1 r * P) =
      T₃ * (futileModGamma2 r * P - futileModDelta2 r * S) /
        (1 + futileModAlpha2 r * P + futileModBeta2 r * S) ↔ S = futileFluxS r T₂ T₃ P := by
  obtain ⟨ha1, hb1, ha2, hb2, _⟩ := futileModConstants_pos hr
  have hd1 : 0 < 1 + futileModAlpha1 r * S + futileModBeta1 r * P := by positivity
  have hd2 : 0 < 1 + futileModAlpha2 r * P + futileModBeta2 r * S := by positivity
  rw [div_eq_div_iff hd1.ne' hd2.ne', ← sub_eq_zero, futileFlux_quad_eq]
  refine ⟨fun h ↦ futilePosQuadRoot_unique (futileFluxA_pos hr hT₂ hT₃)
    (futileFluxC_pos hr hT₂ hT₃ hP) _ S hS h, fun h ↦ ?_⟩
  rw [h]; exact futilePosQuadRoot_eq_zero (futileFluxA_pos hr hT₂ hT₃)
    (futileFluxC_pos hr hT₂ hT₃ hP) _

private lemma futileFluxS_balance {r : FutileCycleRates} (hr : r.IsPositive)
    {T₂ T₃ P : ℝ} (hT₂ : 0 < T₂) (hT₃ : 0 < T₃) (hP : 0 < P) :
    T₂ * (futileModGamma1 r * futileFluxS r T₂ T₃ P - futileModDelta1 r * P) /
        (1 + futileModAlpha1 r * futileFluxS r T₂ T₃ P + futileModBeta1 r * P) =
      T₃ * (futileModGamma2 r * P - futileModDelta2 r * futileFluxS r T₂ T₃ P) /
        (1 + futileModAlpha2 r * P + futileModBeta2 r * futileFluxS r T₂ T₃ P) :=
  (futileFluxS_iff hr hT₂ hT₃ (futileFluxS_pos hr hT₂ hT₃ hP) hP).mpr rfl

private lemma futileFluxS_bounds {r : FutileCycleRates} (hr : r.IsPositive)
    {T₂ T₃ P : ℝ} (hT₂ : 0 < T₂) (hT₃ : 0 < T₃) (hP : 0 < P) :
    min (futileModR1 r) (futileModR2 r) * P ≤ futileFluxS r T₂ T₃ P ∧
      futileFluxS r T₂ T₃ P ≤ max (futileModR1 r) (futileModR2 r) * P := by
  obtain ⟨ha1, hb1, ha2, hb2, _⟩ := futileModConstants_pos hr
  have hS := futileFluxS_pos hr hT₂ hT₃ hP
  have hflux : (futileModGamma1 r * futileFluxS r T₂ T₃ P - futileModDelta1 r * P) *
      (T₂ / (1 + futileModAlpha1 r * futileFluxS r T₂ T₃ P + futileModBeta1 r * P)) =
      (futileModGamma2 r * P - futileModDelta2 r * futileFluxS r T₂ T₃ P) *
      (T₃ / (1 + futileModAlpha2 r * P + futileModBeta2 r * futileFluxS r T₂ T₃ P)) := by
    linear_combination futileFluxS_balance hr hT₂ hT₃ hP
  exact futileMod_flux_sandwich hr hP (by positivity) (by positivity) hflux

private lemma futileFluxS_continuousOn {r : FutileCycleRates} (hr : r.IsPositive)
    {T₂ T₃ : ℝ} (hT₂ : 0 < T₂) (hT₃ : 0 < T₃) :
    ContinuousOn (futileFluxS r T₂ T₃) (Set.Ioi 0) := by
  refine ContinuousOn.congr (f := fun P ↦
      (-futileFluxB r T₂ T₃ P + Real.sqrt (futileFluxB r T₂ T₃ P ^ 2 +
        4 * futileFluxA r T₂ T₃ * futileFluxC r T₂ T₃ P)) / (2 * futileFluxA r T₂ T₃)) ?_ ?_
  · have hB : Continuous (fun P ↦ futileFluxB r T₂ T₃ P) := by dsimp [futileFluxB]; fun_prop
    have hC : Continuous (fun P ↦ futileFluxC r T₂ T₃ P) := by dsimp [futileFluxC]; fun_prop
    exact (((hB.neg).add ((hB.pow 2).add (hC.const_mul _)).sqrt).div_const _).continuousOn
  · intro P hP; dsimp [futileFluxS]
    exact futilePosQuadRoot_eq_sub (futileFluxA_pos hr hT₂ hT₃) (futileFluxC_pos hr hT₂ hT₃ hP) _

private lemma futileMod_rat_mono_lt (T a b c d p x₁ x₂ : ℝ) (hT : 0 < T)
    (h1 : 0 < 1 + c * x₁ + d * p) (h2 : 0 < 1 + c * x₂ + d * p)
    (hpos : 0 < a + (a * d + b * c) * p) (hlt : x₁ < x₂) :
    T * (a * x₁ - b * p) / (1 + c * x₁ + d * p) <
      T * (a * x₂ - b * p) / (1 + c * x₂ + d * p) := by
  rw [div_lt_div_iff₀ h1 h2]; linarith [mul_pos (mul_pos (sub_pos.mpr hlt) hT) hpos]

private lemma futileMod_rat_anti_lt (T a b c d p x₁ x₂ : ℝ) (hT : 0 < T)
    (h1 : 0 < 1 + d * p + c * x₁) (h2 : 0 < 1 + d * p + c * x₂)
    (hpos : 0 < b + (b * d + a * c) * p) (hlt : x₁ < x₂) :
    T * (a * p - b * x₂) / (1 + d * p + c * x₂) <
      T * (a * p - b * x₁) / (1 + d * p + c * x₁) := by
  rw [div_lt_div_iff₀ h2 h1]; linarith [mul_pos (mul_pos (sub_pos.mpr hlt) hT) hpos]

private lemma futileFluxS_strictMonoOn {r : FutileCycleRates} (hr : r.IsPositive)
    {T₂ T₃ : ℝ} (hT₂ : 0 < T₂) (hT₃ : 0 < T₃) :
    StrictMonoOn (futileFluxS r T₂ T₃) (Set.Ioi 0) := by
  obtain ⟨ha1, hb1, ha2, hb2, hg1, hd1, hg2, hd2, _⟩ := futileModConstants_pos hr
  let F : ℝ → ℝ → ℝ := fun S P ↦
    T₂ * (futileModGamma1 r * S - futileModDelta1 r * P) /
      (1 + futileModAlpha1 r * S + futileModBeta1 r * P) -
    T₃ * (futileModGamma2 r * P - futileModDelta2 r * S) /
      (1 + futileModAlpha2 r * P + futileModBeta2 r * S)
  have hF_S : ∀ {P S₁ S₂ : ℝ}, 0 < P → 0 < S₁ → 0 < S₂ → S₁ ≤ S₂ → F S₁ P ≤ F S₂ P := by
    intro P S₁ S₂ hP hS₁ hS₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have hm1 := futileMod_rat_mono_lt T₂ (futileModGamma1 r) (futileModDelta1 r)
        (futileModAlpha1 r) (futileModBeta1 r) P S₁ S₂ hT₂
        (by positivity) (by positivity) (by positivity) hlt
      have hm2 := futileMod_rat_anti_lt T₃ (futileModGamma2 r) (futileModDelta2 r)
        (futileModBeta2 r) (futileModAlpha2 r) P S₁ S₂ hT₃
        (by positivity) (by positivity) (by positivity) hlt
      dsimp [F]; linarith
  have hF_P : ∀ {S P₁ P₂ : ℝ}, 0 < S → 0 < P₁ → 0 < P₂ → P₁ < P₂ → F S P₂ < F S P₁ := by
    intro S P₁ P₂ hS hP₁ hP₂ hlt
    have hm1 := futileMod_rat_anti_lt T₂ (futileModGamma1 r) (futileModDelta1 r)
      (futileModBeta1 r) (futileModAlpha1 r) S P₁ P₂ hT₂
      (by positivity) (by positivity) (by positivity) hlt
    have hm2 := futileMod_rat_mono_lt T₃ (futileModGamma2 r) (futileModDelta2 r)
      (futileModAlpha2 r) (futileModBeta2 r) S P₁ P₂ hT₃
      (by positivity) (by positivity) (by positivity) hlt
    dsimp [F]; linarith
  intro P₁ hP₁ P₂ hP₂ hlt; by_contra hle; push Not at hle
  have hS₁ := futileFluxS_pos hr hT₂ hT₃ hP₁; have hS₂ := futileFluxS_pos hr hT₂ hT₃ hP₂
  have h0₁ : F (futileFluxS r T₂ T₃ P₁) P₁ = 0 :=
    sub_eq_zero.mpr (futileFluxS_balance hr hT₂ hT₃ hP₁)
  have h0₂ : F (futileFluxS r T₂ T₃ P₂) P₂ = 0 :=
    sub_eq_zero.mpr (futileFluxS_balance hr hT₂ hT₃ hP₂)
  linarith [hF_S hP₂ hS₂ hS₁ hle, hF_P hS₁ hP₁ hP₂ hlt]

private noncomputable def futileTotalSubstrate (r : FutileCycleRates) (T₂ T₃ P : ℝ) : ℝ :=
  let S := futileFluxS r T₂ T₃ P
  S + P + T₂ * (futileModAlpha1 r * S + futileModBeta1 r * P) /
      (1 + futileModAlpha1 r * S + futileModBeta1 r * P) +
    T₃ * (futileModAlpha2 r * P + futileModBeta2 r * S) /
      (1 + futileModAlpha2 r * P + futileModBeta2 r * S)

private lemma futileTotalSubstrate_continuousOn {r : FutileCycleRates} (hr : r.IsPositive)
    {T₂ T₃ : ℝ} (hT₂ : 0 < T₂) (hT₃ : 0 < T₃) :
    ContinuousOn (futileTotalSubstrate r T₂ T₃) (Set.Ioi 0) := by
  obtain ⟨ha1, hb1, ha2, hb2, _⟩ := futileModConstants_pos hr
  have hS := futileFluxS_continuousOn hr hT₂ hT₃
  unfold futileTotalSubstrate
  refine ((hS.add continuousOn_id).add
    (ContinuousOn.div (ContinuousOn.mul continuousOn_const
      ((hS.const_mul _).add (continuousOn_id.const_mul _)))
      ((continuousOn_const.add (hS.const_mul _)).add (continuousOn_id.const_mul _))
      fun P (hP : 0 < P) ↦ by
        have := futileFluxS_pos hr hT₂ hT₃ hP; dsimp; positivity)).add
    (ContinuousOn.div (ContinuousOn.mul continuousOn_const
      ((continuousOn_id.const_mul _).add (hS.const_mul _)))
      ((continuousOn_const.add (continuousOn_id.const_mul _)).add (hS.const_mul _))
      fun P (hP : 0 < P) ↦ by
        have := futileFluxS_pos hr hT₂ hT₃ hP; dsimp; positivity)

private lemma futileTotalSubstrate_strictMonoOn {r : FutileCycleRates} (hr : r.IsPositive)
    {T₂ T₃ : ℝ} (hT₂ : 0 < T₂) (hT₃ : 0 < T₃) :
    StrictMonoOn (futileTotalSubstrate r T₂ T₃) (Set.Ioi 0) := by
  obtain ⟨ha1, hb1, ha2, hb2, _⟩ := futileModConstants_pos hr
  have hS_mono := futileFluxS_strictMonoOn hr hT₂ hT₃
  have frac_mono : ∀ (T u₁ u₂ : ℝ), 0 < T → 0 < u₁ → u₁ < u₂ →
      T * u₁ / (1 + u₁) < T * u₂ / (1 + u₂) := fun T u₁ u₂ hT hu₁ hlt ↦ by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith [mul_pos hT (sub_pos.mpr hlt)]
  intro P₁ (hP₁ : 0 < P₁) P₂ (hP₂ : 0 < P₂) hlt
  have hS1 := futileFluxS_pos hr hT₂ hT₃ hP₁; have hS_lt := hS_mono hP₁ hP₂ hlt
  have hm1 := frac_mono T₂ (futileModAlpha1 r * futileFluxS r T₂ T₃ P₁ + futileModBeta1 r * P₁)
    (futileModAlpha1 r * futileFluxS r T₂ T₃ P₂ + futileModBeta1 r * P₂) hT₂ (by positivity)
    (by nlinarith)
  have hm2 := frac_mono T₃ (futileModAlpha2 r * P₁ + futileModBeta2 r * futileFluxS r T₂ T₃ P₁)
    (futileModAlpha2 r * P₂ + futileModBeta2 r * futileFluxS r T₂ T₃ P₂) hT₃ (by positivity)
    (by nlinarith)
  simp only [← add_assoc] at hm1 hm2; unfold futileTotalSubstrate; linarith

private lemma futileCycleModified_existsUnique_P {r : FutileCycleRates} (hr : r.IsPositive)
    {T₁ T₂ T₃ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hT₃ : 0 < T₃) :
    ∃! P : ℝ, 0 < P ∧ futileTotalSubstrate r T₂ T₃ P = T₁ := by
  obtain ⟨ha1, hb1, ha2, hb2, _, _, _, _, hr1, hr2⟩ := futileModConstants_pos hr
  let M : ℝ := max (futileModR1 r) (futileModR2 r)
  have hM : 0 < M := lt_of_lt_of_le hr1 (le_max_left _ _)
  let K : ℝ := (M + 1) + T₂ * (futileModAlpha1 r * M + futileModBeta1 r) +
    T₃ * (futileModAlpha2 r + futileModBeta2 r * M)
  have hK : 0 < K := by positivity
  let P_L : ℝ := min (T₁ / 2) (T₁ / (2 * K)); let P_R : ℝ := T₁ + 1
  have hPL_pos : 0 < P_L := lt_min (by positivity) (by positivity)
  have hPL_lt_PR : P_L < P_R := by dsimp [P_R]; linarith [min_le_left (T₁ / 2) (T₁ / (2 * K))]
  have hPhi_L : futileTotalSubstrate r T₂ T₃ P_L < T₁ := by
    have hS_pos := futileFluxS_pos hr hT₂ hT₃ hPL_pos
    have hS_le := (futileFluxS_bounds hr hT₂ hT₃ hPL_pos).2
    have ht1 : T₂ * (futileModAlpha1 r * futileFluxS r T₂ T₃ P_L + futileModBeta1 r * P_L) /
          (1 + futileModAlpha1 r * futileFluxS r T₂ T₃ P_L + futileModBeta1 r * P_L) ≤
        T₂ * (futileModAlpha1 r * M + futileModBeta1 r) * P_L := by
      have hd1 : 1 ≤ 1 + futileModAlpha1 r * futileFluxS r T₂ T₃ P_L + futileModBeta1 r * P_L := by
        linarith [show 0 < futileModAlpha1 r * futileFluxS r T₂ T₃ P_L + futileModBeta1 r * P_L by
          positivity]
      exact (div_le_self (by positivity) hd1).trans
        (by nlinarith [mul_le_mul_of_nonneg_left hS_le ha1.le])
    have ht2 : T₃ * (futileModAlpha2 r * P_L + futileModBeta2 r * futileFluxS r T₂ T₃ P_L) /
          (1 + futileModAlpha2 r * P_L + futileModBeta2 r * futileFluxS r T₂ T₃ P_L) ≤
        T₃ * (futileModAlpha2 r + futileModBeta2 r * M) * P_L := by
      have hd2 : 1 ≤ 1 + futileModAlpha2 r * P_L + futileModBeta2 r * futileFluxS r T₂ T₃ P_L := by
        linarith [show 0 < futileModAlpha2 r * P_L + futileModBeta2 r * futileFluxS r T₂ T₃ P_L by
          positivity]
      exact (div_le_self (by positivity) hd2).trans
        (by nlinarith [mul_le_mul_of_nonneg_left hS_le hb2.le])
    have hKP : K * P_L ≤ T₁ / 2 := by
      have heq : K * (T₁ / (2 * K)) = T₁ / 2 := by field_simp [hK.ne']
      nlinarith [min_le_right (T₁ / 2) (T₁ / (2 * K))]
    unfold futileTotalSubstrate; dsimp [K] at hKP; linarith
  have hPhi_R : T₁ < futileTotalSubstrate r T₂ T₃ P_R := by
    have hPR_pos : 0 < P_R := by dsimp [P_R]; linarith
    have hS_pos := futileFluxS_pos hr hT₂ hT₃ hPR_pos
    have h1 : 0 < T₂ * (futileModAlpha1 r * futileFluxS r T₂ T₃ P_R + futileModBeta1 r * P_R) /
        (1 + futileModAlpha1 r * futileFluxS r T₂ T₃ P_R + futileModBeta1 r * P_R) := by positivity
    have h2 : 0 < T₃ * (futileModAlpha2 r * P_R + futileModBeta2 r * futileFluxS r T₂ T₃ P_R) /
        (1 + futileModAlpha2 r * P_R + futileModBeta2 r * futileFluxS r T₂ T₃ P_R) := by positivity
    unfold futileTotalSubstrate; dsimp [P_R] at h1 h2 ⊢; linarith
  have hIcc_sub : Set.Icc P_L P_R ⊆ Set.Ioi 0 := fun P hP ↦ lt_of_lt_of_le hPL_pos hP.1
  obtain ⟨P, hP_icc, hP_root⟩ := intermediate_value_Icc hPL_lt_PR.le
    ((futileTotalSubstrate_continuousOn hr hT₂ hT₃).mono hIcc_sub) ⟨hPhi_L.le, hPhi_R.le⟩
  exact ⟨P, ⟨hIcc_sub hP_icc, hP_root⟩, fun Q ⟨hQ_pos, hQ_root⟩ ↦
    (futileTotalSubstrate_strictMonoOn hr hT₂ hT₃).injOn
      hQ_pos (hIcc_sub hP_icc) (hQ_root.trans hP_root.symm)⟩

/-- Existence and uniqueness of a positive steady state in every stoichiometric compatibility class
with positive conservation totals `T₁, T₂, T₃ > 0` for `futileCycleModifiedSys r`. -/
theorem futileCycleModified_unique_posEquilibrium_of_pos
    {r : FutileCycleRates} (hr : r.IsPositive) {y₀ : EuclideanSpace ℝ (Fin 6)}
    (hT₁ : 0 < ⟪futileAlpha1, y₀⟫_ℝ) (hT₂ : 0 < ⟪futileAlpha2, y₀⟫_ℝ)
    (hT₃ : 0 < ⟪futileAlpha3, y₀⟫_ℝ) :
    ∃! x : EuclideanSpace ℝ (Fin 6), (futileCycleModifiedSys r).IsPositiveEquilibrium x ∧
      x ∈ (futileCycleModifiedSys r).stoichiometricCompatibilityClass y₀ := by
  obtain ⟨ha1, hb1, ha2, hb2, _⟩ := futileModConstants_pos hr
  let T₁ := ⟪futileAlpha1, y₀⟫_ℝ; let T₂ := ⟪futileAlpha2, y₀⟫_ℝ; let T₃ := ⟪futileAlpha3, y₀⟫_ℝ
  obtain ⟨P, ⟨hP_pos, hP_root⟩, hP_uniq⟩ := futileCycleModified_existsUnique_P hr hT₁ hT₂ hT₃
  let S := futileFluxS r T₂ T₃ P; have hS_pos : 0 < S := futileFluxS_pos hr hT₂ hT₃ hP_pos
  let den1 := 1 + futileModAlpha1 r * S + futileModBeta1 r * P
  let den2 := 1 + futileModAlpha2 r * P + futileModBeta2 r * S
  have hden1 : 0 < den1 := by positivity
  have hden2 : 0 < den2 := by positivity
  let E := T₂ / den1; let F := T₃ / den2
  let SE := (futileModAlpha1 r * S + futileModBeta1 r * P) * E
  let PF := (futileModAlpha2 r * P + futileModBeta2 r * S) * F
  let x : EuclideanSpace ℝ (Fin 6) := (WithLp.equiv 2 (Fin 6 → ℝ)).symm ![S, P, E, F, SE, PF]
  have hx_eq : (futileCycleModifiedSys r).IsPositiveEquilibrium x := by
    rw [futileCycleModified_positiveEquilibrium_iff hr]
    refine ⟨hS_pos, hP_pos, div_pos hT₂ hden1, div_pos hT₃ hden2, rfl, rfl, ?_⟩
    have hbal := futileFluxS_balance hr hT₂ hT₃ hP_pos
    change (futileModGamma1 r * S - futileModDelta1 r * P) * E =
      (futileModGamma2 r * P - futileModDelta2 r * S) * F
    dsimp [E, F, den1, den2, S] at hbal ⊢; linear_combination hbal
  have hx_mem : x ∈ (futileCycleModifiedSys r).stoichiometricCompatibilityClass y₀ := by
    rw [futileCycleModified_mem_stoichiometricCompatibilityClass_iff,
      inner_futileAlpha1, inner_futileAlpha2, inner_futileAlpha3]
    have hSE : SE = T₂ * (futileModAlpha1 r * S + futileModBeta1 r * P) / den1 := by
      dsimp [SE, E]; ring
    have hPF : PF = T₃ * (futileModAlpha2 r * P + futileModBeta2 r * S) / den2 := by
      dsimp [PF, F]; ring
    have h2 : E + SE = T₂ := by dsimp [E, SE, den1]; field_simp [hden1.ne']; ring
    have h3 : F + PF = T₃ := by dsimp [F, PF, den2]; field_simp [hden2.ne']; ring
    have h1 : S + P + SE + PF = T₁ := by
      rw [hSE, hPF]; simpa [futileTotalSubstrate, S, den1, den2] using hP_root
    exact ⟨h1, h2, h3⟩
  refine ⟨x, ⟨hx_eq, hx_mem⟩, fun z ⟨hz_eq, hz_mem⟩ ↦ ?_⟩
  obtain ⟨hz0, hz1, hz2, hz3, hz4, hz5, hz_flux⟩ :=
    (futileCycleModified_positiveEquilibrium_iff hr z).mp hz_eq
  obtain ⟨hc1, hc2, hc3⟩ :=
    (futileCycleModified_mem_stoichiometricCompatibilityClass_iff r y₀ z).mp hz_mem
  rw [inner_futileAlpha1] at hc1; rw [inner_futileAlpha2] at hc2; rw [inner_futileAlpha3] at hc3
  let dz1 := 1 + futileModAlpha1 r * z 0 + futileModBeta1 r * z 1
  let dz2 := 1 + futileModAlpha2 r * z 1 + futileModBeta2 r * z 0
  have hdz1 : 0 < dz1 := by positivity
  have hdz2 : 0 < dz2 := by positivity
  have hz2_eq : z 2 = T₂ / dz1 := by
    rw [eq_div_iff hdz1.ne']; dsimp [dz1, T₂]; linear_combination hc2 - hz4
  have hz3_eq : z 3 = T₃ / dz2 := by
    rw [eq_div_iff hdz2.ne']; dsimp [dz2, T₃]; linear_combination hc3 - hz5
  have hz0_eq : z 0 = futileFluxS r T₂ T₃ (z 1) := by
    refine (futileFluxS_iff hr hT₂ hT₃ hz0 hz1).mp ?_
    change T₂ * (futileModGamma1 r * z 0 - futileModDelta1 r * z 1) / dz1 =
      T₃ * (futileModGamma2 r * z 1 - futileModDelta2 r * z 0) / dz2
    have hflux' : (futileModGamma1 r * z 0 - futileModDelta1 r * z 1) * (T₂ / dz1) =
        (futileModGamma2 r * z 1 - futileModDelta2 r * z 0) * (T₃ / dz2) := by
      rw [← hz2_eq, ← hz3_eq]; exact hz_flux
    linear_combination hflux'
  have hz_root : futileTotalSubstrate r T₂ T₃ (z 1) = T₁ := by
    unfold futileTotalSubstrate; rw [← hz0_eq]
    have h4' : z 4 = T₂ * (futileModAlpha1 r * z 0 + futileModBeta1 r * z 1) / dz1 := by
      rw [hz4, hz2_eq]; ring
    have h5' : z 5 = T₃ * (futileModAlpha2 r * z 1 + futileModBeta2 r * z 0) / dz2 := by
      rw [hz5, hz3_eq]; ring
    dsimp [dz1, dz2, T₁] at h4' h5' hc1 ⊢; linarith
  have hz1_eq : z 1 = P := hP_uniq (z 1) ⟨hz1, hz_root⟩
  have hz0_eq' : z 0 = S := by rw [hz0_eq, hz1_eq]
  have hz2_eq' : z 2 = E := by dsimp [dz1, E] at hz2_eq ⊢; rw [hz2_eq, hz0_eq', hz1_eq]
  have hz3_eq' : z 3 = F := by dsimp [dz2, F] at hz3_eq ⊢; rw [hz3_eq, hz0_eq', hz1_eq]
  have hz4_eq' : z 4 = SE := by rw [hz4, hz0_eq', hz1_eq, hz2_eq']
  have hz5_eq' : z 5 = PF := by rw [hz5, hz0_eq', hz1_eq, hz3_eq']
  ext k; fin_cases k <;> simp [x, hz0_eq', hz1_eq, hz2_eq', hz3_eq', hz4_eq', hz5_eq']

/-! ### 3. Global dose-response, Theorem 5.3 corollaries, and absence of exact ACR -/

private lemma futileMod_inner_add_eUnit_pos
    {α x₀ : EuclideanSpace ℝ (Fin 6)} (hα : ∀ k, 0 ≤ α k) (hx₀ : 0 < ⟪α, x₀⟫_ℝ)
    (i : Fin 6) {lam : ℝ} (hlam : 0 ≤ lam) : 0 < ⟪α, x₀ + lam • eUnit i⟫_ℝ := by
  rw [inner_add_right, inner_smul_right, inner_eUnit_right]
  linarith [mul_nonneg hlam (hα i)]

/-- Global well-definedness of dose-response curves for `futileCycleModifiedSys r` across all
positive baseline states `x₀ ∈ ℝ^6_{>0}` and all input species `i : Fin 6`. -/
theorem futileCycleModified_hasWellDefinedDoseResponse
    {r : FutileCycleRates} (hr : r.IsPositive) (i : Fin 6) :
    (futileCycleModifiedSys r).HasWellDefinedDoseResponse i := by
  rw [RationalReactionSystem.hasWellDefinedDoseResponse_iff]
  intro x₀ hx₀
  rw [RationalReactionSystem.hasWellDefinedDoseResponseAt_iff]
  refine ⟨0, fun lam hlam ↦ futileCycleModified_unique_posEquilibrium_of_pos hr
    (futileMod_inner_add_eUnit_pos (futileCycleModifiedSys_isPositiveConservationLaw_1 r).2.1
      (inner_pos_of_isPositiveConservationLaw
        (futileCycleModifiedSys_isPositiveConservationLaw_1 r) hx₀) i hlam.le)
    (futileMod_inner_add_eUnit_pos (futileCycleModifiedSys_isPositiveConservationLaw_2 r).2.1
      (inner_pos_of_isPositiveConservationLaw
        (futileCycleModifiedSys_isPositiveConservationLaw_2 r) hx₀) i hlam.le)
    (futileMod_inner_add_eUnit_pos (futileCycleModifiedSys_isPositiveConservationLaw_3 r).2.1
      (inner_pos_of_isPositiveConservationLaw
        (futileCycleModifiedSys_isPositiveConservationLaw_3 r) hx₀) i hlam.le)⟩

/-- Unconditional conservation-law aACR corollary for `futileCycleModifiedSys`: for input
`i ∈ {E, F}`, at least one species in `Σ_{T₁} = {S, P, SE, PF}` admits aACR with respect to `i`. -/
theorem futileCycleModified_exists_admitsAACRAt_T1_uncond
    {r : FutileCycleRates} (hr : r.IsPositive)
    {i : Fin 6} (hi : i ∈ ({2, 3} : Finset (Fin 6)))
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : ∀ k, 0 < x₀ k) :
    ∃ j ∈ ({0, 1, 4, 5} : Finset (Fin 6)), (futileCycleModifiedSys r).AdmitsAACRAt i j x₀ :=
  futileCycleModified_exists_admitsAACRAt_T1 r hi hx₀
    (futileCycleModified_hasWellDefinedDoseResponse hr i x₀ hx₀)

/-- Unconditional conservation-law aACR corollary for `futileCycleModifiedSys`: for input
`i ∈ {S, P, F, PF}`, at least one species in `Σ_{T₂} = {E, SE}` admits aACR with respect to
`i`. -/
theorem futileCycleModified_exists_admitsAACRAt_T2_uncond
    {r : FutileCycleRates} (hr : r.IsPositive)
    {i : Fin 6} (hi : i ∈ ({0, 1, 3, 5} : Finset (Fin 6)))
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : ∀ k, 0 < x₀ k) :
    ∃ j ∈ ({2, 4} : Finset (Fin 6)), (futileCycleModifiedSys r).AdmitsAACRAt i j x₀ :=
  futileCycleModified_exists_admitsAACRAt_T2 r hi hx₀
    (futileCycleModified_hasWellDefinedDoseResponse hr i x₀ hx₀)

/-- Unconditional conservation-law aACR corollary for `futileCycleModifiedSys`: for input
`i ∈ {S, P, E, SE}`, at least one species in `Σ_{T₃} = {F, PF}` admits aACR with respect to
`i`. -/
theorem futileCycleModified_exists_admitsAACRAt_T3_uncond
    {r : FutileCycleRates} (hr : r.IsPositive)
    {i : Fin 6} (hi : i ∈ ({0, 1, 2, 4} : Finset (Fin 6)))
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : ∀ k, 0 < x₀ k) :
    ∃ j ∈ ({3, 5} : Finset (Fin 6)), (futileCycleModifiedSys r).AdmitsAACRAt i j x₀ :=
  futileCycleModified_exists_admitsAACRAt_T3 r hi hx₀
    (futileCycleModified_hasWellDefinedDoseResponse hr i x₀ hx₀)

/-- No species `j : Fin 6` exhibits exact absolute concentration robustness (`AdmitsACR j`) in
`futileCycleModifiedSys r`. -/
theorem futileCycleModified_not_admitsACR
    {r : FutileCycleRates} (hr : r.IsPositive) (j : Fin 6) :
    ¬ (futileCycleModifiedSys r).AdmitsACR j := by
  rw [RationalReactionSystem.admitsACR_iff]; rintro ⟨val, _, _, hconst⟩
  obtain ⟨ha1, hb1, ha2, hb2, hg1, _, _, hd2, _⟩ := futileModConstants_pos hr
  let κ : ℝ := (futileModDelta1 r + futileModGamma2 r) / (futileModGamma1 r + futileModDelta2 r)
  have hκ : 0 < κ := by positivity
  let xPt : ℝ → EuclideanSpace ℝ (Fin 6) := fun t ↦ (WithLp.equiv 2 (Fin 6 → ℝ)).symm
    ![κ * t, t, t, t, (futileModAlpha1 r * κ + futileModBeta1 r) * t ^ 2,
      (futileModAlpha2 r + futileModBeta2 r * κ) * t ^ 2]
  have hxPt : ∀ {t : ℝ}, 0 < t → (futileCycleModifiedSys r).IsPositiveEquilibrium (xPt t) := by
    intro t ht
    refine (futileCycleModified_positiveEquilibrium_iff hr (xPt t)).mpr
      ⟨mul_pos hκ ht, ht, ht, ht, by simp [xPt]; ring, by simp [xPt]; ring, ?_⟩
    change (futileModGamma1 r * (κ * t) - futileModDelta1 r * t) * t =
      (futileModGamma2 r * t - futileModDelta2 r * (κ * t)) * t
    dsimp [κ]; field_simp [(add_pos hg1 hd2).ne']; ring
  have hEq : xPt 1 j = xPt 2 j :=
    (hconst (xPt 1) (hxPt zero_lt_one)).trans (hconst (xPt 2) (hxPt zero_lt_two)).symm
  have hc4 : 0 < futileModAlpha1 r * κ + futileModBeta1 r := by positivity
  have hc5 : 0 < futileModAlpha2 r + futileModBeta2 r * κ := by positivity
  fin_cases j <;> simp [xPt] at hEq <;> linarith

/-! ### 4. Complete 36-entry steady-state response classification (`tab:FutCyc-modified-3`) -/

private lemma futileMod_admitsAACRAt_of_tendsto
    {r : FutileCycleRates} {i j : Fin 6} {x₀ : EuclideanSpace ℝ (Fin 6)}
    (hdose : (futileCycleModifiedSys r).HasWellDefinedDoseResponseAt i x₀)
    {L : ℝ} (hL : 0 < L)
    (hlim : Filter.Tendsto ((futileCycleModifiedSys r).doseResponseCurve i j x₀)
      Filter.atTop (nhds L)) :
    (futileCycleModifiedSys r).AdmitsAACRAt i j x₀ ∧
      Filter.Tendsto ((futileCycleModifiedSys r).doseResponseCurve i j x₀)
        Filter.atTop (nhds L) :=
  ⟨((futileCycleModifiedSys r).admitsAACRAt_iff i j x₀).mpr ⟨hdose, L, hL, hlim⟩, hlim⟩

private lemma futileMod_extinct_of_pos_le_div
    {f g : ℝ → ℝ} (M a lam₀ : ℝ) (ha : 0 < a) (hg : Filter.Tendsto g Filter.atTop Filter.atTop)
    (hpos : ∀ lam > lam₀, 0 < f lam) (hle : ∀ lam > lam₀, f lam ≤ M / (a * g lam)) :
    Filter.Tendsto f Filter.atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (hg.const_mul_atTop ha))
    ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ (hpos lam hlam).le)
    ((Filter.eventually_gt_atTop lam₀).mono hle)

private lemma futileMod_tendsto_atTop_of_sub_le
    {f : ℝ → ℝ} (lam₀ b : ℝ) (hle : ∀ lam > lam₀, lam + b ≤ f lam) :
    Filter.Tendsto f Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono' _ ((Filter.eventually_gt_atTop lam₀).mono hle)
    (by simpa [add_comm] using Filter.tendsto_id.atTop_add (tendsto_const_nhds (x := b)))

private lemma futileMod_tendsto_atTop_of_quad_le
    {f : ℝ → ℝ} (lam₀ A B C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hnonneg : ∀ lam > lam₀, 0 ≤ f lam)
    (hle : ∀ lam > lam₀, lam ≤ A * (f lam) ^ 2 + B * f lam + C) :
    Filter.Tendsto f Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro M; rw [Filter.eventually_atTop]
  let M' : ℝ := max M 0
  refine ⟨max lam₀ (A * M' ^ 2 + B * M' + C) + 1, fun lam hlam ↦ ?_⟩
  have hlam₀ : lam₀ < lam :=
    lt_of_le_of_lt (le_max_left lam₀ (A * M' ^ 2 + B * M' + C)) (by linarith)
  have hlamB : A * M' ^ 2 + B * M' + C < lam :=
    lt_of_le_of_lt (le_max_right lam₀ (A * M' ^ 2 + B * M' + C)) (by linarith)
  by_contra hlt; push Not at hlt
  have hfm : f lam ≤ M' := le_trans hlt.le (le_max_left _ _)
  have hsq : f lam ^ 2 ≤ M' ^ 2 := by have := hnonneg lam hlam₀; nlinarith
  nlinarith [hle lam hlam₀, mul_le_mul_of_nonneg_left hsq hA, mul_le_mul_of_nonneg_left hfm hB]

private lemma futileMod_doseResponse_relations
    {r : FutileCycleRates} (hr : r.IsPositive)
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : ∀ k, 0 < x₀ k) (i : Fin 6) :
    let sys := futileCycleModifiedSys r
    ∃ lam₀ : ℝ, 0 ≤ lam₀ ∧ ∀ lam > lam₀,
      let c := fun k ↦ sys.doseResponseCurve i k x₀ lam
      (∀ k : Fin 6, 0 < c k) ∧
      c 4 = (futileModAlpha1 r * c 0 + futileModBeta1 r * c 1) * c 2 ∧
      c 5 = (futileModAlpha2 r * c 1 + futileModBeta2 r * c 0) * c 3 ∧
      c 2 + c 4 = ⟪futileAlpha2, x₀⟫_ℝ + lam * futileAlpha2 i ∧
      c 3 + c 5 = ⟪futileAlpha3, x₀⟫_ℝ + lam * futileAlpha3 i ∧
      c 0 + c 1 + c 4 + c 5 = ⟪futileAlpha1, x₀⟫_ℝ + lam * futileAlpha1 i ∧
      min (futileModR1 r) (futileModR2 r) * c 1 ≤ c 0 ∧
      c 0 ≤ max (futileModR1 r) (futileModR2 r) * c 1 := by
  have hdose := futileCycleModified_hasWellDefinedDoseResponse hr i x₀ hx₀
  obtain ⟨lam₁, hlam₁⟩ := (futileCycleModifiedSys r).doseResponseVec_spec hdose
  refine ⟨max lam₁ 0, le_max_right _ _, fun lam hlam ↦ ?_⟩
  obtain ⟨hx_eq, hx_mem⟩ := hlam₁ lam (lt_of_le_of_lt (le_max_left _ _) hlam)
  have h1 := (futileCycleModifiedSys r).inner_doseResponseVec_eq_of_mem
    (futileCycleModifiedSys_isPositiveConservationLaw_1 r).1 hx_mem
  have h2 := (futileCycleModifiedSys r).inner_doseResponseVec_eq_of_mem
    (futileCycleModifiedSys_isPositiveConservationLaw_2 r).1 hx_mem
  have h3 := (futileCycleModifiedSys r).inner_doseResponseVec_eq_of_mem
    (futileCycleModifiedSys_isPositiveConservationLaw_3 r).1 hx_mem
  rw [inner_futileAlpha1] at h1; rw [inner_futileAlpha2] at h2; rw [inner_futileAlpha3] at h3
  obtain ⟨_, _, _, _, hx4, hx5, _⟩ := (futileCycleModified_positiveEquilibrium_iff hr _).mp hx_eq
  exact ⟨hx_eq.1, hx4, hx5, h2, h3, h1, futileCycleModified_ratio_bounds hr hx_eq⟩

private lemma futileMod_complex_saturate_of_P_atTop
    {r : FutileCycleRates} {x₀ : EuclideanSpace ℝ (Fin 6)} (i e c : Fin 6)
    {a b TF lam₀ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hTF : 0 < TF)
    (hdose : (futileCycleModifiedSys r).HasWellDefinedDoseResponseAt i x₀)
    (hp_lim : Filter.Tendsto ((futileCycleModifiedSys r).doseResponseCurve i 1 x₀)
      Filter.atTop Filter.atTop)
    (hrel : ∀ lam > lam₀,
      let v := fun k ↦ (futileCycleModifiedSys r).doseResponseCurve i k x₀ lam
      0 < v 0 ∧ 0 < v 1 ∧ 0 < v e ∧ v c = (a * v 0 + b * v 1) * v e ∧ v e + v c = TF) :
    let sys := futileCycleModifiedSys r
    sys.ExtinctAt i e x₀ ∧
      (sys.AdmitsAACRAt i c x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i c x₀) Filter.atTop (nhds TF)) := by
  have he_lim : Filter.Tendsto ((futileCycleModifiedSys r).doseResponseCurve i e x₀)
      Filter.atTop (nhds 0) :=
    futileMod_extinct_of_pos_le_div TF b lam₀ hb hp_lim
      (fun lam hlam ↦ (hrel lam hlam).2.2.1) fun lam hlam ↦ by
        obtain ⟨hv0, hv1, hve, hvc, hsum⟩ := hrel lam hlam
        rw [le_div_iff₀ (mul_pos hb hv1)]; nlinarith [mul_nonneg (mul_nonneg ha hv0.le) hve.le]
  have hc_lim : Filter.Tendsto ((futileCycleModifiedSys r).doseResponseCurve i c x₀)
      Filter.atTop (nhds TF) :=
    ((sub_zero TF ▸ (tendsto_const_nhds (x := TF)).sub he_lim)).congr'
      ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ by linarith [(hrel lam hlam).2.2.2.2])
  exact ⟨(RationalReactionSystem.extinctAt_iff _ _ _ _).mpr ⟨hdose, he_lim⟩,
    futileMod_admitsAACRAt_of_tendsto hdose hTF hc_lim⟩

private lemma futileMod_SP_extinct_of_prod_le
    {f0 f1 g : ℝ → ℝ} (M a b lam₀ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hg : Filter.Tendsto g Filter.atTop Filter.atTop)
    (hf0 : ∀ lam > lam₀, 0 < f0 lam) (hf1 : ∀ lam > lam₀, 0 < f1 lam)
    (hgpos : ∀ lam > lam₀, 0 < g lam)
    (hle : ∀ lam > lam₀, (a * f0 lam + b * f1 lam) * g lam ≤ M) :
    Filter.Tendsto f0 Filter.atTop (nhds 0) ∧ Filter.Tendsto f1 Filter.atTop (nhds 0) :=
  ⟨futileMod_extinct_of_pos_le_div M a lam₀ ha hg hf0 fun lam hlam ↦ by
      rw [le_div_iff₀ (mul_pos ha (hgpos lam hlam))]
      nlinarith [mul_nonneg (mul_nonneg hb.le (hf1 lam hlam).le) (hgpos lam hlam).le, hle lam hlam],
   futileMod_extinct_of_pos_le_div M b lam₀ hb hg hf1 fun lam hlam ↦ by
      rw [le_div_iff₀ (mul_pos hb (hgpos lam hlam))]
      nlinarith [mul_nonneg (mul_nonneg ha.le (hf0 lam hlam).le) (hgpos lam hlam).le, hle lam hlam]⟩

private lemma futileMod_row_S_P
    {r : FutileCycleRates} (hr : r.IsPositive)
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : ∀ k, 0 < x₀ k)
    {i : Fin 6} (hi : i ∈ ({0, 1} : Finset (Fin 6))) :
    let sys := futileCycleModifiedSys r
    let T₂ := ⟪futileAlpha2, x₀⟫_ℝ; let T₃ := ⟪futileAlpha3, x₀⟫_ℝ
    sys.DivergesAt i 0 x₀ ∧ sys.DivergesAt i 1 x₀ ∧
    sys.ExtinctAt i 2 x₀ ∧ sys.ExtinctAt i 3 x₀ ∧
    (sys.AdmitsAACRAt i 4 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve i 4 x₀) Filter.atTop (nhds T₂)) ∧
    (sys.AdmitsAACRAt i 5 x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve i 5 x₀) Filter.atTop (nhds T₃)) := by
  obtain ⟨ha1, hb1, ha2, hb2, _, _, _, _, hr1, hr2⟩ := futileModConstants_pos hr
  have hdose := futileCycleModified_hasWellDefinedDoseResponse hr i x₀ hx₀
  obtain ⟨lam₀, _, hrel⟩ := futileMod_doseResponse_relations hr hx₀ i
  have ha : futileAlpha1 i = 1 ∧ futileAlpha2 i = 0 ∧ futileAlpha3 i = 0 := by
    fin_cases i <;> simp_all
  set T₁ := ⟪futileAlpha1, x₀⟫_ℝ; set T₂ := ⟪futileAlpha2, x₀⟫_ℝ; set T₃ := ⟪futileAlpha3, x₀⟫_ℝ
  have hT₂ := inner_pos_of_isPositiveConservationLaw
    (futileCycleModifiedSys_isPositiveConservationLaw_2 r) hx₀
  have hT₃ := inner_pos_of_isPositiveConservationLaw
    (futileCycleModifiedSys_isPositiveConservationLaw_3 r) hx₀
  let m := min (futileModR1 r) (futileModR2 r)
  let M := max (futileModR1 r) (futileModR2 r)
  have hM1 : 0 < M + 1 := by
    linarith [le_trans hr1.le (le_max_left (futileModR1 r) (futileModR2 r))]
  have hp_lim : Filter.Tendsto ((futileCycleModifiedSys r).doseResponseCurve i 1 x₀)
      Filter.atTop Filter.atTop := by
    have hmul := futileMod_tendsto_atTop_of_sub_le lam₀ (T₁ - T₂ - T₃)
      (f := fun lam ↦ (M + 1) * (futileCycleModifiedSys r).doseResponseCurve i 1 x₀ lam)
      fun lam hlam ↦ by
        obtain ⟨hpos, _, _, h2, h3, h1, _, hmax⟩ := hrel lam hlam
        dsimp only at h2 h3 h1 hmax
        rw [ha.2.1] at h2; rw [ha.2.2] at h3; rw [ha.1] at h1
        linarith [hpos 2, hpos 3]
    exact (hmul.const_mul_atTop (inv_pos.mpr hM1)).congr fun lam ↦ by field_simp [hM1.ne']
  have hs_lim : Filter.Tendsto ((futileCycleModifiedSys r).doseResponseCurve i 0 x₀)
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono' _ ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦
      (hrel lam hlam).2.2.2.2.2.2.1) (hp_lim.const_mul_atTop (lt_min hr1 hr2))
  obtain ⟨he_lim, hse_lim⟩ := futileMod_complex_saturate_of_P_atTop i 2 4 ha1.le hb1 hT₂
    hdose hp_lim (lam₀ := lam₀) fun lam hlam ↦ by
      obtain ⟨hpos, hx4, _, h2, _⟩ := hrel lam hlam
      dsimp only at hx4 h2; rw [ha.2.1, mul_zero, add_zero] at h2
      exact ⟨hpos 0, hpos 1, hpos 2, hx4, h2⟩
  obtain ⟨hf_lim, hpf_lim⟩ := futileMod_complex_saturate_of_P_atTop i 3 5 hb2.le ha2 hT₃
    hdose hp_lim (lam₀ := lam₀) fun lam hlam ↦ by
      obtain ⟨hpos, _, hx5, _, h3, _⟩ := hrel lam hlam
      dsimp only at hx5 h3; rw [ha.2.2, mul_zero, add_zero] at h3
      exact ⟨hpos 0, hpos 1, hpos 3, by dsimp only; rw [hx5]; ring, h3⟩
  exact ⟨(RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, hs_lim⟩,
    (RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, hp_lim⟩,
    he_lim, hf_lim, hse_lim, hpf_lim⟩

private lemma futileMod_row_enzyme
    {r : FutileCycleRates} {x₀ : EuclideanSpace ℝ (Fin 6)} (i e₁ e₂ c₁ c₂ : Fin 6)
    {a₁ b₁ a₂ b₂ TE TF lam₀ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (hT₁ : 0 < ⟪futileAlpha1, x₀⟫_ℝ) (hTF : 0 < TF)
    (hdose : (futileCycleModifiedSys r).HasWellDefinedDoseResponseAt i x₀)
    (hrel : ∀ lam > lam₀,
      let v := fun k ↦ (futileCycleModifiedSys r).doseResponseCurve i k x₀ lam
      (∀ k : Fin 6, 0 < v k) ∧
      v c₁ = (a₁ * v 0 + b₁ * v 1) * v e₁ ∧ v c₂ = (a₂ * v 0 + b₂ * v 1) * v e₂ ∧
      v e₁ + v c₁ = TE + lam ∧ v e₂ + v c₂ = TF ∧
      v 0 + v 1 + v c₁ + v c₂ = ⟪futileAlpha1, x₀⟫_ℝ) :
    let sys := futileCycleModifiedSys r; let T₁ := ⟪futileAlpha1, x₀⟫_ℝ
    sys.ExtinctAt i 0 x₀ ∧ sys.ExtinctAt i 1 x₀ ∧ sys.DivergesAt i e₁ x₀ ∧
    (sys.AdmitsAACRAt i e₂ x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve i e₂ x₀) Filter.atTop (nhds TF)) ∧
    (sys.AdmitsAACRAt i c₁ x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve i c₁ x₀) Filter.atTop (nhds T₁)) ∧
    sys.ExtinctAt i c₂ x₀ := by
  set T₁ := ⟪futileAlpha1, x₀⟫_ℝ
  have he₁_lim : Filter.Tendsto ((futileCycleModifiedSys r).doseResponseCurve i e₁ x₀)
      Filter.atTop Filter.atTop :=
    futileMod_tendsto_atTop_of_sub_le lam₀ (TE - T₁) fun lam hlam ↦ by
      obtain ⟨hpos, _, _, he₁, _, h1⟩ := hrel lam hlam; linarith [hpos 0, hpos 1, hpos c₂]
  obtain ⟨hs_lim, hp_lim⟩ := futileMod_SP_extinct_of_prod_le T₁ a₁ b₁ lam₀ ha₁ hb₁ he₁_lim
    (fun lam hlam ↦ (hrel lam hlam).1 0) (fun lam hlam ↦ (hrel lam hlam).1 1)
    (fun lam hlam ↦ (hrel lam hlam).1 e₁) fun lam hlam ↦ by
      obtain ⟨hpos, hc₁, _, _, _, h1⟩ := hrel lam hlam
      dsimp only at hc₁; rw [← hc₁]; linarith [hpos 0, hpos 1, hpos c₂]
  have hc₂_lim : Filter.Tendsto ((futileCycleModifiedSys r).doseResponseCurve i c₂ x₀)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((hs_lim.const_mul a₂).add (hp_lim.const_mul b₂)).mul_const TF)
      ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ ((hrel lam hlam).1 c₂).le)
      ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ by
        obtain ⟨hpos, _, hc₂, _, he₂, _⟩ := hrel lam hlam
        dsimp only at hc₂; rw [hc₂]
        exact mul_le_mul_of_nonneg_left (by linarith [hpos c₂])
          (add_nonneg (mul_nonneg ha₂ (hpos 0).le) (mul_nonneg hb₂ (hpos 1).le)))
  have he₂_lim : Filter.Tendsto ((futileCycleModifiedSys r).doseResponseCurve i e₂ x₀)
      Filter.atTop (nhds TF) :=
    ((sub_zero TF ▸ (tendsto_const_nhds (x := TF)).sub hc₂_lim)).congr'
      ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ by
        linarith [(hrel lam hlam).2.2.2.2.1])
  have hc₁_lim : Filter.Tendsto ((futileCycleModifiedSys r).doseResponseCurve i c₁ x₀)
      Filter.atTop (nhds T₁) := by
    have hsub := (((tendsto_const_nhds (x := T₁)).sub hs_lim).sub hp_lim).sub hc₂_lim
    simp only [sub_zero] at hsub
    exact hsub.congr' ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ by
      linarith [(hrel lam hlam).2.2.2.2.2])
  exact ⟨(RationalReactionSystem.extinctAt_iff _ _ _ _).mpr ⟨hdose, hs_lim⟩,
    (RationalReactionSystem.extinctAt_iff _ _ _ _).mpr ⟨hdose, hp_lim⟩,
    (RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, he₁_lim⟩,
    futileMod_admitsAACRAt_of_tendsto hdose hTF he₂_lim,
    futileMod_admitsAACRAt_of_tendsto hdose hT₁ hc₁_lim,
    (RationalReactionSystem.extinctAt_iff _ _ _ _).mpr ⟨hdose, hc₂_lim⟩⟩

private lemma futileMod_row_complex
    {r : FutileCycleRates} {x₀ : EuclideanSpace ℝ (Fin 6)} (i e₁ e₂ c₁ c₂ : Fin 6)
    {a₁ b₁ a₂ b₂ TE TF m M lam₀ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 < b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 < b₂)
    (hm : 0 < m) (hM : 0 ≤ M) (hT₁ : 0 < ⟪futileAlpha1, x₀⟫_ℝ) (hTE : 0 < TE) (hTF : 0 < TF)
    (hdose : (futileCycleModifiedSys r).HasWellDefinedDoseResponseAt i x₀)
    (hrel : ∀ lam > lam₀,
      let v := fun k ↦ (futileCycleModifiedSys r).doseResponseCurve i k x₀ lam
      (∀ k : Fin 6, 0 < v k) ∧
      v c₁ = (a₁ * v 0 + b₁ * v 1) * v e₁ ∧ v c₂ = (a₂ * v 0 + b₂ * v 1) * v e₂ ∧
      v e₁ + v c₁ = TE + lam ∧ v e₂ + v c₂ = TF ∧
      v 0 + v 1 + v c₁ + v c₂ = ⟪futileAlpha1, x₀⟫_ℝ + lam ∧
      m * v 1 ≤ v 0 ∧ v 0 ≤ M * v 1) :
    let sys := futileCycleModifiedSys r
    sys.DivergesAt i 0 x₀ ∧ sys.DivergesAt i 1 x₀ ∧
    sys.DivergesAt i e₁ x₀ ∧ sys.DivergesAt i c₁ x₀ ∧
    sys.ExtinctAt i e₂ x₀ ∧
    (sys.AdmitsAACRAt i c₂ x₀ ∧
      Filter.Tendsto (sys.doseResponseCurve i c₂ x₀) Filter.atTop (nhds TF)) := by
  set T₁ := ⟪futileAlpha1, x₀⟫_ℝ
  let A : ℝ := (a₁ * M + b₁) * (M + 1); let B : ℝ := (M + 1) + (a₁ * M + b₁) * (TF + TE)
  have hp_lim : Filter.Tendsto ((futileCycleModifiedSys r).doseResponseCurve i 1 x₀)
      Filter.atTop Filter.atTop := by
    refine futileMod_tendsto_atTop_of_quad_le lam₀ A B (TF - T₁)
      (mul_nonneg (add_nonneg (mul_nonneg ha₁ hM) hb₁.le) (by linarith))
      (add_nonneg (by linarith) (mul_nonneg (add_nonneg (mul_nonneg ha₁ hM) hb₁.le)
        (add_pos hTF hTE).le))
      (fun lam hlam ↦ ((hrel lam hlam).1 1).le) fun lam hlam ↦ ?_
    obtain ⟨hpos, hc₁, _, he₁, he₂, h1, _, hmax⟩ := hrel lam hlam
    dsimp only at hc₁ he₁ he₂ h1 hmax
    have hc₁_le := mul_le_mul (by nlinarith [mul_le_mul_of_nonneg_left hmax ha₁] :
        a₁ * (futileCycleModifiedSys r).doseResponseCurve i 0 x₀ lam +
          b₁ * (futileCycleModifiedSys r).doseResponseCurve i 1 x₀ lam ≤
        (a₁ * M + b₁) * (futileCycleModifiedSys r).doseResponseCurve i 1 x₀ lam)
      (by linarith [hpos e₂] : (futileCycleModifiedSys r).doseResponseCurve i e₁ x₀ lam ≤
        (M + 1) * (futileCycleModifiedSys r).doseResponseCurve i 1 x₀ lam + TF + TE)
      (hpos e₁).le (mul_nonneg (add_nonneg (mul_nonneg ha₁ hM) hb₁.le) (hpos 1).le)
    rw [← hc₁] at hc₁_le; dsimp [A, B]; linarith [hpos e₂]
  have hs_lim : Filter.Tendsto ((futileCycleModifiedSys r).doseResponseCurve i 0 x₀)
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono' _ ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦
      (hrel lam hlam).2.2.2.2.2.2.1) (hp_lim.const_mul_atTop hm)
  have he₁_lim : Filter.Tendsto ((futileCycleModifiedSys r).doseResponseCurve i e₁ x₀)
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono' _ ((Filter.eventually_gt_atTop lam₀).mono fun lam hlam ↦ by
      obtain ⟨hpos, _, _, he₁, _, h1, _⟩ := hrel lam hlam
      dsimp only at he₁ h1; linarith [hpos 0, hpos c₂])
      (hp_lim.atTop_add (tendsto_const_nhds (x := TE - T₁)))
  have hc₁_lim : Filter.Tendsto ((futileCycleModifiedSys r).doseResponseCurve i c₁ x₀)
      Filter.atTop Filter.atTop := by
    obtain ⟨lam₁, hlam₁⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp he₁_lim 1)
    refine Filter.tendsto_atTop_mono' _
      ((Filter.eventually_gt_atTop (max lam₀ lam₁)).mono fun lam hlam ↦ ?_)
      (hp_lim.const_mul_atTop hb₁)
    obtain ⟨hpos, hc₁, _⟩ := hrel lam (lt_of_le_of_lt (le_max_left _ _) hlam)
    have hE1 := hlam₁ lam (lt_of_le_of_lt (le_max_right _ _) hlam).le
    dsimp only at hc₁; rw [hc₁]; nlinarith [mul_nonneg ha₁ (hpos 0).le, mul_pos hb₁ (hpos 1)]
  obtain ⟨he₂_lim, hc₂_lim⟩ := futileMod_complex_saturate_of_P_atTop i e₂ c₂ ha₂ hb₂ hTF hdose
    hp_lim (lam₀ := lam₀) fun lam hlam ↦ by
      obtain ⟨hpos, _, hc₂, _, he₂, _⟩ := hrel lam hlam; exact ⟨hpos 0, hpos 1, hpos e₂, hc₂, he₂⟩
  exact ⟨(RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, hs_lim⟩,
    (RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, hp_lim⟩,
    (RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, he₁_lim⟩,
    (RationalReactionSystem.divergesAt_iff _ _ _ _).mpr ⟨hdose, hc₁_lim⟩, he₂_lim, hc₂_lim⟩

/-- Complete 36-entry steady-state response classification for the fully reversible modified
futile cycle across all input species `i : Fin 6`, output species `j : Fin 6`, positive rate
constants `r`, and positive baseline concentrations `x₀`. -/
theorem futileCycleModified_table_classification
    {r : FutileCycleRates} (hr : r.IsPositive)
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : ∀ k, 0 < x₀ k) :
    let sys := futileCycleModifiedSys r
    let T₁ := ⟪futileAlpha1, x₀⟫_ℝ; let T₂ := ⟪futileAlpha2, x₀⟫_ℝ; let T₃ := ⟪futileAlpha3, x₀⟫_ℝ
    (∀ i ∈ ({0, 1} : Finset (Fin 6)),
      sys.DivergesAt i 0 x₀ ∧ sys.DivergesAt i 1 x₀ ∧
      sys.ExtinctAt i 2 x₀ ∧ sys.ExtinctAt i 3 x₀ ∧
      (sys.AdmitsAACRAt i 4 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i 4 x₀) Filter.atTop (nhds T₂)) ∧
      (sys.AdmitsAACRAt i 5 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve i 5 x₀) Filter.atTop (nhds T₃))) ∧
    (sys.ExtinctAt 2 0 x₀ ∧ sys.ExtinctAt 2 1 x₀ ∧ sys.DivergesAt 2 2 x₀ ∧
      (sys.AdmitsAACRAt 2 3 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve 2 3 x₀) Filter.atTop (nhds T₃)) ∧
      (sys.AdmitsAACRAt 2 4 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve 2 4 x₀) Filter.atTop (nhds T₁)) ∧
      sys.ExtinctAt 2 5 x₀) ∧
    (sys.ExtinctAt 3 0 x₀ ∧ sys.ExtinctAt 3 1 x₀ ∧
      (sys.AdmitsAACRAt 3 2 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve 3 2 x₀) Filter.atTop (nhds T₂)) ∧
      sys.DivergesAt 3 3 x₀ ∧ sys.ExtinctAt 3 4 x₀ ∧
      (sys.AdmitsAACRAt 3 5 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve 3 5 x₀) Filter.atTop (nhds T₁))) ∧
    (sys.DivergesAt 4 0 x₀ ∧ sys.DivergesAt 4 1 x₀ ∧
      sys.DivergesAt 4 2 x₀ ∧ sys.ExtinctAt 4 3 x₀ ∧ sys.DivergesAt 4 4 x₀ ∧
      (sys.AdmitsAACRAt 4 5 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve 4 5 x₀) Filter.atTop (nhds T₃))) ∧
    (sys.DivergesAt 5 0 x₀ ∧ sys.DivergesAt 5 1 x₀ ∧
      sys.ExtinctAt 5 2 x₀ ∧ sys.DivergesAt 5 3 x₀ ∧
      (sys.AdmitsAACRAt 5 4 x₀ ∧
        Filter.Tendsto (sys.doseResponseCurve 5 4 x₀) Filter.atTop (nhds T₂)) ∧
      sys.DivergesAt 5 5 x₀) := by
  obtain ⟨ha1, hb1, ha2, hb2, _, _, _, _, hr1, hr2⟩ := futileModConstants_pos hr
  have hT₁ := inner_pos_of_isPositiveConservationLaw
    (futileCycleModifiedSys_isPositiveConservationLaw_1 r) hx₀
  have hT₂ := inner_pos_of_isPositiveConservationLaw
    (futileCycleModifiedSys_isPositiveConservationLaw_2 r) hx₀
  have hT₃ := inner_pos_of_isPositiveConservationLaw
    (futileCycleModifiedSys_isPositiveConservationLaw_3 r) hx₀
  let m := min (futileModR1 r) (futileModR2 r); let M := max (futileModR1 r) (futileModR2 r)
  have hm : 0 < m := lt_min hr1 hr2
  have hM : 0 ≤ M := le_trans hr1.le (le_max_left _ _)
  obtain ⟨lam2, _, hrel2⟩ := futileMod_doseResponse_relations hr hx₀ 2
  have ha2v : futileAlpha1 2 = 0 ∧ futileAlpha2 2 = 1 ∧ futileAlpha3 2 = 0 := by simp
  have r2 := futileMod_row_enzyme 2 2 3 4 5 ha1 hb1 hb2.le ha2.le hT₁ hT₃
    (futileCycleModified_hasWellDefinedDoseResponse hr 2 x₀ hx₀) (lam₀ := lam2)
    (TE := ⟪futileAlpha2, x₀⟫_ℝ) fun lam hlam ↦ by
      obtain ⟨hpos, hx4, hx5, h2, h3, h1, _⟩ := hrel2 lam hlam
      dsimp only at hx4 hx5 h2 h3 h1; rw [ha2v.1] at h1; rw [ha2v.2.1] at h2; rw [ha2v.2.2] at h3
      exact ⟨hpos, hx4, by dsimp only; rw [hx5]; ring, by linarith, by linarith, by linarith⟩
  obtain ⟨lam3, _, hrel3⟩ := futileMod_doseResponse_relations hr hx₀ 3
  have ha3v : futileAlpha1 3 = 0 ∧ futileAlpha2 3 = 0 ∧ futileAlpha3 3 = 1 := by simp
  have r3 := futileMod_row_enzyme 3 3 2 5 4 hb2 ha2 ha1.le hb1.le hT₁ hT₂
    (futileCycleModified_hasWellDefinedDoseResponse hr 3 x₀ hx₀) (lam₀ := lam3)
    (TE := ⟪futileAlpha3, x₀⟫_ℝ) fun lam hlam ↦ by
      obtain ⟨hpos, hx4, hx5, h2, h3, h1, _⟩ := hrel3 lam hlam
      dsimp only at hx4 hx5 h2 h3 h1; rw [ha3v.1] at h1; rw [ha3v.2.1] at h2; rw [ha3v.2.2] at h3
      exact ⟨hpos, by dsimp only; rw [hx5]; ring, hx4, by linarith, by linarith, by linarith⟩
  obtain ⟨lam4, _, hrel4⟩ := futileMod_doseResponse_relations hr hx₀ 4
  have ha4v : futileAlpha1 4 = 1 ∧ futileAlpha2 4 = 1 ∧ futileAlpha3 4 = 0 := by simp
  have r4 := futileMod_row_complex 4 2 3 4 5 ha1.le hb1 hb2.le ha2 hm hM hT₁ hT₂ hT₃
    (futileCycleModified_hasWellDefinedDoseResponse hr 4 x₀ hx₀) (lam₀ := lam4) fun lam hlam ↦ by
      obtain ⟨hpos, hx4, hx5, h2, h3, h1, hmin, hmax⟩ := hrel4 lam hlam
      dsimp only at hx4 hx5 h2 h3 h1; rw [ha4v.1] at h1; rw [ha4v.2.1] at h2; rw [ha4v.2.2] at h3
      exact ⟨hpos, hx4, by dsimp only; rw [hx5]; ring, by linarith, by linarith, by linarith,
        hmin, hmax⟩
  obtain ⟨lam5, _, hrel5⟩ := futileMod_doseResponse_relations hr hx₀ 5
  have ha5v : futileAlpha1 5 = 1 ∧ futileAlpha2 5 = 0 ∧ futileAlpha3 5 = 1 := by simp
  have r5 := futileMod_row_complex 5 3 2 5 4 hb2.le ha2 ha1.le hb1 hm hM hT₁ hT₃ hT₂
    (futileCycleModified_hasWellDefinedDoseResponse hr 5 x₀ hx₀) (lam₀ := lam5) fun lam hlam ↦ by
      obtain ⟨hpos, hx4, hx5, h2, h3, h1, hmin, hmax⟩ := hrel5 lam hlam
      dsimp only at hx4 hx5 h2 h3 h1; rw [ha5v.1] at h1; rw [ha5v.2.1] at h2; rw [ha5v.2.2] at h3
      exact ⟨hpos, by dsimp only; rw [hx5]; ring, hx4, by linarith, by linarith, by linarith,
        hmin, hmax⟩
  exact ⟨fun _ hi ↦ futileMod_row_S_P hr hx₀ hi, r2,
    ⟨r3.1, r3.2.1, r3.2.2.2.1, r3.2.2.1, r3.2.2.2.2.2, r3.2.2.2.2.1⟩,
    ⟨r4.1, r4.2.1, r4.2.2.1, r4.2.2.2.2.1, r4.2.2.2.1, r4.2.2.2.2.2⟩,
    ⟨r5.1, r5.2.1, r5.2.2.2.2.1, r5.2.2.1, r5.2.2.2.2.2, r5.2.2.2.1⟩⟩

/-! ### 5. Concrete intended-domain witness -/

/-- Non-degenerate intended-domain witness instantiating `FutileCycleRates.unit` and positive
baseline `x₀ = ![1, 1, 1, 1, 1, 1]`, verifying positive equilibrium existence, uniqueness in its
stoichiometric compatibility class, absence of exact ACR for all six species, and representative
asymptotic limits (`T₁ = 4`, `T₂ = 2`, `T₃ = 2`). -/
theorem futileCycleModified_intended_domain_witness :
    let r := FutileCycleRates.unit
    let sys := futileCycleModifiedSys r
    let x₀ : EuclideanSpace ℝ (Fin 6) := (WithLp.equiv 2 (Fin 6 → ℝ)).symm ![1, 1, 1, 1, 1, 1]
    r.IsPositive ∧ (∀ k : Fin 6, 0 < x₀ k) ∧
      sys.IsPositiveEquilibrium x₀ ∧
      (∃! x : EuclideanSpace ℝ (Fin 6),
        sys.IsPositiveEquilibrium x ∧ x ∈ sys.stoichiometricCompatibilityClass x₀) ∧
      (∀ j : Fin 6, ¬ sys.AdmitsACR j) ∧
      (sys.DivergesAt 0 0 x₀ ∧ sys.ExtinctAt 0 2 x₀ ∧
        (sys.AdmitsAACRAt 0 4 x₀ ∧
          Filter.Tendsto (sys.doseResponseCurve 0 4 x₀) Filter.atTop (nhds 2))) ∧
      (sys.ExtinctAt 2 0 x₀ ∧ sys.DivergesAt 2 2 x₀ ∧
        (sys.AdmitsAACRAt 2 4 x₀ ∧
          Filter.Tendsto (sys.doseResponseCurve 2 4 x₀) Filter.atTop (nhds 4))) ∧
      (sys.DivergesAt 4 4 x₀ ∧
        (sys.AdmitsAACRAt 4 5 x₀ ∧
          Filter.Tendsto (sys.doseResponseCurve 4 5 x₀) Filter.atTop (nhds 2))) := by
  intro r sys x₀
  have hr : r.IsPositive := FutileCycleRates.unit_isPositive
  have hx₀ : ∀ k : Fin 6, 0 < x₀ k := fun k ↦ by fin_cases k <;> norm_num [x₀]
  have hT₁ : ⟪futileAlpha1, x₀⟫_ℝ = 4 := by rw [inner_futileAlpha1]; norm_num [x₀]
  have hT₂ : ⟪futileAlpha2, x₀⟫_ℝ = 2 := by rw [inner_futileAlpha2]; norm_num [x₀]
  have hT₃ : ⟪futileAlpha3, x₀⟫_ℝ = 2 := by rw [inner_futileAlpha3]; norm_num [x₀]
  have hunit : r = ⟨1, 1, 1, 1, 1, 1, 1, 1⟩ := rfl
  have hxEq : sys.IsPositiveEquilibrium x₀ :=
    (futileCycleModified_positiveEquilibrium_iff hr x₀).mpr (by
      simp [x₀, hunit, futileModAlpha1_def, futileModBeta1_def,
        futileModAlpha2_def, futileModBeta2_def, futileModGamma1_def, futileModDelta1_def,
        futileModGamma2_def, futileModDelta2_def]; norm_num)
  obtain ⟨rSP, rE, _, rSE, _⟩ := futileCycleModified_table_classification hr hx₀
  have r0 := rSP 0 (by simp)
  exact ⟨hr, hx₀, hxEq,
    futileCycleModified_unique_posEquilibrium_of_pos hr (by linarith) (by linarith) (by linarith),
    fun j ↦ futileCycleModified_not_admitsACR hr j,
    ⟨r0.1, r0.2.2.1, hT₂ ▸ r0.2.2.2.2.1⟩, ⟨rE.1, rE.2.2.1, hT₁ ▸ rE.2.2.2.2.1⟩,
    ⟨rSE.2.2.2.2.1, hT₃ ▸ rSE.2.2.2.2.2⟩⟩

end Papers.arxiv_2505_21900
