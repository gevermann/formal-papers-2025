module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. J. Dubicki, V. V. Slastikov, A.
   Bernand-Mantel, C. B. Muratov, "Skyrmion stacking in stray field-coupled ultrathin
   ferromagnetic multilayers", arXiv:2505.14649, https://arxiv.org/abs/2505.14649, DOI:
   https://doi.org/10.1007/s00332-025-10223-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14649.AppendixBounds
public import Papers.arxiv_2505_14649.EnergyDefs

import PaperLib.Analysis.SpecialFunctions.LambertLower
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Characterization of Bilayer Skyrmion Energy Minimizers

Complete characterization of global minimizers of the zero-DMI bilayer skyrmion energy `energyF2`
from N. J. Dubicki, V. V. Slastikov, A. Bernand-Mantel, and C. B. Muratov, *Skyrmion stacking in
stray field-coupled ultrathin ferromagnetic multilayers* (`arXiv:2505.14649`), together with the
closed-form optimal angle minimization for equal-radius separated bilayers.

The proof decomposes the bilayer energy into a non-negative angular quadratic form
`bilayerAngleQuad`, sharp Bessel interaction deficits, and a sum of decoupled single-layer radial
energies `bilayerRadialEnergy`, then minimizes the strictly convex radial profile via the lower
real branch `Real.lambertWLower` of the Lambert `W` function. All results are proved under
standard Lean axioms.

## Main declarations

* `bilayerAngleQuad`, `bilayerAngleQuad_def`, `bilayerAngleQuad_nonneg`,
  `bilayerAngleQuad_eq_zero_iff`: non-negative angular quadratic form and exact zero locus.
* `energyF2_concentric_neel`, `energyF2_ge_radial_sum`, `energyF2_eq_radial_sum_iff`: master
  bilayer lower bound in terms of `bilayerRadialEnergy` and exact equality characterization.
* `bilayerDeltaThreshold`, `bilayerDeltaThreshold_def`, `bilayerDeltaThreshold_pos`,
  `bilayerOptimalRadius_mem_Ioo`, `deriv_bilayerRadialEnergy_optimalRadius`,
  `bilayerRadialEnergy_optimalRadius_le`, `bilayerRadialEnergy_optimalRadius_lt`: sharp dipolar
  threshold and unique radial minimization via `Real.lambertWLower`.
* `is_bilayer_minimizer_iff`, `theorem_bilayer_minimizer`, `theorem_bilayer_minimizer_nonvacuous`:
  existence and complete characterization of bilayer energy minimizers and non-vacuity check.
* `Fvs_one_pos`, `symBilayerOptCos`, `symBilayerOptCos_def`, `symBilayerEnergy`,
  `symBilayerEnergy_def`, `energyF2_equal_radius_decomp`, `symmetric_bilayer_angle_min`:
  antiparallel angle minimization for equal-radius separated bilayers.

## Source correspondence

* `multilayers.tex` (`arXiv:2505.14649`):
  - `\label{t:bilayer}`, `\label{eq:rho2}`: `bilayerDeltaThreshold`,
    `bilayerOptimalRadius_mem_Ioo`, `deriv_bilayerRadialEnergy_optimalRadius`,
    `is_bilayer_minimizer_iff`, `theorem_bilayer_minimizer`,
    `theorem_bilayer_minimizer_nonvacuous`.
  - `\label{11}`: `bilayerAngleQuad`, `bilayerAngleQuad_nonneg`, `bilayerAngleQuad_eq_zero_iff`.
  - `\label{s:bilayer}` (lower bound and symmetric angle minimization): `energyF2_ge_radial_sum`,
    `energyF2_eq_radial_sum_iff`, `symBilayerOptCos`, `symBilayerEnergy`,
    `symmetric_bilayer_angle_min`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2505_14649

/-! ### Trigonometric angle characterizations on `[-π, π)` -/

private lemma abs_eq_of_cos_eq {θ α : ℝ} (hθ : θ ∈ Set.Ico (-Real.pi) Real.pi)
    (hα : α ∈ Set.Icc 0 Real.pi) (h : Real.cos θ = Real.cos α) : |θ| = α := by
  rcases le_or_gt 0 θ with h0 | hneg
  · rw [abs_of_nonneg h0]
    exact Real.strictAntiOn_cos.injOn ⟨h0, hθ.2.le⟩ hα h
  · rw [← abs_neg, abs_of_pos (neg_pos.mpr hneg)]
    exact Real.strictAntiOn_cos.injOn ⟨by linarith, by linarith [hθ.1]⟩ hα
      ((Real.cos_neg θ).trans h)

private lemma cos_eq_zero_iff_abs_eq_pi_div_two {θ : ℝ} (hθ : θ ∈ Set.Ico (-Real.pi) Real.pi) :
    Real.cos θ = 0 ↔ |θ| = Real.pi / 2 := by
  refine ⟨fun h ↦ abs_eq_of_cos_eq hθ ⟨by positivity, by linarith [Real.pi_pos]⟩
      (h.trans Real.cos_pi_div_two.symm), fun h ↦ ?_⟩
  rcases (abs_eq (by positivity : (0 : ℝ) ≤ Real.pi / 2)).mp h with rfl | rfl
  · exact Real.cos_pi_div_two
  · rw [Real.cos_neg, Real.cos_pi_div_two]

private lemma cos_eq_one_iff_eq_zero {θ : ℝ} (hθ : θ ∈ Set.Ico (-Real.pi) Real.pi) :
    Real.cos θ = 1 ↔ θ = 0 :=
  ⟨fun h ↦ abs_eq_zero.mp (abs_eq_of_cos_eq hθ ⟨le_rfl, Real.pi_pos.le⟩
      (h.trans Real.cos_zero.symm)),
    by rintro rfl; exact Real.cos_zero⟩

private lemma cos_eq_neg_one_iff_eq_neg_pi {θ : ℝ} (hθ : θ ∈ Set.Ico (-Real.pi) Real.pi) :
    Real.cos θ = -1 ↔ θ = -Real.pi := by
  refine ⟨fun h ↦ ?_, by rintro rfl; rw [Real.cos_neg, Real.cos_pi]⟩
  have habs := abs_eq_of_cos_eq hθ ⟨Real.pi_pos.le, le_rfl⟩ (h.trans Real.cos_pi.symm)
  rcases (abs_eq Real.pi_pos.le).mp habs with rfl | hneg
  · exact absurd hθ.2 (lt_irrefl _)
  · exact hneg

/-! ### Quadratic angle form `h_0(θ_1, θ_2)` -/

/-- Non-negative angular quadratic form extracted from the volume-volume bilayer interaction at
zero shift. -/
def bilayerAngleQuad (dbar ρ₁ ρ₂ θ₁ θ₂ : ℝ) : ℝ :=
  (3 * Real.pi ^ 3 / 8) * dbar *
    (ρ₁ * Real.cos θ₁ ^ 2 + ρ₂ * Real.cos θ₂ ^ 2 -
      2 * Real.sqrt (ρ₁ * ρ₂) * Fvv (Real.sqrt (ρ₂ / ρ₁)) 0 *
        |Real.cos θ₁| * |Real.cos θ₂|)

/-- Definitional unfolding of `bilayerAngleQuad`. -/
theorem bilayerAngleQuad_def (dbar ρ₁ ρ₂ θ₁ θ₂ : ℝ) :
    bilayerAngleQuad dbar ρ₁ ρ₂ θ₁ θ₂ =
      (3 * Real.pi ^ 3 / 8) * dbar *
        (ρ₁ * Real.cos θ₁ ^ 2 + ρ₂ * Real.cos θ₂ ^ 2 -
          2 * Real.sqrt (ρ₁ * ρ₂) * Fvv (Real.sqrt (ρ₂ / ρ₁)) 0 *
            |Real.cos θ₁| * |Real.cos θ₂|) := by rfl

private lemma bilayerAngleQuad_decomp {dbar ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁) (h₂ : 0 < ρ₂) (θ₁ θ₂ : ℝ) :
    bilayerAngleQuad dbar ρ₁ ρ₂ θ₁ θ₂ =
      (3 * Real.pi ^ 3 / 8) * dbar *
        ((Real.sqrt ρ₁ * |Real.cos θ₁| - Real.sqrt ρ₂ * |Real.cos θ₂|) ^ 2 +
          2 * Real.sqrt (ρ₁ * ρ₂) * (1 - Fvv (Real.sqrt (ρ₂ / ρ₁)) 0) *
            |Real.cos θ₁| * |Real.cos θ₂|) := by
  rw [bilayerAngleQuad_def]
  have hsq1 : Real.sqrt ρ₁ ^ 2 = ρ₁ := Real.sq_sqrt h₁.le
  have hsq2 : Real.sqrt ρ₂ ^ 2 = ρ₂ := Real.sq_sqrt h₂.le
  have hmul : Real.sqrt ρ₁ * Real.sqrt ρ₂ = Real.sqrt (ρ₁ * ρ₂) := (Real.sqrt_mul h₁.le ρ₂).symm
  have hc1 : |Real.cos θ₁| ^ 2 = Real.cos θ₁ ^ 2 := sq_abs _
  have hc2 : |Real.cos θ₂| ^ 2 = Real.cos θ₂ ^ 2 := sq_abs _
  congr 1
  calc ρ₁ * Real.cos θ₁ ^ 2 + ρ₂ * Real.cos θ₂ ^ 2 -
        2 * Real.sqrt (ρ₁ * ρ₂) * Fvv (Real.sqrt (ρ₂ / ρ₁)) 0 *
          |Real.cos θ₁| * |Real.cos θ₂|
      = Real.sqrt ρ₁ ^ 2 * |Real.cos θ₁| ^ 2 + Real.sqrt ρ₂ ^ 2 * |Real.cos θ₂| ^ 2 -
          2 * (Real.sqrt ρ₁ * Real.sqrt ρ₂) * Fvv (Real.sqrt (ρ₂ / ρ₁)) 0 *
            |Real.cos θ₁| * |Real.cos θ₂| := by rw [hsq1, hsq2, hmul, hc1, hc2]
    _ = (Real.sqrt ρ₁ * |Real.cos θ₁| - Real.sqrt ρ₂ * |Real.cos θ₂|) ^ 2 +
          2 * (Real.sqrt ρ₁ * Real.sqrt ρ₂) * (1 - Fvv (Real.sqrt (ρ₂ / ρ₁)) 0) *
            |Real.cos θ₁| * |Real.cos θ₂| := by ring
    _ = (Real.sqrt ρ₁ * |Real.cos θ₁| - Real.sqrt ρ₂ * |Real.cos θ₂|) ^ 2 +
          2 * Real.sqrt (ρ₁ * ρ₂) * (1 - Fvv (Real.sqrt (ρ₂ / ρ₁)) 0) *
            |Real.cos θ₁| * |Real.cos θ₂| := by rw [hmul]

/-- Non-negativity of `bilayerAngleQuad` for positive dipolar coupling and skyrmion radii. -/
theorem bilayerAngleQuad_nonneg {dbar ρ₁ ρ₂ : ℝ} (hd : 0 < dbar) (h₁ : 0 < ρ₁) (h₂ : 0 < ρ₂)
    (θ₁ θ₂ : ℝ) : 0 ≤ bilayerAngleQuad dbar ρ₁ ρ₂ θ₁ θ₂ := by
  rw [bilayerAngleQuad_decomp h₁ h₂]
  have hα : 0 < Real.sqrt (ρ₂ / ρ₁) := Real.sqrt_pos.mpr (div_pos h₂ h₁)
  have hvv : 0 ≤ 1 - Fvv (Real.sqrt (ρ₂ / ρ₁)) 0 := sub_nonneg.mpr (Fvv_zero_le_one hα)
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Exact zero-locus characterization of `bilayerAngleQuad` on `[-π, π)^2`. -/
theorem bilayerAngleQuad_eq_zero_iff {dbar ρ₁ ρ₂ : ℝ} (hd : 0 < dbar) (h₁ : 0 < ρ₁) (h₂ : 0 < ρ₂)
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Set.Ico (-Real.pi) Real.pi)
    (hθ₂ : θ₂ ∈ Set.Ico (-Real.pi) Real.pi) :
    bilayerAngleQuad dbar ρ₁ ρ₂ θ₁ θ₂ = 0 ↔
      (ρ₁ ≠ ρ₂ ∧ |θ₁| = Real.pi / 2 ∧ |θ₂| = Real.pi / 2) ∨
      (ρ₁ = ρ₂ ∧ |Real.cos θ₁| = |Real.cos θ₂|) := by
  rw [bilayerAngleQuad_decomp h₁ h₂]
  have hpref : (3 * Real.pi ^ 3 / 8) * dbar ≠ 0 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  rw [mul_eq_zero, or_iff_right hpref]
  have hα : 0 < Real.sqrt (ρ₂ / ρ₁) := Real.sqrt_pos.mpr (div_pos h₂ h₁)
  have hvv : 0 ≤ 1 - Fvv (Real.sqrt (ρ₂ / ρ₁)) 0 := sub_nonneg.mpr (Fvv_zero_le_one hα)
  have ht1 : 0 ≤ (Real.sqrt ρ₁ * |Real.cos θ₁| - Real.sqrt ρ₂ * |Real.cos θ₂|) ^ 2 := sq_nonneg _
  have ht2 : 0 ≤ 2 * Real.sqrt (ρ₁ * ρ₂) * (1 - Fvv (Real.sqrt (ρ₂ / ρ₁)) 0) *
      |Real.cos θ₁| * |Real.cos θ₂| := by positivity
  constructor
  · intro hsum
    have hz1 : Real.sqrt ρ₁ * |Real.cos θ₁| - Real.sqrt ρ₂ * |Real.cos θ₂| = 0 :=
      sq_eq_zero_iff.mp (by linarith)
    have hz2 : 2 * Real.sqrt (ρ₁ * ρ₂) * (1 - Fvv (Real.sqrt (ρ₂ / ρ₁)) 0) *
        |Real.cos θ₁| * |Real.cos θ₂| = 0 := by linarith
    rcases eq_or_ne ρ₁ ρ₂ with rfl | hne
    · refine Or.inr ⟨rfl, ?_⟩
      have hsq : Real.sqrt ρ₁ ≠ 0 := (Real.sqrt_pos.mpr h₁).ne'
      exact mul_left_cancel₀ hsq (by linarith)
    · refine Or.inl ⟨hne, ?_⟩
      have hα_ne : Real.sqrt (ρ₂ / ρ₁) ≠ 1 := by
        intro h
        have hdiv : ρ₂ / ρ₁ = 1 := by
          have := congrArg (· ^ 2) h
          simpa [Real.sq_sqrt (div_pos h₂ h₁).le] using this
        exact hne ((div_eq_one_iff_eq h₁.ne').mp hdiv).symm
      have hvv_pos : 0 < 1 - Fvv (Real.sqrt (ρ₂ / ρ₁)) 0 :=
        sub_pos.mpr (Fvv_zero_lt_one hα hα_ne)
      have hcoeff : 2 * Real.sqrt (ρ₁ * ρ₂) * (1 - Fvv (Real.sqrt (ρ₂ / ρ₁)) 0) ≠ 0 := by
        positivity
      have hprod : |Real.cos θ₁| * |Real.cos θ₂| = 0 := by
        have hrew : (2 * Real.sqrt (ρ₁ * ρ₂) * (1 - Fvv (Real.sqrt (ρ₂ / ρ₁)) 0)) *
            (|Real.cos θ₁| * |Real.cos θ₂|) = 0 := by linarith
        exact (mul_eq_zero.mp hrew).resolve_left hcoeff
      have hsq1 : Real.sqrt ρ₁ ≠ 0 := (Real.sqrt_pos.mpr h₁).ne'
      have hsq2 : Real.sqrt ρ₂ ≠ 0 := (Real.sqrt_pos.mpr h₂).ne'
      have hboth : Real.cos θ₁ = 0 ∧ Real.cos θ₂ = 0 := by
        rcases mul_eq_zero.mp hprod with hc1 | hc2
        · have hc2' : |Real.cos θ₂| = 0 := by
            rw [hc1, mul_zero, zero_sub, neg_eq_zero] at hz1
            exact (mul_eq_zero.mp hz1).resolve_left hsq2
          exact ⟨abs_eq_zero.mp hc1, abs_eq_zero.mp hc2'⟩
        · have hc1' : |Real.cos θ₁| = 0 := by
            rw [hc2, mul_zero, sub_zero] at hz1
            exact (mul_eq_zero.mp hz1).resolve_left hsq1
          exact ⟨abs_eq_zero.mp hc1', abs_eq_zero.mp hc2⟩
      exact ⟨(cos_eq_zero_iff_abs_eq_pi_div_two hθ₁).mp hboth.1,
        (cos_eq_zero_iff_abs_eq_pi_div_two hθ₂).mp hboth.2⟩
  · rintro (⟨_, h1, h2⟩ | ⟨rfl, hcos⟩)
    · have hc1 : Real.cos θ₁ = 0 := (cos_eq_zero_iff_abs_eq_pi_div_two hθ₁).mpr h1
      have hc2 : Real.cos θ₂ = 0 := (cos_eq_zero_iff_abs_eq_pi_div_two hθ₂).mpr h2
      simp [hc1, hc2]
    · simp [div_self h₁.ne', Fvv_one_zero, hcos]

/-! ### Master bilayer lower bound and equality characterization -/

/-- Exact evaluation of `energyF2` on a concentric antiparallel Néel bilayer pair. -/
theorem energyF2_concentric_neel (dbar ρ : ℝ) (hρ : 0 < ρ) (r : EuclideanSpace ℝ (Fin 2)) :
    energyF2 dbar ρ ρ 0 (-Real.pi) r r = 2 * bilayerRadialEnergy dbar ρ := by
  rw [energyF2_def, bilayerRadialEnergy_def]
  simp only [sub_self, norm_zero, zero_div, div_self hρ.ne', Real.sqrt_one,
    Real.sqrt_mul_self hρ.le, Real.cos_zero, Real.cos_neg, Real.cos_pi,
    Fvv_one_zero, Fss_one_zero, Fvs_one_zero]
  ring

private lemma energyF2_deficit_parts {dbar ρ₁ ρ₂ : ℝ} (hd : 0 < dbar) (h₁ : 0 < ρ₁) (h₂ : 0 < ρ₂)
    (θ₁ θ₂ : ℝ) (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) :
    let α := Real.sqrt (ρ₂ / ρ₁)
    let lam := ‖r₂ - r₁‖ / Real.sqrt (ρ₁ * ρ₂)
    let c1 := dbar * (Real.pi ^ 3 / 4) * Real.sqrt (ρ₁ * ρ₂)
    let c2 := 4 * Real.pi * dbar * Real.sqrt (ρ₁ * ρ₂)
    let t_vv := Real.cos θ₁ * Real.cos θ₂ * Fvv α lam + |Real.cos θ₁| * |Real.cos θ₂| * Fvv α 0
    let t_ss := Fss α 0 - Fss α lam
    let t_vs1 := |Real.cos θ₁| * Fvs α 0 - Real.cos θ₁ * Fvs α lam
    let t_vs2 := |Real.cos θ₂| * Fvs α⁻¹ 0 + Real.cos θ₂ * Fvs α⁻¹ lam
    let t_c1 := (1 - |Real.cos θ₁|) * Fvs α 0
    let t_c2 := (1 - |Real.cos θ₂|) * Fvs α⁻¹ 0
    let t_rad := (dbar * (Real.pi ^ 3 / 8) + 4 * Real.pi * dbar) *
      (Real.sqrt ρ₁ - Real.sqrt ρ₂) ^ 2
    energyF2 dbar ρ₁ ρ₂ θ₁ θ₂ r₁ r₂ -
        (bilayerRadialEnergy dbar ρ₁ + bilayerRadialEnergy dbar ρ₂) =
      c1 * (3 * t_vv + t_ss) + c2 * (t_vs1 + t_vs2) +
        bilayerAngleQuad dbar ρ₁ ρ₂ θ₁ θ₂ + c1 * (1 - Fss α 0) +
        c2 * (t_c1 + t_c2) + c2 * (2 - (Fvs α 0 + Fvs α⁻¹ 0)) + t_rad ∧
    0 ≤ t_vv ∧ 0 ≤ t_ss ∧ 0 ≤ t_vs1 ∧ 0 ≤ t_vs2 ∧
    0 ≤ bilayerAngleQuad dbar ρ₁ ρ₂ θ₁ θ₂ ∧ 0 ≤ 1 - Fss α 0 ∧
    0 ≤ t_c1 ∧ 0 ≤ t_c2 ∧ 0 ≤ 2 - (Fvs α 0 + Fvs α⁻¹ 0) ∧ 0 ≤ t_rad := by
  dsimp only
  set α : ℝ := Real.sqrt (ρ₂ / ρ₁)
  set lam : ℝ := ‖r₂ - r₁‖ / Real.sqrt (ρ₁ * ρ₂)
  have hα : 0 < α := Real.sqrt_pos.mpr (div_pos h₂ h₁)
  have hα_inv : 0 < α⁻¹ := inv_pos.mpr hα
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, bilayerAngleQuad_nonneg hd h₁ h₂ θ₁ θ₂,
    sub_nonneg.mpr (Fss_zero_le_one hα),
    mul_nonneg (sub_nonneg.mpr (Real.abs_cos_le_one θ₁)) (Fvs_zero_pos hα).le,
    mul_nonneg (sub_nonneg.mpr (Real.abs_cos_le_one θ₂)) (Fvs_zero_pos hα_inv).le,
    sub_nonneg.mpr (Fvs_zero_add_inv_le_two hα), by positivity⟩
  · rw [energyF2_def, bilayerRadialEnergy_def, bilayerRadialEnergy_def, bilayerAngleQuad_def]
    have hinv : Real.sqrt (ρ₁ / ρ₂) = α⁻¹ := by
      dsimp only [α]
      rw [← Real.sqrt_inv, inv_div]
    have hdiff_sq : (Real.sqrt ρ₁ - Real.sqrt ρ₂) ^ 2 = ρ₁ + ρ₂ - 2 * Real.sqrt (ρ₁ * ρ₂) := by
      have hsq1 : Real.sqrt ρ₁ ^ 2 = ρ₁ := Real.sq_sqrt h₁.le
      have hsq2 : Real.sqrt ρ₂ ^ 2 = ρ₂ := Real.sq_sqrt h₂.le
      have hmul : Real.sqrt ρ₁ * Real.sqrt ρ₂ = Real.sqrt (ρ₁ * ρ₂) :=
        (Real.sqrt_mul h₁.le ρ₂).symm
      calc (Real.sqrt ρ₁ - Real.sqrt ρ₂) ^ 2
          = Real.sqrt ρ₁ ^ 2 + Real.sqrt ρ₂ ^ 2 - 2 * (Real.sqrt ρ₁ * Real.sqrt ρ₂) := by ring
        _ = ρ₁ + ρ₂ - 2 * Real.sqrt (ρ₁ * ρ₂) := by rw [hsq1, hsq2, hmul]
    rw [hinv, hdiff_sq]
    dsimp only [α, lam]
    ring
  · have h1 : |Real.cos θ₁ * Real.cos θ₂ * Fvv α lam| ≤
        |Real.cos θ₁| * |Real.cos θ₂| * Fvv α 0 := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_Fvv_le_zero hα lam) (by positivity)
    linarith [neg_abs_le (Real.cos θ₁ * Real.cos θ₂ * Fvv α lam)]
  · exact sub_nonneg.mpr ((le_abs_self _).trans (abs_Fss_le_zero hα lam))
  · have h1 : Real.cos θ₁ * Fvs α lam ≤ |Real.cos θ₁| * Fvs α 0 :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_Fvs_le_zero hα lam) (abs_nonneg _))
    linarith
  · have h1 : -(Real.cos θ₂ * Fvs α⁻¹ lam) ≤ |Real.cos θ₂| * Fvs α⁻¹ 0 :=
      (neg_le_abs _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_Fvs_le_zero hα_inv lam) (abs_nonneg _))
    linarith

/-- Master lower bound on the zero-DMI bilayer energy in terms of the decoupled single-layer
radial profiles. -/
theorem energyF2_ge_radial_sum {dbar ρ₁ ρ₂ : ℝ} (hd : 0 < dbar) (h₁ : 0 < ρ₁) (h₂ : 0 < ρ₂)
    (θ₁ θ₂ : ℝ) (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) :
    bilayerRadialEnergy dbar ρ₁ + bilayerRadialEnergy dbar ρ₂ ≤
      energyF2 dbar ρ₁ ρ₂ θ₁ θ₂ r₁ r₂ := by
  obtain ⟨hdecomp, hvv, hss, hvs1, hvs2, hquad, hss0, hc1, hc2, hvs_sum, hrad⟩ :=
    energyF2_deficit_parts hd h₁ h₂ θ₁ θ₂ r₁ r₂
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : 0 < Real.sqrt (ρ₁ * ρ₂) := Real.sqrt_pos.mpr (mul_pos h₁ h₂)
  have hc1_pos : 0 < dbar * (Real.pi ^ 3 / 4) * Real.sqrt (ρ₁ * ρ₂) := by positivity
  have hc2_pos : 0 < 4 * Real.pi * dbar * Real.sqrt (ρ₁ * ρ₂) := by positivity
  have h1 := mul_nonneg hc1_pos.le (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hvv) hss)
  have h2 := mul_nonneg hc2_pos.le (add_nonneg hvs1 hvs2)
  have h3 := mul_nonneg hc1_pos.le hss0
  have h4 := mul_nonneg hc2_pos.le (add_nonneg hc1 hc2)
  have h5 := mul_nonneg hc2_pos.le hvs_sum
  linarith

/-- Exact equality characterization for the master bilayer lower bound on `[-π, π)^2`. -/
theorem energyF2_eq_radial_sum_iff {dbar ρ₁ ρ₂ : ℝ} (hd : 0 < dbar) (h₁ : 0 < ρ₁) (h₂ : 0 < ρ₂)
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Set.Ico (-Real.pi) Real.pi)
    (hθ₂ : θ₂ ∈ Set.Ico (-Real.pi) Real.pi) (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) :
    energyF2 dbar ρ₁ ρ₂ θ₁ θ₂ r₁ r₂ =
        bilayerRadialEnergy dbar ρ₁ + bilayerRadialEnergy dbar ρ₂ ↔
      r₁ = r₂ ∧ θ₁ = 0 ∧ θ₂ = -Real.pi ∧ ρ₁ = ρ₂ := by
  constructor
  · intro heq
    obtain ⟨hdecomp, hvv, hss, hvs1, hvs2, hquad, hss0, hc1, hc2, hvs_sum, hrad⟩ :=
      energyF2_deficit_parts hd h₁ h₂ θ₁ θ₂ r₁ r₂
    set α : ℝ := Real.sqrt (ρ₂ / ρ₁)
    set lam : ℝ := ‖r₂ - r₁‖ / Real.sqrt (ρ₁ * ρ₂)
    set c1 : ℝ := dbar * (Real.pi ^ 3 / 4) * Real.sqrt (ρ₁ * ρ₂)
    set c2 : ℝ := 4 * Real.pi * dbar * Real.sqrt (ρ₁ * ρ₂)
    have hα : 0 < α := Real.sqrt_pos.mpr (div_pos h₂ h₁)
    have hα_inv : 0 < α⁻¹ := inv_pos.mpr hα
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsqrt : 0 < Real.sqrt (ρ₁ * ρ₂) := Real.sqrt_pos.mpr (mul_pos h₁ h₂)
    have hc1_pos : 0 < c1 := by positivity
    have hc2_pos : 0 < c2 := by positivity
    have h1 := mul_nonneg hc1_pos.le (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hvv) hss)
    have h2 := mul_nonneg hc2_pos.le (add_nonneg hvs1 hvs2)
    have h3 := mul_nonneg hc1_pos.le hss0
    have h4 := mul_nonneg hc2_pos.le (add_nonneg hc1 hc2)
    have h5 := mul_nonneg hc2_pos.le hvs_sum
    have hz1 : c1 * (3 * (Real.cos θ₁ * Real.cos θ₂ * Fvv α lam +
        |Real.cos θ₁| * |Real.cos θ₂| * Fvv α 0) + (Fss α 0 - Fss α lam)) = 0 := by linarith
    have hz2 : c2 * ((|Real.cos θ₁| * Fvs α 0 - Real.cos θ₁ * Fvs α lam) +
        (|Real.cos θ₂| * Fvs α⁻¹ 0 + Real.cos θ₂ * Fvs α⁻¹ lam)) = 0 := by linarith
    have hz4 : c2 * ((1 - |Real.cos θ₁|) * Fvs α 0 +
        (1 - |Real.cos θ₂|) * Fvs α⁻¹ 0) = 0 := by linarith
    have hrad_zero : (dbar * (Real.pi ^ 3 / 8) + 4 * Real.pi * dbar) *
        (Real.sqrt ρ₁ - Real.sqrt ρ₂) ^ 2 = 0 := by linarith
    have hz1' := (mul_eq_zero.mp hz1).resolve_left hc1_pos.ne'
    have hz2' := (mul_eq_zero.mp hz2).resolve_left hc2_pos.ne'
    have hz4' := (mul_eq_zero.mp hz4).resolve_left hc2_pos.ne'
    have hss_zero : Fss α 0 - Fss α lam = 0 := by linarith
    have hvs1_zero : |Real.cos θ₁| * Fvs α 0 - Real.cos θ₁ * Fvs α lam = 0 := by linarith
    have hvs2_zero : |Real.cos θ₂| * Fvs α⁻¹ 0 + Real.cos θ₂ * Fvs α⁻¹ lam = 0 := by linarith
    have hc1_zero : (1 - |Real.cos θ₁|) * Fvs α 0 = 0 := by linarith
    have hc2_zero : (1 - |Real.cos θ₂|) * Fvs α⁻¹ 0 = 0 := by linarith
    have hlam0 : lam = 0 := by
      by_contra hne
      linarith [(le_abs_self _).trans_lt (abs_Fss_lt_zero hα hne)]
    have hr_eq : r₁ = r₂ := by
      have hnorm : ‖r₂ - r₁‖ = 0 := (div_eq_zero_iff.mp hlam0).resolve_right hsqrt.ne'
      exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm
    have hρ_eq : ρ₁ = ρ₂ := by
      have hp : dbar * (Real.pi ^ 3 / 8) + 4 * Real.pi * dbar ≠ 0 := by positivity
      have hsq : Real.sqrt ρ₁ = Real.sqrt ρ₂ :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hrad_zero).resolve_left hp))
      have := congrArg (· ^ 2) hsq
      simpa [Real.sq_sqrt h₁.le, Real.sq_sqrt h₂.le] using this
    have hc1_abs : |Real.cos θ₁| = 1 := by
      linarith [(mul_eq_zero.mp hc1_zero).resolve_right (Fvs_zero_pos hα).ne']
    have hc2_abs : |Real.cos θ₂| = 1 := by
      linarith [(mul_eq_zero.mp hc2_zero).resolve_right (Fvs_zero_pos hα_inv).ne']
    rw [hlam0] at hvs1_zero hvs2_zero
    have hcos1_eq : Real.cos θ₁ = 1 := by
      have h0 : (|Real.cos θ₁| - Real.cos θ₁) * Fvs α 0 = 0 := by linarith
      linarith [(mul_eq_zero.mp h0).resolve_right (Fvs_zero_pos hα).ne']
    have hcos2_eq : Real.cos θ₂ = -1 := by
      have h0 : (|Real.cos θ₂| + Real.cos θ₂) * Fvs α⁻¹ 0 = 0 := by linarith
      linarith [(mul_eq_zero.mp h0).resolve_right (Fvs_zero_pos hα_inv).ne']
    exact ⟨hr_eq, (cos_eq_one_iff_eq_zero hθ₁).mp hcos1_eq,
      (cos_eq_neg_one_iff_eq_neg_pi hθ₂).mp hcos2_eq, hρ_eq⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rw [energyF2_concentric_neel dbar ρ₁ h₁ r₁, two_mul]

/-! ### Radial minimization and Lambert `W_{-1}` optimal radius -/

/-- Sharp upper threshold on the dipolar coupling `dbar` ensuring that the optimal bilayer
skyrmion radius lies in the admissible interval `(0, L0⁻¹)`. -/
def bilayerDeltaThreshold (L0 : ℝ) : ℝ :=
  64 * L0⁻¹ * Real.log (2 * L0 / Real.exp (1 + Real.eulerMascheroniConstant)) /
    (16 + Real.pi ^ 2)

/-- Definitional unfolding of `bilayerDeltaThreshold`. -/
theorem bilayerDeltaThreshold_def (L0 : ℝ) :
    bilayerDeltaThreshold L0 =
      64 * L0⁻¹ * Real.log (2 * L0 / Real.exp (1 + Real.eulerMascheroniConstant)) /
        (16 + Real.pi ^ 2) := by rfl

/-- Positivity of `bilayerDeltaThreshold L0` whenever `L0Bar < L0`. -/
theorem bilayerDeltaThreshold_pos {L0 : ℝ} (hL0 : L0Bar < L0) :
    0 < bilayerDeltaThreshold L0 := by
  rw [bilayerDeltaThreshold_def]
  have hL0_pos : 0 < L0 := L0Bar_pos.trans hL0
  have harg : 1 < 2 * L0 / Real.exp (1 + Real.eulerMascheroniConstant) := by
    rw [one_lt_div (Real.exp_pos _)]
    have hbar : Real.exp (1 + Real.eulerMascheroniConstant) < 2 * L0Bar := by
      rw [L0Bar_def]
      have hlt : Real.exp (1 + Real.eulerMascheroniConstant) <
          Real.exp (2 + Real.eulerMascheroniConstant) :=
        Real.exp_lt_exp.mpr (by linarith)
      linarith
    linarith
  have hlog : 0 < Real.log (2 * L0 / Real.exp (1 + Real.eulerMascheroniConstant)) :=
    Real.log_pos harg
  positivity

private lemma bilayerLambertArg_bounds {L0 dbar : ℝ} (hL0 : L0Bar < L0)
    (hd : 0 < dbar) (hd_lt : dbar < bilayerDeltaThreshold L0) :
    let t := -((16 + Real.pi ^ 2) / 128) * Real.exp (1 + Real.eulerMascheroniConstant) * dbar
    let w := Real.log (Real.exp (1 + Real.eulerMascheroniConstant) / (2 * L0))
    w < -1 ∧ -Real.exp (-1) < w * Real.exp w ∧ w * Real.exp w < t ∧ t < 0 := by
  dsimp only
  set γ : ℝ := Real.eulerMascheroniConstant
  set t : ℝ := -((16 + Real.pi ^ 2) / 128) * Real.exp (1 + γ) * dbar
  set y : ℝ := Real.exp (1 + γ) / (2 * L0)
  set w : ℝ := Real.log y
  have hL0_pos : 0 < L0 := L0Bar_pos.trans hL0
  have hy_pos : 0 < y := div_pos (Real.exp_pos _) (by positivity)
  have hy_lt : y < Real.exp (-1) := by
    dsimp only [y]
    rw [div_lt_iff₀ (by positivity)]
    rw [L0Bar_def] at hL0
    have hexp : Real.exp (-1) * (2 * ((1 / 2 : ℝ) * Real.exp (2 + γ))) = Real.exp (1 + γ) := by
      have : 2 * ((1 / 2 : ℝ) * Real.exp (2 + γ)) = Real.exp (2 + γ) := by ring
      rw [this, ← Real.exp_add]
      congr 1
      ring
    nlinarith [Real.exp_pos (-1)]
  have hw_lt : w < -1 := by
    calc w = Real.log y := rfl
      _ < Real.log (Real.exp (-1)) := Real.log_lt_log hy_pos hy_lt
      _ = -1 := Real.log_exp (-1)
  have hneg_exp_lt : -Real.exp (-1) < w * Real.exp w := by
    have hx_ne : -(w + 1) ≠ 0 := by linarith
    have hexp := Real.add_one_lt_exp hx_ne
    have hmul : (-(w + 1) + 1) * Real.exp w < Real.exp (-(w + 1)) * Real.exp w :=
      mul_lt_mul_of_pos_right hexp (Real.exp_pos w)
    rw [← Real.exp_add] at hmul
    have hadd : -(w + 1) + w = -1 := by ring
    rw [hadd] at hmul
    linarith
  have hwexp_eq : w * Real.exp w =
      -((16 + Real.pi ^ 2) / 128) * Real.exp (1 + γ) * bilayerDeltaThreshold L0 := by
    rw [bilayerDeltaThreshold_def]
    have hlog_inv : w = -Real.log (2 * L0 / Real.exp (1 + γ)) := by
      dsimp only [w, y]
      rw [← Real.log_inv, inv_div]
    have hexpw : Real.exp w = y := Real.exp_log hy_pos
    rw [hexpw, hlog_inv]
    dsimp only [y]
    have hden : 16 + Real.pi ^ 2 ≠ 0 := by positivity
    field_simp [hL0_pos.ne', hden]
    dsimp only [γ]
    ring
  have hwexp_lt_t : w * Real.exp w < t := by
    rw [hwexp_eq]
    have hcoeff : 0 < ((16 + Real.pi ^ 2) / 128) * Real.exp (1 + γ) := by positivity
    dsimp only [t]
    nlinarith
  have ht_neg : t < 0 := by
    have hcoeff : 0 < ((16 + Real.pi ^ 2) / 128) * Real.exp (1 + γ) := by positivity
    dsimp only [t]
    nlinarith
  exact ⟨hw_lt, hneg_exp_lt, hwexp_lt_t, ht_neg⟩

private lemma bilayerOptimalRadius_eq_scaled {dbar : ℝ}
    (ht1 : -Real.exp (-1) ≤
      -((16 + Real.pi ^ 2) / 128) * Real.exp (1 + Real.eulerMascheroniConstant) * dbar)
    (ht2 : -((16 + Real.pi ^ 2) / 128) * Real.exp (1 + Real.eulerMascheroniConstant) * dbar < 0) :
    let γ := Real.eulerMascheroniConstant
    let t := -((16 + Real.pi ^ 2) / 128) * Real.exp (1 + γ) * dbar
    bilayerOptimalRadius dbar = (2 / Real.exp (1 + γ)) * (t / Real.lambertWLower t) := by
  dsimp only
  set γ : ℝ := Real.eulerMascheroniConstant
  set t : ℝ := -((16 + Real.pi ^ 2) / 128) * Real.exp (1 + γ) * dbar
  have hW_neg : Real.lambertWLower t < 0 := Real.lambertWLower_neg ⟨ht1, ht2⟩
  rw [bilayerOptimalRadius_def]
  dsimp only [t]
  field_simp [(Real.exp_pos (1 + γ)).ne', hW_neg.ne]
  ring

/-- The closed-form optimal bilayer radius lies in `(0, L0⁻¹)` whenever `L0Bar < L0` and
`0 < dbar < bilayerDeltaThreshold L0`. -/
theorem bilayerOptimalRadius_mem_Ioo {L0 dbar : ℝ} (hL0 : L0Bar < L0)
    (hd : 0 < dbar) (hd_lt : dbar < bilayerDeltaThreshold L0) :
    bilayerOptimalRadius dbar ∈ Set.Ioo 0 L0⁻¹ := by
  have hb := bilayerLambertArg_bounds hL0 hd hd_lt
  dsimp only at hb
  set γ : ℝ := Real.eulerMascheroniConstant
  set t : ℝ := -((16 + Real.pi ^ 2) / 128) * Real.exp (1 + γ) * dbar
  set y : ℝ := Real.exp (1 + γ) / (2 * L0)
  have hL0_pos : 0 < L0 := L0Bar_pos.trans hL0
  have hy_pos : 0 < y := div_pos (Real.exp_pos _) (by positivity)
  have ht1 : -Real.exp (-1) ≤ t := (hb.2.1.trans hb.2.2.1).le
  have ht2 : t < 0 := hb.2.2.2
  have hW_lt : Real.lambertWLower t < Real.log y :=
    (Real.lambertWLower_lt_iff ⟨ht1, ht2⟩ hb.1.le).mpr hb.2.2.1
  rw [bilayerOptimalRadius_eq_scaled ht1 ht2, ← Real.exp_lambertWLower ⟨ht1, ht2⟩]
  refine ⟨by positivity, ?_⟩
  have hexp_lt : Real.exp (Real.lambertWLower t) < y :=
    (Real.exp_lt_exp.mpr hW_lt).trans_eq (Real.exp_log hy_pos)
  calc (2 / Real.exp (1 + γ)) * Real.exp (Real.lambertWLower t)
      < (2 / Real.exp (1 + γ)) * y := mul_lt_mul_of_pos_left hexp_lt (by positivity)
    _ = L0⁻¹ := by
        dsimp only [y]
        field_simp [(Real.exp_pos (1 + γ)).ne', hL0_pos.ne']

/-- The optimal bilayer radius is a critical point of `bilayerRadialEnergy dbar`. -/
theorem deriv_bilayerRadialEnergy_optimalRadius {L0 dbar : ℝ} (hL0 : L0Bar < L0)
    (hd : 0 < dbar) (hd_lt : dbar < bilayerDeltaThreshold L0) :
    deriv (bilayerRadialEnergy dbar) (bilayerOptimalRadius dbar) = 0 := by
  have hb := bilayerLambertArg_bounds hL0 hd hd_lt
  dsimp only at hb
  set γ : ℝ := Real.eulerMascheroniConstant
  set t : ℝ := -((16 + Real.pi ^ 2) / 128) * Real.exp (1 + γ) * dbar
  have ht1 : -Real.exp (-1) ≤ t := (hb.2.1.trans hb.2.2.1).le
  have ht2 : t < 0 := hb.2.2.2
  have hρ_pos : 0 < bilayerOptimalRadius dbar := (bilayerOptimalRadius_mem_Ioo hL0 hd hd_lt).1
  rw [(hasDerivAt_bilayerRadialEnergy hρ_pos).deriv]
  set z : ℝ := t / Real.lambertWLower t
  have hρ_eq : bilayerOptimalRadius dbar = (2 / Real.exp (1 + γ)) * z :=
    bilayerOptimalRadius_eq_scaled ht1 ht2
  have hlog_eq :
      Real.log (Real.exp (1 + 2 * γ) / 4 * (bilayerOptimalRadius dbar) ^ 2) + 1 =
        2 * Real.log z := by
    have harg_pos : 0 < Real.exp (1 + 2 * γ) / 4 * (bilayerOptimalRadius dbar) ^ 2 := by
      positivity
    have hsq :
        Real.exp (1 + 2 * γ) / 4 * (bilayerOptimalRadius dbar) ^ 2 * Real.exp 1 = z ^ 2 := by
      rw [hρ_eq]
      have hexp : Real.exp (1 + 2 * γ) * Real.exp 1 = Real.exp (1 + γ) ^ 2 := by
        rw [← Real.exp_add, sq, ← Real.exp_add]
        congr 1
        ring
      calc Real.exp (1 + 2 * γ) / 4 * ((2 / Real.exp (1 + γ)) * z) ^ 2 * Real.exp 1
          = (Real.exp (1 + 2 * γ) * Real.exp 1) / Real.exp (1 + γ) ^ 2 * z ^ 2 := by
            field_simp [(Real.exp_pos (1 + γ)).ne']
            ring
        _ = z ^ 2 := by rw [hexp, div_self (pow_ne_zero 2 (Real.exp_pos _).ne'), one_mul]
    calc Real.log (Real.exp (1 + 2 * γ) / 4 * (bilayerOptimalRadius dbar) ^ 2) + 1
        = Real.log (Real.exp (1 + 2 * γ) / 4 * (bilayerOptimalRadius dbar) ^ 2) +
            Real.log (Real.exp 1) := by rw [Real.log_exp]
      _ = Real.log (Real.exp (1 + 2 * γ) / 4 * (bilayerOptimalRadius dbar) ^ 2 * Real.exp 1) := by
          rw [← Real.log_mul harg_pos.ne' (Real.exp_pos 1).ne']
      _ = Real.log (z ^ 2) := by rw [hsq]
      _ = 2 * Real.log z := by rw [Real.log_pow]; norm_num
  have hzlog : z * Real.log z = t := by
    dsimp only [z]
    rw [← Real.exp_lambertWLower ⟨ht1, ht2⟩, Real.log_exp, mul_comm]
    exact Real.lambertWLower_mul_exp ⟨ht1, ht2⟩
  rw [hlog_eq, hρ_eq]
  have hsimp : -8 * Real.pi * ((2 / Real.exp (1 + γ)) * z) * (2 * Real.log z) =
      -(32 * Real.pi / Real.exp (1 + γ)) * (z * Real.log z) := by ring
  rw [hsimp, hzlog]
  dsimp only [t]
  field_simp [(Real.exp_pos (1 + γ)).ne']
  ring

private lemma strictConvexOn_min_of_hasDerivAt_zero {f : ℝ → ℝ} {a b x₀ : ℝ}
    (hconv : StrictConvexOn ℝ (Set.Ioo a b) f) (hx₀ : x₀ ∈ Set.Ioo a b)
    (hder : HasDerivAt f 0 x₀) :
    (∀ x ∈ Set.Ioo a b, f x₀ ≤ f x) ∧
    (∀ x ∈ Set.Ioo a b, x ≠ x₀ → f x₀ < f x) := by
  have hle : ∀ x ∈ Set.Ioo a b, f x₀ ≤ f x := by
    intro x hx
    rcases eq_or_ne x x₀ with rfl | hne
    · exact le_rfl
    · let g : ℝ → ℝ := fun t ↦ f (x₀ + t * (x - x₀))
      have hlin : HasDerivAt (fun t : ℝ ↦ x₀ + t * (x - x₀)) (x - x₀) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (x - x₀)).const_add x₀
      have hg : HasDerivAt g 0 0 := by
        have hder' : HasDerivAt f 0 (x₀ + 0 * (x - x₀)) := by simpa using hder
        exact (hder'.comp (0 : ℝ) hlin).congr_deriv (zero_mul _)
      have htend := hg.tendsto_slope_zero_right
      have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (g (0 + t) - g 0) ≤ f x - f x₀ := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        have hlt := hconv.2 hx₀ hx hne.symm (sub_pos.mpr ht.2) ht.1 (sub_add_cancel 1 t)
        simp only [smul_eq_mul] at hlt ⊢
        have harg : x₀ + (0 + t) * (x - x₀) = (1 - t) * x₀ + t * x := by ring
        have hg0 : g 0 = f x₀ := by simp [g]
        have hgt : g (0 + t) < (1 - t) * f x₀ + t * f x := by
          dsimp only [g]
          rw [harg]
          exact hlt
        have hmul : t⁻¹ * (g (0 + t) - g 0) ≤ t⁻¹ * (t * (f x - f x₀)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ht.1.le)
          linarith
        rw [inv_mul_cancel_left₀ ht.1.ne'] at hmul
        exact hmul
      have h0 : (0 : ℝ) ≤ f x - f x₀ := le_of_tendsto htend hbound
      linarith
  refine ⟨hle, fun x hx hne ↦ ?_⟩
  let m : ℝ := (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x
  have hm : m ∈ Set.Ioo a b := hconv.1 hx₀ hx (by positivity) (by positivity) (by norm_num)
  have h1 : f x₀ ≤ f m := hle m hm
  have h2 : f m < (1 / 2 : ℝ) • f x₀ + (1 / 2 : ℝ) • f x :=
    hconv.2 hx₀ hx hne.symm (by positivity) (by positivity) (by norm_num)
  simp only [smul_eq_mul] at h2
  linarith

private lemma bilayerRadialEnergy_optimalRadius_min {L0 dbar : ℝ} (hL0 : L0Bar < L0)
    (hd : 0 < dbar) (hd_lt : dbar < bilayerDeltaThreshold L0) :
    (∀ ρ ∈ Set.Ioo 0 L0⁻¹,
      bilayerRadialEnergy dbar (bilayerOptimalRadius dbar) ≤ bilayerRadialEnergy dbar ρ) ∧
    (∀ ρ ∈ Set.Ioo 0 L0⁻¹, ρ ≠ bilayerOptimalRadius dbar →
      bilayerRadialEnergy dbar (bilayerOptimalRadius dbar) < bilayerRadialEnergy dbar ρ) := by
  have hsub : Set.Ioo (0 : ℝ) L0⁻¹ ⊆ Set.Ioo 0 L0Bar⁻¹ :=
    Set.Ioo_subset_Ioo_right (inv_anti₀ L0Bar_pos hL0.le)
  have hconv : StrictConvexOn ℝ (Set.Ioo 0 L0⁻¹) (bilayerRadialEnergy dbar) :=
    (strictConvexOn_bilayerRadialEnergy dbar).subset hsub (convex_Ioo 0 L0⁻¹)
  have hmem := bilayerOptimalRadius_mem_Ioo hL0 hd hd_lt
  have hder : HasDerivAt (bilayerRadialEnergy dbar) 0 (bilayerOptimalRadius dbar) := by
    have hd0 := hasDerivAt_bilayerRadialEnergy (dbar := dbar) hmem.1
    rw [← deriv_bilayerRadialEnergy_optimalRadius hL0 hd hd_lt, hd0.deriv]
    exact hd0
  exact strictConvexOn_min_of_hasDerivAt_zero hconv hmem hder

/-- Global minimality of `bilayerOptimalRadius dbar` for `bilayerRadialEnergy dbar` on
`(0, L0⁻¹)`. -/
theorem bilayerRadialEnergy_optimalRadius_le {L0 dbar : ℝ} (hL0 : L0Bar < L0)
    (hd : 0 < dbar) (hd_lt : dbar < bilayerDeltaThreshold L0) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 L0⁻¹) :
    bilayerRadialEnergy dbar (bilayerOptimalRadius dbar) ≤ bilayerRadialEnergy dbar ρ :=
  (bilayerRadialEnergy_optimalRadius_min hL0 hd hd_lt).1 ρ hρ

/-- Strict minimality of `bilayerOptimalRadius dbar` for `bilayerRadialEnergy dbar` on
`(0, L0⁻¹)`. -/
theorem bilayerRadialEnergy_optimalRadius_lt {L0 dbar : ℝ} (hL0 : L0Bar < L0)
    (hd : 0 < dbar) (hd_lt : dbar < bilayerDeltaThreshold L0) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 L0⁻¹)
    (hne : ρ ≠ bilayerOptimalRadius dbar) :
    bilayerRadialEnergy dbar (bilayerOptimalRadius dbar) < bilayerRadialEnergy dbar ρ :=
  (bilayerRadialEnergy_optimalRadius_min hL0 hd hd_lt).2 ρ hρ hne

/-! ### Complete characterization of bilayer skyrmion minimizers -/

private lemma zero_mem_Ico_pi : (0 : ℝ) ∈ Set.Ico (-Real.pi) Real.pi :=
  ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos⟩

private lemma neg_pi_mem_Ico_pi : -Real.pi ∈ Set.Ico (-Real.pi) Real.pi :=
  ⟨le_rfl, by linarith [Real.pi_pos]⟩

/-- Exact characterization of global minimizers of `energyF2` on the admissible bilayer domain
for `0 < dbar < bilayerDeltaThreshold L0`. -/
theorem is_bilayer_minimizer_iff {L0 dbar : ℝ} (hL0 : L0Bar < L0)
    (hd : 0 < dbar) (hd_lt : dbar < bilayerDeltaThreshold L0)
    {ρ₁ ρ₂ θ₁ θ₂ : ℝ} {r₁ r₂ : EuclideanSpace ℝ (Fin 2)}
    (hρ₁ : ρ₁ ∈ Set.Ioo 0 L0⁻¹) (hρ₂ : ρ₂ ∈ Set.Ioo 0 L0⁻¹)
    (hθ₁ : θ₁ ∈ Set.Ico (-Real.pi) Real.pi) (hθ₂ : θ₂ ∈ Set.Ico (-Real.pi) Real.pi) :
    (∀ (ρ₁' ρ₂' θ₁' θ₂' : ℝ) (r₁' r₂' : EuclideanSpace ℝ (Fin 2)),
      ρ₁' ∈ Set.Ioo 0 L0⁻¹ → ρ₂' ∈ Set.Ioo 0 L0⁻¹ →
      θ₁' ∈ Set.Ico (-Real.pi) Real.pi → θ₂' ∈ Set.Ico (-Real.pi) Real.pi →
      energyF2 dbar ρ₁ ρ₂ θ₁ θ₂ r₁ r₂ ≤ energyF2 dbar ρ₁' ρ₂' θ₁' θ₂' r₁' r₂') ↔
    (r₁ = r₂ ∧ θ₁ = 0 ∧ θ₂ = -Real.pi ∧
      ρ₁ = bilayerOptimalRadius dbar ∧ ρ₂ = bilayerOptimalRadius dbar) := by
  have hopt_mem := bilayerOptimalRadius_mem_Ioo hL0 hd hd_lt
  constructor
  · intro hmin
    have hcomp := hmin (bilayerOptimalRadius dbar) (bilayerOptimalRadius dbar) 0 (-Real.pi) 0 0
      hopt_mem hopt_mem zero_mem_Ico_pi neg_pi_mem_Ico_pi
    rw [energyF2_concentric_neel dbar (bilayerOptimalRadius dbar) hopt_mem.1 0] at hcomp
    have hrad1 := bilayerRadialEnergy_optimalRadius_le hL0 hd hd_lt hρ₁
    have hrad2 := bilayerRadialEnergy_optimalRadius_le hL0 hd hd_lt hρ₂
    have hge := energyF2_ge_radial_sum hd hρ₁.1 hρ₂.1 θ₁ θ₂ r₁ r₂
    have hρ1_eq : ρ₁ = bilayerOptimalRadius dbar := by
      by_contra hne
      linarith [bilayerRadialEnergy_optimalRadius_lt hL0 hd hd_lt hρ₁ hne]
    have hρ2_eq : ρ₂ = bilayerOptimalRadius dbar := by
      by_contra hne
      linarith [bilayerRadialEnergy_optimalRadius_lt hL0 hd hd_lt hρ₂ hne]
    obtain ⟨hr, h1, h2, _⟩ :=
      (energyF2_eq_radial_sum_iff hd hρ₁.1 hρ₂.1 hθ₁ hθ₂ r₁ r₂).mp (by linarith)
    exact ⟨hr, h1, h2, hρ1_eq, hρ2_eq⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩ ρ₁' ρ₂' θ₁' θ₂' r₁' r₂' hρ₁' hρ₂' _ _
    rw [energyF2_concentric_neel dbar (bilayerOptimalRadius dbar) hopt_mem.1 r₁]
    linarith [bilayerRadialEnergy_optimalRadius_le hL0 hd hd_lt hρ₁',
      bilayerRadialEnergy_optimalRadius_le hL0 hd hd_lt hρ₂',
      energyF2_ge_radial_sum hd hρ₁'.1 hρ₂'.1 θ₁' θ₂' r₁' r₂']

/-- Existence and complete characterization of global minimizers of the zero-DMI bilayer skyrmion
energy `energyF2` for `L0 > L0Bar` and sufficiently small `dbar > 0`. -/
theorem theorem_bilayer_minimizer {L0 : ℝ} (hL0 : L0Bar < L0) :
    ∃ dbar0 > 0, ∀ dbar : ℝ, 0 < dbar → dbar < dbar0 →
      (∃ (ρ₁ ρ₂ θ₁ θ₂ : ℝ) (r₁ r₂ : EuclideanSpace ℝ (Fin 2)),
        ρ₁ ∈ Set.Ioo 0 L0⁻¹ ∧ ρ₂ ∈ Set.Ioo 0 L0⁻¹ ∧
        θ₁ ∈ Set.Ico (-Real.pi) Real.pi ∧ θ₂ ∈ Set.Ico (-Real.pi) Real.pi ∧
        ∀ (ρ₁' ρ₂' θ₁' θ₂' : ℝ) (r₁' r₂' : EuclideanSpace ℝ (Fin 2)),
          ρ₁' ∈ Set.Ioo 0 L0⁻¹ → ρ₂' ∈ Set.Ioo 0 L0⁻¹ →
          θ₁' ∈ Set.Ico (-Real.pi) Real.pi → θ₂' ∈ Set.Ico (-Real.pi) Real.pi →
          energyF2 dbar ρ₁ ρ₂ θ₁ θ₂ r₁ r₂ ≤ energyF2 dbar ρ₁' ρ₂' θ₁' θ₂' r₁' r₂') ∧
      (∀ (ρ₁ ρ₂ θ₁ θ₂ : ℝ) (r₁ r₂ : EuclideanSpace ℝ (Fin 2)),
        ρ₁ ∈ Set.Ioo 0 L0⁻¹ → ρ₂ ∈ Set.Ioo 0 L0⁻¹ →
        θ₁ ∈ Set.Ico (-Real.pi) Real.pi → θ₂ ∈ Set.Ico (-Real.pi) Real.pi →
        (∀ (ρ₁' ρ₂' θ₁' θ₂' : ℝ) (r₁' r₂' : EuclideanSpace ℝ (Fin 2)),
          ρ₁' ∈ Set.Ioo 0 L0⁻¹ → ρ₂' ∈ Set.Ioo 0 L0⁻¹ →
          θ₁' ∈ Set.Ico (-Real.pi) Real.pi → θ₂' ∈ Set.Ico (-Real.pi) Real.pi →
          energyF2 dbar ρ₁ ρ₂ θ₁ θ₂ r₁ r₂ ≤ energyF2 dbar ρ₁' ρ₂' θ₁' θ₂' r₁' r₂') →
        r₁ = r₂ ∧ θ₁ = 0 ∧ θ₂ = -Real.pi ∧
        ρ₁ = bilayerOptimalRadius dbar ∧ ρ₂ = bilayerOptimalRadius dbar) := by
  refine ⟨bilayerDeltaThreshold L0, bilayerDeltaThreshold_pos hL0, fun dbar hd hd_lt ↦ ?_⟩
  have hopt_mem := bilayerOptimalRadius_mem_Ioo hL0 hd hd_lt
  exact ⟨⟨bilayerOptimalRadius dbar, bilayerOptimalRadius dbar, 0, -Real.pi, 0, 0,
      hopt_mem, hopt_mem, zero_mem_Ico_pi, neg_pi_mem_Ico_pi,
      (is_bilayer_minimizer_iff hL0 hd hd_lt hopt_mem hopt_mem zero_mem_Ico_pi
        neg_pi_mem_Ico_pi).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩⟩,
    fun _ _ _ _ _ _ hρ₁ hρ₂ hθ₁ hθ₂ hmin ↦
      (is_bilayer_minimizer_iff hL0 hd hd_lt hρ₁ hρ₂ hθ₁ hθ₂).mp hmin⟩

/-- Intended-domain non-vacuity check verifying an explicit admissible bilayer minimizer at
`L0 = L0Bar + 1` and `dbar = bilayerDeltaThreshold L0 / 2`. -/
theorem theorem_bilayer_minimizer_nonvacuous :
    let L0 : ℝ := L0Bar + 1
    let dbar : ℝ := bilayerDeltaThreshold L0 / 2
    L0Bar < L0 ∧ 0 < dbar ∧ dbar < bilayerDeltaThreshold L0 ∧
      bilayerOptimalRadius dbar ∈ Set.Ioo 0 L0⁻¹ ∧
      ∀ (ρ₁' ρ₂' θ₁' θ₂' : ℝ) (r₁' r₂' : EuclideanSpace ℝ (Fin 2)),
        ρ₁' ∈ Set.Ioo 0 L0⁻¹ → ρ₂' ∈ Set.Ioo 0 L0⁻¹ →
        θ₁' ∈ Set.Ico (-Real.pi) Real.pi → θ₂' ∈ Set.Ico (-Real.pi) Real.pi →
        energyF2 dbar (bilayerOptimalRadius dbar) (bilayerOptimalRadius dbar)
          0 (-Real.pi) 0 0 ≤ energyF2 dbar ρ₁' ρ₂' θ₁' θ₂' r₁' r₂' := by
  dsimp only
  set L0 : ℝ := L0Bar + 1
  have hL0 : L0Bar < L0 := by dsimp only [L0]; linarith
  have hthresh : 0 < bilayerDeltaThreshold L0 := bilayerDeltaThreshold_pos hL0
  have hd : 0 < bilayerDeltaThreshold L0 / 2 := half_pos hthresh
  have hd_lt : bilayerDeltaThreshold L0 / 2 < bilayerDeltaThreshold L0 := half_lt_self hthresh
  have hopt_mem := bilayerOptimalRadius_mem_Ioo hL0 hd hd_lt
  exact ⟨hL0, hd, hd_lt, hopt_mem,
    (is_bilayer_minimizer_iff hL0 hd hd_lt hopt_mem hopt_mem zero_mem_Ico_pi
      neg_pi_mem_Ico_pi).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-! ### Equal-radius symmetric bilayer energy and antiparallel angle minimization -/

/-- Strict positivity of the equal-radius volume-surface interaction `Fvs 1 lam` for all
non-negative dimensionless shifts `lam ≥ 0`. -/
theorem Fvs_one_pos {lam : ℝ} (hlam : 0 ≤ lam) : 0 < Fvs 1 lam := by
  rcases hlam.eq_or_lt with rfl | hpos
  · rw [Fvs_one_zero]
    exact zero_lt_one
  · rw [Fvs_one_eq_closed hpos]
    have harsinh : 0 < Real.arsinh (lam / 2) := by
      rw [← Real.arsinh_zero]
      exact Real.arsinh_strictMono (half_pos hpos)
    have hpow : 0 < (lam ^ 2 + 4) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    positivity

/-- Optimal antiparallel cosine value `cos θ₁ = -cos θ₂ ∈ (0, 1]` minimizing the equal-radius
bilayer energy at dimensionless shift `lam > 0`. -/
def symBilayerOptCos (lam : ℝ) : ℝ :=
  min 1 (16 * Fvs 1 lam / (3 * Real.pi ^ 2 * (1 - Fvv 1 lam)))

/-- Definitional unfolding of `symBilayerOptCos`. -/
theorem symBilayerOptCos_def (lam : ℝ) :
    symBilayerOptCos lam =
      min 1 (16 * Fvs 1 lam / (3 * Real.pi ^ 2 * (1 - Fvv 1 lam))) := by rfl

/-- Strict positivity of `symBilayerOptCos lam` for every `lam > 0`. -/
theorem symBilayerOptCos_pos {lam : ℝ} (hlam : 0 < lam) : 0 < symBilayerOptCos lam := by
  rw [symBilayerOptCos_def]
  have hvv : Fvv 1 lam < 1 := by
    have hlt : |Fvv 1 lam| < 1 := by
      simpa [Fvv_one_zero] using abs_Fvv_lt_zero zero_lt_one hlam.ne'
    exact (abs_lt.mp hlt).2
  have hvs : 0 < Fvs 1 lam := Fvs_one_pos hlam.le
  have h1m : 0 < 1 - Fvv 1 lam := sub_pos.mpr hvv
  have hpi : 0 < Real.pi := Real.pi_pos
  exact lt_min zero_lt_one (by positivity)

/-- Upper bound `symBilayerOptCos lam ≤ 1`. -/
theorem symBilayerOptCos_le_one (lam : ℝ) : symBilayerOptCos lam ≤ 1 := by
  rw [symBilayerOptCos_def]
  exact min_le_left _ _

/-- Closed-form angle-minimized equal-radius bilayer energy `F_2^{sym}(ρ, r)` parameterized by the
dimensionless shift `lam = r / ρ`. -/
def symBilayerEnergy (dbar ρ lam : ℝ) : ℝ :=
  2 * selfAnisotropyTerm ρ - dbar * (Real.pi ^ 3 / 4) * ρ * (1 + Fss 1 lam) +
    (3 * Real.pi ^ 3 / 4) * dbar * ρ * (1 - Fvv 1 lam) * symBilayerOptCos lam ^ 2 -
    8 * Real.pi * dbar * ρ * Fvs 1 lam * symBilayerOptCos lam

/-- Definitional unfolding of `symBilayerEnergy`. -/
theorem symBilayerEnergy_def (dbar ρ lam : ℝ) :
    symBilayerEnergy dbar ρ lam =
      2 * selfAnisotropyTerm ρ - dbar * (Real.pi ^ 3 / 4) * ρ * (1 + Fss 1 lam) +
        (3 * Real.pi ^ 3 / 4) * dbar * ρ * (1 - Fvv 1 lam) * symBilayerOptCos lam ^ 2 -
        8 * Real.pi * dbar * ρ * Fvs 1 lam * symBilayerOptCos lam := by rfl

/-- Orthogonal decomposition of the equal-radius bilayer energy into antiparallel (`u`) and
parallel (`v`) cosine coordinates `u = (cos θ₁ - cos θ₂) / 2`, `v = (cos θ₁ + cos θ₂) / 2`. -/
theorem energyF2_equal_radius_decomp {dbar ρ : ℝ} (hρ : 0 < ρ) (θ₁ θ₂ : ℝ)
    (r₁ r₂ : EuclideanSpace ℝ (Fin 2)) :
    let lam := ‖r₁ - r₂‖ / ρ
    let u := (Real.cos θ₁ - Real.cos θ₂) / 2
    let v := (Real.cos θ₁ + Real.cos θ₂) / 2
    energyF2 dbar ρ ρ θ₁ θ₂ r₁ r₂ =
      2 * selfAnisotropyTerm ρ - dbar * (Real.pi ^ 3 / 4) * ρ * (1 + Fss 1 lam) +
        (3 * Real.pi ^ 3 / 4) * dbar * ρ *
          ((1 + Fvv 1 lam) * v ^ 2 + (1 - Fvv 1 lam) * u ^ 2) -
        8 * Real.pi * dbar * ρ * Fvs 1 lam * u := by
  dsimp only
  rw [energyF2_def, norm_sub_rev r₂ r₁]
  simp only [div_self hρ.ne', Real.sqrt_one, Real.sqrt_mul_self hρ.le]
  ring

/-- Complete angle minimization of the equal-radius bilayer energy at nonzero center separation:
the minimum equals `symBilayerEnergy dbar ρ lam`, is uniquely attained when
`cos θ₁ = -cos θ₂ = symBilayerOptCos lam > 0`, and is realized inside `[-π, π)^2`. -/
theorem symmetric_bilayer_angle_min {dbar ρ : ℝ} (hd : 0 < dbar) (hρ : 0 < ρ)
    {r₁ r₂ : EuclideanSpace ℝ (Fin 2)} (hr : r₁ ≠ r₂) :
    let lam := ‖r₁ - r₂‖ / ρ
    (∀ θ₁ θ₂ : ℝ, symBilayerEnergy dbar ρ lam ≤ energyF2 dbar ρ ρ θ₁ θ₂ r₁ r₂) ∧
    (∀ θ₁ θ₂ : ℝ, energyF2 dbar ρ ρ θ₁ θ₂ r₁ r₂ = symBilayerEnergy dbar ρ lam ↔
      Real.cos θ₁ = symBilayerOptCos lam ∧ Real.cos θ₂ = -symBilayerOptCos lam) ∧
    (∃ θ₁ ∈ Set.Ico (-Real.pi) Real.pi, ∃ θ₂ ∈ Set.Ico (-Real.pi) Real.pi,
      Real.cos θ₁ = symBilayerOptCos lam ∧ Real.cos θ₂ = -symBilayerOptCos lam ∧
      energyF2 dbar ρ ρ θ₁ θ₂ r₁ r₂ = symBilayerEnergy dbar ρ lam) := by
  dsimp only
  set lam : ℝ := ‖r₁ - r₂‖ / ρ
  have hlam : 0 < lam := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hr)) hρ
  have hvv_abs : |Fvv 1 lam| < 1 := by
    simpa [Fvv_one_zero] using abs_Fvv_lt_zero zero_lt_one hlam.ne'
  have h1p : 0 < 1 + Fvv 1 lam := by linarith [(abs_lt.mp hvv_abs).1]
  have h1m : 0 < 1 - Fvv 1 lam := by linarith [(abs_lt.mp hvv_abs).2]
  have hpi : 0 < Real.pi := Real.pi_pos
  set a : ℝ := (3 * Real.pi ^ 3 / 4) * dbar * ρ * (1 - Fvv 1 lam)
  set c_v : ℝ := (3 * Real.pi ^ 3 / 4) * dbar * ρ * (1 + Fvv 1 lam)
  set b : ℝ := 8 * Real.pi * dbar * ρ * Fvs 1 lam
  set u₀ : ℝ := 16 * Fvs 1 lam / (3 * Real.pi ^ 2 * (1 - Fvv 1 lam))
  set ustar : ℝ := symBilayerOptCos lam
  have ha : 0 < a := by positivity
  have hcv : 0 < c_v := by positivity
  have h2au₀ : 2 * a * u₀ = b := by
    dsimp only [a, b, u₀]
    field_simp [hpi.ne', h1m.ne']
    ring
  have hdiff : ∀ θ₁ θ₂ : ℝ,
      energyF2 dbar ρ ρ θ₁ θ₂ r₁ r₂ - symBilayerEnergy dbar ρ lam =
        c_v * ((Real.cos θ₁ + Real.cos θ₂) / 2) ^ 2 +
          a * ((Real.cos θ₁ - Real.cos θ₂) / 2 - ustar) ^ 2 +
          (2 * a * ustar - b) * ((Real.cos θ₁ - Real.cos θ₂) / 2 - ustar) := by
    intro θ₁ θ₂
    rw [energyF2_equal_radius_decomp hρ θ₁ θ₂ r₁ r₂, symBilayerEnergy_def]
    dsimp only [a, c_v, b, ustar, lam]
    ring
  have hlin_nonneg : ∀ θ₁ θ₂ : ℝ,
      0 ≤ (2 * a * ustar - b) * ((Real.cos θ₁ - Real.cos θ₂) / 2 - ustar) := by
    intro θ₁ θ₂
    have hu_le : (Real.cos θ₁ - Real.cos θ₂) / 2 ≤ 1 := by
      linarith [Real.cos_le_one θ₁, Real.neg_one_le_cos θ₂]
    rcases le_or_gt u₀ 1 with hle | hgt
    · have hu : ustar = u₀ := by dsimp only [ustar]; rw [symBilayerOptCos_def, min_eq_right hle]
      rw [hu, h2au₀, sub_self, zero_mul]
    · have hu : ustar = 1 := by dsimp only [ustar]; rw [symBilayerOptCos_def, min_eq_left hgt.le]
      rw [hu]
      exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (by linarith)
  have hiff : ∀ θ₁ θ₂ : ℝ,
      energyF2 dbar ρ ρ θ₁ θ₂ r₁ r₂ = symBilayerEnergy dbar ρ lam ↔
        Real.cos θ₁ = ustar ∧ Real.cos θ₂ = -ustar := by
    intro θ₁ θ₂
    have hd_eq := hdiff θ₁ θ₂
    have h1 : 0 ≤ c_v * ((Real.cos θ₁ + Real.cos θ₂) / 2) ^ 2 := by positivity
    have h2 : 0 ≤ a * ((Real.cos θ₁ - Real.cos θ₂) / 2 - ustar) ^ 2 := by positivity
    have h3 := hlin_nonneg θ₁ θ₂
    constructor
    · intro heq
      have hv0 : c_v * ((Real.cos θ₁ + Real.cos θ₂) / 2) ^ 2 = 0 := by linarith
      have hu0 : a * ((Real.cos θ₁ - Real.cos θ₂) / 2 - ustar) ^ 2 = 0 := by linarith
      have hv : (Real.cos θ₁ + Real.cos θ₂) / 2 = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hv0).resolve_left hcv.ne')
      have hu : (Real.cos θ₁ - Real.cos θ₂) / 2 - ustar = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hu0).resolve_left ha.ne')
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hc1, hc2⟩
      rw [hc1, hc2] at hd_eq
      have h0 : c_v * ((ustar + -ustar) / 2) ^ 2 +
          a * ((ustar - -ustar) / 2 - ustar) ^ 2 +
          (2 * a * ustar - b) * ((ustar - -ustar) / 2 - ustar) = 0 := by ring
      linarith
  refine ⟨fun θ₁ θ₂ ↦ by
      have hd_eq := hdiff θ₁ θ₂
      have h1 : 0 ≤ c_v * ((Real.cos θ₁ + Real.cos θ₂) / 2) ^ 2 := by positivity
      have h2 : 0 ≤ a * ((Real.cos θ₁ - Real.cos θ₂) / 2 - ustar) ^ 2 := by positivity
      have h3 := hlin_nonneg θ₁ θ₂
      linarith,
    hiff, ?_⟩
  have hustar_pos : 0 < ustar := symBilayerOptCos_pos hlam
  have hustar_le : ustar ≤ 1 := symBilayerOptCos_le_one lam
  let θ₁ : ℝ := Real.arccos ustar
  let θ₂ : ℝ := -Real.arccos (-ustar)
  have hc1 : Real.cos θ₁ = ustar := Real.cos_arccos (by linarith) hustar_le
  have hc2 : Real.cos θ₂ = -ustar := by
    dsimp only [θ₂]
    rw [Real.cos_neg, Real.cos_arccos (by linarith) (by linarith)]
  exact ⟨θ₁, ⟨by linarith [Real.arccos_nonneg ustar, Real.pi_pos],
      Real.arccos_lt_pi.mpr (by linarith)⟩,
    θ₂, ⟨by linarith [Real.arccos_le_pi (-ustar)],
      by linarith [Real.arccos_pos.mpr (by linarith : -ustar < 1), Real.pi_pos]⟩,
    hc1, hc2, (hiff θ₁ θ₂).mpr ⟨hc1, hc2⟩⟩

end Papers.arxiv_2505_14649
