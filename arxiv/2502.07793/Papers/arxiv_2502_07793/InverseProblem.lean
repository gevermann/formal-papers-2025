module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Rybkin, Oleksandr Bobrovnikov, Noah
   Palmer, Daniel Abramowicz, Efim Pelinovsky, "Separation of the initial conditions in the
   inverse problem for 1D non-linear tsunami wave run-up theory", arXiv:2502.07793,
   https://arxiv.org/abs/2502.07793. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07793.GaussianWaveWitness
public import Papers.arxiv_2502_07793.ShorelineSeparation

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Shoreline Separation of Initial Conditions and Exact Tsunami Inverse Recovery

Formalizes Section 4 Proposition 2, Section 5 Step (1) Abel–cosine
hodograph recovery (`\eqref{finalPsi}`, `\eqref{finalPhi}`), Section 5 Step (2) exact physical
initial-condition recovery from vertical shoreline run-up `R(t)` alone without Taylor projection
truncation, and a joint non-degenerate Gaussian tsunami wave witness, for Alexei Rybkin, Oleksandr
Bobrovnikov, Noah Palmer, Daniel Abramowicz, and Efim Pelinovsky, *Separation of the initial
conditions in the inverse problem for 1D non-linear tsunami wave run-up theory*
(`arXiv:2502.07793`), under standard Lean axioms.

## Main declarations

* **Section 4 (`file_v6.tex:313-320`)**: `recoveredPsiShore_eq_psiShoreForward`,
  `recoveredPhiShore_eq_phiShoreForward`, `shoreline_separation_from_analytic_runup`,
  `evenPart_recoveredPsiShore_indep_phi`, `oddPart_recoveredPsiShore_indep_psi`.
* **Section 5 (`file_v6.tex:323-353`)**: `shorelinePeriodScale`, `shorelineEvenPsiScaled`,
  `shorelineEvenPhiScaled`, `abelRecoverPsiProjQuad`, `abelRecoverPhiProjQuad`,
  `abelRecoverPsiProj`, `abelRecoverPhiProj`, `abelRecoverPhiProjQuad_eq_normalized`,
  `abelRecoverPsiProj_psiShoreForward`, `abelRecoverPhiProj_phiShoreForward`,
  `psiForward_congr_Ioi`, `phiForward_congr_Ioi`, `inverseRecoveredProj_reproduces_runup`,
  `exact_tsunami_inverse_recovery`, `exists_analytic_nonbreaking_tsunami_inverse_witness`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_07793

open Filter MeasureTheory Set Topology
open scoped ContDiff

/-! ### 1. Shoreline Separation from Real-Analytic Vertical Run-Up -/

/-- Pointwise agreement of `recoveredPsiShore R` and `psiShoreForward` under bijective `τ(t)`. -/
theorem recoveredPsiShore_eq_psiShoreForward {m : ℝ} {R ψ_proj φ_proj : ℝ → ℝ}
    (hbij : Function.Bijective (tauFromRunup R))
    (hfit : ∀ t, psiShoreFromRunup R t = psiShoreForward m ψ_proj φ_proj (tauFromRunup R t))
    (τ : ℝ) : recoveredPsiShore R τ = psiShoreForward m ψ_proj φ_proj τ := by
  rw [recoveredPsiShore_def, hfit (timeFromDelayedShore R τ), (timeFromDelayedShore_spec hbij).1 τ]
/-- Pointwise agreement of `recoveredPhiShore R` and `phiShoreForward` for real-analytic `R`. -/
theorem recoveredPhiShore_eq_phiShoreForward {m : ℝ} (hm : 0 < m) {R ψ_proj φ_proj : ℝ → ℝ}
    (hR : AnalyticOnNhd ℝ R Set.univ) (hbij : Function.Bijective (tauFromRunup R))
    (hjac : ∀ t, 0 < 1 + deriv (deriv R) t)
    (hfit : ∀ t, psiShoreFromRunup R t = psiShoreForward m ψ_proj φ_proj (tauFromRunup R t))
    (hA1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hA2 : IntegrableOn (fun k ↦ k ^ (2 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    (hB2 : IntegrableOn (fun k ↦ k ^ (2 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    (τ : ℝ) : recoveredPhiShore R τ = phiShoreForward m ψ_proj φ_proj τ := by
  have hψ_eq := funext (recoveredPsiShore_eq_psiShoreForward hbij hfit)
  rw [recoveredPhiShore_eq_neg_deriv_recoveredPsiShore hR hbij (fun t ↦ (hjac t).ne') τ, hψ_eq,
    ← phiShoreForward_eq_neg_deriv_psiShoreForward hm ψ_proj φ_proj hA1 hA2 hB1 hB2 τ]
/-- Differentiating `oddPart f` of a differentiable `f : ℝ → ℝ` yields `evenPart (deriv f)`. -/
theorem evenPart_deriv_oddPart_eq {f : ℝ → ℝ} (hf : Differentiable ℝ f) (τ : ℝ) :
    deriv (oddPart f) τ = evenPart (deriv f) τ := by
  have hneg : HasDerivAt (fun s : ℝ ↦ f (-s)) (-deriv f (-τ)) τ := by
    simpa [Function.comp_def] using (hf (-τ)).hasDerivAt.comp τ (hasDerivAt_neg τ)
  have hodd : HasDerivAt (oddPart f) ((deriv f τ + deriv f (-τ)) / 2) τ := by
    rw [funext (oddPart_def f)]
    exact (((hf τ).hasDerivAt.sub hneg).div_const 2).congr_deriv (by ring)
  rw [hodd.deriv, evenPart_def]
/-- Even component of `-deriv f` equals `-deriv (oddPart f)` for any differentiable `f : ℝ → ℝ`. -/
theorem evenPart_neg_deriv_eq_neg_deriv_oddPart {f : ℝ → ℝ} (hf : Differentiable ℝ f) (τ : ℝ) :
    evenPart (fun s ↦ -deriv f s) τ = -deriv (oddPart f) τ := by
  rw [evenPart_deriv_oddPart_eq hf τ, evenPart_def, evenPart_def]; ring

/-- Real-analytic shoreline separation of initial conditions: for a globally real-analytic run-up
`R` with bijective `tauFromRunup R` and `0 < 1 + R''(t)` fitting `(ψ_proj, φ_proj)`, the recovered
shoreline fields are globally real-analytic, satisfy `ψ(0, τ) = R(t) + R'(t)² / 2` and
`t = τ + φ(0, τ) = τ - R'(t)` at `t = timeFromDelayedShore R τ`, and uncouple into even and odd
pressure components depending solely on `ψ_proj` and `φ_proj` respectively. -/
theorem shoreline_separation_from_analytic_runup {m : ℝ} (hm : 0 < m) {R ψ_proj φ_proj : ℝ → ℝ}
    (hR : AnalyticOnNhd ℝ R Set.univ) (hbij : Function.Bijective (tauFromRunup R))
    (hjac : ∀ t, 0 < 1 + deriv (deriv R) t)
    (hfit : ∀ t, psiShoreFromRunup R t = psiShoreForward m ψ_proj φ_proj (tauFromRunup R t))
    (hA1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume) :
    AnalyticOnNhd ℝ (recoveredPsiShore R) Set.univ ∧
      AnalyticOnNhd ℝ (recoveredPhiShore R) Set.univ ∧
      (∀ τ, let t := timeFromDelayedShore R τ
        recoveredPsiShore R τ = R t + (deriv R t) ^ 2 / 2 ∧
          t = τ + recoveredPhiShore R τ ∧ t = τ - deriv R t) ∧
      (∀ τ, evenPart (recoveredPsiShore R) τ = psiShoreForward m ψ_proj 0 τ) ∧
      (∀ τ, oddPart (recoveredPsiShore R) τ = psiShoreForward m 0 φ_proj τ) := by
  have hjac_ne : ∀ t, 1 + deriv (deriv R) t ≠ 0 := fun t ↦ (hjac t).ne'
  have hψ_eq := funext (recoveredPsiShore_eq_psiShoreForward hbij hfit)
  refine ⟨analyticOnNhd_recoveredPsiShore hR hbij hjac_ne,
    analyticOnNhd_recoveredPhiShore hR hbij hjac_ne, fun τ ↦ ?_,
    fun τ ↦ by rw [hψ_eq, evenPart_psiShoreForward_eq_zero_right hm ψ_proj φ_proj hA1 hB1 τ],
    fun τ ↦ by rw [hψ_eq, oddPart_psiShoreForward_eq_zero_left hm ψ_proj φ_proj hA1 hB1 τ]⟩
  dsimp only; rcases timeFromDelayedShore_eq_add_recoveredPhiShore hbij τ with ⟨ht1, ht2⟩
  exact ⟨by rw [recoveredPsiShore_def, psiShoreFromRunup_def], ht1, ht1.trans ht2⟩

/-- Invariance of `evenPart (recoveredPsiShore R)` under changes to initial velocity `φ_proj`. -/
theorem evenPart_recoveredPsiShore_indep_phi {m : ℝ} (hm : 0 < m) {R₁ R₂ ψ_proj φ₁ φ₂ : ℝ → ℝ}
    (hbij₁ : Function.Bijective (tauFromRunup R₁)) (hbij₂ : Function.Bijective (tauFromRunup R₂))
    (hfit₁ : ∀ t, psiShoreFromRunup R₁ t = psiShoreForward m ψ_proj φ₁ (tauFromRunup R₁ t))
    (hfit₂ : ∀ t, psiShoreFromRunup R₂ t = psiShoreForward m ψ_proj φ₂ (tauFromRunup R₂ t))
    (hA1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB1₁ : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ₁) k|) (Set.Ioi 0) volume)
    (hB1₂ : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ₂) k|) (Set.Ioi 0) volume) :
    evenPart (recoveredPsiShore R₁) = evenPart (recoveredPsiShore R₂) := by
  rw [funext (recoveredPsiShore_eq_psiShoreForward hbij₁ hfit₁),
    funext (recoveredPsiShore_eq_psiShoreForward hbij₂ hfit₂)]
  exact funext (evenPart_psiShoreForward_indep_phi hm ψ_proj φ₁ φ₂ hA1 hB1₁ hB1₂)

/-- Invariance of `oddPart (recoveredPsiShore R)` under changes to initial pressure `ψ_proj`. -/
theorem oddPart_recoveredPsiShore_indep_psi {m : ℝ} (hm : 0 < m) {R₁ R₂ ψ₁ ψ₂ φ_proj : ℝ → ℝ}
    (hbij₁ : Function.Bijective (tauFromRunup R₁)) (hbij₂ : Function.Bijective (tauFromRunup R₂))
    (hfit₁ : ∀ t, psiShoreFromRunup R₁ t = psiShoreForward m ψ₁ φ_proj (tauFromRunup R₁ t))
    (hfit₂ : ∀ t, psiShoreFromRunup R₂ t = psiShoreForward m ψ₂ φ_proj (tauFromRunup R₂ t))
    (hA1₁ : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ₁) k|) (Set.Ioi 0) volume)
    (hA1₂ : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ₂) k|) (Set.Ioi 0) volume)
    (hB1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume) :
    oddPart (recoveredPsiShore R₁) = oddPart (recoveredPsiShore R₂) := by
  rw [funext (recoveredPsiShore_eq_psiShoreForward hbij₁ hfit₁),
    funext (recoveredPsiShore_eq_psiShoreForward hbij₂ hfit₂)]
  exact funext (oddPart_psiShoreForward_indep_psi hm ψ₁ ψ₂ φ_proj hA1₁ hA1₂ hB1)

/-! ### 2. Abel–Cosine Hodograph Initial-Line Recovery and `(0, ∞)` Congruence -/

/-- Shoreline temporal scaling factor `q = 2π / ω` converting Abel frequency `ξ` to `τ = q ξ`. -/
def shorelinePeriodScale (m : ℝ) : ℝ := 2 * Real.pi / bayFreq m
theorem shorelinePeriodScale_def : shorelinePeriodScale = fun m ↦ 2 * Real.pi / bayFreq m := by rfl
@[simp, grind =] theorem shorelinePeriodScale_apply (m : ℝ) :
    shorelinePeriodScale m = 2 * Real.pi / bayFreq m := by rfl
/-- Positivity of `shorelinePeriodScale m = 2π / ω` for `0 < m`. -/
theorem shorelinePeriodScale_pos {m : ℝ} (hm : 0 < m) : 0 < shorelinePeriodScale m := by
  rw [shorelinePeriodScale_apply]; exact div_pos (mul_pos two_pos Real.pi_pos) (bayFreq_pos hm)
/-- Product identity `ω * q = 2π` for `bayFreq m` and `shorelinePeriodScale m` when `0 < m`. -/
theorem bayFreq_mul_shorelinePeriodScale {m : ℝ} (hm : 0 < m) :
    bayFreq m * shorelinePeriodScale m = 2 * Real.pi := by
  rw [shorelinePeriodScale_apply, mul_div_cancel₀ _ (bayFreq_pos hm).ne']
/-- Scaled even shoreline pressure profile `Ψ(ξ) = ψ_even(0, q ξ)`. -/
def shorelineEvenPsiScaled (m : ℝ) (ψ_shore : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  evenPart ψ_shore (shorelinePeriodScale m * ξ)
theorem shorelineEvenPsiScaled_def (m : ℝ) (ψ_shore : ℝ → ℝ) (ξ : ℝ) :
    shorelineEvenPsiScaled m ψ_shore ξ = evenPart ψ_shore (shorelinePeriodScale m * ξ) := by rfl
@[simp, grind =] theorem shorelineEvenPsiScaled_apply (m : ℝ) (ψ_shore : ℝ → ℝ) (ξ : ℝ) :
    shorelineEvenPsiScaled m ψ_shore ξ =
      (ψ_shore (2 * Real.pi / bayFreq m * ξ) + ψ_shore (-(2 * Real.pi / bayFreq m * ξ))) / 2 := by
  simp [shorelineEvenPsiScaled_def]
/-- Scaled even shoreline velocity profile `Φ(ξ) = φ_even(0, q ξ)`. -/
def shorelineEvenPhiScaled (m : ℝ) (φ_shore : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  evenPart φ_shore (shorelinePeriodScale m * ξ)
theorem shorelineEvenPhiScaled_def (m : ℝ) (φ_shore : ℝ → ℝ) (ξ : ℝ) :
    shorelineEvenPhiScaled m φ_shore ξ = evenPart φ_shore (shorelinePeriodScale m * ξ) := by rfl
@[simp, grind =] theorem shorelineEvenPhiScaled_apply (m : ℝ) (φ_shore : ℝ → ℝ) (ξ : ℝ) :
    shorelineEvenPhiScaled m φ_shore ξ =
      (φ_shore (2 * Real.pi / bayFreq m * ξ) + φ_shore (-(2 * Real.pi / bayFreq m * ξ))) / 2 := by
  simp [shorelineEvenPhiScaled_def]
/-- Sonine–Poisson–Abel integral operator recovering `ψ̂_proj(r)` from shoreline pressure. -/
def abelRecoverPsiProjQuad (m : ℝ) (ψ_shore : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * Real.sqrt Real.pi * Real.Gamma (1 + 1 / m) / (r * Real.Gamma (1 / m + 1 / 2)) *
    ∫ ξ in (0 : ℝ)..(r / Real.pi),
      (1 - (Real.pi * ξ / r) ^ 2) ^ (1 / m - 1 / 2) * shorelineEvenPsiScaled m ψ_shore ξ
theorem abelRecoverPsiProjQuad_def (m : ℝ) (ψ_shore : ℝ → ℝ) (r : ℝ) :
    abelRecoverPsiProjQuad m ψ_shore r =
      2 * Real.sqrt Real.pi * Real.Gamma (1 + 1 / m) / (r * Real.Gamma (1 / m + 1 / 2)) *
        ∫ ξ in (0 : ℝ)..(r / Real.pi),
          (1 - (Real.pi * ξ / r) ^ 2) ^ (1 / m - 1 / 2) * shorelineEvenPsiScaled m ψ_shore ξ := by
  rfl
@[simp, grind =] theorem abelRecoverPsiProjQuad_zero (m r : ℝ) :
    abelRecoverPsiProjQuad m 0 r = 0 := by simp [abelRecoverPsiProjQuad_def]
/-- Sonine–Poisson–Abel integral operator recovering `φ̂_proj(r)` from shoreline velocity. -/
def abelRecoverPhiProjQuad (m : ℝ) (φ_shore : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * Real.sqrt Real.pi * Real.Gamma (2 + 1 / m) /
      (r ^ (2 + 2 / m) * Real.Gamma (3 / 2 + 1 / m)) *
    ∫ ξ in (0 : ℝ)..(r / Real.pi),
      (r ^ 2 - Real.pi ^ 2 * ξ ^ 2) ^ (1 / m + 1 / 2) * shorelineEvenPhiScaled m φ_shore ξ
theorem abelRecoverPhiProjQuad_def (m : ℝ) (φ_shore : ℝ → ℝ) (r : ℝ) :
    abelRecoverPhiProjQuad m φ_shore r =
      2 * Real.sqrt Real.pi * Real.Gamma (2 + 1 / m) /
          (r ^ (2 + 2 / m) * Real.Gamma (3 / 2 + 1 / m)) *
        ∫ ξ in (0 : ℝ)..(r / Real.pi),
          (r ^ 2 - Real.pi ^ 2 * ξ ^ 2) ^ (1 / m + 1 / 2) * shorelineEvenPhiScaled m φ_shore ξ := by
  rfl
@[simp, grind =] theorem abelRecoverPhiProjQuad_zero (m r : ℝ) :
    abelRecoverPhiProjQuad m 0 r = 0 := by simp [abelRecoverPhiProjQuad_def]
/-- Hodograph initial-line pressure `ψ_proj(σ)` recovered via `abelRecoverPsiProjQuad` at `√σ`. -/
def abelRecoverPsiProj (m : ℝ) (ψ_shore : ℝ → ℝ) (σ : ℝ) : ℝ :=
  abelRecoverPsiProjQuad m ψ_shore (Real.sqrt σ)
theorem abelRecoverPsiProj_def (m : ℝ) (ψ_shore : ℝ → ℝ) :
    abelRecoverPsiProj m ψ_shore = fun σ ↦ abelRecoverPsiProjQuad m ψ_shore (Real.sqrt σ) := by rfl
@[simp, grind =] theorem abelRecoverPsiProj_apply (m : ℝ) (ψ_shore : ℝ → ℝ) (σ : ℝ) :
    abelRecoverPsiProj m ψ_shore σ = abelRecoverPsiProjQuad m ψ_shore (Real.sqrt σ) := by rfl
/-- Hodograph initial-line velocity `φ_proj(σ)` recovered via `abelRecoverPhiProjQuad` at `√σ`. -/
def abelRecoverPhiProj (m : ℝ) (φ_shore : ℝ → ℝ) (σ : ℝ) : ℝ :=
  abelRecoverPhiProjQuad m φ_shore (Real.sqrt σ)
theorem abelRecoverPhiProj_def (m : ℝ) (φ_shore : ℝ → ℝ) :
    abelRecoverPhiProj m φ_shore = fun σ ↦ abelRecoverPhiProjQuad m φ_shore (Real.sqrt σ) := by rfl
@[simp, grind =] theorem abelRecoverPhiProj_apply (m : ℝ) (φ_shore : ℝ → ℝ) (σ : ℝ) :
    abelRecoverPhiProj m φ_shore σ = abelRecoverPhiProjQuad m φ_shore (Real.sqrt σ) := by rfl

/-- Algebraic reduction of `abelRecoverPhiProjQuad` for `0 < r` to the normalized
Sonine–Poisson–Abel integral of order `ν = 1 / m + 1`. -/
theorem abelRecoverPhiProjQuad_eq_normalized {m r : ℝ} (hr : 0 < r) (φ_shore : ℝ → ℝ) :
    abelRecoverPhiProjQuad m φ_shore r =
      2 * Real.sqrt Real.pi * Real.Gamma ((1 / m + 1) + 1) /
          (r * Real.Gamma ((1 / m + 1) + 1 / 2)) *
        ∫ ξ in (0 : ℝ)..(r / Real.pi),
          (1 - (Real.pi * ξ / r) ^ 2) ^ ((1 / m + 1) - 1 / 2) *
            shorelineEvenPhiScaled m φ_shore ξ := by
  have hint : ∫ ξ in (0 : ℝ)..(r / Real.pi),
        (r ^ 2 - Real.pi ^ 2 * ξ ^ 2) ^ (1 / m + 1 / 2) * shorelineEvenPhiScaled m φ_shore ξ =
      r ^ (1 + 2 / m) * ∫ ξ in (0 : ℝ)..(r / Real.pi),
        (1 - (Real.pi * ξ / r) ^ 2) ^ ((1 / m + 1) - 1 / 2) *
          shorelineEvenPhiScaled m φ_shore ξ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [Set.uIcc_of_le (div_pos hr Real.pi_pos).le] at hξ
    have ht0 : 0 ≤ Real.pi * ξ / r := div_nonneg (mul_nonneg Real.pi_pos.le hξ.1) hr.le
    have ht1 : Real.pi * ξ / r ≤ 1 :=
      (div_le_one hr).mpr (by linarith [(le_div_iff₀ Real.pi_pos).mp hξ.2])
    have hfac : r ^ 2 - Real.pi ^ 2 * ξ ^ 2 = r ^ 2 * (1 - (Real.pi * ξ / r) ^ 2) := by
      field_simp [hr.ne']
    have hrpow : (r ^ 2) ^ (1 / m + 1 / 2) = r ^ (1 + 2 / m) := by
      rw [← Real.rpow_two r, ← Real.rpow_mul hr.le, show 2 * (1 / m + 1 / 2) = 1 + 2 / m by ring]
    rw [hfac, Real.mul_rpow (sq_nonneg r) (by nlinarith), hrpow,
      show (1 / m + 1) - 1 / 2 = 1 / m + 1 / 2 by ring, mul_assoc]
  have hr_split : r ^ (2 + 2 / m) = r * r ^ (1 + 2 / m) := by
    nth_rw 2 [← Real.rpow_one r]; rw [← Real.rpow_add hr, show 1 + (1 + 2 / m) = 2 + 2 / m by ring]
  by_cases hΓ : Real.Gamma ((1 / m + 1) + 1 / 2) = 0
  · rw [abelRecoverPhiProjQuad_def, show 3 / 2 + 1 / m = (1 / m + 1) + 1 / 2 by ring, hΓ]; simp
  · rw [abelRecoverPhiProjQuad_def, hint, hr_split, show 2 + 1 / m = (1 / m + 1) + 1 by ring,
      show 3 / 2 + 1 / m = (1 / m + 1) + 1 / 2 by ring]
    field_simp [hr.ne', (Real.rpow_pos_of_pos hr (1 + 2 / m)).ne', hΓ]

/-- Exact Abel–cosine recovery of `psiProjQuad ψ_proj r` from `psiShoreForward` for `0 < r`. -/
theorem abelRecoverPsiProjQuad_psiShoreForward {m : ℝ} (hm : 0 < m) {ψ_proj φ_proj : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ_proj (Set.Ioi 0))
    (hψ_int : IntegrableOn (fun s ↦ ψ_proj s * s ^ (1 / m)) (Set.Ioi 0) volume)
    (hψ_L2 : MemLp (fun x : PosHalfLine ↦ (psiProjQuad ψ_proj x.val : ℂ)) 2
      (besselMeasure1DSub (2 * (1 / m) + 1)))
    (hA1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    {r : ℝ} (hr : 0 < r) :
    abelRecoverPsiProjQuad m (psiShoreForward m ψ_proj φ_proj) r = psiProjQuad ψ_proj r := by
  have hA1' : IntegrableOn (fun k ↦ k ^ (1 / m + 1) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume :=
    hA1.congr_fun (fun k _ ↦ by dsimp only; rw [add_comm]) measurableSet_Ioi
  have hrec := MeasureTheory.abel_recovery_of_even_cosine_hankel
    (ν := 1 / m) (by linarith [one_div_pos.mpr hm]) (continuousOn_psiProjQuad_iff.mpr hψ_cont)
    ((integrableOn_psiProjQuad_iff m ψ_proj).mpr hψ_int) hψ_L2 hA1' hr
  dsimp only at hrec
  have hΨ_eq : ∀ ξ : ℝ, shorelineEvenPsiScaled m (psiShoreForward m ψ_proj φ_proj) ξ =
      4 / Real.Gamma (1 / m + 1) * ∫ k in Set.Ioi (0 : ℝ),
        k ^ (1 / m + 1) * besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k *
          Real.cos (2 * Real.pi * k * ξ) := fun ξ ↦ by
    rw [shorelineEvenPsiScaled_def, evenPart_psiShoreForward hm ψ_proj φ_proj hA1 hB1,
      show 1 + 1 / m = 1 / m + 1 by ring]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
    rw [← besselHankelTransform2_def, ← bayFreq_def,
      show bayFreq m * k * (shorelinePeriodScale m * ξ) =
        (bayFreq m * shorelinePeriodScale m) * k * ξ by ring, bayFreq_mul_shorelinePeriodScale hm]
  rw [abelRecoverPsiProjQuad_def, show 1 + 1 / m = 1 / m + 1 by ring]; simpa only [hΨ_eq] using hrec

/-- Exact Abel–cosine recovery of `ψ_proj σ` from `psiShoreForward m ψ_proj φ_proj` for `0 < σ`. -/
theorem abelRecoverPsiProj_psiShoreForward {m : ℝ} (hm : 0 < m) {ψ_proj φ_proj : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ_proj (Set.Ioi 0))
    (hψ_int : IntegrableOn (fun s ↦ ψ_proj s * s ^ (1 / m)) (Set.Ioi 0) volume)
    (hψ_L2 : MemLp (fun x : PosHalfLine ↦ (psiProjQuad ψ_proj x.val : ℂ)) 2
      (besselMeasure1DSub (2 * (1 / m) + 1)))
    (hA1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    {σ : ℝ} (hσ : 0 < σ) :
    abelRecoverPsiProj m (psiShoreForward m ψ_proj φ_proj) σ = ψ_proj σ := by
  rw [abelRecoverPsiProj_apply,
    abelRecoverPsiProjQuad_psiShoreForward hm hψ_cont hψ_int hψ_L2 hA1 hB1 (Real.sqrt_pos.mpr hσ),
    psiProjQuad_apply, Real.sq_sqrt hσ.le]

/-- Exact Abel–cosine recovery of `phiProjQuad φ_proj r` from `phiShoreForward` for `0 < r`. -/
theorem abelRecoverPhiProjQuad_phiShoreForward {m : ℝ} (hm : 0 < m) {ψ_proj φ_proj : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ_proj (Set.Ioi 0))
    (hφ_int : IntegrableOn (fun s ↦ φ_proj s * s ^ (1 / m + 1)) (Set.Ioi 0) volume)
    (hφ_L2 : MemLp (fun x : PosHalfLine ↦ (phiProjQuad φ_proj x.val : ℂ)) 2
      (besselMeasure1DSub (2 * (1 / m + 1) + 1)))
    (hA2 : IntegrableOn (fun k ↦ k ^ (2 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB2 : IntegrableOn (fun k ↦ k ^ (2 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    {r : ℝ} (hr : 0 < r) :
    abelRecoverPhiProjQuad m (phiShoreForward m ψ_proj φ_proj) r = phiProjQuad φ_proj r := by
  have hB2' : IntegrableOn (fun k ↦ k ^ ((1 / m + 1) + 1) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume :=
    hB2.congr_fun (fun k _ ↦ by
      dsimp only; rw [show (1 / m + 1) + 1 = 2 + 1 / m by ring]) measurableSet_Ioi
  have hrec := MeasureTheory.abel_recovery_of_even_cosine_hankel
    (ν := 1 / m + 1) (by linarith [one_div_pos.mpr hm]) (continuousOn_phiProjQuad_iff.mpr hφ_cont)
    ((integrableOn_phiProjQuad_iff m φ_proj).mpr hφ_int) hφ_L2 hB2' hr
  dsimp only at hrec
  have hΦ_eq : ∀ ξ : ℝ, shorelineEvenPhiScaled m (phiShoreForward m ψ_proj φ_proj) ξ =
      4 / Real.Gamma ((1 / m + 1) + 1) * ∫ k in Set.Ioi (0 : ℝ),
        k ^ ((1 / m + 1) + 1) * besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k *
          Real.cos (2 * Real.pi * k * ξ) := fun ξ ↦ by
    rw [shorelineEvenPhiScaled_def, evenPart_phiShoreForward hm ψ_proj φ_proj hA2 hB2,
      show 2 + 1 / m = (1 / m + 1) + 1 by ring]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
    rw [← bayFreq_def, show bayFreq m * k * (shorelinePeriodScale m * ξ) =
      (bayFreq m * shorelinePeriodScale m) * k * ξ by ring, bayFreq_mul_shorelinePeriodScale hm]
  rw [abelRecoverPhiProjQuad_eq_normalized hr]; simpa only [hΦ_eq] using hrec

/-- Exact Abel–cosine recovery of `φ_proj σ` from `phiShoreForward m ψ_proj φ_proj` for `0 < σ`. -/
theorem abelRecoverPhiProj_phiShoreForward {m : ℝ} (hm : 0 < m) {ψ_proj φ_proj : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ_proj (Set.Ioi 0))
    (hφ_int : IntegrableOn (fun s ↦ φ_proj s * s ^ (1 / m + 1)) (Set.Ioi 0) volume)
    (hφ_L2 : MemLp (fun x : PosHalfLine ↦ (phiProjQuad φ_proj x.val : ℂ)) 2
      (besselMeasure1DSub (2 * (1 / m + 1) + 1)))
    (hA2 : IntegrableOn (fun k ↦ k ^ (2 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB2 : IntegrableOn (fun k ↦ k ^ (2 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    {σ : ℝ} (hσ : 0 < σ) :
    abelRecoverPhiProj m (phiShoreForward m ψ_proj φ_proj) σ = φ_proj σ := by
  rw [abelRecoverPhiProj_apply,
    abelRecoverPhiProjQuad_phiShoreForward hm hφ_cont hφ_int hφ_L2 hA2 hB2 (Real.sqrt_pos.mpr hσ),
    phiProjQuad_apply, Real.sq_sqrt hσ.le]

private lemma besselHankelTransform2_congr_Ioi (ν : ℝ) {g₁ g₂ : ℝ → ℝ}
    (hg : ∀ r > 0, g₁ r = g₂ r) (k : ℝ) :
    besselHankelTransform2 ν g₁ k = besselHankelTransform2 ν g₂ k := by
  rw [besselHankelTransform2_def, besselHankelTransform2_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by rw [hg r (Set.mem_Ioi.mp hr)]

private lemma besselHankel_proj_congr (m : ℝ) {ψ₁ ψ₂ φ₁ φ₂ : ℝ → ℝ}
    (hψ : ∀ s > 0, ψ₁ s = ψ₂ s) (hφ : ∀ s > 0, φ₁ s = φ₂ s) (k : ℝ) :
    besselHankelTransform2 (1 / m) (psiProjQuad ψ₁) k =
        besselHankelTransform2 (1 / m) (psiProjQuad ψ₂) k ∧
      besselHankelTransform2 (1 / m + 1) (phiProjQuad φ₁) k =
        besselHankelTransform2 (1 / m + 1) (phiProjQuad φ₂) k :=
  ⟨besselHankelTransform2_congr_Ioi _ (fun r hr ↦ by simp [hψ (r ^ 2) (sq_pos_of_pos hr)]) k,
   besselHankelTransform2_congr_Ioi _ (fun r hr ↦ by simp [hφ (r ^ 2) (sq_pos_of_pos hr)]) k⟩

/-- Global equality of `psiForward` when the initial-line profiles agree on `(0, ∞)`. -/
theorem psiForward_congr_Ioi (m : ℝ) {ψ₁ ψ₂ φ₁ φ₂ : ℝ → ℝ}
    (hψ : ∀ s > 0, ψ₁ s = ψ₂ s) (hφ : ∀ s > 0, φ₁ s = φ₂ s) :
    psiForward m ψ₁ φ₁ = psiForward m ψ₂ φ₂ := by
  ext σ τ; rw [psiForward_eq_besselHankelTransform2, psiForward_eq_besselHankelTransform2]
  dsimp only; congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
  rcases besselHankel_proj_congr m hψ hφ k with ⟨h1, h2⟩; rw [h1, h2]

/-- Global equality of `phiForward` when the initial-line profiles agree on `(0, ∞)`. -/
theorem phiForward_congr_Ioi (m : ℝ) {ψ₁ ψ₂ φ₁ φ₂ : ℝ → ℝ}
    (hψ : ∀ s > 0, ψ₁ s = ψ₂ s) (hφ : ∀ s > 0, φ₁ s = φ₂ s) :
    phiForward m ψ₁ φ₁ = phiForward m ψ₂ φ₂ := by
  ext σ τ; rw [phiForward_eq_besselHankelTransform2, phiForward_eq_besselHankelTransform2]
  dsimp only; congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
  rcases besselHankel_proj_congr m hψ hφ k with ⟨h1, h2⟩; rw [h1, h2]

/-- Global equality of `psiShoreForward` when the initial-line profiles agree on `(0, ∞)`. -/
theorem psiShoreForward_congr_Ioi (m : ℝ) {ψ₁ ψ₂ φ₁ φ₂ : ℝ → ℝ}
    (hψ : ∀ s > 0, ψ₁ s = ψ₂ s) (hφ : ∀ s > 0, φ₁ s = φ₂ s) :
    psiShoreForward m ψ₁ φ₁ = psiShoreForward m ψ₂ φ₂ := by
  ext τ; rw [psiShoreForward_eq_besselHankelTransform2, psiShoreForward_eq_besselHankelTransform2]
  dsimp only; congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
  rcases besselHankel_proj_congr m hψ hφ k with ⟨h1, h2⟩; rw [h1, h2]

/-- Global equality of `phiShoreForward` when the initial-line profiles agree on `(0, ∞)`. -/
theorem phiShoreForward_congr_Ioi (m : ℝ) {ψ₁ ψ₂ φ₁ φ₂ : ℝ → ℝ}
    (hψ : ∀ s > 0, ψ₁ s = ψ₂ s) (hφ : ∀ s > 0, φ₁ s = φ₂ s) :
    phiShoreForward m ψ₁ φ₁ = phiShoreForward m ψ₂ φ₂ := by
  ext τ; rw [phiShoreForward_eq_besselHankelTransform2, phiShoreForward_eq_besselHankelTransform2]
  dsimp only; congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
  rcases besselHankel_proj_congr m hψ hφ k with ⟨h1, h2⟩; rw [h1, h2]

/-! ### 3. End-to-End Exact Tsunami Inverse Recovery from Shoreline Run-Up `R(t)` Alone -/

/-- Hodograph initial-line pressure `ψ_proj` recovered directly from shoreline run-up `R`. -/
def inverseRecoveredPsiProj (m : ℝ) (R : ℝ → ℝ) : ℝ → ℝ :=
  abelRecoverPsiProj m (recoveredPsiShore R)
theorem inverseRecoveredPsiProj_def (m : ℝ) (R : ℝ → ℝ) :
    inverseRecoveredPsiProj m R = abelRecoverPsiProj m (recoveredPsiShore R) := by rfl
@[simp, grind =] theorem inverseRecoveredPsiProj_apply (m : ℝ) (R : ℝ → ℝ) (σ : ℝ) :
    inverseRecoveredPsiProj m R σ =
      abelRecoverPsiProjQuad m (recoveredPsiShore R) (Real.sqrt σ) := by rfl
/-- Hodograph initial-line velocity `φ_proj` recovered directly from shoreline run-up `R`. -/
def inverseRecoveredPhiProj (m : ℝ) (R : ℝ → ℝ) : ℝ → ℝ :=
  abelRecoverPhiProj m (recoveredPhiShore R)
theorem inverseRecoveredPhiProj_def (m : ℝ) (R : ℝ → ℝ) :
    inverseRecoveredPhiProj m R = abelRecoverPhiProj m (recoveredPhiShore R) := by rfl
@[simp, grind =] theorem inverseRecoveredPhiProj_apply (m : ℝ) (R : ℝ → ℝ) (σ : ℝ) :
    inverseRecoveredPhiProj m R σ =
      abelRecoverPhiProjQuad m (recoveredPhiShore R) (Real.sqrt σ) := by rfl
/-- Full hodograph Bernoulli pressure field `ψ(σ, τ)` reconstructed solely from `(m, R)`. -/
def inverseRecoveredPsi (m : ℝ) (R : ℝ → ℝ) : ℝ → ℝ → ℝ :=
  psiForward m (inverseRecoveredPsiProj m R) (inverseRecoveredPhiProj m R)
theorem inverseRecoveredPsi_def (m : ℝ) (R : ℝ → ℝ) : inverseRecoveredPsi m R =
    psiForward m (inverseRecoveredPsiProj m R) (inverseRecoveredPhiProj m R) := by rfl
@[simp, grind =] theorem inverseRecoveredPsi_apply (m : ℝ) (R : ℝ → ℝ) (σ τ : ℝ) :
    inverseRecoveredPsi m R σ τ =
      psiForward m (inverseRecoveredPsiProj m R) (inverseRecoveredPhiProj m R) σ τ := by rfl
/-- Full hodograph flow velocity field `φ(σ, τ)` reconstructed solely from `(m, R)`. -/
def inverseRecoveredPhi (m : ℝ) (R : ℝ → ℝ) : ℝ → ℝ → ℝ :=
  phiForward m (inverseRecoveredPsiProj m R) (inverseRecoveredPhiProj m R)
theorem inverseRecoveredPhi_def (m : ℝ) (R : ℝ → ℝ) : inverseRecoveredPhi m R =
    phiForward m (inverseRecoveredPsiProj m R) (inverseRecoveredPhiProj m R) := by rfl
@[simp, grind =] theorem inverseRecoveredPhi_apply (m : ℝ) (R : ℝ → ℝ) (σ τ : ℝ) :
    inverseRecoveredPhi m R σ τ =
      phiForward m (inverseRecoveredPsiProj m R) (inverseRecoveredPhiProj m R) σ τ := by rfl
/-- Hodograph initial curve `γ(σ)` solving `γ(σ) = -φ(σ, γ(σ))` reconstructed from `(m, R)`. -/
def inverseRecoveredCurve (m : ℝ) (R : ℝ → ℝ) : ℝ → ℝ := initialCurve (inverseRecoveredPhi m R)
theorem inverseRecoveredCurve_def (m : ℝ) (R : ℝ → ℝ) :
    inverseRecoveredCurve m R = initialCurve (inverseRecoveredPhi m R) := by rfl
@[simp, grind =] theorem inverseRecoveredCurve_apply (m : ℝ) (R : ℝ → ℝ) (σ : ℝ) :
    inverseRecoveredCurve m R σ = initialCurve (inverseRecoveredPhi m R) σ := by rfl
/-- Physical initial spatial coordinate `x(σ)` reconstructed solely from `(m, R)`. -/
def inverseRecoveredX (m : ℝ) (R : ℝ → ℝ) (σ : ℝ) : ℝ :=
  recoveredInitialX (inverseRecoveredPsi m R) (inverseRecoveredPhi m R)
    (inverseRecoveredCurve m R) σ
theorem inverseRecoveredX_def (m : ℝ) (R : ℝ → ℝ) : inverseRecoveredX m R =
    recoveredInitialX (inverseRecoveredPsi m R) (inverseRecoveredPhi m R)
      (inverseRecoveredCurve m R) := by rfl
@[simp, grind =] theorem inverseRecoveredX_apply (m : ℝ) (R : ℝ → ℝ) (σ : ℝ) :
    inverseRecoveredX m R σ = recoveredInitialX (inverseRecoveredPsi m R)
      (inverseRecoveredPhi m R) (inverseRecoveredCurve m R) σ := by rfl
/-- Physical initial water displacement `η₀` reconstructed solely from `(m, R)`. -/
def inverseRecoveredEta0 (m : ℝ) (R : ℝ → ℝ) (σ : ℝ) : ℝ :=
  recoveredInitialEta (inverseRecoveredPsi m R) (inverseRecoveredPhi m R)
    (inverseRecoveredCurve m R) σ
theorem inverseRecoveredEta0_def (m : ℝ) (R : ℝ → ℝ) : inverseRecoveredEta0 m R =
    recoveredInitialEta (inverseRecoveredPsi m R) (inverseRecoveredPhi m R)
      (inverseRecoveredCurve m R) := by rfl
@[simp, grind =] theorem inverseRecoveredEta0_apply (m : ℝ) (R : ℝ → ℝ) (σ : ℝ) :
    inverseRecoveredEta0 m R σ = recoveredInitialEta (inverseRecoveredPsi m R)
      (inverseRecoveredPhi m R) (inverseRecoveredCurve m R) σ := by rfl
/-- Physical initial flow velocity `u₀` reconstructed solely from `(m, R)`. -/
def inverseRecoveredU0 (m : ℝ) (R : ℝ → ℝ) (σ : ℝ) : ℝ :=
  recoveredInitialU (inverseRecoveredPhi m R) (inverseRecoveredCurve m R) σ
theorem inverseRecoveredU0_def (m : ℝ) (R : ℝ → ℝ) : inverseRecoveredU0 m R =
    recoveredInitialU (inverseRecoveredPhi m R) (inverseRecoveredCurve m R) := by rfl
@[simp, grind =] theorem inverseRecoveredU0_apply (m : ℝ) (R : ℝ → ℝ) (σ : ℝ) :
    inverseRecoveredU0 m R σ =
      recoveredInitialU (inverseRecoveredPhi m R) (inverseRecoveredCurve m R) σ := by rfl

private lemma runupFromShoreFields_recoveredShore {R : ℝ → ℝ}
    (hbij : Function.Bijective (tauFromRunup R)) (t : ℝ) :
    runupFromShoreFields (recoveredPsiShore R) (recoveredPhiShore R) t = R t := by
  have hex : ∃ τ, τ + recoveredPhiShore R τ = t :=
    ⟨tauFromRunup R t, by rw [← (timeFromDelayedShore_eq_add_recoveredPhiShore hbij _).1,
      (timeFromDelayedShore_spec hbij).2 t]⟩
  have hdel_eq : delayedShoreFromTime (recoveredPhiShore R) t = tauFromRunup R t := by
    classical
    rw [delayedShoreFromTime_def]
    have hd : @dite ℝ (∃ τ, τ + recoveredPhiShore R τ = t) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) = Classical.choose hex := by split_ifs; rfl
    rw [hd]
    have htime : timeFromDelayedShore R (Classical.choose hex) = t :=
      (timeFromDelayedShore_eq_add_recoveredPhiShore hbij _).1.trans (Classical.choose_spec hex)
    exact (((timeFromDelayedShore_spec hbij).1 _).symm).trans (by rw [htime])
  rw [runupFromShoreFields_def, hdel_eq, recoveredPsiShore_tauFromRunup hbij t,
    recoveredPhiShore_tauFromRunup hbij t, psiShoreFromRunup_sub_sq_phiShoreFromRunup]

/-- Exactness of hodograph initial-line recovery from vertical shoreline run-up `R(t)`:
`inverseRecoveredPsiProj m R` and `inverseRecoveredPhiProj m R` recover `(ψ_proj, φ_proj)` on
`(0, ∞)`, reconstruct `(ψ, φ)` and the shoreline traces, and reproduce `R(t)` identically. -/
theorem inverseRecoveredProj_reproduces_runup {m : ℝ} (hm : 0 < m) {R ψ_proj φ_proj : ℝ → ℝ}
    (hR : AnalyticOnNhd ℝ R Set.univ) (hbij : Function.Bijective (tauFromRunup R))
    (hjac : ∀ t, 0 < 1 + deriv (deriv R) t)
    (hfit : ∀ t, psiShoreFromRunup R t = psiShoreForward m ψ_proj φ_proj (tauFromRunup R t))
    (hψ_cont : ContinuousOn ψ_proj (Set.Ioi 0)) (hφ_cont : ContinuousOn φ_proj (Set.Ioi 0))
    (hψ_int : IntegrableOn (fun s ↦ ψ_proj s * s ^ (1 / m)) (Set.Ioi 0) volume)
    (hφ_int : IntegrableOn (fun s ↦ φ_proj s * s ^ (1 / m + 1)) (Set.Ioi 0) volume)
    (hψ_L2 : MemLp (fun x : PosHalfLine ↦ (psiProjQuad ψ_proj x.val : ℂ)) 2
      (besselMeasure1DSub (2 * (1 / m) + 1)))
    (hφ_L2 : MemLp (fun x : PosHalfLine ↦ (phiProjQuad φ_proj x.val : ℂ)) 2
      (besselMeasure1DSub (2 * (1 / m + 1) + 1)))
    (hA1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hA2 : IntegrableOn (fun k ↦ k ^ (2 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    (hB2 : IntegrableOn (fun k ↦ k ^ (2 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume) :
    (∀ σ > 0, inverseRecoveredPsiProj m R σ = ψ_proj σ ∧
      inverseRecoveredPhiProj m R σ = φ_proj σ) ∧
      (inverseRecoveredPsi m R = psiForward m ψ_proj φ_proj ∧
        inverseRecoveredPhi m R = phiForward m ψ_proj φ_proj) ∧
      (psiShoreForward m (inverseRecoveredPsiProj m R) (inverseRecoveredPhiProj m R) =
          recoveredPsiShore R ∧
        phiShoreForward m (inverseRecoveredPsiProj m R) (inverseRecoveredPhiProj m R) =
          recoveredPhiShore R) ∧
      (∀ t, runupFromShoreFields
        (psiShoreForward m (inverseRecoveredPsiProj m R) (inverseRecoveredPhiProj m R))
        (phiShoreForward m (inverseRecoveredPsiProj m R) (inverseRecoveredPhiProj m R)) t = R t) :=
by
  have hrec_psi := funext (recoveredPsiShore_eq_psiShoreForward hbij hfit)
  have hrec_phi :=
    funext (recoveredPhiShore_eq_phiShoreForward hm hR hbij hjac hfit hA1 hA2 hB1 hB2)
  have hproj_psi : ∀ σ > 0, inverseRecoveredPsiProj m R σ = ψ_proj σ := fun σ hσ ↦ by
    rw [inverseRecoveredPsiProj_def, hrec_psi]
    exact abelRecoverPsiProj_psiShoreForward hm hψ_cont hψ_int hψ_L2 hA1 hB1 hσ
  have hproj_phi : ∀ σ > 0, inverseRecoveredPhiProj m R σ = φ_proj σ := fun σ hσ ↦ by
    rw [inverseRecoveredPhiProj_def, hrec_phi]
    exact abelRecoverPhiProj_phiShoreForward hm hφ_cont hφ_int hφ_L2 hA2 hB2 hσ
  have hpsi_shore := (psiShoreForward_congr_Ioi m hproj_psi hproj_phi).trans hrec_psi.symm
  have hphi_shore := (phiShoreForward_congr_Ioi m hproj_psi hproj_phi).trans hrec_phi.symm
  refine ⟨fun σ hσ ↦ ⟨hproj_psi σ hσ, hproj_phi σ hσ⟩,
    ⟨(inverseRecoveredPsi_def m R).trans (psiForward_congr_Ioi m hproj_psi hproj_phi),
      (inverseRecoveredPhi_def m R).trans (phiForward_congr_Ioi m hproj_psi hproj_phi)⟩,
    ⟨hpsi_shore, hphi_shore⟩, fun t ↦ ?_⟩
  rw [hpsi_shore, hphi_shore]; exact runupFromShoreFields_recoveredShore hbij t

/-- Full exact tsunami inverse recovery theorem: from the real-analytic non-breaking vertical
shoreline run-up `R(t)` alone, the Abel–cosine and Carrier–Greenspan recovery operators reconstruct
`(ψ_proj, φ_proj)` on `(0, ∞)`, reproduce `(ψ, φ)` and `R(t)`, and recover `γ(σ) = -u₀(x)`, `x`,
`η₀(x)`, and `u₀(x)` at every `x ∈ X₀` without Taylor projection error. -/
theorem exact_tsunami_inverse_recovery {m : ℝ} (hm : 0 < m)
    {R ψ_proj φ_proj η₀ u₀ : ℝ → ℝ} {η u : ℝ → ℝ → ℝ} {X₀ : Set ℝ}
    (hR : AnalyticOnNhd ℝ R Set.univ) (hbij : Function.Bijective (tauFromRunup R))
    (hjac : ∀ t, 0 < 1 + deriv (deriv R) t)
    (hfit : ∀ t, psiShoreFromRunup R t = psiShoreForward m ψ_proj φ_proj (tauFromRunup R t))
    (hψ_cont : ContinuousOn ψ_proj (Set.Ioi 0)) (hφ_cont : ContinuousOn φ_proj (Set.Ioi 0))
    (hψ_int : IntegrableOn (fun s ↦ ψ_proj s * s ^ (1 / m)) (Set.Ioi 0) volume)
    (hφ_int : IntegrableOn (fun s ↦ φ_proj s * s ^ (1 / m + 1)) (Set.Ioi 0) volume)
    (hψ_L2 : MemLp (fun x : PosHalfLine ↦ (psiProjQuad ψ_proj x.val : ℂ)) 2
      (besselMeasure1DSub (2 * (1 / m) + 1)))
    (hφ_L2 : MemLp (fun x : PosHalfLine ↦ (phiProjQuad φ_proj x.val : ℂ)) 2
      (besselMeasure1DSub (2 * (1 / m + 1) + 1)))
    (hA1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hA2 : IntegrableOn (fun k ↦ k ^ (2 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hA4 : IntegrableOn (fun k ↦ k ^ (4 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    (hB2 : IntegrableOn (fun k ↦ k ^ (2 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    (hB4 : IntegrableOn (fun k ↦ k ^ (4 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    (hwet : ∀ x ∈ X₀, 0 < x + η₀ x)
    (hnonbreak : ∀ σ > 0, ∀ τ, 0 < 1 + deriv (fun τ' ↦ phiForward m ψ_proj φ_proj σ τ') τ)
    (hic : SatisfiesInitialConditionsOn η u η₀ u₀ X₀)
    (hlink : ∀ x ∈ X₀,
      phiForward m ψ_proj φ_proj (cgtForward η u (x, 0)).1 (cgtForward η u (x, 0)).2 = u x 0 ∧
        psiForward m ψ_proj φ_proj (cgtForward η u (x, 0)).1 (cgtForward η u (x, 0)).2 =
          psiFromPhys η u x 0) :
    (∀ σ > 0, inverseRecoveredPsiProj m R σ = ψ_proj σ ∧
      inverseRecoveredPhiProj m R σ = φ_proj σ) ∧
      (inverseRecoveredPsi m R = psiForward m ψ_proj φ_proj ∧
        inverseRecoveredPhi m R = phiForward m ψ_proj φ_proj) ∧
      (∀ t, runupFromShoreFields
        (psiShoreForward m (inverseRecoveredPsiProj m R) (inverseRecoveredPhiProj m R))
        (phiShoreForward m (inverseRecoveredPsiProj m R) (inverseRecoveredPhiProj m R)) t = R t) ∧
      (∀ x ∈ X₀, let σ := x + η₀ x
        inverseRecoveredCurve m R σ = -u₀ x ∧ inverseRecoveredX m R σ = x ∧
          inverseRecoveredEta0 m R σ = η₀ x ∧ inverseRecoveredU0 m R σ = u₀ x) := by
  rcases inverseRecoveredProj_reproduces_runup hm hR hbij hjac hfit hψ_cont hφ_cont
      hψ_int hφ_int hψ_L2 hφ_L2 hA1 hA2 hB1 hB2 with ⟨hproj, ⟨hpsi_eq, hphi_eq⟩, _, hrunup⟩
  refine ⟨hproj, ⟨hpsi_eq, hphi_eq⟩, hrunup, fun x hx ↦ ?_⟩
  have hφ_diff : ∀ σ ∈ (fun y ↦ y + η₀ y) '' X₀,
      Differentiable ℝ (fun τ ↦ phiForward m ψ_proj φ_proj σ τ) := by
    rintro _ ⟨y, hy, rfl⟩ τ
    have hcd := contDiffAt_phiForward hm ψ_proj φ_proj hA2 hA4 hB2 hB4 (hwet y hy) τ
    simpa [Function.comp_def] using
      (hcd.differentiableAt one_ne_zero).comp τ (hasFDerivAt_prodMk_right _ τ).differentiableAt
  have hderiv : ∀ σ ∈ (fun y ↦ y + η₀ y) '' X₀,
      ∀ τ, 0 < 1 + deriv (fun τ' ↦ phiForward m ψ_proj φ_proj σ τ') τ := by
    rintro _ ⟨y, hy, rfl⟩ τ; exact hnonbreak (y + η₀ y) (hwet y hy) τ
  have hrec_ic := recover_initialConditions_of_deriv_pos hic hlink hφ_diff hderiv hx
  dsimp only at hrec_ic ⊢
  rw [inverseRecoveredCurve_apply, inverseRecoveredX_apply, inverseRecoveredEta0_apply,
    inverseRecoveredU0_apply, inverseRecoveredCurve_def, hpsi_eq, hphi_eq]
  exact hrec_ic

/-! ### 4. Gaussian Shoreline Real-Analyticity and Joint Non-Vacuity Witness -/

private lemma integrableOn_gaussian_shore_trig {a p : ℝ} (ha : 0 < a) (hp : -1 < p)
    (c freq τ : ℝ) {trig : ℝ → ℝ} (htrig_cont : Continuous trig)
    (htrig_bd : ∀ θ : ℝ, |trig θ| ≤ 1) :
    IntegrableOn (fun k : ℝ ↦ c * (k ^ p * Real.exp (-k ^ 2 / a) * trig (freq * k * τ)))
      (Set.Ioi 0) volume := by
  have hdom := (integrableOn_rpow_mul_exp_neg_mul_sq (inv_pos.mpr ha) hp).const_mul |c|
  have hmeas : AEStronglyMeasurable
      (fun k : ℝ ↦ c * (k ^ p * Real.exp (-k ^ 2 / a) * trig (freq * k * τ)))
      (volume.restrict (Set.Ioi 0)) :=
    ((measurable_id.pow_const p).mul
      (Real.continuous_exp.measurable.comp ((measurable_id.pow_const 2).neg.div_const a)) |>.mul
      (htrig_cont.measurable.comp ((measurable_const.mul measurable_id).mul_const τ)) |>.const_mul
        c).aestronglyMeasurable
  refine hdom.mono' hmeas ?_; filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hk0 : 0 < k := Set.mem_Ioi.mp hk
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hk0 p),
    abs_of_pos (Real.exp_pos _), show -k ^ 2 / a = -a⁻¹ * k ^ 2 by ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg hk0.le p) (Real.exp_pos _).le)
      (htrig_bd _)) (abs_nonneg c)

/-- Global real-analyticity on `ℝ` of `psiShoreForward` for Gaussian initial-line profiles. -/
theorem analyticOnNhd_psiShoreForward_gaussian {m a : ℝ} (hm : 0 < m) (ha : 0 < a) (ε₁ ε₂ : ℝ) :
    AnalyticOnNhd ℝ
      (psiShoreForward m (gaussianHodographProfile ε₁ a) (gaussianHodographProfile ε₂ a))
      Set.univ := by
  set freq := Real.sqrt (m / (m + 1)); set pref := 4 / Real.Gamma (1 + 1 / m)
  set c₁ := ε₁ / (2 * a ^ (1 / m + 1)); set c₂ := freq * ε₂ / (2 * a ^ (1 / m + 2))
  have h2m : 0 < 2 / m := div_pos two_pos hm
  have hcos_int := fun τ ↦ integrableOn_gaussian_shore_trig ha (by linarith : -1 < 1 + 2 / m)
    c₁ freq τ Real.continuous_cos Real.abs_cos_le_one
  have hsin_int := fun τ ↦ integrableOn_gaussian_shore_trig ha (by linarith : -1 < 2 + 2 / m)
    c₂ freq τ Real.continuous_sin Real.abs_sin_le_one
  have hfun : psiShoreForward m (gaussianHodographProfile ε₁ a) (gaussianHodographProfile ε₂ a) =
      fun τ ↦ pref * (c₁ * (∫ k in Set.Ioi (0 : ℝ),
          k ^ (1 + 2 / m) * Real.exp (-k ^ 2 / a) * Real.cos (freq * k * τ)) -
        c₂ * (∫ k in Set.Ioi (0 : ℝ),
          k ^ (2 + 2 / m) * Real.exp (-k ^ 2 / a) * Real.sin (freq * k * τ))) := by
    ext τ; rw [psiShoreForward_eq_besselHankelTransform2]; dsimp only; congr 1
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hcos_int τ) (hsin_int τ)]
    refine setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ ?_
    have hk0 : 0 < k := Set.mem_Ioi.mp hk
    rw [besselHankelTransform2_psiProjQuad_gaussian hm ha ε₁ hk0,
      besselHankelTransform2_phiProjQuad_gaussian hm ha ε₂ hk0]
    have hp1 : k ^ (1 + 1 / m) * k ^ (1 / m) = k ^ (1 + 2 / m) := by
      rw [← Real.rpow_add hk0, show 1 + 1 / m + 1 / m = 1 + 2 / m by ring]
    have hp2 : k ^ (1 + 1 / m) * k ^ (1 / m + 1) = k ^ (2 + 2 / m) := by
      rw [← Real.rpow_add hk0, show 1 + 1 / m + (1 / m + 1) = 2 + 2 / m by ring]
    dsimp only [c₁, c₂]
    calc k ^ (1 + 1 / m) * (ε₁ * (k ^ (1 / m) / (2 * a ^ (1 / m + 1)) * Real.exp (-k ^ 2 / a)) *
            Real.cos (freq * k * τ) - freq * (ε₂ * (k ^ (1 / m + 1) / (2 * a ^ (1 / m + 2)) *
              Real.exp (-k ^ 2 / a))) * Real.sin (freq * k * τ))
        = ε₁ / (2 * a ^ (1 / m + 1)) * ((k ^ (1 + 1 / m) * k ^ (1 / m)) *
            Real.exp (-k ^ 2 / a) * Real.cos (freq * k * τ)) - freq * ε₂ / (2 * a ^ (1 / m + 2)) *
            ((k ^ (1 + 1 / m) * k ^ (1 / m + 1)) * Real.exp (-k ^ 2 / a) *
              Real.sin (freq * k * τ)) := by ring
      _ = _ := by rw [hp1, hp2]
  rw [hfun]
  have hcos_anal := analyticOnNhd_integral_rpow_exp_neg_sq_mul_cos ha
    (by linarith : -1 < 1 + 2 / m) freq
  have hsin_anal := analyticOnNhd_integral_rpow_exp_neg_sq_mul_sin ha
    (by linarith : -1 < 2 + 2 / m) freq
  exact fun τ hτ ↦ analyticAt_const.mul
    ((analyticAt_const.mul (hcos_anal τ hτ)).sub (analyticAt_const.mul (hsin_anal τ hτ)))

/-- Global real-analyticity on `ℝ` of `phiShoreForward` for Gaussian initial-line profiles. -/
theorem analyticOnNhd_phiShoreForward_gaussian {m a : ℝ} (hm : 0 < m) (ha : 0 < a) (ε₁ ε₂ : ℝ) :
    AnalyticOnNhd ℝ
      (phiShoreForward m (gaussianHodographProfile ε₁ a) (gaussianHodographProfile ε₂ a))
      Set.univ := by
  have hm_inv : 0 < 1 / m := one_div_pos.mpr hm
  have hA := fun p (hp : 0 ≤ p) ↦
    integrableOn_rpow_abs_besselHankelTransform2_psiProjQuad_gaussian hm ha hp ε₁
  have hB := fun p (hp : 0 ≤ p) ↦
    integrableOn_rpow_abs_besselHankelTransform2_phiProjQuad_gaussian hm ha hp ε₂
  rw [funext (phiShoreForward_eq_neg_deriv_psiShoreForward hm _ _
    (hA (1 + 1 / m) (by linarith)) (hA (2 + 1 / m) (by linarith))
    (hB (1 + 1 / m) (by linarith)) (hB (2 + 1 / m) (by linarith)))]
  exact fun τ hτ ↦ ((analyticOnNhd_psiShoreForward_gaussian hm ha ε₁ ε₂).deriv τ hτ).neg

/-- Joint intended-domain non-vacuity witness: for every `0 < m` and `0 < a`, there exist positive
Gaussian amplitudes `ε₁ > 0` and `ε₂ > 0` generating a classical globally non-breaking `C¹`
shallow-water tsunami wave `(η, u)` on open `Ω_wet` with `η₀ ≠ 0`, `u₀ ≠ 0`, and globally
real-analytic shoreline run-up `R(t)` satisfying both shoreline separation and exact inverse
recovery. -/
theorem exists_analytic_nonbreaking_tsunami_inverse_witness {m a : ℝ} (hm : 0 < m) (ha : 0 < a) :
    ∃ ε₁ > 0, ∃ ε₂ > 0,
      let ψ_proj := gaussianHodographProfile ε₁ a; let φ_proj := gaussianHodographProfile ε₂ a
      let ψ := psiForward m ψ_proj φ_proj; let φ := phiForward m ψ_proj φ_proj
      let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1}; let Ω_wet : Set (ℝ × ℝ) := cgtInverse ψ φ '' U
      let η := physicalEtaFromHodograph ψ φ; let u := physicalUFromHodograph ψ φ
      let X₀ : Set ℝ := {x : ℝ | (x, 0) ∈ Ω_wet}
      let η₀ : ℝ → ℝ := fun x ↦ η x 0; let u₀ : ℝ → ℝ := fun x ↦ u x 0
      let R := runupFromShoreFields
        (psiShoreForward m ψ_proj φ_proj) (phiShoreForward m ψ_proj φ_proj)
      IsOpen Ω_wet ∧ ContDiffOn ℝ 1 (Function.uncurry η) Ω_wet ∧
        ContDiffOn ℝ 1 (Function.uncurry u) Ω_wet ∧
        SatisfiesShallowWaterOn m η u Ω_wet ∧ SatisfiesInitialConditionsOn η u η₀ u₀ X₀ ∧
        Set.InjOn (cgtInverse ψ φ) U ∧ (∀ p ∈ Ω_wet, 0 < p.1 + η p.1 p.2) ∧
        (∀ σ > 0, ∀ τ : ℝ, 1 / 2 ≤ cgtInverseJacobian ψ φ σ τ) ∧
        ((∃ x ∈ X₀, η₀ x ≠ 0) ∧ (∃ x ∈ X₀, u₀ x ≠ 0)) ∧
        AnalyticOnNhd ℝ R Set.univ ∧ Function.Bijective (tauFromRunup R) ∧
        (∀ t, 0 < 1 + deriv (deriv R) t) ∧
        (∀ τ, evenPart (recoveredPsiShore R) τ = psiShoreForward m ψ_proj 0 τ ∧
          oddPart (recoveredPsiShore R) τ = psiShoreForward m 0 φ_proj τ) ∧
        (∀ σ > 0, inverseRecoveredPsiProj m R σ = ψ_proj σ ∧
          inverseRecoveredPhiProj m R σ = φ_proj σ) ∧
        (∀ x ∈ X₀, let σ := x + η₀ x
          inverseRecoveredCurve m R σ = -u₀ x ∧ inverseRecoveredX m R σ = x ∧
            inverseRecoveredEta0 m R σ = η₀ x ∧ inverseRecoveredU0 m R σ = u₀ x) := by
  obtain ⟨ε₁, hε₁_pos, ε₂, hε₂_pos, _, hφ_cd, _, hpt, hinj, hΩ_open, hη_cd, hu_cd,
    hprops_Ω, hswe, hic_on, hnondeg⟩ := exists_nonbreaking_gaussian_tsunami_wave hm ha
  refine ⟨ε₁, hε₁_pos, ε₂, hε₂_pos, ?_⟩; dsimp only
  set ψ_proj := gaussianHodographProfile ε₁ a; set φ_proj := gaussianHodographProfile ε₂ a
  set ψ := psiForward m ψ_proj φ_proj; set φ := phiForward m ψ_proj φ_proj
  set U : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1}; set Ω_wet : Set (ℝ × ℝ) := cgtInverse ψ φ '' U
  set η := physicalEtaFromHodograph ψ φ; set u := physicalUFromHodograph ψ φ
  set X₀ : Set ℝ := {x : ℝ | (x, 0) ∈ Ω_wet}
  set η₀ : ℝ → ℝ := fun x ↦ η x 0; set u₀ : ℝ → ℝ := fun x ↦ u x 0
  set ψ_shore := psiShoreForward m ψ_proj φ_proj; set φ_shore := phiShoreForward m ψ_proj φ_proj
  set R : ℝ → ℝ := runupFromShoreFields ψ_shore φ_shore
  have hm_inv : 0 < 1 / m := one_div_pos.mpr hm
  have hA := fun p (hp : 0 ≤ p) ↦
    integrableOn_rpow_abs_besselHankelTransform2_psiProjQuad_gaussian hm ha hp ε₁
  have hB := fun p (hp : 0 ≤ p) ↦
    integrableOn_rpow_abs_besselHankelTransform2_phiProjQuad_gaussian hm ha hp ε₂
  have hA1 := hA (1 + 1 / m) (by linarith); have hA2 := hA (2 + 1 / m) (by linarith)
  have hA4 := hA (4 + 1 / m) (by linarith); have hB1 := hB (1 + 1 / m) (by linarith)
  have hB2 := hB (2 + 1 / m) (by linarith); have hB4 := hB (4 + 1 / m) (by linarith)
  have hψ_shore_anal := analyticOnNhd_psiShoreForward_gaussian hm ha ε₁ ε₂
  have hφ_shore_anal := analyticOnNhd_phiShoreForward_gaussian hm ha ε₁ ε₂
  have hrel_shore := phiShoreForward_eq_neg_deriv_psiShoreForward hm ψ_proj φ_proj hA1 hA2 hB1 hB2
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hφ_slice_diff : ∀ σ > 0, Differentiable ℝ (fun τ ↦ φ σ τ) := fun σ hσ τ ↦ by
    have hd := ((hφ_cd (σ, τ) hσ).contDiffAt (hU_open.mem_nhds hσ)).differentiableAt one_ne_zero
    simpa [Function.comp_def] using hd.comp τ (hasFDerivAt_prodMk_right σ τ).differentiableAt
  have hlin : ∀ τ : ℝ, HasDerivAt (fun y : ℝ ↦ (3 / 4) * y) (3 / 4) τ := fun τ ↦ by
    simpa [mul_one] using (hasDerivAt_id' τ).const_mul (3 / 4 : ℝ)
  have hcoerc_shore : ∃ δ > 0, ∀ τ, δ ≤ 1 + deriv φ_shore τ := by
    have hg_mono : Monotone (fun τ ↦ τ + φ_shore τ - (3 / 4) * τ) := fun τ₁ τ₂ hle ↦ by
      have hσ_ineq : ∀ σ : ℝ, 0 < σ →
          τ₁ + φ σ τ₁ - (3 / 4) * τ₁ ≤ τ₂ + φ σ τ₂ - (3 / 4) * τ₂ := fun σ hσ ↦ by
        have hdiff_s : Differentiable ℝ (fun y ↦ y + φ σ y - (3 / 4) * y) := fun y ↦
          ((differentiableAt_id.add (hφ_slice_diff σ hσ y)).sub
            (differentiableAt_id.const_mul (3 / 4)))
        refine monotone_of_deriv_nonneg hdiff_s (fun τ ↦ ?_) hle
        linarith [(((hasDerivAt_id' τ).fun_add ((hφ_slice_diff σ hσ τ).hasDerivAt)).fun_sub
          (hlin τ)).deriv, (hpt σ hσ τ).2.2.2]
      have ht := fun τ ↦ (tendsto_const_nhds (x := τ)).add
        (tendsto_phiForward_nhdsWithin_zero hm ψ_proj φ_proj hA2 hB2 τ) |>.sub
          (tendsto_const_nhds (x := (3 / 4) * τ))
      exact le_of_tendsto_of_tendsto (ht τ₁) (ht τ₂)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun σ hσ ↦ hσ_ineq σ hσ)
    refine ⟨3 / 4, by norm_num, fun τ ↦ ?_⟩
    linarith [hg_mono.deriv_nonneg (x := τ), (((hasDerivAt_id' τ).fun_add
      ((hφ_shore_anal τ (mem_univ τ)).differentiableAt.hasDerivAt)).fun_sub (hlin τ)).deriv]
  rcases analyticRunup_of_hodographShoreFields hψ_shore_anal hφ_shore_anal hrel_shore
      hcoerc_shore with ⟨_, _, _, _, hR_anal, _, _, htau_bij, hrec_psi, _, hjac_R⟩
  have hfit : ∀ t, psiShoreFromRunup R t = ψ_shore (tauFromRunup R t) := fun t ↦ by
    rw [← recoveredPsiShore_tauFromRunup htau_bij t, hrec_psi (tauFromRunup R t)]
  rcases shoreline_separation_from_analytic_runup hm hR_anal htau_bij hjac_R hfit hA1 hB1 with
    ⟨_, _, _, heven_sep, hodd_sep⟩
  have hwet : ∀ x ∈ X₀, 0 < x + η₀ x := fun x hx ↦ (hprops_Ω (x, 0) hx).2.2
  have hnonbreak : ∀ σ > 0, ∀ τ, 0 < 1 + deriv (fun τ' ↦ φ σ τ') τ := fun σ hσ τ ↦ by
    linarith [(hpt σ hσ τ).2.2.2]
  have hlink : ∀ x ∈ X₀,
      φ (cgtForward η u (x, 0)).1 (cgtForward η u (x, 0)).2 = u x 0 ∧
        ψ (cgtForward η u (x, 0)).1 (cgtForward η u (x, 0)).2 = psiFromPhys η u x 0 := by
    intro x hx; rw [(hprops_Ω (x, 0) hx).1]; set q := cgtInverseOnWet ψ φ (x, 0)
    have hu_val : u x 0 = φ q.1 q.2 := rfl
    have hη_val : η x 0 = ψ q.1 q.2 - φ q.1 q.2 ^ 2 / 2 := etaFromHodograph_def ψ φ q.1 q.2
    exact ⟨hu_val.symm, by rw [psiFromPhys_def, hu_val, hη_val]; ring⟩
  rcases exact_tsunami_inverse_recovery hm hR_anal htau_bij hjac_R hfit
      (continuousOn_gaussianHodographProfile ε₁ a) (continuousOn_gaussianHodographProfile ε₂ a)
      (integrableOn_gaussianHodographProfile_mul_rpow ha (by linarith) ε₁)
      (integrableOn_gaussianHodographProfile_mul_rpow ha (by linarith) ε₂)
      (memLp_psiProjQuad_gaussian hm ha ε₁) (memLp_phiProjQuad_gaussian hm ha ε₂)
      hA1 hA2 hA4 hB1 hB2 hB4 hwet hnonbreak hic_on hlink with
    ⟨hproj_rec, _, _, hphys_rec⟩
  exact ⟨hΩ_open, hη_cd, hu_cd, hswe, hic_on, hinj, fun p hp ↦ (hprops_Ω p hp).2.2,
    fun σ hσ τ ↦ (hpt σ hσ τ).2.2.1, hnondeg, hR_anal, htau_bij, hjac_R,
    fun τ ↦ ⟨heven_sep τ, hodd_sep τ⟩, hproj_rec, hphys_rec⟩

end Papers.arxiv_2502_07793
