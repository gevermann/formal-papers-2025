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

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2502_07793.FourierBessel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2502_07793.BesselKernelCalculus

/-!
# Shoreline Fourier–Bessel Limits, Velocity–Pressure Identity, and Even/Odd Separation

Formalizes the shoreline (`σ → 0⁺`) Fourier–Bessel representations (`\eqref{psistep2}`,
`\eqref{phistep2}`), the shoreline velocity–pressure identity (`\eqref{derivativeatshore}`,
Proposition 1), and the even/odd temporal separation of initial conditions at the shoreline
(`\eqref{eq:separ}`, Proposition 2) in Sections 3–4 of Alexei Rybkin, Oleksandr Bobrovnikov, Noah
Palmer, Daniel Abramowicz, and Efim Pelinovsky, *Separation of the initial conditions in the
inverse problem for 1D non-linear tsunami wave run-up theory* (`arXiv:2502.07793`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2502_07793.psiShoreForward`, `Papers.arxiv_2502_07793.phiShoreForward`,
  `Papers.arxiv_2502_07793.tendsto_psiForward_nhdsWithin_zero`,
  `Papers.arxiv_2502_07793.tendsto_phiForward_nhdsWithin_zero`.
* `Papers.arxiv_2502_07793.hasDerivAt_psiShoreForward`,
  `Papers.arxiv_2502_07793.phiShoreForward_eq_neg_deriv_psiShoreForward`,
  `Papers.arxiv_2502_07793.hasDerivAt_phiShoreForward`,
  `Papers.arxiv_2502_07793.abs_deriv_phiShoreForward_le`.
* `Papers.arxiv_2502_07793.evenPart`, `Papers.arxiv_2502_07793.oddPart`,
  `Papers.arxiv_2502_07793.evenPart_psiShoreForward`,
  `Papers.arxiv_2502_07793.oddPart_psiShoreForward`,
  `Papers.arxiv_2502_07793.evenPart_phiShoreForward`,
  `Papers.arxiv_2502_07793.oddPart_phiShoreForward`.

## Source correspondence & errata

Corresponds to Section 3 (lines 250–260) and Section 4 (lines 273–322) of
`file_v6.tex` (`arXiv:2502.07793`). Source discrepancies: None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2502_07793

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Nat Real

/-! ### 1. Shoreline Fourier–Bessel Representations and `σ → 0⁺` Limits -/

/-- Shoreline (`σ = 0`) Fourier–Bessel hodograph pressure representation `ψ(0, τ)`. -/
def psiShoreForward (m : ℝ) (ψ_proj φ_proj : ℝ → ℝ) (τ : ℝ) : ℝ :=
  let ω := Real.sqrt (m / (m + 1))
  4 / Real.Gamma (1 + 1 / m) * ∫ k in Set.Ioi (0 : ℝ), k ^ (1 + 1 / m) *
    ((∫ r in Set.Ioi (0 : ℝ),
        psiProjQuad ψ_proj r * r ^ (1 / m + 1) * Real.besselJ (1 / m) (2 * k * r)) *
      Real.cos (ω * k * τ) -
    ω * (∫ r in Set.Ioi (0 : ℝ),
        phiProjQuad φ_proj r * r ^ (1 / m + 2) * Real.besselJ (1 / m + 1) (2 * k * r)) *
      Real.sin (ω * k * τ))

/-- Definitional unfolding of `psiShoreForward`. -/
theorem psiShoreForward_def (m : ℝ) (ψ_proj φ_proj : ℝ → ℝ) (τ : ℝ) :
    psiShoreForward m ψ_proj φ_proj τ = let ω := Real.sqrt (m / (m + 1))
      4 / Real.Gamma (1 + 1 / m) * ∫ k in Set.Ioi (0 : ℝ), k ^ (1 + 1 / m) *
        ((∫ r in Set.Ioi (0 : ℝ),
            psiProjQuad ψ_proj r * r ^ (1 / m + 1) * Real.besselJ (1 / m) (2 * k * r)) *
          Real.cos (ω * k * τ) - ω * (∫ r in Set.Ioi (0 : ℝ),
            phiProjQuad φ_proj r * r ^ (1 / m + 2) * Real.besselJ (1 / m + 1) (2 * k * r)) *
          Real.sin (ω * k * τ)) := rfl

/-- Representation of `psiShoreForward` via `MeasureTheory.besselHankelTransform2`. -/
theorem psiShoreForward_eq_besselHankelTransform2 (m : ℝ) (ψ_proj φ_proj : ℝ → ℝ) (τ : ℝ) :
    psiShoreForward m ψ_proj φ_proj τ = let ω := Real.sqrt (m / (m + 1))
      4 / Real.Gamma (1 + 1 / m) * ∫ k in Set.Ioi (0 : ℝ), k ^ (1 + 1 / m) *
        (besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k * Real.cos (ω * k * τ) -
          ω * besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k *
            Real.sin (ω * k * τ)) := by
  rw [psiShoreForward_def]; dsimp only; congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
  rw [besselHankelTransform2_def, besselHankelTransform2_def,
    show (1 / m + 1) + 1 = 1 / m + 2 by ring]

/-- Shoreline (`σ = 0`) Fourier–Bessel hodograph velocity representation `φ(0, τ)`. -/
def phiShoreForward (m : ℝ) (ψ_proj φ_proj : ℝ → ℝ) (τ : ℝ) : ℝ :=
  let ω := Real.sqrt (m / (m + 1))
  4 / (ω * Real.Gamma (2 + 1 / m)) * ∫ k in Set.Ioi (0 : ℝ), k ^ (2 + 1 / m) *
    ((∫ r in Set.Ioi (0 : ℝ),
        psiProjQuad ψ_proj r * r ^ (1 + 1 / m) * Real.besselJ (1 / m) (2 * k * r)) *
      Real.sin (ω * k * τ) + ω * (∫ r in Set.Ioi (0 : ℝ),
        phiProjQuad φ_proj r * r ^ (1 / m + 2) * Real.besselJ (1 / m + 1) (2 * k * r)) *
      Real.cos (ω * k * τ))

/-- Definitional unfolding of `phiShoreForward`. -/
theorem phiShoreForward_def (m : ℝ) (ψ_proj φ_proj : ℝ → ℝ) (τ : ℝ) :
    phiShoreForward m ψ_proj φ_proj τ = let ω := Real.sqrt (m / (m + 1))
      4 / (ω * Real.Gamma (2 + 1 / m)) * ∫ k in Set.Ioi (0 : ℝ), k ^ (2 + 1 / m) *
        ((∫ r in Set.Ioi (0 : ℝ),
            psiProjQuad ψ_proj r * r ^ (1 + 1 / m) * Real.besselJ (1 / m) (2 * k * r)) *
          Real.sin (ω * k * τ) + ω * (∫ r in Set.Ioi (0 : ℝ),
            phiProjQuad φ_proj r * r ^ (1 / m + 2) * Real.besselJ (1 / m + 1) (2 * k * r)) *
          Real.cos (ω * k * τ)) := rfl

/-- Representation of `phiShoreForward` via `MeasureTheory.besselHankelTransform2`. -/
theorem phiShoreForward_eq_besselHankelTransform2 (m : ℝ) (ψ_proj φ_proj : ℝ → ℝ) (τ : ℝ) :
    phiShoreForward m ψ_proj φ_proj τ =
      let ω := Real.sqrt (m / (m + 1))
      4 / (ω * Real.Gamma (2 + 1 / m)) * ∫ k in Set.Ioi (0 : ℝ), k ^ (2 + 1 / m) *
        (besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k * Real.sin (ω * k * τ) +
          ω * besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k *
            Real.cos (ω * k * τ)) := by
  rw [phiShoreForward_def]; dsimp only; congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
  rw [besselHankelTransform2_def, besselHankelTransform2_def,
    show 1 / m + 1 = 1 + 1 / m by ring, show (1 + 1 / m) + 1 = 1 / m + 2 by ring]

private lemma psiHankel_meas {m : ℝ} (hm : 0 < m) (ψ_proj : ℝ → ℝ) :
    AEStronglyMeasurable (besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj))
      (volume.restrict (Set.Ioi 0)) :=
  aestronglyMeasurable_besselHankelTransform2 (ν := 1 / m) (by linarith [one_div_pos.mpr hm]) _

private lemma phiHankel_meas {m : ℝ} (hm : 0 < m) (φ_proj : ℝ → ℝ) :
    AEStronglyMeasurable (besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj))
      (volume.restrict (Set.Ioi 0)) :=
  aestronglyMeasurable_besselHankelTransform2 (ν := 1 / m + 1) (by linarith [one_div_pos.mpr hm]) _

private lemma psiShoreForward_eq_shoreTrig (m : ℝ) (ψ_proj φ_proj : ℝ → ℝ) :
    let ω := Real.sqrt (m / (m + 1))
    psiShoreForward m ψ_proj φ_proj = fun t ↦ 4 / Real.Gamma (1 + 1 / m) *
      ∫ k in Set.Ioi (0 : ℝ), k ^ (1 + 1 / m) *
        (besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k * Real.cos (ω * k * t) +
          (-ω * besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k) *
            Real.sin (ω * k * t)) := by
  ext t; rw [psiShoreForward_eq_besselHankelTransform2]; dsimp only; congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ by ring

private lemma phiShoreForward_eq_shoreTrig (m : ℝ) (ψ_proj φ_proj : ℝ → ℝ) :
    let ω := Real.sqrt (m / (m + 1))
    phiShoreForward m ψ_proj φ_proj = fun t ↦ 4 / (ω * Real.Gamma (2 + 1 / m)) *
      ∫ k in Set.Ioi (0 : ℝ), k ^ (2 + 1 / m) *
        ((ω * besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k) * Real.cos (ω * k * t) +
          besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k * Real.sin (ω * k * t)) := by
  ext t; rw [phiShoreForward_eq_besselHankelTransform2]; dsimp only; congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ by ring

private lemma abs_trig_lin_le (c₁ c₂ θ : ℝ) :
    |c₁ * Real.cos θ + c₂ * Real.sin θ| ≤ |c₁| + |c₂| := by
  calc |c₁ * Real.cos θ + c₂ * Real.sin θ|
      ≤ |c₁ * Real.cos θ| + |c₂ * Real.sin θ| := abs_add_le _ _
    _ = |c₁| * |Real.cos θ| + |c₂| * |Real.sin θ| := by rw [abs_mul, abs_mul]
    _ ≤ |c₁| * 1 + |c₂| * 1 := by gcongr; exacts [Real.abs_cos_le_one _, Real.abs_sin_le_one _]
    _ = |c₁| + |c₂| := by ring

private lemma integrableOn_rpow_abs_const_mul {p : ℝ} (c : ℝ) {g : ℝ → ℝ}
    (hg : IntegrableOn (fun k ↦ k ^ p * |g k|) (Set.Ioi 0) volume) :
    IntegrableOn (fun k ↦ k ^ p * |c * g k|) (Set.Ioi 0) volume :=
  Integrable.congr (hg.const_mul |c|) (ae_of_all _ fun k ↦ by dsimp only; rw [abs_mul]; ring)

private lemma integrableOn_rpow_abs_shift {p q : ℝ} (hpq : p = q) {g : ℝ → ℝ}
    (hg : IntegrableOn (fun k ↦ k ^ q * |g k|) (Set.Ioi 0) volume) :
    IntegrableOn (fun k ↦ k ^ p * |g k|) (Set.Ioi 0) volume := hpq ▸ hg

private lemma aestronglyMeasurable_shoreTrig (ω : ℝ) {c₁ c₂ : ℝ → ℝ}
    (hc₁ : AEStronglyMeasurable c₁ (volume.restrict (Set.Ioi 0)))
    (hc₂ : AEStronglyMeasurable c₂ (volume.restrict (Set.Ioi 0))) (t : ℝ) :
    AEStronglyMeasurable (fun k : ℝ ↦ c₁ k * Real.cos (ω * k * t) + c₂ k * Real.sin (ω * k * t))
      (volume.restrict (Set.Ioi 0)) :=
  (hc₁.mul (Real.continuous_cos.measurable.comp
    ((measurable_id.const_mul ω).mul_const t)).aestronglyMeasurable).add
  (hc₂.mul (Real.continuous_sin.measurable.comp
    ((measurable_id.const_mul ω).mul_const t)).aestronglyMeasurable)

private lemma integrableOn_shoreTrig_abs {p ω : ℝ} {c₁ c₂ : ℝ → ℝ}
    (hc₁_meas : AEStronglyMeasurable c₁ (volume.restrict (Set.Ioi 0)))
    (hc₂_meas : AEStronglyMeasurable c₂ (volume.restrict (Set.Ioi 0)))
    (hc₁ : IntegrableOn (fun k ↦ k ^ p * |c₁ k|) (Set.Ioi 0) volume)
    (hc₂ : IntegrableOn (fun k ↦ k ^ p * |c₂ k|) (Set.Ioi 0) volume) (t : ℝ) :
    IntegrableOn
      (fun k ↦ k ^ p * |c₁ k * Real.cos (ω * k * t) + c₂ k * Real.sin (ω * k * t)|)
      (Set.Ioi 0) volume := by
  refine (hc₁.add hc₂).mono' ((measurable_id.pow_const p).aestronglyMeasurable.mul
    (aestronglyMeasurable_shoreTrig ω hc₁_meas hc₂_meas t).norm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hk_nn : 0 ≤ k ^ p := Real.rpow_nonneg (Set.mem_Ioi.mp hk).le p
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk_nn (abs_nonneg _))]
  calc k ^ p * |c₁ k * Real.cos (ω * k * t) + c₂ k * Real.sin (ω * k * t)|
      ≤ k ^ p * (|c₁ k| + |c₂ k|) := mul_le_mul_of_nonneg_left (abs_trig_lin_le _ _ _) hk_nn
    _ = k ^ p * |c₁ k| + k ^ p * |c₂ k| := by ring

private lemma integrableOn_shoreTrig {p ω : ℝ} {c₁ c₂ : ℝ → ℝ}
    (hc₁_meas : AEStronglyMeasurable c₁ (volume.restrict (Set.Ioi 0)))
    (hc₂_meas : AEStronglyMeasurable c₂ (volume.restrict (Set.Ioi 0)))
    (hc₁ : IntegrableOn (fun k ↦ k ^ p * |c₁ k|) (Set.Ioi 0) volume)
    (hc₂ : IntegrableOn (fun k ↦ k ^ p * |c₂ k|) (Set.Ioi 0) volume) (t : ℝ) :
    IntegrableOn
      (fun k ↦ k ^ p * (c₁ k * Real.cos (ω * k * t) + c₂ k * Real.sin (ω * k * t)))
      (Set.Ioi 0) volume := by
  refine (integrableOn_shoreTrig_abs (ω := ω) hc₁_meas hc₂_meas hc₁ hc₂ t).mono'
    ((measurable_id.pow_const p).aestronglyMeasurable.mul
      (aestronglyMeasurable_shoreTrig ω hc₁_meas hc₂_meas t)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hk).le p)]

private lemma tendsto_kernel_integral_nhdsWithin_zero {μ : ℝ} (hμ : -1 / 2 ≤ μ) {G : ℝ → ℝ}
    (hG_meas : AEStronglyMeasurable G (volume.restrict (Set.Ioi 0)))
    (hG_int : IntegrableOn (fun k ↦ k ^ (1 + μ) * |G k|) (Set.Ioi 0) volume) :
    Tendsto
      (fun σ : ℝ ↦ ∫ k in Set.Ioi (0 : ℝ),
        k * G k * (σ ^ (-μ / 2) * Real.besselJ μ (2 * k * Real.sqrt σ)))
      (𝓝[>] 0)
      (𝓝 ((Real.Gamma (1 + μ))⁻¹ * ∫ k in Set.Ioi (0 : ℝ), k ^ (1 + μ) * G k)) := by
  let F : ℝ → ℝ → ℝ := fun σ k ↦ k * G k * (σ ^ (-μ / 2) * Real.besselJ μ (2 * k * Real.sqrt σ))
  let f : ℝ → ℝ := fun k ↦ (Real.Gamma (1 + μ))⁻¹ * (k ^ (1 + μ) * G k)
  let bound : ℝ → ℝ := fun k ↦ (Real.Gamma (μ + 1))⁻¹ * (k ^ (1 + μ) * |G k|)
  have hF_meas : ∀ᶠ σ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F σ) (volume.restrict (Set.Ioi 0)) :=
    Filter.Eventually.of_forall fun σ ↦ (measurable_id.aestronglyMeasurable.mul hG_meas).mul
      ((measurable_const.mul ((measurable_besselJ_real μ).comp
        ((measurable_const.mul measurable_id).mul_const (Real.sqrt σ)))).aestronglyMeasurable)
  have h_bound : ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ᵐ k ∂volume.restrict (Set.Ioi 0), ‖F σ k‖ ≤ bound k := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk0 : 0 < k := Set.mem_Ioi.mp hk
    have hK := abs_rpow_neg_div_two_mul_besselJ_sqrt_le hμ (Set.mem_Ioi.mp hσ) hk0
    have hp : k * k ^ μ = k ^ (1 + μ) := by nth_rw 1 [← Real.rpow_one k]; rw [← Real.rpow_add hk0]
    dsimp only [F, bound]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hk0]
    calc k * |G k| * |σ ^ (-μ / 2) * Real.besselJ μ (2 * k * Real.sqrt σ)|
        ≤ k * |G k| * (k ^ μ / Real.Gamma (μ + 1)) := by gcongr
      _ = (Real.Gamma (μ + 1))⁻¹ * (k ^ (1 + μ) * |G k|) := by rw [← hp]; ring
  have h_lim : ∀ᵐ k ∂volume.restrict (Set.Ioi 0),
      Tendsto (fun σ ↦ F σ k) (𝓝[>] 0) (𝓝 (f k)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk0 : 0 < k := Set.mem_Ioi.mp hk
    have h_arg : Tendsto (fun σ : ℝ ↦ 2 * k * Real.sqrt σ) (𝓝[>] 0) (𝓝[≥] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have ht0 : Tendsto (fun σ : ℝ ↦ 2 * k * Real.sqrt σ) (𝓝 0) (𝓝 0) := by
          simpa using ((Real.continuous_sqrt.const_mul (2 * k)).continuousAt (x := 0)).tendsto
        exact ht0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with σ _
        exact Set.mem_Ici.mpr (mul_nonneg (mul_pos two_pos hk0).le (Real.sqrt_nonneg σ))
    have h_kern := ((continuousOn_hankelKernel1D (2 * μ + 1)).continuousWithinAt
      (Set.mem_Ici.mpr le_rfl)).tendsto.comp h_arg
    have h_mul := tendsto_const_nhds (x := k * G k * (2 * k) ^ μ).mul h_kern
    have hval : k * G k * (2 * k) ^ μ * hankelKernel1D (2 * μ + 1) 0 = f k := by
      rw [hankelKernel1D_zero, show (2 * μ + 1 - 1) / 2 = μ by ring,
        show (2 * μ + 1 + 1) / 2 = 1 + μ by ring, Real.mul_rpow two_pos.le hk0.le, mul_inv]
      have h2μ : (2 : ℝ) ^ μ ≠ 0 := (Real.rpow_pos_of_pos two_pos μ).ne'
      have hp : k * k ^ μ = k ^ (1 + μ) := by nth_rw 1 [← Real.rpow_one k]; rw [← Real.rpow_add hk0]
      dsimp only [f]
      calc k * G k * (2 ^ μ * k ^ μ) * ((2 ^ μ)⁻¹ * (Real.Gamma (1 + μ))⁻¹)
          = (2 ^ μ * (2 ^ μ)⁻¹) * ((Real.Gamma (1 + μ))⁻¹ * ((k * k ^ μ) * G k)) := by ring
        _ = (Real.Gamma (1 + μ))⁻¹ * (k ^ (1 + μ) * G k) := by rw [mul_inv_cancel₀ h2μ, one_mul, hp]
    rw [hval] at h_mul; refine h_mul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    dsimp only [F, Function.comp_apply]
    rw [rpow_neg_div_two_mul_besselJ_sqrt_eq_hankelKernel1D μ (Set.mem_Ioi.mp hσ) hk0, mul_assoc]
  have hdom := tendsto_integral_filter_of_dominated_convergence bound
    hF_meas h_bound (hG_int.const_mul _) h_lim
  rwa [show ∫ k in Set.Ioi (0 : ℝ), f k =
    (Real.Gamma (1 + μ))⁻¹ * ∫ k in Set.Ioi (0 : ℝ), k ^ (1 + μ) * G k from
    integral_const_mul _ _] at hdom

/-- Shoreline limit `σ → 0⁺` of `psiForward m ψ_proj φ_proj σ τ` to `psiShoreForward`. -/
theorem tendsto_psiForward_nhdsWithin_zero {m : ℝ} (hm : 0 < m) (ψ_proj φ_proj : ℝ → ℝ)
    (hA1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume) (τ : ℝ) :
    Tendsto (fun σ ↦ psiForward m ψ_proj φ_proj σ τ) (𝓝[>] 0)
      (𝓝 (psiShoreForward m ψ_proj φ_proj τ)) := by
  set ω := Real.sqrt (m / (m + 1))
  have hG_meas := aestronglyMeasurable_shoreTrig ω
    (psiHankel_meas hm ψ_proj) ((phiHankel_meas hm φ_proj).const_mul (-ω)) τ
  have hG_int := integrableOn_shoreTrig_abs (ω := ω)
    (psiHankel_meas hm ψ_proj) ((phiHankel_meas hm φ_proj).const_mul (-ω))
    hA1 (integrableOn_rpow_abs_const_mul (-ω) hB1) τ
  have hlim := tendsto_const_nhds (x := (4 : ℝ)).mul
    (tendsto_kernel_integral_nhdsWithin_zero (μ := 1 / m)
      (by linarith [one_div_pos.mpr hm]) hG_meas hG_int)
  rw [psiShoreForward_eq_shoreTrig]; dsimp only; rw [div_eq_mul_inv, mul_assoc]
  refine hlim.congr fun σ ↦ ?_
  rw [psiForward_eq_kernel_integral]; dsimp only; congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
  rw [show -(1 / m) / 2 = -1 / (2 * m) by ring]; ring

/-- Shoreline limit `σ → 0⁺` of `phiForward m ψ_proj φ_proj σ τ` to `phiShoreForward`. -/
theorem tendsto_phiForward_nhdsWithin_zero {m : ℝ} (hm : 0 < m) (ψ_proj φ_proj : ℝ → ℝ)
    (hA2 : IntegrableOn (fun k ↦ k ^ (2 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB2 : IntegrableOn (fun k ↦ k ^ (2 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume) (τ : ℝ) :
    Tendsto (fun σ ↦ phiForward m ψ_proj φ_proj σ τ) (𝓝[>] 0)
      (𝓝 (phiShoreForward m ψ_proj φ_proj τ)) := by
  set ω := Real.sqrt (m / (m + 1))
  have hG_meas := aestronglyMeasurable_shoreTrig ω
    ((phiHankel_meas hm φ_proj).const_mul ω) (psiHankel_meas hm ψ_proj) τ
  have hG_int := integrableOn_rpow_abs_shift (p := 1 + (1 / m + 1)) (by ring)
    (integrableOn_shoreTrig_abs (ω := ω)
      ((phiHankel_meas hm φ_proj).const_mul ω) (psiHankel_meas hm ψ_proj)
      (integrableOn_rpow_abs_const_mul ω hB2) hA2 τ)
  have hlim := tendsto_const_nhds (x := 4 / ω).mul
    (tendsto_kernel_integral_nhdsWithin_zero (μ := 1 / m + 1)
      (by linarith [one_div_pos.mpr hm]) hG_meas hG_int)
  rw [phiShoreForward_eq_shoreTrig]; dsimp only
  rw [show (1 + (1 / m + 1) : ℝ) = 2 + 1 / m by ring] at hlim
  rw [show 4 / (ω * Real.Gamma (2 + 1 / m)) =
    4 / ω * (Real.Gamma (2 + 1 / m))⁻¹ by ring, mul_assoc]
  refine hlim.congr fun σ ↦ ?_
  rw [phiForward_eq_kernel_integral]; dsimp only; congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
  rw [show -(1 / m + 1) / 2 = -1 / (2 * m) - 1 / 2 by ring]; ring

/-! ### 2. Shoreline Velocity–Pressure Derivative Identity and Derivative Bound -/

private lemma hasDerivAt_shoreTrigIntegral {p ω : ℝ} (hω : 0 ≤ ω) {c₁ c₂ : ℝ → ℝ}
    (hc₁_meas : AEStronglyMeasurable c₁ (volume.restrict (Set.Ioi 0)))
    (hc₂_meas : AEStronglyMeasurable c₂ (volume.restrict (Set.Ioi 0)))
    (hc₁_0 : IntegrableOn (fun k ↦ k ^ p * |c₁ k|) (Set.Ioi 0) volume)
    (hc₂_0 : IntegrableOn (fun k ↦ k ^ p * |c₂ k|) (Set.Ioi 0) volume)
    (hc₁_1 : IntegrableOn (fun k ↦ k ^ (p + 1) * |c₁ k|) (Set.Ioi 0) volume)
    (hc₂_1 : IntegrableOn (fun k ↦ k ^ (p + 1) * |c₂ k|) (Set.Ioi 0) volume) (τ : ℝ) :
    HasDerivAt
      (fun t ↦ ∫ k in Set.Ioi (0 : ℝ),
        k ^ p * (c₁ k * Real.cos (ω * k * t) + c₂ k * Real.sin (ω * k * t)))
      (ω * ∫ k in Set.Ioi (0 : ℝ),
        k ^ (p + 1) * (-c₁ k * Real.sin (ω * k * τ) + c₂ k * Real.cos (ω * k * τ))) τ := by
  let F : ℝ → ℝ → ℝ := fun t k ↦ k ^ p * (c₁ k * Real.cos (ω * k * t) + c₂ k * Real.sin (ω * k * t))
  let F' : ℝ → ℝ → ℝ := fun t k ↦
    ω * (k ^ (p + 1) * (-c₁ k * Real.sin (ω * k * t) + c₂ k * Real.cos (ω * k * t)))
  let bound : ℝ → ℝ := fun k ↦ ω * (k ^ (p + 1) * |c₁ k| + k ^ (p + 1) * |c₂ k|)
  have hF_meas : ∀ᶠ t in 𝓝 τ, AEStronglyMeasurable (F t) (volume.restrict (Set.Ioi 0)) :=
    Filter.Eventually.of_forall fun t ↦ (measurable_id.pow_const p).aestronglyMeasurable.mul
      (aestronglyMeasurable_shoreTrig ω hc₁_meas hc₂_meas t)
  have hF'_meas : AEStronglyMeasurable (F' τ) (volume.restrict (Set.Ioi 0)) := by
    have htrig := aestronglyMeasurable_shoreTrig ω hc₂_meas (hc₁_meas.const_mul (-1)) τ
    refine ((measurable_id.pow_const (p + 1)).aestronglyMeasurable.mul htrig |>.const_mul ω).congr
      (ae_of_all _ fun k ↦ ?_)
    dsimp only [F', Pi.mul_apply, id_eq]; ring
  have h_bound : ∀ᵐ k ∂volume.restrict (Set.Ioi 0), ∀ t ∈ (Set.univ : Set ℝ),
      ‖F' t k‖ ≤ bound k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    intro t _
    have hk_nn : 0 ≤ k ^ (p + 1) := Real.rpow_nonneg (Set.mem_Ioi.mp hk).le _
    have htr : |-c₁ k * Real.sin (ω * k * t) + c₂ k * Real.cos (ω * k * t)| ≤ |c₁ k| + |c₂ k| := by
      have h := abs_trig_lin_le (c₂ k) (-c₁ k) (ω * k * t); rw [abs_neg] at h
      rw [show -c₁ k * Real.sin (ω * k * t) + c₂ k * Real.cos (ω * k * t) =
        c₂ k * Real.cos (ω * k * t) + -c₁ k * Real.sin (ω * k * t) by ring]; linarith
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hω, abs_of_nonneg hk_nn, ← mul_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htr hk_nn) hω
  have h_diff : ∀ᵐ k ∂volume.restrict (Set.Ioi 0), ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivAt (F · k) (F' t k) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    intro t _
    have hk0 : 0 < k := Set.mem_Ioi.mp hk
    have hp1 : k ^ p * k = k ^ (p + 1) := by nth_rw 2 [← Real.rpow_one k]; rw [← Real.rpow_add hk0]
    have hlin : HasDerivAt (fun s : ℝ ↦ ω * k * s) (ω * k) t := by
      simpa [mul_one] using (hasDerivAt_id t).const_mul (ω * k)
    have hcos := ((Real.hasDerivAt_cos (ω * k * t)).comp t hlin).const_mul (c₁ k)
    have hsin := ((Real.hasDerivAt_sin (ω * k * t)).comp t hlin).const_mul (c₂ k)
    refine ((hcos.add hsin).const_mul (k ^ p)).congr_deriv ?_
    dsimp only [F']; rw [← hp1]; ring
  have hdom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
    hF_meas (integrableOn_shoreTrig hc₁_meas hc₂_meas hc₁_0 hc₂_0 τ) hF'_meas h_bound
    ((hc₁_1.add hc₂_1).const_mul ω) h_diff).2
  exact hdom.congr_deriv (integral_const_mul ω _)

/-- Differentiability of `psiShoreForward m ψ_proj φ_proj` and shoreline identity
`∂_τ ψ(0, τ) = -φ(0, τ)`. -/
theorem hasDerivAt_psiShoreForward {m : ℝ} (hm : 0 < m) (ψ_proj φ_proj : ℝ → ℝ)
    (hA1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hA2 : IntegrableOn (fun k ↦ k ^ (2 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    (hB2 : IntegrableOn (fun k ↦ k ^ (2 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume) (τ : ℝ) :
    HasDerivAt (psiShoreForward m ψ_proj φ_proj) (-phiShoreForward m ψ_proj φ_proj τ) τ := by
  set A := besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj)
  set B := besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj)
  set ω := Real.sqrt (m / (m + 1))
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (div_pos hm (by linarith))
  have hd := (hasDerivAt_shoreTrigIntegral hω_pos.le
    (psiHankel_meas hm ψ_proj) ((phiHankel_meas hm φ_proj).const_mul (-ω))
    hA1 (integrableOn_rpow_abs_const_mul (-ω) hB1) (integrableOn_rpow_abs_shift (by ring) hA2)
    (integrableOn_rpow_abs_shift (by ring) (integrableOn_rpow_abs_const_mul (-ω) hB2))
    τ).const_mul (4 / Real.Gamma (1 + 1 / m))
  rw [← psiShoreForward_eq_shoreTrig] at hd; refine hd.congr_deriv ?_
  rw [phiShoreForward_eq_besselHankelTransform2]; dsimp only
  have h1m_pos : 0 < 1 + 1 / m := by positivity
  have hΓ_step : Real.Gamma (2 + 1 / m) = (1 + 1 / m) * Real.Gamma (1 + 1 / m) := by
    rw [show 2 + 1 / m = (1 + 1 / m) + 1 by ring]; exact Real.Gamma_add_one h1m_pos.ne'
  have hΓ1_ne : Real.Gamma (1 + 1 / m) ≠ 0 := (Real.Gamma_pos_of_pos h1m_pos).ne'
  have hω_rel : ω ^ 2 * (1 + 1 / m) = 1 := by
    rw [Real.sq_sqrt (div_nonneg hm.le (by linarith))]
    field_simp [hm.ne', show m + 1 ≠ 0 by linarith]
  have hpref : 4 / (ω * Real.Gamma (2 + 1 / m)) = 4 * ω / Real.Gamma (1 + 1 / m) := by
    rw [hΓ_step, div_eq_div_iff (mul_ne_zero hω_pos.ne' (mul_ne_zero h1m_pos.ne' hΓ1_ne)) hΓ1_ne]
    linear_combination -4 * Real.Gamma (1 + 1 / m) * hω_rel
  have hint_eq : ∫ k in Set.Ioi (0 : ℝ),
        k ^ ((1 + 1 / m) + 1) * (-A k * Real.sin (ω * k * τ) + (-ω * B k) * Real.cos (ω * k * τ)) =
      -∫ k in Set.Ioi (0 : ℝ),
        k ^ (2 + 1 / m) * (A k * Real.sin (ω * k * τ) + ω * B k * Real.cos (ω * k * τ)) := by
    rw [← integral_neg]; apply setIntegral_congr_fun measurableSet_Ioi; intro k _
    rw [show (1 + 1 / m) + 1 = 2 + 1 / m by ring]; ring
  rw [hint_eq, hpref]; ring

/-- Shoreline velocity–pressure identity `φ(0, τ) = -∂_τ ψ(0, τ)` for `psiShoreForward`. -/
theorem phiShoreForward_eq_neg_deriv_psiShoreForward {m : ℝ} (hm : 0 < m) (ψ_proj φ_proj : ℝ → ℝ)
    (hA1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hA2 : IntegrableOn (fun k ↦ k ^ (2 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    (hB2 : IntegrableOn (fun k ↦ k ^ (2 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume) (τ : ℝ) :
    phiShoreForward m ψ_proj φ_proj τ = -deriv (psiShoreForward m ψ_proj φ_proj) τ := by
  linarith [(hasDerivAt_psiShoreForward hm ψ_proj φ_proj hA1 hA2 hB1 hB2 τ).deriv]

/-- Differentiability of `phiShoreForward` and spectral formula for `∂_τ φ(0, τ)`. -/
theorem hasDerivAt_phiShoreForward {m : ℝ} (hm : 0 < m) (ψ_proj φ_proj : ℝ → ℝ)
    (hA2 : IntegrableOn (fun k ↦ k ^ (2 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hA3 : IntegrableOn (fun k ↦ k ^ (3 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB2 : IntegrableOn (fun k ↦ k ^ (2 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    (hB3 : IntegrableOn (fun k ↦ k ^ (3 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume) (τ : ℝ) :
    let ω := Real.sqrt (m / (m + 1))
    HasDerivAt (phiShoreForward m ψ_proj φ_proj)
      (4 / Real.Gamma (2 + 1 / m) * ∫ k in Set.Ioi (0 : ℝ), k ^ (3 + 1 / m) *
        (besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k * Real.cos (ω * k * τ) -
          ω * besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k *
            Real.sin (ω * k * τ))) τ := by
  dsimp only
  set A := besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj)
  set B := besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj)
  set ω := Real.sqrt (m / (m + 1))
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (div_pos hm (by linarith))
  have hd := (hasDerivAt_shoreTrigIntegral hω_pos.le
    ((phiHankel_meas hm φ_proj).const_mul ω) (psiHankel_meas hm ψ_proj)
    (integrableOn_rpow_abs_const_mul ω hB2) hA2
    (integrableOn_rpow_abs_shift (by ring) (integrableOn_rpow_abs_const_mul ω hB3))
    (integrableOn_rpow_abs_shift (by ring) hA3) τ).const_mul (4 / (ω * Real.Gamma (2 + 1 / m)))
  rw [← phiShoreForward_eq_shoreTrig] at hd; refine hd.congr_deriv ?_
  have hint_eq : ∫ k in Set.Ioi (0 : ℝ),
        k ^ ((2 + 1 / m) + 1) * (-(ω * B k) * Real.sin (ω * k * τ) + A k * Real.cos (ω * k * τ)) =
      ∫ k in Set.Ioi (0 : ℝ),
        k ^ (3 + 1 / m) * (A k * Real.cos (ω * k * τ) - ω * B k * Real.sin (ω * k * τ)) := by
    apply setIntegral_congr_fun measurableSet_Ioi; intro k _
    rw [show (2 + 1 / m) + 1 = 3 + 1 / m by ring]; ring
  have hsc (x : ℝ) : 4 / (ω * Real.Gamma (2 + 1 / m)) * (ω * x) =
      4 / Real.Gamma (2 + 1 / m) * x := by field_simp [hω_pos.ne']
  rw [hint_eq, hsc]

/-- Uniform global `L^∞` bound on `|deriv (phiShoreForward m ψ_proj φ_proj) τ|`. -/
theorem abs_deriv_phiShoreForward_le {m : ℝ} (hm : 0 < m) (ψ_proj φ_proj : ℝ → ℝ)
    (hA2 : IntegrableOn (fun k ↦ k ^ (2 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hA3 : IntegrableOn (fun k ↦ k ^ (3 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB2 : IntegrableOn (fun k ↦ k ^ (2 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    (hB3 : IntegrableOn (fun k ↦ k ^ (3 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume) (τ : ℝ) :
    |deriv (phiShoreForward m ψ_proj φ_proj) τ| ≤
      4 / Real.Gamma (2 + 1 / m) * ∫ k in Set.Ioi (0 : ℝ), k ^ (3 + 1 / m) *
        (|besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k| +
          Real.sqrt (m / (m + 1)) *
            |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) := by
  set A := besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj)
  set B := besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj)
  set ω := Real.sqrt (m / (m + 1))
  rw [(hasDerivAt_phiShoreForward hm ψ_proj φ_proj hA2 hA3 hB2 hB3 τ).deriv]
  have hpref_pos : 0 < 4 / Real.Gamma (2 + 1 / m) :=
    div_pos (by norm_num) (Real.Gamma_pos_of_pos (by positivity))
  rw [abs_mul, abs_of_pos hpref_pos]
  let f_ker : ℝ → ℝ := fun k ↦
    k ^ (3 + 1 / m) * (A k * Real.cos (ω * k * τ) - ω * B k * Real.sin (ω * k * τ))
  have hb_int : IntegrableOn
      (fun k ↦ k ^ (3 + 1 / m) * (|A k| + ω * |B k|)) (Set.Ioi 0) volume :=
    Integrable.congr (hA3.add (hB3.const_mul ω))
      (ae_of_all _ fun k ↦ by dsimp only [Pi.add_apply]; ring)
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm f_ker).trans
    (integral_mono_of_nonneg (ae_of_all _ fun k ↦ norm_nonneg (f_ker k)) hb_int ?_)) hpref_pos.le
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hk_nn : 0 ≤ k ^ (3 + 1 / m) := Real.rpow_nonneg (Set.mem_Ioi.mp hk).le _
  have htr : |A k * Real.cos (ω * k * τ) - ω * B k * Real.sin (ω * k * τ)| ≤ |A k| + ω * |B k| := by
    have h := abs_trig_lin_le (A k) (-ω * B k) (ω * k * τ)
    rw [abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)] at h
    rwa [show A k * Real.cos (ω * k * τ) - ω * B k * Real.sin (ω * k * τ) =
      A k * Real.cos (ω * k * τ) + (-ω * B k) * Real.sin (ω * k * τ) by ring]
  dsimp only [f_ker]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk_nn]
  exact mul_le_mul_of_nonneg_left htr hk_nn

/-! ### 3. Even/Odd Decomposition and Shoreline Separation -/

/-- Even component `f_even(x) = (f(x) + f(-x)) / 2` of a real function `f : ℝ → ℝ`. -/
def evenPart (f : ℝ → ℝ) (x : ℝ) : ℝ := (f x + f (-x)) / 2

/-- Definitional unfolding of `evenPart`. -/
theorem evenPart_def (f : ℝ → ℝ) (x : ℝ) : evenPart f x = (f x + f (-x)) / 2 := rfl

@[simp, grind =]
theorem evenPart_apply (f : ℝ → ℝ) (x : ℝ) : evenPart f x = (f x + f (-x)) / 2 := rfl

/-- Odd component `f_odd(x) = (f(x) - f(-x)) / 2` of a real function `f : ℝ → ℝ`. -/
def oddPart (f : ℝ → ℝ) (x : ℝ) : ℝ := (f x - f (-x)) / 2

/-- Definitional unfolding of `oddPart`. -/
theorem oddPart_def (f : ℝ → ℝ) (x : ℝ) : oddPart f x = (f x - f (-x)) / 2 := rfl

@[simp, grind =]
theorem oddPart_apply (f : ℝ → ℝ) (x : ℝ) : oddPart f x = (f x - f (-x)) / 2 := rfl

/-- The even component `evenPart f` is an even function. -/
theorem even_evenPart (f : ℝ → ℝ) : Function.Even (evenPart f) := fun x ↦ by
  simp only [evenPart_apply, neg_neg]; ring

/-- The odd component `oddPart f` is an odd function. -/
theorem odd_oddPart (f : ℝ → ℝ) : Function.Odd (oddPart f) := fun x ↦ by
  simp only [oddPart_apply, neg_neg]; ring

/-- Pointwise decomposition `evenPart f x + oddPart f x = f x`. -/
theorem evenPart_add_oddPart (f : ℝ → ℝ) (x : ℝ) : evenPart f x + oddPart f x = f x := by
  simp only [evenPart_apply, oddPart_apply]; ring

/-- If `f` is even, `evenPart f = f`. -/
theorem evenPart_of_even {f : ℝ → ℝ} (hf : Function.Even f) : evenPart f = f := by
  ext x; rw [evenPart_apply, hf x]; ring

/-- If `f` is odd, `evenPart f = 0`. -/
theorem evenPart_of_odd {f : ℝ → ℝ} (hf : Function.Odd f) : evenPart f = 0 := by
  ext x; rw [evenPart_apply, hf x, Pi.zero_apply]; ring

/-- If `f` is even, `oddPart f = 0`. -/
theorem oddPart_of_even {f : ℝ → ℝ} (hf : Function.Even f) : oddPart f = 0 := by
  ext x; rw [oddPart_apply, hf x, Pi.zero_apply]; ring

/-- If `f` is odd, `oddPart f = f`. -/
theorem oddPart_of_odd {f : ℝ → ℝ} (hf : Function.Odd f) : oddPart f = f := by
  ext x; rw [oddPart_apply, hf x]; ring

/-- Uniqueness of the even/odd decomposition into even and odd summands. -/
theorem eq_evenPart_and_eq_oddPart_of_even_of_odd {f f_even f_odd : ℝ → ℝ}
    (he : Function.Even f_even) (ho : Function.Odd f_odd) (hsum : ∀ x, f_even x + f_odd x = f x) :
    f_even = evenPart f ∧ f_odd = oddPart f := by
  refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_⟩ <;>
    (have h2 := hsum (-x); rw [he x, ho x] at h2; simp only [evenPart_apply, oddPart_apply];
      linarith [hsum x])

private lemma evenPart_shoreTrigIntegral {p ω : ℝ} (pref : ℝ) {c₁ c₂ : ℝ → ℝ}
    (hc₁_meas : AEStronglyMeasurable c₁ (volume.restrict (Set.Ioi 0)))
    (hc₂_meas : AEStronglyMeasurable c₂ (volume.restrict (Set.Ioi 0)))
    (hc₁ : IntegrableOn (fun k ↦ k ^ p * |c₁ k|) (Set.Ioi 0) volume)
    (hc₂ : IntegrableOn (fun k ↦ k ^ p * |c₂ k|) (Set.Ioi 0) volume) (τ : ℝ) :
    evenPart (fun t ↦ pref * ∫ k in Set.Ioi (0 : ℝ),
        k ^ p * (c₁ k * Real.cos (ω * k * t) + c₂ k * Real.sin (ω * k * t))) τ =
      pref * ∫ k in Set.Ioi (0 : ℝ), k ^ p * c₁ k * Real.cos (ω * k * τ) := by
  have hpos := integrableOn_shoreTrig (ω := ω) hc₁_meas hc₂_meas hc₁ hc₂ τ
  have hneg := integrableOn_shoreTrig (ω := ω) hc₁_meas hc₂_meas hc₁ hc₂ (-τ)
  rw [evenPart_apply, ← mul_add, mul_div_assoc, ← integral_add hpos hneg, ← integral_div]
  congr 1; apply setIntegral_congr_fun measurableSet_Ioi; intro k _; dsimp only
  rw [show ω * k * -τ = -(ω * k * τ) by ring, Real.cos_neg, Real.sin_neg]; ring

private lemma oddPart_shoreTrigIntegral {p ω : ℝ} (pref : ℝ) {c₁ c₂ : ℝ → ℝ}
    (hc₁_meas : AEStronglyMeasurable c₁ (volume.restrict (Set.Ioi 0)))
    (hc₂_meas : AEStronglyMeasurable c₂ (volume.restrict (Set.Ioi 0)))
    (hc₁ : IntegrableOn (fun k ↦ k ^ p * |c₁ k|) (Set.Ioi 0) volume)
    (hc₂ : IntegrableOn (fun k ↦ k ^ p * |c₂ k|) (Set.Ioi 0) volume) (τ : ℝ) :
    oddPart (fun t ↦ pref * ∫ k in Set.Ioi (0 : ℝ),
        k ^ p * (c₁ k * Real.cos (ω * k * t) + c₂ k * Real.sin (ω * k * t))) τ =
      pref * ∫ k in Set.Ioi (0 : ℝ), k ^ p * c₂ k * Real.sin (ω * k * τ) := by
  have hpos := integrableOn_shoreTrig (ω := ω) hc₁_meas hc₂_meas hc₁ hc₂ τ
  have hneg := integrableOn_shoreTrig (ω := ω) hc₁_meas hc₂_meas hc₁ hc₂ (-τ)
  rw [oddPart_apply, ← mul_sub, mul_div_assoc, ← integral_sub hpos hneg, ← integral_div]
  congr 1; apply setIntegral_congr_fun measurableSet_Ioi; intro k _; dsimp only
  rw [show ω * k * -τ = -(ω * k * τ) by ring, Real.cos_neg, Real.sin_neg]; ring

/-- Evaluating `psiShoreForward` at `φ_proj = 0` isolates the cosine pressure integral. -/
theorem psiShoreForward_zero_right (m : ℝ) (ψ_proj : ℝ → ℝ) (τ : ℝ) :
    psiShoreForward m ψ_proj 0 τ = 4 / Real.Gamma (1 + 1 / m) * ∫ k in Set.Ioi (0 : ℝ),
      k ^ (1 + 1 / m) * (∫ r in Set.Ioi (0 : ℝ),
        psiProjQuad ψ_proj r * r ^ (1 / m + 1) * Real.besselJ (1 / m) (2 * k * r)) *
      Real.cos (Real.sqrt (m / (m + 1)) * k * τ) := by
  rw [psiShoreForward_def]; dsimp only; congr 1
  apply setIntegral_congr_fun measurableSet_Ioi; intro k _; dsimp only
  simp only [phiProjQuad_apply, Pi.zero_apply, zero_mul, integral_zero, mul_zero, sub_zero]; ring

/-- Evaluating `psiShoreForward` at `ψ_proj = 0` isolates the sine velocity integral. -/
theorem psiShoreForward_zero_left (m : ℝ) (φ_proj : ℝ → ℝ) (τ : ℝ) :
    psiShoreForward m 0 φ_proj τ =
      -4 * Real.sqrt (m / (m + 1)) / Real.Gamma (1 + 1 / m) * ∫ k in Set.Ioi (0 : ℝ),
        k ^ (1 + 1 / m) * (∫ r in Set.Ioi (0 : ℝ),
          phiProjQuad φ_proj r * r ^ (1 / m + 2) * Real.besselJ (1 / m + 1) (2 * k * r)) *
        Real.sin (Real.sqrt (m / (m + 1)) * k * τ) := by
  rw [psiShoreForward_def]; dsimp only
  rw [show -4 * Real.sqrt (m / (m + 1)) / Real.Gamma (1 + 1 / m) =
    4 / Real.Gamma (1 + 1 / m) * (-Real.sqrt (m / (m + 1))) by ring, mul_assoc]
  congr 1; rw [← integral_const_mul]; apply setIntegral_congr_fun measurableSet_Ioi; intro k _
  simp only [psiProjQuad_apply, Pi.zero_apply, zero_mul, integral_zero, zero_sub]; ring

/-- Even component of `psiShoreForward`: retains only the cosine integral of `ψ_proj`. -/
theorem evenPart_psiShoreForward {m : ℝ} (hm : 0 < m) (ψ_proj φ_proj : ℝ → ℝ)
    (hA1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume) (τ : ℝ) :
    evenPart (psiShoreForward m ψ_proj φ_proj) τ =
      4 / Real.Gamma (1 + 1 / m) * ∫ k in Set.Ioi (0 : ℝ), k ^ (1 + 1 / m) *
        (∫ r in Set.Ioi (0 : ℝ),
          psiProjQuad ψ_proj r * r ^ (1 / m + 1) * Real.besselJ (1 / m) (2 * k * r)) *
        Real.cos (Real.sqrt (m / (m + 1)) * k * τ) := by
  set ω := Real.sqrt (m / (m + 1))
  rw [psiShoreForward_eq_shoreTrig, evenPart_shoreTrigIntegral (4 / Real.Gamma (1 + 1 / m))
    (psiHankel_meas hm ψ_proj) ((phiHankel_meas hm φ_proj).const_mul (-ω))
    hA1 (integrableOn_rpow_abs_const_mul (-ω) hB1) τ]; rfl

/-- `evenPart (psiShoreForward m ψ_proj φ_proj) τ` equals `psiShoreForward m ψ_proj 0 τ`. -/
theorem evenPart_psiShoreForward_eq_zero_right {m : ℝ} (hm : 0 < m) (ψ_proj φ_proj : ℝ → ℝ)
    (hA1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume) (τ : ℝ) :
    evenPart (psiShoreForward m ψ_proj φ_proj) τ = psiShoreForward m ψ_proj 0 τ := by
  rw [evenPart_psiShoreForward hm ψ_proj φ_proj hA1 hB1 τ, psiShoreForward_zero_right]

/-- Independence of `evenPart (psiShoreForward m ψ_proj φ_proj)` from `φ_proj`. -/
theorem evenPart_psiShoreForward_indep_phi {m : ℝ} (hm : 0 < m) (ψ_proj φ₁ φ₂ : ℝ → ℝ)
    (hA1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB1₁ : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ₁) k|) (Set.Ioi 0) volume)
    (hB1₂ : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ₂) k|) (Set.Ioi 0) volume) (τ : ℝ) :
    evenPart (psiShoreForward m ψ_proj φ₁) τ = evenPart (psiShoreForward m ψ_proj φ₂) τ := by
  rw [evenPart_psiShoreForward_eq_zero_right hm ψ_proj φ₁ hA1 hB1₁ τ,
    evenPart_psiShoreForward_eq_zero_right hm ψ_proj φ₂ hA1 hB1₂ τ]

/-- Odd component of `psiShoreForward`: retains only the sine integral of `φ_proj`. -/
theorem oddPart_psiShoreForward {m : ℝ} (hm : 0 < m) (ψ_proj φ_proj : ℝ → ℝ)
    (hA1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume) (τ : ℝ) :
    oddPart (psiShoreForward m ψ_proj φ_proj) τ =
      -4 * Real.sqrt (m / (m + 1)) / Real.Gamma (1 + 1 / m) * ∫ k in Set.Ioi (0 : ℝ),
        k ^ (1 + 1 / m) * (∫ r in Set.Ioi (0 : ℝ),
          phiProjQuad φ_proj r * r ^ (1 / m + 2) * Real.besselJ (1 / m + 1) (2 * k * r)) *
        Real.sin (Real.sqrt (m / (m + 1)) * k * τ) := by
  set ω := Real.sqrt (m / (m + 1))
  rw [psiShoreForward_eq_shoreTrig, oddPart_shoreTrigIntegral (4 / Real.Gamma (1 + 1 / m))
    (psiHankel_meas hm ψ_proj) ((phiHankel_meas hm φ_proj).const_mul (-ω))
    hA1 (integrableOn_rpow_abs_const_mul (-ω) hB1) τ,
    show -4 * ω / Real.Gamma (1 + 1 / m) = 4 / Real.Gamma (1 + 1 / m) * (-ω) by ring, mul_assoc]
  congr 1; rw [← integral_const_mul]; apply setIntegral_congr_fun measurableSet_Ioi; intro k _
  dsimp only; rw [besselHankelTransform2_def, show (1 / m + 1) + 1 = 1 / m + 2 by ring]; ring

/-- `oddPart (psiShoreForward m ψ_proj φ_proj) τ` equals `psiShoreForward m 0 φ_proj τ`. -/
theorem oddPart_psiShoreForward_eq_zero_left {m : ℝ} (hm : 0 < m) (ψ_proj φ_proj : ℝ → ℝ)
    (hA1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume) (τ : ℝ) :
    oddPart (psiShoreForward m ψ_proj φ_proj) τ = psiShoreForward m 0 φ_proj τ := by
  rw [oddPart_psiShoreForward hm ψ_proj φ_proj hA1 hB1 τ, psiShoreForward_zero_left]

/-- Independence of `oddPart (psiShoreForward m ψ_proj φ_proj)` from `ψ_proj`. -/
theorem oddPart_psiShoreForward_indep_psi {m : ℝ} (hm : 0 < m) (ψ₁ ψ₂ φ_proj : ℝ → ℝ)
    (hA1₁ : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ₁) k|) (Set.Ioi 0) volume)
    (hA1₂ : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ₂) k|) (Set.Ioi 0) volume)
    (hB1 : IntegrableOn (fun k ↦ k ^ (1 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume) (τ : ℝ) :
    oddPart (psiShoreForward m ψ₁ φ_proj) τ = oddPart (psiShoreForward m ψ₂ φ_proj) τ := by
  rw [oddPart_psiShoreForward_eq_zero_left hm ψ₁ φ_proj hA1₁ hB1 τ,
    oddPart_psiShoreForward_eq_zero_left hm ψ₂ φ_proj hA1₂ hB1 τ]

/-- Even component of `phiShoreForward`: retains only the cosine integral of `φ_proj`. -/
theorem evenPart_phiShoreForward {m : ℝ} (hm : 0 < m) (ψ_proj φ_proj : ℝ → ℝ)
    (hA2 : IntegrableOn (fun k ↦ k ^ (2 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB2 : IntegrableOn (fun k ↦ k ^ (2 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume) (τ : ℝ) :
    evenPart (phiShoreForward m ψ_proj φ_proj) τ =
      4 / Real.Gamma (2 + 1 / m) * ∫ k in Set.Ioi (0 : ℝ), k ^ (2 + 1 / m) *
        besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k *
        Real.cos (Real.sqrt (m / (m + 1)) * k * τ) := by
  set ω := Real.sqrt (m / (m + 1))
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (div_pos hm (by linarith))
  rw [phiShoreForward_eq_shoreTrig, evenPart_shoreTrigIntegral (4 / (ω * Real.Gamma (2 + 1 / m)))
    ((phiHankel_meas hm φ_proj).const_mul ω) (psiHankel_meas hm ψ_proj)
    (integrableOn_rpow_abs_const_mul ω hB2) hA2 τ]
  have hsc (x : ℝ) : 4 / Real.Gamma (2 + 1 / m) * x =
      4 / (ω * Real.Gamma (2 + 1 / m)) * (ω * x) := by field_simp [hω_pos.ne']
  rw [hsc]; congr 1; rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi; intro k _; ring

/-- Independence of `evenPart (phiShoreForward m ψ_proj φ_proj)` from `ψ_proj`. -/
theorem evenPart_phiShoreForward_indep_psi {m : ℝ} (hm : 0 < m) (ψ₁ ψ₂ φ_proj : ℝ → ℝ)
    (hA2₁ : IntegrableOn (fun k ↦ k ^ (2 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ₁) k|) (Set.Ioi 0) volume)
    (hA2₂ : IntegrableOn (fun k ↦ k ^ (2 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ₂) k|) (Set.Ioi 0) volume)
    (hB2 : IntegrableOn (fun k ↦ k ^ (2 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume) (τ : ℝ) :
    evenPart (phiShoreForward m ψ₁ φ_proj) τ = evenPart (phiShoreForward m ψ₂ φ_proj) τ := by
  rw [evenPart_phiShoreForward hm ψ₁ φ_proj hA2₁ hB2 τ,
    evenPart_phiShoreForward hm ψ₂ φ_proj hA2₂ hB2 τ]

/-- Odd component of `phiShoreForward`: retains only the sine integral of `ψ_proj`. -/
theorem oddPart_phiShoreForward {m : ℝ} (hm : 0 < m) (ψ_proj φ_proj : ℝ → ℝ)
    (hA2 : IntegrableOn (fun k ↦ k ^ (2 + 1 / m) *
      |besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB2 : IntegrableOn (fun k ↦ k ^ (2 + 1 / m) *
      |besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume) (τ : ℝ) :
    oddPart (phiShoreForward m ψ_proj φ_proj) τ =
      4 / (Real.sqrt (m / (m + 1)) * Real.Gamma (2 + 1 / m)) * ∫ k in Set.Ioi (0 : ℝ),
        k ^ (2 + 1 / m) * besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k *
          Real.sin (Real.sqrt (m / (m + 1)) * k * τ) := by
  set ω := Real.sqrt (m / (m + 1))
  rw [phiShoreForward_eq_shoreTrig, oddPart_shoreTrigIntegral (4 / (ω * Real.Gamma (2 + 1 / m)))
    ((phiHankel_meas hm φ_proj).const_mul ω) (psiHankel_meas hm ψ_proj)
    (integrableOn_rpow_abs_const_mul ω hB2) hA2 τ]

end Papers.arxiv_2502_07793
