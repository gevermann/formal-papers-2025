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

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2502_07793.HodographPDE

import PaperLib.Analysis.SpecialFunctions.ComplexSinc
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Forward Derivative Bounds, Gaussian Hodograph Profiles, and Analytic Shoreline Integrals

Establishes uniform global `L^∞` partial-derivative bounds on `(0, ∞) × ℝ` for the forward
Fourier–Bessel representations `(psiForward, phiForward)`, defines the exponential hodograph
initial-line profile `gaussianHodographProfile` whose quadratic pullbacks are Gaussians with
closed-form scale-`2` Bessel–Hankel transforms, proves arbitrary-order spectral moment
integrability and initial-line `τ = 0` recovery, and proves global real-analyticity on `ℝ` of
Gaussian-weighted cosine and sine shoreline integrals for Alexei Rybkin, Oleksandr Bobrovnikov,
Noah Palmer, Daniel Abramowicz, and Efim Pelinovsky, *Separation of the initial conditions in the
inverse problem for 1D non-linear tsunami wave run-up theory* (`arXiv:2502.07793`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2502_07793.abs_deriv_sigma_psiForward_le`,
  `Papers.arxiv_2502_07793.abs_deriv_tau_psiForward_le`,
  `Papers.arxiv_2502_07793.abs_deriv_sigma_phiForward_le`,
  `Papers.arxiv_2502_07793.abs_deriv_tau_phiForward_le`:
  uniform global partial-derivative bounds on `(0, ∞) × ℝ` for `psiForward` and `phiForward`.
* `Papers.arxiv_2502_07793.gaussianHodographProfile`,
  `Papers.arxiv_2502_07793.besselHankelTransform2_psiProjQuad_gaussian`,
  `Papers.arxiv_2502_07793.besselHankelTransform2_phiProjQuad_gaussian`,
  `Papers.arxiv_2502_07793.continuousOn_gaussianHodographProfile`,
  `Papers.arxiv_2502_07793.abs_gaussianHodographProfile_le`,
  `Papers.arxiv_2502_07793.integrableOn_gaussianHodographProfile_mul_rpow`,
  `Papers.arxiv_2502_07793.memLp_psiProjQuad_gaussian`,
  `Papers.arxiv_2502_07793.memLp_phiProjQuad_gaussian`,
  `Papers.arxiv_2502_07793.integrableOn_rpow_abs_besselHankelTransform2_psiProjQuad_gaussian`,
  `Papers.arxiv_2502_07793.integrableOn_rpow_abs_besselHankelTransform2_phiProjQuad_gaussian`,
  `Papers.arxiv_2502_07793.psiForward_gaussian_zero`,
  `Papers.arxiv_2502_07793.phiForward_gaussian_zero`:
  Gaussian hodograph initial-line profile, closed-form scale-`2` Bessel–Hankel transforms,
  spatial and spectral integrability of all non-negative power moments, and `τ = 0` recovery.
* `Papers.arxiv_2502_07793.analyticOnNhd_integral_rpow_exp_neg_sq_mul_cos`,
  `Papers.arxiv_2502_07793.analyticOnNhd_integral_rpow_exp_neg_sq_mul_sin`:
  global real-analyticity on `Set.univ` of Gaussian-weighted cosine and sine shoreline integrals via
  holomorphic strip continuation.

## Source correspondence

Supports Section 3 (`\label{sec:solToFp}`, `\eqref{psisol}`, `\eqref{phisol}`, `\eqref{psistep2}`)
and Section 4 (`\label{sec:sep}`, `\eqref{phistep2}`) of `arXiv:2502.07793`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Nat Real

namespace Papers.arxiv_2502_07793

/-! ### 1. Uniform Global Partial-Derivative Bounds for `(psiForward, phiForward)` -/

private lemma abs_mul_cos_add_mul_sin_le (u v x : ℝ) :
    |u * Real.cos x + v * Real.sin x| ≤ |u| + |v| := by
  calc |u * Real.cos x + v * Real.sin x|
      ≤ |u * Real.cos x| + |v * Real.sin x| := abs_add_le _ _
    _ = |u| * |Real.cos x| + |v| * |Real.sin x| := by rw [abs_mul, abs_mul]
    _ ≤ |u| * 1 + |v| * 1 := by gcongr; exacts [Real.abs_cos_le_one x, Real.abs_sin_le_one x]
    _ = |u| + |v| := by ring

private lemma abs_setIntegral_Ioi_le_spectral_moment {q c ω : ℝ} {A B : ℝ → ℝ} (f : ℝ → ℝ)
    (hAq : IntegrableOn (fun k ↦ k ^ q * |A k|) (Set.Ioi 0) volume)
    (hBq : IntegrableOn (fun k ↦ k ^ q * |B k|) (Set.Ioi 0) volume)
    (hpt : ∀ k, 0 < k → |f k| ≤ c * (k ^ q * (|A k| + ω * |B k|))) :
    |∫ k in Set.Ioi (0 : ℝ), f k| ≤
      c * ∫ k in Set.Ioi (0 : ℝ), k ^ q * (|A k| + ω * |B k|) := by
  have hb_int : IntegrableOn
      (fun k ↦ c * (k ^ q * (|A k| + ω * |B k|))) (Set.Ioi 0) volume := by
    refine Integrable.congr ((hAq.add (hBq.const_mul ω)).const_mul c) ?_
    filter_upwards with k; dsimp only [Pi.add_apply]; ring
  calc |∫ k in Set.Ioi (0 : ℝ), f k|
      ≤ ∫ k in Set.Ioi (0 : ℝ), ‖f k‖ := norm_integral_le_integral_norm f
    _ ≤ ∫ k in Set.Ioi (0 : ℝ), c * (k ^ q * (|A k| + ω * |B k|)) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun k ↦ norm_nonneg (f k)) hb_int ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
        rw [Real.norm_eq_abs]
        exact hpt k (Set.mem_Ioi.mp hk)
    _ = c * ∫ k in Set.Ioi (0 : ℝ), k ^ q * (|A k| + ω * |B k|) := integral_const_mul c _

/-- Global uniform bound on `|deriv (fun s ↦ psiForward m ψ_proj φ_proj s τ) σ|` for `0 < σ` and
`τ : ℝ`. -/
theorem abs_deriv_sigma_psiForward_le {m : ℝ} (hm : 0 < m) (ψ_proj φ_proj : ℝ → ℝ)
    (hA1 : IntegrableOn
      (fun k ↦ k ^ (1 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m)
        (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hA3 : IntegrableOn
      (fun k ↦ k ^ (3 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m)
        (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB1 : IntegrableOn
      (fun k ↦ k ^ (1 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m + 1)
        (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    (hB3 : IntegrableOn
      (fun k ↦ k ^ (3 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m + 1)
        (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    |deriv (fun s ↦ psiForward m ψ_proj φ_proj s τ) σ| ≤
      4 / Real.Gamma (2 + 1 / m) *
        ∫ k in Set.Ioi (0 : ℝ),
          k ^ (3 + 1 / m) *
            (|MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k| +
              Real.sqrt (m / (m + 1)) *
                |MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) := by
  set A := MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj)
  set B := MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj)
  set ω := Real.sqrt (m / (m + 1))
  let f_ker : ℝ → ℝ := fun k ↦
    ((1 * k * A k) * Real.cos (ω * k * τ) + (-ω * k * B k) * Real.sin (ω * k * τ)) *
      (-k * σ ^ (-(1 / m + 1) / 2) * Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ))
  rw [deriv_sigma_psiForward hm ψ_proj φ_proj hA1 hA3 hB1 hB3 hσ τ]
  dsimp only
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  change 4 * |∫ k in Set.Ioi (0 : ℝ), f_ker k| ≤ _
  have hint := abs_setIntegral_Ioi_le_spectral_moment (c := (Real.Gamma (2 + 1 / m))⁻¹) (ω := ω)
    f_ker hA3 hB3 fun k hk0 ↦ by
      have hK := abs_rpow_neg_div_two_mul_besselJ_sqrt_le (μ := 1 / m + 1)
        (by linarith [one_div_pos.mpr hm]) hσ hk0
      rw [show (1 / m + 1) + 1 = 2 + 1 / m by ring] at hK
      have hp : k * k * k ^ (1 / m + 1) = k ^ (3 + 1 / m) := by
        rw [← sq, ← Real.rpow_two k, ← Real.rpow_add hk0,
          show 2 + (1 / m + 1) = 3 + 1 / m by ring]
      have htr : |(1 * k * A k) * Real.cos (ω * k * τ) + (-ω * k * B k) * Real.sin (ω * k * τ)| ≤
          k * (|A k| + ω * |B k|) := by
        refine (abs_mul_cos_add_mul_sin_le _ _ _).trans_eq ?_
        rw [one_mul, show -ω * k * B k = -(ω * k * B k) by ring, abs_neg,
          abs_mul, abs_mul, abs_mul, abs_of_pos hk0, abs_of_nonneg (Real.sqrt_nonneg _)]
        ring
      dsimp only [f_ker]
      rw [show -k * σ ^ (-(1 / m + 1) / 2) *
            Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ) =
          -(k * (σ ^ (-(1 / m + 1) / 2) *
            Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ))) by ring,
        abs_mul, abs_neg, abs_mul, abs_of_pos hk0]
      calc |(1 * k * A k) * Real.cos (ω * k * τ) + (-ω * k * B k) * Real.sin (ω * k * τ)| *
            (k * |σ ^ (-(1 / m + 1) / 2) * Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ)|)
          ≤ (k * (|A k| + ω * |B k|)) *
              (k * (k ^ (1 / m + 1) / Real.Gamma (2 + 1 / m))) := by gcongr
        _ = _ := by rw [← hp]; ring
  calc 4 * |∫ k in Set.Ioi (0 : ℝ), f_ker k|
      ≤ 4 * ((Real.Gamma (2 + 1 / m))⁻¹ *
          ∫ k in Set.Ioi (0 : ℝ), k ^ (3 + 1 / m) * (|A k| + ω * |B k|)) :=
        mul_le_mul_of_nonneg_left hint (by norm_num)
    _ = 4 / Real.Gamma (2 + 1 / m) *
          ∫ k in Set.Ioi (0 : ℝ), k ^ (3 + 1 / m) * (|A k| + ω * |B k|) := by ring

/-- Global uniform bound on `|deriv (fun t ↦ psiForward m ψ_proj φ_proj σ t) τ|` for `0 < σ` and
`τ : ℝ`. -/
theorem abs_deriv_tau_psiForward_le {m : ℝ} (hm : 0 < m) (ψ_proj φ_proj : ℝ → ℝ)
    (hA1 : IntegrableOn
      (fun k ↦ k ^ (1 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m)
        (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hA3 : IntegrableOn
      (fun k ↦ k ^ (3 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m)
        (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB1 : IntegrableOn
      (fun k ↦ k ^ (1 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m + 1)
        (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    (hB3 : IntegrableOn
      (fun k ↦ k ^ (3 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m + 1)
        (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    |deriv (fun t ↦ psiForward m ψ_proj φ_proj σ t) τ| ≤
      4 * Real.sqrt (m / (m + 1)) / Real.Gamma (1 / m + 1) *
        ∫ k in Set.Ioi (0 : ℝ),
          k ^ (2 + 1 / m) *
            (|MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k| +
              Real.sqrt (m / (m + 1)) *
                |MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) := by
  set A := MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj)
  set B := MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj)
  set ω := Real.sqrt (m / (m + 1))
  have hA2 := integrableOn_rpow_abs_of_le_of_le (p₀ := 1 + 1 / m) (p := 2 + 1 / m)
    (p₁ := 3 + 1 / m) (by linarith) (by linarith) hA1 hA3
  have hB2 := integrableOn_rpow_abs_of_le_of_le (p₀ := 1 + 1 / m) (p := 2 + 1 / m)
    (p₁ := 3 + 1 / m) (by linarith) (by linarith) hB1 hB3
  let f_ker : ℝ → ℝ := fun k ↦
    (-ω * k * (1 * k * A k) * Real.sin (ω * k * τ) +
      ω * k * (-ω * k * B k) * Real.cos (ω * k * τ)) *
      (σ ^ (-(1 / m) / 2) * Real.besselJ (1 / m) (2 * k * Real.sqrt σ))
  rw [deriv_tau_psiForward hm ψ_proj φ_proj hA1 hA3 hB1 hB3 hσ τ]
  dsimp only
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  change 4 * |∫ k in Set.Ioi (0 : ℝ), f_ker k| ≤ _
  have hint := abs_setIntegral_Ioi_le_spectral_moment (c := ω * (Real.Gamma (1 / m + 1))⁻¹) (ω := ω)
    f_ker hA2 hB2 fun k hk0 ↦ by
      have hK := abs_rpow_neg_div_two_mul_besselJ_sqrt_le (μ := 1 / m)
        (by linarith [one_div_pos.mpr hm]) hσ hk0
      have hp : k ^ 2 * k ^ (1 / m) = k ^ (2 + 1 / m) := by
        rw [← Real.rpow_two k, ← Real.rpow_add hk0]
      have htr : |-ω * k * (1 * k * A k) * Real.sin (ω * k * τ) +
            ω * k * (-ω * k * B k) * Real.cos (ω * k * τ)| ≤
          ω * k ^ 2 * (|A k| + ω * |B k|) := by
        rw [add_comm]
        refine (abs_mul_cos_add_mul_sin_le _ _ _).trans_eq ?_
        rw [show ω * k * (-ω * k * B k) = -(ω * k ^ 2 * (ω * B k)) by ring,
          show -ω * k * (1 * k * A k) = -(ω * k ^ 2 * A k) by ring,
          abs_neg, abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (sq_pos_of_pos hk0)]
        ring
      dsimp only [f_ker]
      rw [abs_mul]
      calc |-ω * k * (1 * k * A k) * Real.sin (ω * k * τ) +
              ω * k * (-ω * k * B k) * Real.cos (ω * k * τ)| *
            |σ ^ (-(1 / m) / 2) * Real.besselJ (1 / m) (2 * k * Real.sqrt σ)|
          ≤ (ω * k ^ 2 * (|A k| + ω * |B k|)) *
              (k ^ (1 / m) / Real.Gamma (1 / m + 1)) := by gcongr
        _ = _ := by rw [← hp]; ring
  calc 4 * |∫ k in Set.Ioi (0 : ℝ), f_ker k|
      ≤ 4 * (ω * (Real.Gamma (1 / m + 1))⁻¹ *
          ∫ k in Set.Ioi (0 : ℝ), k ^ (2 + 1 / m) * (|A k| + ω * |B k|)) :=
        mul_le_mul_of_nonneg_left hint (by norm_num)
    _ = 4 * ω / Real.Gamma (1 / m + 1) *
          ∫ k in Set.Ioi (0 : ℝ), k ^ (2 + 1 / m) * (|A k| + ω * |B k|) := by ring

/-- Global uniform bound on `|deriv (fun s ↦ phiForward m ψ_proj φ_proj s τ) σ|` for `0 < σ` and
`τ : ℝ`. -/
theorem abs_deriv_sigma_phiForward_le {m : ℝ} (hm : 0 < m) (ψ_proj φ_proj : ℝ → ℝ)
    (hA2 : IntegrableOn
      (fun k ↦ k ^ (2 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m)
        (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hA4 : IntegrableOn
      (fun k ↦ k ^ (4 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m)
        (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB2 : IntegrableOn
      (fun k ↦ k ^ (2 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m + 1)
        (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    (hB4 : IntegrableOn
      (fun k ↦ k ^ (4 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m + 1)
        (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    |deriv (fun s ↦ phiForward m ψ_proj φ_proj s τ) σ| ≤
      4 / (Real.sqrt (m / (m + 1)) * Real.Gamma (3 + 1 / m)) *
        ∫ k in Set.Ioi (0 : ℝ),
          k ^ (4 + 1 / m) *
            (|MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k| +
              Real.sqrt (m / (m + 1)) *
                |MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) := by
  set A := MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj)
  set B := MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj)
  set ω := Real.sqrt (m / (m + 1))
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (div_pos hm (by linarith))
  let f_ker : ℝ → ℝ := fun k ↦
    ((ω * k * B k) * Real.cos (ω * k * τ) + (1 * k * A k) * Real.sin (ω * k * τ)) *
      (-k * σ ^ (-(1 / m + 1 + 1) / 2) *
        Real.besselJ (1 / m + 1 + 1) (2 * k * Real.sqrt σ))
  rw [deriv_sigma_phiForward hm ψ_proj φ_proj hA2 hA4 hB2 hB4 hσ τ]
  dsimp only
  rw [abs_mul, abs_of_pos (div_pos (by norm_num) hω_pos)]
  change 4 / ω * |∫ k in Set.Ioi (0 : ℝ), f_ker k| ≤ _
  have hint := abs_setIntegral_Ioi_le_spectral_moment (c := (Real.Gamma (3 + 1 / m))⁻¹) (ω := ω)
    f_ker hA4 hB4 fun k hk0 ↦ by
      have hK := abs_rpow_neg_div_two_mul_besselJ_sqrt_le (μ := 1 / m + 1 + 1)
        (by linarith [one_div_pos.mpr hm]) hσ hk0
      rw [show (1 / m + 1 + 1) + 1 = 3 + 1 / m by ring] at hK
      have hp : k * k * k ^ (1 / m + 1 + 1) = k ^ (4 + 1 / m) := by
        rw [← sq, ← Real.rpow_two k, ← Real.rpow_add hk0,
          show 2 + (1 / m + 1 + 1) = 4 + 1 / m by ring]
      have htr : |(ω * k * B k) * Real.cos (ω * k * τ) + (1 * k * A k) * Real.sin (ω * k * τ)| ≤
          k * (|A k| + ω * |B k|) := by
        refine (abs_mul_cos_add_mul_sin_le _ _ _).trans_eq ?_
        rw [one_mul, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hk0]
        ring
      dsimp only [f_ker]
      rw [show -k * σ ^ (-(1 / m + 1 + 1) / 2) *
            Real.besselJ (1 / m + 1 + 1) (2 * k * Real.sqrt σ) =
          -(k * (σ ^ (-(1 / m + 1 + 1) / 2) *
            Real.besselJ (1 / m + 1 + 1) (2 * k * Real.sqrt σ))) by ring,
        abs_mul, abs_neg, abs_mul, abs_of_pos hk0]
      calc |(ω * k * B k) * Real.cos (ω * k * τ) + (1 * k * A k) * Real.sin (ω * k * τ)| *
            (k * |σ ^ (-(1 / m + 1 + 1) / 2) *
              Real.besselJ (1 / m + 1 + 1) (2 * k * Real.sqrt σ)|)
          ≤ (k * (|A k| + ω * |B k|)) *
              (k * (k ^ (1 / m + 1 + 1) / Real.Gamma (3 + 1 / m))) := by gcongr
        _ = _ := by rw [← hp]; ring
  calc 4 / ω * |∫ k in Set.Ioi (0 : ℝ), f_ker k|
      ≤ 4 / ω * ((Real.Gamma (3 + 1 / m))⁻¹ *
          ∫ k in Set.Ioi (0 : ℝ), k ^ (4 + 1 / m) * (|A k| + ω * |B k|)) :=
        mul_le_mul_of_nonneg_left hint (div_nonneg (by norm_num) hω_pos.le)
    _ = 4 / (ω * Real.Gamma (3 + 1 / m)) *
          ∫ k in Set.Ioi (0 : ℝ), k ^ (4 + 1 / m) * (|A k| + ω * |B k|) := by ring

/-- Global uniform bound on `|deriv (fun t ↦ phiForward m ψ_proj φ_proj σ t) τ|` for `0 < σ` and
`τ : ℝ`. -/
theorem abs_deriv_tau_phiForward_le {m : ℝ} (hm : 0 < m) (ψ_proj φ_proj : ℝ → ℝ)
    (hA2 : IntegrableOn
      (fun k ↦ k ^ (2 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m)
        (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hA4 : IntegrableOn
      (fun k ↦ k ^ (4 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m)
        (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB2 : IntegrableOn
      (fun k ↦ k ^ (2 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m + 1)
        (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    (hB4 : IntegrableOn
      (fun k ↦ k ^ (4 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m + 1)
        (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    |deriv (fun t ↦ phiForward m ψ_proj φ_proj σ t) τ| ≤
      4 / Real.Gamma (2 + 1 / m) *
        ∫ k in Set.Ioi (0 : ℝ),
          k ^ (3 + 1 / m) *
            (|MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k| +
              Real.sqrt (m / (m + 1)) *
                |MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) := by
  set A := MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj)
  set B := MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj)
  set ω := Real.sqrt (m / (m + 1))
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (div_pos hm (by linarith))
  have hA3 := integrableOn_rpow_abs_of_le_of_le (p₀ := 2 + 1 / m) (p := 3 + 1 / m)
    (p₁ := 4 + 1 / m) (by linarith) (by linarith) hA2 hA4
  have hB3 := integrableOn_rpow_abs_of_le_of_le (p₀ := 2 + 1 / m) (p := 3 + 1 / m)
    (p₁ := 4 + 1 / m) (by linarith) (by linarith) hB2 hB4
  let f_ker : ℝ → ℝ := fun k ↦
    (-ω * k * (ω * k * B k) * Real.sin (ω * k * τ) +
      ω * k * (1 * k * A k) * Real.cos (ω * k * τ)) *
      (σ ^ (-(1 / m + 1) / 2) * Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ))
  rw [deriv_tau_phiForward hm ψ_proj φ_proj hA2 hA4 hB2 hB4 hσ τ]
  dsimp only
  rw [abs_mul, abs_of_pos (div_pos (by norm_num) hω_pos)]
  change 4 / ω * |∫ k in Set.Ioi (0 : ℝ), f_ker k| ≤ _
  have hint := abs_setIntegral_Ioi_le_spectral_moment (c := ω * (Real.Gamma (2 + 1 / m))⁻¹) (ω := ω)
    f_ker hA3 hB3 fun k hk0 ↦ by
      have hK := abs_rpow_neg_div_two_mul_besselJ_sqrt_le (μ := 1 / m + 1)
        (by linarith [one_div_pos.mpr hm]) hσ hk0
      rw [show (1 / m + 1) + 1 = 2 + 1 / m by ring] at hK
      have hp : k ^ 2 * k ^ (1 / m + 1) = k ^ (3 + 1 / m) := by
        rw [← Real.rpow_two k, ← Real.rpow_add hk0, show 2 + (1 / m + 1) = 3 + 1 / m by ring]
      have htr : |-ω * k * (ω * k * B k) * Real.sin (ω * k * τ) +
            ω * k * (1 * k * A k) * Real.cos (ω * k * τ)| ≤
          ω * k ^ 2 * (|A k| + ω * |B k|) := by
        rw [add_comm]
        refine (abs_mul_cos_add_mul_sin_le _ _ _).trans_eq ?_
        rw [show ω * k * (1 * k * A k) = ω * k ^ 2 * A k by ring,
          show -ω * k * (ω * k * B k) = -(ω * k ^ 2 * (ω * B k)) by ring,
          abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (sq_pos_of_pos hk0)]
        ring
      dsimp only [f_ker]
      rw [abs_mul]
      calc |-ω * k * (ω * k * B k) * Real.sin (ω * k * τ) +
              ω * k * (1 * k * A k) * Real.cos (ω * k * τ)| *
            |σ ^ (-(1 / m + 1) / 2) * Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ)|
          ≤ (ω * k ^ 2 * (|A k| + ω * |B k|)) *
              (k ^ (1 / m + 1) / Real.Gamma (2 + 1 / m)) := by gcongr
        _ = _ := by rw [← hp]; ring
  calc 4 / ω * |∫ k in Set.Ioi (0 : ℝ), f_ker k|
      ≤ 4 / ω * (ω * (Real.Gamma (2 + 1 / m))⁻¹ *
          ∫ k in Set.Ioi (0 : ℝ), k ^ (3 + 1 / m) * (|A k| + ω * |B k|)) :=
        mul_le_mul_of_nonneg_left hint (div_nonneg (by norm_num) hω_pos.le)
    _ = 4 / Real.Gamma (2 + 1 / m) *
          ∫ k in Set.Ioi (0 : ℝ), k ^ (3 + 1 / m) * (|A k| + ω * |B k|) := by
        rw [div_eq_mul_inv]
        linear_combination (4 * (Real.Gamma (2 + 1 / m))⁻¹ *
          ∫ k in Set.Ioi (0 : ℝ), k ^ (3 + 1 / m) * (|A k| + ω * |B k|)) *
          inv_mul_cancel₀ hω_pos.ne'

/-! ### 2. Gaussian Hodograph Initial-Line Profiles and Spectral Moments -/

/-- Exponential hodograph initial-line profile `ε * exp(-a * σ)` whose quadratic pullbacks
`psiProjQuad` and `phiProjQuad` are Gaussians `ε * exp(-a * r ^ 2)`. -/
def gaussianHodographProfile (ε a σ : ℝ) : ℝ :=
  ε * Real.exp (-a * σ)

/-- Definitional unfolding of `gaussianHodographProfile`. -/
theorem gaussianHodographProfile_def (ε a σ : ℝ) :
    gaussianHodographProfile ε a σ = ε * Real.exp (-a * σ) := rfl

@[simp, grind =]
theorem gaussianHodographProfile_apply (ε a σ : ℝ) :
    gaussianHodographProfile ε a σ = ε * Real.exp (-a * σ) := rfl

private lemma besselHankelTransform2_const_mul (ν c : ℝ) (g : ℝ → ℝ) (k : ℝ) :
    MeasureTheory.besselHankelTransform2 ν (fun r ↦ c * g r) k =
      c * MeasureTheory.besselHankelTransform2 ν g k := by
  rw [MeasureTheory.besselHankelTransform2_def, MeasureTheory.besselHankelTransform2_def,
    ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by ring

/-- Closed-form scale-`2` Bessel–Hankel transform of `psiProjQuad (gaussianHodographProfile ε a)`
at order `1 / m` for `0 < m`, `0 < a`, and `0 < k`. -/
theorem besselHankelTransform2_psiProjQuad_gaussian {m a k : ℝ} (hm : 0 < m) (ha : 0 < a)
    (ε : ℝ) (hk : 0 < k) :
    MeasureTheory.besselHankelTransform2 (1 / m)
        (psiProjQuad (gaussianHodographProfile ε a)) k =
      ε * (k ^ (1 / m) / (2 * a ^ (1 / m + 1)) * Real.exp (-k ^ 2 / a)) := by
  have hfun : psiProjQuad (gaussianHodographProfile ε a) =
      fun r : ℝ ↦ ε * Real.exp (-a * r ^ 2) := by
    ext r; simp
  rw [hfun, besselHankelTransform2_const_mul,
    MeasureTheory.besselHankelTransform2_exp_neg_mul_sq (by linarith [one_div_pos.mpr hm]) ha hk]

/-- Closed-form scale-`2` Bessel–Hankel transform of `phiProjQuad (gaussianHodographProfile ε a)`
at order `1 / m + 1` for `0 < m`, `0 < a`, and `0 < k`. -/
theorem besselHankelTransform2_phiProjQuad_gaussian {m a k : ℝ} (hm : 0 < m) (ha : 0 < a)
    (ε : ℝ) (hk : 0 < k) :
    MeasureTheory.besselHankelTransform2 (1 / m + 1)
        (phiProjQuad (gaussianHodographProfile ε a)) k =
      ε * (k ^ (1 / m + 1) / (2 * a ^ (1 / m + 2)) * Real.exp (-k ^ 2 / a)) := by
  have hfun : phiProjQuad (gaussianHodographProfile ε a) =
      fun r : ℝ ↦ ε * Real.exp (-a * r ^ 2) := by
    ext r; simp
  rw [hfun, besselHankelTransform2_const_mul,
    MeasureTheory.besselHankelTransform2_exp_neg_mul_sq (by linarith [one_div_pos.mpr hm]) ha hk,
    show (1 / m + 1) + 1 = 1 / m + 2 by ring]

/-- Continuity of `gaussianHodographProfile ε a` on `(0, ∞)`. -/
theorem continuousOn_gaussianHodographProfile (ε a : ℝ) :
    ContinuousOn (gaussianHodographProfile ε a) (Set.Ioi 0) :=
  (continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul continuous_id))).continuousOn

/-- Uniform bound `|gaussianHodographProfile ε a s| ≤ |ε|` on `(0, ∞)` for `0 ≤ a`. -/
theorem abs_gaussianHodographProfile_le {a : ℝ} (ha : 0 ≤ a) (ε : ℝ)
    {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) :
    |gaussianHodographProfile ε a s| ≤ |ε| := by
  have hs0 : 0 < s := Set.mem_Ioi.mp hs
  rw [gaussianHodographProfile_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg ε)
    (Real.exp_le_one_iff.mpr (by nlinarith))

/-- Spatial power-weighted integrability of `gaussianHodographProfile ε a` on `(0, ∞)` for `0 < a`
and `-1 < q`. -/
theorem integrableOn_gaussianHodographProfile_mul_rpow {a q : ℝ} (ha : 0 < a) (hq : -1 < q)
    (ε : ℝ) :
    IntegrableOn (fun s ↦ gaussianHodographProfile ε a s * s ^ q) (Set.Ioi 0) volume := by
  have hgam := (integrableOn_rpow_mul_exp_neg_mul_rpow hq one_pos ha).const_mul ε
  refine Integrable.congr hgam ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
  rw [Real.rpow_one, gaussianHodographProfile_apply]
  ring

private lemma memLp_two_besselMeasure1DSub_of_real_bound {α M : ℝ} {g : ℝ → ℝ}
    (hg_int : IntegrableOn (fun r ↦ g r * r ^ α) (Set.Ioi 0) volume)
    (hM : ∀ r ∈ Set.Ioi (0 : ℝ), |g r| ≤ M) :
    MemLp (fun x : PosHalfLine ↦ (g x.val : ℂ)) 2 (MeasureTheory.besselMeasure1DSub α) :=
  MeasureTheory.memLp_two_besselMeasure1DSub_of_integrableOn_of_bound (M := M)
    (hg_int.ofReal.congr_fun (fun _ _ ↦ by push_cast; rfl) measurableSet_Ioi)
    (fun r hr ↦ by simpa [Complex.norm_real] using hM r hr)

/-- `L²(besselMeasure1DSub (2 * (1 / m) + 1))` membership of
`psiProjQuad (gaussianHodographProfile ε a)` on `PosHalfLine` for `0 < m` and `0 < a`. -/
theorem memLp_psiProjQuad_gaussian {m a : ℝ} (hm : 0 < m) (ha : 0 < a) (ε : ℝ) :
    MemLp (fun x : PosHalfLine ↦ (psiProjQuad (gaussianHodographProfile ε a) x.val : ℂ)) 2
      (MeasureTheory.besselMeasure1DSub (2 * (1 / m) + 1)) :=
  memLp_two_besselMeasure1DSub_of_real_bound
    ((integrableOn_psiProjQuad_iff m _).mpr
      (integrableOn_gaussianHodographProfile_mul_rpow ha (by linarith [one_div_pos.mpr hm]) ε))
    fun r hr ↦ by
      rw [psiProjQuad_apply]
      exact abs_gaussianHodographProfile_le ha.le ε (sq_pos_of_pos (Set.mem_Ioi.mp hr))

/-- `L²(besselMeasure1DSub (2 * (1 / m + 1) + 1))` membership of
`phiProjQuad (gaussianHodographProfile ε a)` on `PosHalfLine` for `0 < m` and `0 < a`. -/
theorem memLp_phiProjQuad_gaussian {m a : ℝ} (hm : 0 < m) (ha : 0 < a) (ε : ℝ) :
    MemLp (fun x : PosHalfLine ↦ (phiProjQuad (gaussianHodographProfile ε a) x.val : ℂ)) 2
      (MeasureTheory.besselMeasure1DSub (2 * (1 / m + 1) + 1)) :=
  memLp_two_besselMeasure1DSub_of_real_bound
    ((integrableOn_phiProjQuad_iff m _).mpr
      (integrableOn_gaussianHodographProfile_mul_rpow ha (by linarith [one_div_pos.mpr hm]) ε))
    fun r hr ↦ by
      rw [phiProjQuad_apply]
      exact abs_gaussianHodographProfile_le ha.le ε (sq_pos_of_pos (Set.mem_Ioi.mp hr))

private lemma integrableOn_rpow_abs_gaussian_hankel_aux {ν a p : ℝ} (hν : -1 < ν) (ha : 0 < a)
    (hp : -1 < p + ν) (ε : ℝ) :
    IntegrableOn
      (fun k ↦ k ^ p *
        |MeasureTheory.besselHankelTransform2 ν
          (fun r ↦ ε * Real.exp (-a * r ^ 2)) k|)
      (Set.Ioi 0) volume := by
  have hdom : Integrable
      (fun k : ℝ ↦ (|ε| / (2 * a ^ (ν + 1))) * (k ^ (p + ν) * Real.exp (-a⁻¹ * k ^ 2)))
      (volume.restrict (Set.Ioi 0)) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq (inv_pos.mpr ha) hp).const_mul _
  refine Integrable.congr hdom ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hk0 : 0 < k := Set.mem_Ioi.mp hk
  rw [besselHankelTransform2_const_mul,
    MeasureTheory.besselHankelTransform2_exp_neg_mul_sq hν ha hk0]
  have hpos : 0 ≤ k ^ ν / (2 * a ^ (ν + 1)) * Real.exp (-k ^ 2 / a) :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg hk0.le _)
      (mul_nonneg two_pos.le (Real.rpow_nonneg ha.le _))) (Real.exp_pos _).le
  rw [abs_mul, abs_of_nonneg hpos, Real.rpow_add hk0, show -a⁻¹ * k ^ 2 = -k ^ 2 / a by ring]
  ring

/-- Arbitrary non-negative power-moment spectral integrability on `(0, ∞)` of the scale-`2`
Bessel–Hankel transform of `psiProjQuad (gaussianHodographProfile ε a)` for `0 < m` and `0 < a`. -/
theorem integrableOn_rpow_abs_besselHankelTransform2_psiProjQuad_gaussian
    {m a p : ℝ} (hm : 0 < m) (ha : 0 < a) (hp : 0 ≤ p) (ε : ℝ) :
    IntegrableOn
      (fun k ↦ k ^ p *
        |MeasureTheory.besselHankelTransform2 (1 / m)
          (psiProjQuad (gaussianHodographProfile ε a)) k|)
      (Set.Ioi 0) volume :=
  integrableOn_rpow_abs_gaussian_hankel_aux (by linarith [one_div_pos.mpr hm]) ha
    (by linarith [one_div_pos.mpr hm]) ε

/-- Arbitrary non-negative power-moment spectral integrability on `(0, ∞)` of the scale-`2`
Bessel–Hankel transform of `phiProjQuad (gaussianHodographProfile ε a)` for `0 < m` and `0 < a`. -/
theorem integrableOn_rpow_abs_besselHankelTransform2_phiProjQuad_gaussian
    {m a p : ℝ} (hm : 0 < m) (ha : 0 < a) (hp : 0 ≤ p) (ε : ℝ) :
    IntegrableOn
      (fun k ↦ k ^ p *
        |MeasureTheory.besselHankelTransform2 (1 / m + 1)
          (phiProjQuad (gaussianHodographProfile ε a)) k|)
      (Set.Ioi 0) volume :=
  integrableOn_rpow_abs_gaussian_hankel_aux (by linarith [one_div_pos.mpr hm]) ha
    (by linarith [one_div_pos.mpr hm]) ε

private lemma integrableOn_rpow_besselHankelTransform2_of_abs {ν p : ℝ} (hν : -1 < ν) (g : ℝ → ℝ)
    (habs : IntegrableOn (fun k ↦ k ^ p * |MeasureTheory.besselHankelTransform2 ν g k|)
      (Set.Ioi 0) volume) :
    IntegrableOn (fun k ↦ k ^ p * MeasureTheory.besselHankelTransform2 ν g k) (Set.Ioi 0) volume :=
  habs.mono'
    ((measurable_id.pow_const p).aestronglyMeasurable.mul
      (aestronglyMeasurable_besselHankelTransform2 hν g))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (Set.mem_Ioi.mp hk) p)])

/-- Pointwise initial-line recovery `psiForward m (gaussianHodographProfile ε a) φ_proj σ 0 =
gaussianHodographProfile ε a σ` for `0 < m`, `0 < a`, and `0 < σ`. -/
theorem psiForward_gaussian_zero {m a : ℝ} (hm : 0 < m) (ha : 0 < a) (ε : ℝ)
    (φ_proj : ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    psiForward m (gaussianHodographProfile ε a) φ_proj σ 0 = gaussianHodographProfile ε a σ :=
  psiForward_zero hm φ_proj
    (continuousOn_gaussianHodographProfile ε a)
    (integrableOn_gaussianHodographProfile_mul_rpow ha (by linarith [one_div_pos.mpr hm]) ε)
    (memLp_psiProjQuad_gaussian hm ha ε)
    (integrableOn_rpow_besselHankelTransform2_of_abs (by linarith [one_div_pos.mpr hm]) _
      (integrableOn_rpow_abs_besselHankelTransform2_psiProjQuad_gaussian
        (p := 1 / m + 1) hm ha (by linarith [one_div_pos.mpr hm]) ε))
    hσ

/-- Pointwise initial-line recovery `phiForward m ψ_proj (gaussianHodographProfile ε a) σ 0 =
gaussianHodographProfile ε a σ` for `0 < m`, `0 < a`, and `0 < σ`. -/
theorem phiForward_gaussian_zero {m a : ℝ} (hm : 0 < m) (ha : 0 < a) (ψ_proj : ℝ → ℝ) (ε : ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    phiForward m ψ_proj (gaussianHodographProfile ε a) σ 0 = gaussianHodographProfile ε a σ :=
  phiForward_zero hm ψ_proj
    (continuousOn_gaussianHodographProfile ε a)
    (integrableOn_gaussianHodographProfile_mul_rpow ha (by linarith [one_div_pos.mpr hm]) ε)
    (memLp_phiProjQuad_gaussian hm ha ε)
    (integrableOn_rpow_besselHankelTransform2_of_abs (by linarith [one_div_pos.mpr hm]) _
      (integrableOn_rpow_abs_besselHankelTransform2_phiProjQuad_gaussian
        (p := 1 / m + 2) hm ha (by linarith [one_div_pos.mpr hm]) ε))
    hσ

/-! ### 3. Global Real-Analyticity of Gaussian-Weighted Cosine and Sine Shoreline Integrals -/

private lemma cosh_le_exp_abs (y : ℝ) : Real.cosh y ≤ Real.exp |y| := by
  rw [Real.cosh_eq]
  linarith [Real.exp_le_exp.mpr (le_abs_self y), Real.exp_le_exp.mpr (neg_le_abs y)]

private lemma exp_neg_sq_div_add_linear_le {a : ℝ} (ha : 0 < a) (B k : ℝ) :
    Real.exp (-k ^ 2 / a) * Real.exp (B * k) ≤
      Real.exp (a * B ^ 2 / 2) * Real.exp (-(2 * a)⁻¹ * k ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hdiff : (a * B ^ 2 / 2 + -(2 * a)⁻¹ * k ^ 2) - (-k ^ 2 / a + B * k) =
      (k - a * B) ^ 2 / (2 * a) := by field_simp [ha.ne']; ring
  linarith [div_nonneg (sq_nonneg (k - a * B)) (by positivity : (0 : ℝ) ≤ 2 * a)]

private lemma abs_im_ofReal_mul_le_of_mem_ball (ω : ℝ) {k : ℝ} (hk : 0 < k) {z z₀ : ℂ}
    (hz : z ∈ Metric.ball z₀ 1) :
    |(((ω * k : ℝ) : ℂ) * z).im| ≤ (|ω| * (|z₀.im| + 1)) * k := by
  have hdist : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have him_sub : |z.im - z₀.im| ≤ 1 := by
    rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm (z - z₀)).trans hdist.le
  have him_le : |z.im| ≤ |z₀.im| + 1 := by
    calc |z.im| = |(z.im - z₀.im) + z₀.im| := by ring_nf
      _ ≤ |z.im - z₀.im| + |z₀.im| := abs_add_le _ _
      _ ≤ |z₀.im| + 1 := by linarith
  rw [Complex.im_ofReal_mul, abs_mul, abs_mul, abs_of_pos hk]
  calc |ω| * k * |z.im| ≤ |ω| * k * (|z₀.im| + 1) :=
        mul_le_mul_of_nonneg_left him_le (mul_nonneg (abs_nonneg ω) hk.le)
    _ = (|ω| * (|z₀.im| + 1)) * k := by ring

private lemma differentiable_complex_gaussian_trig {a p : ℝ} (ha : 0 < a) (hp : -1 < p) (ω : ℝ)
    {f f' : ℂ → ℂ} (hf_cont : Continuous f) (hf'_cont : Continuous f')
    (hf_bd : ∀ w : ℂ, ‖f w‖ ≤ Real.cosh w.im) (hf'_bd : ∀ w : ℂ, ‖f' w‖ ≤ Real.cosh w.im)
    (hf_deriv : ∀ w : ℂ, HasDerivAt f (f' w) w) :
    Differentiable ℂ (fun z : ℂ ↦ ∫ k in Set.Ioi (0 : ℝ),
      ((k ^ p * Real.exp (-k ^ 2 / a) : ℝ) : ℂ) * f (((ω * k : ℝ) : ℂ) * z)) := by
  intro z₀
  let B : ℝ := |ω| * (|z₀.im| + 1)
  let F : ℂ → ℝ → ℂ := fun z k ↦
    ((k ^ p * Real.exp (-k ^ 2 / a) : ℝ) : ℂ) * f (((ω * k : ℝ) : ℂ) * z)
  let F' : ℂ → ℝ → ℂ := fun z k ↦
    ((k ^ p * Real.exp (-k ^ 2 / a) : ℝ) : ℂ) * (f' (((ω * k : ℝ) : ℂ) * z) * ((ω * k : ℝ) : ℂ))
  have hw_meas : Measurable fun k : ℝ ↦ ((k ^ p * Real.exp (-k ^ 2 / a) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_id.pow_const p).mul
        (Real.continuous_exp.measurable.comp ((measurable_id.pow_const 2).neg.div_const a)))
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume.restrict (Set.Ioi 0)) := fun z ↦
    (hw_meas.mul (hf_cont.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul measurable_id)).mul
        measurable_const))).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.Ioi 0)) :=
    (hw_meas.mul ((hf'_cont.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul measurable_id)).mul
        measurable_const)).mul
      (Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul measurable_id)))).aestronglyMeasurable
  have hF0_int : Integrable (F z₀) (volume.restrict (Set.Ioi 0)) := by
    have hdom : Integrable
        (fun k : ℝ ↦ Real.exp (a * B ^ 2 / 2) * (k ^ p * Real.exp (-(2 * a)⁻¹ * k ^ 2)))
        (volume.restrict (Set.Ioi 0)) :=
      (integrableOn_rpow_mul_exp_neg_mul_sq (by positivity) hp).const_mul _
    refine hdom.mono' (hF_meas z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk0 : 0 < k := Set.mem_Ioi.mp hk
    have him := abs_im_ofReal_mul_le_of_mem_ball ω hk0 (Metric.mem_ball_self (x := z₀) zero_lt_one)
    have hf0 : ‖f (((ω * k : ℝ) : ℂ) * z₀)‖ ≤ Real.exp (B * k) :=
      (hf_bd _).trans ((cosh_le_exp_abs _).trans (Real.exp_le_exp.mpr him))
    have hw_nn : 0 ≤ k ^ p * Real.exp (-k ^ 2 / a) :=
      mul_nonneg (Real.rpow_nonneg hk0.le p) (Real.exp_pos _).le
    dsimp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nn]
    calc (k ^ p * Real.exp (-k ^ 2 / a)) * ‖f (((ω * k : ℝ) : ℂ) * z₀)‖
        ≤ (k ^ p * Real.exp (-k ^ 2 / a)) * Real.exp (B * k) :=
          mul_le_mul_of_nonneg_left hf0 hw_nn
      _ = k ^ p * (Real.exp (-k ^ 2 / a) * Real.exp (B * k)) := by ring
      _ ≤ k ^ p * (Real.exp (a * B ^ 2 / 2) * Real.exp (-(2 * a)⁻¹ * k ^ 2)) :=
          mul_le_mul_of_nonneg_left (exp_neg_sq_div_add_linear_le ha B k)
            (Real.rpow_nonneg hk0.le p)
      _ = Real.exp (a * B ^ 2 / 2) * (k ^ p * Real.exp (-(2 * a)⁻¹ * k ^ 2)) := by ring
  let bound : ℝ → ℝ := fun k ↦
    (|ω| * Real.exp (a * B ^ 2 / 2)) * (k ^ (p + 1) * Real.exp (-(2 * a)⁻¹ * k ^ 2))
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq (by positivity) (by linarith : -1 < p + 1)).const_mul _
  have h_bound : ∀ᵐ k ∂volume.restrict (Set.Ioi 0), ∀ z ∈ Metric.ball z₀ 1, ‖F' z k‖ ≤ bound k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk z hz
    have hk0 : 0 < k := Set.mem_Ioi.mp hk
    have him := abs_im_ofReal_mul_le_of_mem_ball ω hk0 hz
    have hf1 : ‖f' (((ω * k : ℝ) : ℂ) * z)‖ ≤ Real.exp (B * k) :=
      (hf'_bd _).trans ((cosh_le_exp_abs _).trans (Real.exp_le_exp.mpr him))
    have hw_nn : 0 ≤ k ^ p * Real.exp (-k ^ 2 / a) :=
      mul_nonneg (Real.rpow_nonneg hk0.le p) (Real.exp_pos _).le
    have hkpow : k ^ p * k = k ^ (p + 1) := by rw [Real.rpow_add hk0, Real.rpow_one]
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hw_nn, Real.norm_eq_abs, abs_mul, abs_of_pos hk0]
    calc (k ^ p * Real.exp (-k ^ 2 / a)) * (‖f' (((ω * k : ℝ) : ℂ) * z)‖ * (|ω| * k))
        ≤ (k ^ p * Real.exp (-k ^ 2 / a)) * (Real.exp (B * k) * (|ω| * k)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hf1 (mul_nonneg (abs_nonneg ω) hk0.le)) hw_nn
      _ = |ω| * (k ^ p * k) * (Real.exp (-k ^ 2 / a) * Real.exp (B * k)) := by ring
      _ ≤ |ω| * k ^ (p + 1) * (Real.exp (a * B ^ 2 / 2) * Real.exp (-(2 * a)⁻¹ * k ^ 2)) := by
          rw [hkpow]
          exact mul_le_mul_of_nonneg_left (exp_neg_sq_div_add_linear_le ha B k)
            (mul_nonneg (abs_nonneg ω) (Real.rpow_nonneg hk0.le _))
      _ = (|ω| * Real.exp (a * B ^ 2 / 2)) * (k ^ (p + 1) * Real.exp (-(2 * a)⁻¹ * k ^ 2)) := by
          ring
  have h_diff : ∀ᵐ k ∂volume.restrict (Set.Ioi 0), ∀ z ∈ Metric.ball z₀ 1,
      HasDerivAt (fun w ↦ F w k) (F' z k) z := by
    refine ae_of_all _ fun k z _ ↦ ?_
    have hlin : HasDerivAt (fun w : ℂ ↦ ((ω * k : ℝ) : ℂ) * w) ((ω * k : ℝ) : ℂ) z := by
      simpa [mul_one] using (hasDerivAt_id z).const_mul ((ω * k : ℝ) : ℂ)
    exact ((hf_deriv _).comp z hlin).const_mul _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ zero_lt_one) (Eventually.of_forall hF_meas) hF0_int hF'_meas
    h_bound hbound_int h_diff).2.differentiableAt

private lemma analyticOnNhd_re_of_differentiable_complex {g : ℝ → ℝ} {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) (heq : ∀ τ : ℝ, g τ = (G (τ : ℂ)).re) :
    AnalyticOnNhd ℝ g Set.univ := by
  have hfun : g = fun τ : ℝ ↦ Complex.reCLM (G (Complex.ofRealCLM τ)) := funext heq
  rw [hfun]
  intro τ _
  exact (Complex.reCLM.analyticAt _).comp
    (((hG.analyticAt (Complex.ofRealCLM τ)).restrictScalars).comp
      (Complex.ofRealCLM.analyticAt τ))

/-- Global real-analyticity on `Set.univ` of the Gaussian-weighted cosine shoreline integral
`τ ↦ ∫ k in Ioi 0, k ^ p * exp(-k ^ 2 / a) * cos(ω * k * τ)` for `0 < a` and `-1 < p`. -/
theorem analyticOnNhd_integral_rpow_exp_neg_sq_mul_cos {a p : ℝ} (ha : 0 < a) (hp : -1 < p)
    (ω : ℝ) :
    AnalyticOnNhd ℝ
      (fun τ : ℝ ↦ ∫ k in Set.Ioi (0 : ℝ),
        k ^ p * Real.exp (-k ^ 2 / a) * Real.cos (ω * k * τ))
      Set.univ := by
  refine analyticOnNhd_re_of_differentiable_complex
    (differentiable_complex_gaussian_trig ha hp ω
      Complex.continuous_cos Complex.continuous_sin.neg
      PaperLib.Complex.norm_cos_le_cosh_im
      (fun w ↦ by simpa using PaperLib.Complex.norm_sin_le_cosh_im w)
      Complex.hasDerivAt_cos)
    fun τ ↦ ?_
  have hint_cast : ∫ k in Set.Ioi (0 : ℝ),
        ((k ^ p * Real.exp (-k ^ 2 / a) : ℝ) : ℂ) * Complex.cos (((ω * k : ℝ) : ℂ) * (τ : ℂ)) =
      ((∫ k in Set.Ioi (0 : ℝ), k ^ p * Real.exp (-k ^ 2 / a) * Real.cos (ω * k * τ) : ℝ) : ℂ) :=
    (setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ by
      rw [← Complex.ofReal_mul (ω * k) τ, ← Complex.ofReal_cos, ← Complex.ofReal_mul]; rfl).trans
      (integral_ofReal (𝕜 := ℂ))
  rw [hint_cast, Complex.ofReal_re]

/-- Global real-analyticity on `Set.univ` of the Gaussian-weighted sine shoreline integral
`τ ↦ ∫ k in Ioi 0, k ^ p * exp(-k ^ 2 / a) * sin(ω * k * τ)` for `0 < a` and `-1 < p`. -/
theorem analyticOnNhd_integral_rpow_exp_neg_sq_mul_sin {a p : ℝ} (ha : 0 < a) (hp : -1 < p)
    (ω : ℝ) :
    AnalyticOnNhd ℝ
      (fun τ : ℝ ↦ ∫ k in Set.Ioi (0 : ℝ),
        k ^ p * Real.exp (-k ^ 2 / a) * Real.sin (ω * k * τ))
      Set.univ := by
  refine analyticOnNhd_re_of_differentiable_complex
    (differentiable_complex_gaussian_trig ha hp ω
      Complex.continuous_sin Complex.continuous_cos
      PaperLib.Complex.norm_sin_le_cosh_im PaperLib.Complex.norm_cos_le_cosh_im
      Complex.hasDerivAt_sin)
    fun τ ↦ ?_
  have hint_cast : ∫ k in Set.Ioi (0 : ℝ),
        ((k ^ p * Real.exp (-k ^ 2 / a) : ℝ) : ℂ) * Complex.sin (((ω * k : ℝ) : ℂ) * (τ : ℂ)) =
      ((∫ k in Set.Ioi (0 : ℝ), k ^ p * Real.exp (-k ^ 2 / a) * Real.sin (ω * k * τ) : ℝ) : ℂ) :=
    (setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ by
      rw [← Complex.ofReal_mul (ω * k) τ, ← Complex.ofReal_sin, ← Complex.ofReal_mul]; rfl).trans
      (integral_ofReal (𝕜 := ℂ))
  rw [hint_cast, Complex.ofReal_re]

end Papers.arxiv_2502_07793
