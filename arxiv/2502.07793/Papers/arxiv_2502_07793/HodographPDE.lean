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

public import Papers.arxiv_2502_07793.BesselKernelCalculus
public import Papers.arxiv_2502_07793.FourierBessel
public import Papers.arxiv_2502_07793.Model

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Hodograph Hyperbolic System, Wave Equation, and Uniform Bounds for Forward Solutions

Proves joint `C^1`/`C^2` regularity, explicit partial derivative formulas, satisfaction of the
linear hyperbolic hodograph system (`\eqref{eq:hyp_proj}`) and second-order hodograph wave equation
(`\eqref{eq:wave}`), and uniform global `L^∞` bounds on `(0, ∞) × ℝ` for the forward
Fourier–Bessel representations `psiForward` (`\eqref{psisol}`) and `phiForward` (`\eqref{phisol}`)
in Section 3 of Alexei Rybkin, Oleksandr Bobrovnikov, Noah Palmer, Daniel
Abramowicz, and Efim Pelinovsky, *Separation of the initial conditions in the inverse problem for
1D non-linear tsunami wave run-up theory* (`arXiv:2502.07793`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_07793.contDiffAt_psiForward`,
  `Papers.arxiv_2502_07793.contDiffAt_phiForward`,
  `Papers.arxiv_2502_07793.contDiffAt_two_phiForward`:
  joint `C^1` and `C^2` regularity of `psiForward` and `phiForward` on `(0, ∞) × ℝ`.
* `Papers.arxiv_2502_07793.deriv_sigma_psiForward`,
  `Papers.arxiv_2502_07793.deriv_tau_psiForward`,
  `Papers.arxiv_2502_07793.deriv_sigma_phiForward`,
  `Papers.arxiv_2502_07793.deriv_tau_phiForward`:
  explicit spectral integral formulas for partial derivatives on `(0, ∞) × ℝ`.
* `Papers.arxiv_2502_07793.satisfiesHodographSystemAt_psiForward_phiForward`,
  `Papers.arxiv_2502_07793.satisfiesHodographWaveAt_psiForward`:
  the forward Fourier–Bessel pair satisfies the linear hyperbolic hodograph system and second-order
  hodograph wave equation on `(0, ∞) × ℝ`.
* `Papers.arxiv_2502_07793.abs_psiForward_le`,
  `Papers.arxiv_2502_07793.abs_phiForward_le`:
  uniform `L^∞` bounds on `(0, ∞) × ℝ`.

## Source correspondence

Corresponds to Section 3 of `file_v6.tex`
(`arXiv:2502.07793`, lines 212–249):
* `\eqref{eq:hyp_proj}`, `\eqref{eq:wave}`, `\eqref{psisol}`, `\eqref{phisol}`:
  `contDiffAt_psiForward`, `contDiffAt_phiForward`, `contDiffAt_two_phiForward`,
  `satisfiesHodographSystemAt_psiForward_phiForward`, `satisfiesHodographWaveAt_psiForward`,
  `abs_psiForward_le`, `abs_phiForward_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Nat Real

namespace Papers.arxiv_2502_07793

private lemma psiHankelMeas_aux {m : ℝ} (hm : 0 < m) (ψ_proj : ℝ → ℝ) :
    AEStronglyMeasurable
      (MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj))
      (volume.restrict (Set.Ioi 0)) :=
  aestronglyMeasurable_besselHankelTransform2 (by linarith [one_div_pos.mpr hm])
    (psiProjQuad ψ_proj)

private lemma phiHankelMeas_aux {m : ℝ} (hm : 0 < m) (φ_proj : ℝ → ℝ) :
    AEStronglyMeasurable
      (MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj))
      (volume.restrict (Set.Ioi 0)) :=
  aestronglyMeasurable_besselHankelTransform2 (by linarith [one_div_pos.mpr hm])
    (phiProjQuad φ_proj)

/-- Joint `C^1` regularity of `psiForward` at `(σ, τ)` with `0 < σ` under spectral integrability. -/
theorem contDiffAt_psiForward {m : ℝ} (hm : 0 < m) (ψ_proj φ_proj : ℝ → ℝ)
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
    ContDiffAt ℝ 1 (Function.uncurry (psiForward m ψ_proj φ_proj)) (σ, τ) := by
  have hcd := contDiffAt_const (c := (4 : ℝ)).mul
    (contDiffAt_one_besselTrigIntegral (m := m) (μ := 1 / m)
      (by linarith [one_div_pos.mpr hm])
      (C₁ := fun k ↦ 1 * k * MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k)
      (C₂ := fun k ↦ -Real.sqrt (m / (m + 1)) * k *
        MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k)
      ((measurable_id.const_mul 1).aestronglyMeasurable.mul (psiHankelMeas_aux hm ψ_proj))
      ((measurable_id.const_mul (-Real.sqrt (m / (m + 1)))).aestronglyMeasurable.mul
        (phiHankelMeas_aux hm φ_proj))
      (integrableOn_rpow_abs_const_mul_id_mul (by ring) hA1)
      (integrableOn_rpow_abs_const_mul_id_mul (by ring) hB1)
      (integrableOn_rpow_abs_const_mul_id_mul (by ring) hA3)
      (integrableOn_rpow_abs_const_mul_id_mul (by ring) hB3) hσ τ)
  refine hcd.congr_of_eventuallyEq (Eventually.of_forall fun ⟨s, t⟩ ↦ ?_)
  rw [Function.uncurry_apply_pair, psiForward_eq_kernel_integral]
  dsimp only [Pi.mul_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
  rw [show -(1 / m) / 2 = -1 / (2 * m) by ring]; ring

/-- Joint `C^1` regularity of `phiForward` at `(σ, τ)` with `0 < σ` under spectral integrability. -/
theorem contDiffAt_phiForward {m : ℝ} (hm : 0 < m) (ψ_proj φ_proj : ℝ → ℝ)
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
    ContDiffAt ℝ 1 (Function.uncurry (phiForward m ψ_proj φ_proj)) (σ, τ) := by
  set ω := Real.sqrt (m / (m + 1))
  have hcd := contDiffAt_const (c := 4 / ω).mul
    (contDiffAt_one_besselTrigIntegral (m := m) (μ := 1 / m + 1)
      (by linarith [one_div_pos.mpr hm])
      (C₁ := fun k ↦ ω * k *
        MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k)
      (C₂ := fun k ↦ 1 * k * MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k)
      ((measurable_id.const_mul ω).aestronglyMeasurable.mul (phiHankelMeas_aux hm φ_proj))
      ((measurable_id.const_mul 1).aestronglyMeasurable.mul (psiHankelMeas_aux hm ψ_proj))
      (integrableOn_rpow_abs_const_mul_id_mul (by ring) hB2)
      (integrableOn_rpow_abs_const_mul_id_mul (by ring) hA2)
      (integrableOn_rpow_abs_const_mul_id_mul (by ring) hB4)
      (integrableOn_rpow_abs_const_mul_id_mul (by ring) hA4) hσ τ)
  refine hcd.congr_of_eventuallyEq (Eventually.of_forall fun ⟨s, t⟩ ↦ ?_)
  rw [Function.uncurry_apply_pair, phiForward_eq_kernel_integral]
  dsimp only [Pi.mul_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
  rw [show -(1 / m + 1) / 2 = -1 / (2 * m) - 1 / 2 by ring]; ring

/-- Joint `C^2` regularity of `phiForward` at `(σ, τ)` with `0 < σ` under spectral integrability
of orders `2 + 1/m` through `6 + 1/m`. -/
theorem contDiffAt_two_phiForward {m : ℝ} (hm : 0 < m) (ψ_proj φ_proj : ℝ → ℝ)
    (hA2 : IntegrableOn
      (fun k ↦ k ^ (2 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m)
        (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hA6 : IntegrableOn
      (fun k ↦ k ^ (6 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m)
        (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB2 : IntegrableOn
      (fun k ↦ k ^ (2 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m + 1)
        (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    (hB6 : IntegrableOn
      (fun k ↦ k ^ (6 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m + 1)
        (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    ContDiffAt ℝ 2 (Function.uncurry (phiForward m ψ_proj φ_proj)) (σ, τ) := by
  set ω := Real.sqrt (m / (m + 1))
  have hcd := contDiffAt_const (c := 4 / ω).mul
    (contDiffAt_two_besselTrigIntegral (m := m) (μ := 1 / m + 1)
      (by linarith [one_div_pos.mpr hm])
      (C₁ := fun k ↦ ω * k *
        MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k)
      (C₂ := fun k ↦ 1 * k * MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k)
      ((measurable_id.const_mul ω).aestronglyMeasurable.mul (phiHankelMeas_aux hm φ_proj))
      ((measurable_id.const_mul 1).aestronglyMeasurable.mul (psiHankelMeas_aux hm ψ_proj))
      (integrableOn_rpow_abs_const_mul_id_mul (by ring) hB2)
      (integrableOn_rpow_abs_const_mul_id_mul (by ring) hA2)
      (integrableOn_rpow_abs_const_mul_id_mul (by ring) hB6)
      (integrableOn_rpow_abs_const_mul_id_mul (by ring) hA6) hσ τ)
  refine hcd.congr_of_eventuallyEq (Eventually.of_forall fun ⟨s, t⟩ ↦ ?_)
  rw [Function.uncurry_apply_pair, phiForward_eq_kernel_integral]
  dsimp only [Pi.mul_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
  rw [show -(1 / m + 1) / 2 = -1 / (2 * m) - 1 / 2 by ring]; ring

private lemma hasFDerivAt_psiForward_aux {m : ℝ} (hm : 0 < m) (ψ_proj φ_proj : ℝ → ℝ)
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
    let A := MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj)
    let B := MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj)
    let ω := Real.sqrt (m / (m + 1))
    let dσ := ∫ k in Set.Ioi (0 : ℝ),
      ((1 * k * A k) * Real.cos (ω * k * τ) + (-ω * k * B k) * Real.sin (ω * k * τ)) *
        (-k * σ ^ (-(1 / m + 1) / 2) * Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ))
    let dτ := ∫ k in Set.Ioi (0 : ℝ),
      (-ω * k * (1 * k * A k) * Real.sin (ω * k * τ) +
        ω * k * (-ω * k * B k) * Real.cos (ω * k * τ)) *
        (σ ^ (-(1 / m) / 2) * Real.besselJ (1 / m) (2 * k * Real.sqrt σ))
    HasFDerivAt (Function.uncurry (psiForward m ψ_proj φ_proj))
      ((4 : ℝ) • (dσ • ContinuousLinearMap.fst ℝ ℝ ℝ + dτ • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (σ, τ) := by
  dsimp only
  set A := MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj)
  set B := MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj)
  set ω := Real.sqrt (m / (m + 1))
  have hpsi_fd := (hasFDerivAt_besselTrigIntegral (m := m) (μ := 1 / m)
    (by linarith [one_div_pos.mpr hm])
    (C₁ := fun k ↦ 1 * k * A k) (C₂ := fun k ↦ -ω * k * B k)
    ((measurable_id.const_mul 1).aestronglyMeasurable.mul (psiHankelMeas_aux hm ψ_proj))
    ((measurable_id.const_mul (-ω)).aestronglyMeasurable.mul (phiHankelMeas_aux hm φ_proj))
    (integrableOn_rpow_abs_const_mul_id_mul (by ring) hA1)
    (integrableOn_rpow_abs_const_mul_id_mul (by ring) hB1)
    (integrableOn_rpow_abs_const_mul_id_mul (by ring) hA3)
    (integrableOn_rpow_abs_const_mul_id_mul (by ring) hB3) hσ τ).const_mul (4 : ℝ)
  have hpsi_eq : (fun q : ℝ × ℝ ↦ (4 : ℝ) * ∫ k in Set.Ioi (0 : ℝ),
        ((1 * k * A k) * Real.cos (ω * k * q.2) + (-ω * k * B k) * Real.sin (ω * k * q.2)) *
          (q.1 ^ (-(1 / m) / 2) * Real.besselJ (1 / m) (2 * k * Real.sqrt q.1))) =
      Function.uncurry (psiForward m ψ_proj φ_proj) := by
    ext ⟨s, t⟩
    rw [Function.uncurry_apply_pair, psiForward_eq_kernel_integral]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
    rw [show -(1 / m) / 2 = -1 / (2 * m) by ring]; ring
  rw [hpsi_eq] at hpsi_fd
  exact hpsi_fd

private lemma hasFDerivAt_phiForward_aux {m : ℝ} (hm : 0 < m) (ψ_proj φ_proj : ℝ → ℝ)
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
    let A := MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj)
    let B := MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj)
    let ω := Real.sqrt (m / (m + 1))
    let dσ := ∫ k in Set.Ioi (0 : ℝ),
      ((ω * k * B k) * Real.cos (ω * k * τ) + (1 * k * A k) * Real.sin (ω * k * τ)) *
        (-k * σ ^ (-(1 / m + 1 + 1) / 2) * Real.besselJ (1 / m + 1 + 1) (2 * k * Real.sqrt σ))
    let dτ := ∫ k in Set.Ioi (0 : ℝ),
      (-ω * k * (ω * k * B k) * Real.sin (ω * k * τ) +
        ω * k * (1 * k * A k) * Real.cos (ω * k * τ)) *
        (σ ^ (-(1 / m + 1) / 2) * Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ))
    HasFDerivAt (Function.uncurry (phiForward m ψ_proj φ_proj))
      ((4 / ω) • (dσ • ContinuousLinearMap.fst ℝ ℝ ℝ + dτ • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (σ, τ) := by
  dsimp only
  set A := MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj)
  set B := MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj)
  set ω := Real.sqrt (m / (m + 1))
  have hphi_fd := (hasFDerivAt_besselTrigIntegral (m := m) (μ := 1 / m + 1)
    (by linarith [one_div_pos.mpr hm])
    (C₁ := fun k ↦ ω * k * B k) (C₂ := fun k ↦ 1 * k * A k)
    ((measurable_id.const_mul ω).aestronglyMeasurable.mul (phiHankelMeas_aux hm φ_proj))
    ((measurable_id.const_mul 1).aestronglyMeasurable.mul (psiHankelMeas_aux hm ψ_proj))
    (integrableOn_rpow_abs_const_mul_id_mul (by ring) hB2)
    (integrableOn_rpow_abs_const_mul_id_mul (by ring) hA2)
    (integrableOn_rpow_abs_const_mul_id_mul (by ring) hB4)
    (integrableOn_rpow_abs_const_mul_id_mul (by ring) hA4) hσ τ).const_mul (4 / ω)
  have hphi_eq : (fun q : ℝ × ℝ ↦ 4 / ω * ∫ k in Set.Ioi (0 : ℝ),
        ((ω * k * B k) * Real.cos (ω * k * q.2) + (1 * k * A k) * Real.sin (ω * k * q.2)) *
          (q.1 ^ (-(1 / m + 1) / 2) * Real.besselJ (1 / m + 1) (2 * k * Real.sqrt q.1))) =
      Function.uncurry (phiForward m ψ_proj φ_proj) := by
    ext ⟨s, t⟩
    rw [Function.uncurry_apply_pair, phiForward_eq_kernel_integral]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
    rw [show -(1 / m + 1) / 2 = -1 / (2 * m) - 1 / 2 by ring]; ring
  rw [hphi_eq] at hphi_fd
  exact hphi_fd

/-- Spatial partial derivative `∂_σ (psiForward m ψ_proj φ_proj)` on `(0, ∞) × ℝ`. -/
theorem deriv_sigma_psiForward {m : ℝ} (hm : 0 < m) (ψ_proj φ_proj : ℝ → ℝ)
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
    deriv (fun s ↦ psiForward m ψ_proj φ_proj s τ) σ =
      let A := MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj)
      let B := MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj)
      let ω := Real.sqrt (m / (m + 1))
      4 * ∫ k in Set.Ioi (0 : ℝ),
        ((1 * k * A k) * Real.cos (ω * k * τ) + (-ω * k * B k) * Real.sin (ω * k * τ)) *
          (-k * σ ^ (-(1 / m + 1) / 2) * Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ)) := by
  have hpsi_fd := hasFDerivAt_psiForward_aux hm ψ_proj φ_proj hA1 hA3 hB1 hB3 hσ τ
  have hcomp : HasDerivAt (fun s ↦ psiForward m ψ_proj φ_proj s τ) _ σ :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (s, τ)) σ hpsi_fd
      (HasDerivAt.prodMk (hasDerivAt_id' σ) (hasDerivAt_const σ τ))
  exact (hcomp.congr_deriv (by
    simp only [smul_apply, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring)).deriv

/-- Temporal partial derivative `∂_τ (psiForward m ψ_proj φ_proj)` on `(0, ∞) × ℝ`. -/
theorem deriv_tau_psiForward {m : ℝ} (hm : 0 < m) (ψ_proj φ_proj : ℝ → ℝ)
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
    deriv (fun t ↦ psiForward m ψ_proj φ_proj σ t) τ =
      let A := MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj)
      let B := MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj)
      let ω := Real.sqrt (m / (m + 1))
      4 * ∫ k in Set.Ioi (0 : ℝ),
        (-ω * k * (1 * k * A k) * Real.sin (ω * k * τ) +
          ω * k * (-ω * k * B k) * Real.cos (ω * k * τ)) *
          (σ ^ (-(1 / m) / 2) * Real.besselJ (1 / m) (2 * k * Real.sqrt σ)) := by
  have hpsi_fd := hasFDerivAt_psiForward_aux hm ψ_proj φ_proj hA1 hA3 hB1 hB3 hσ τ
  have hcomp : HasDerivAt (fun t ↦ psiForward m ψ_proj φ_proj σ t) _ τ :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ (σ, t)) τ hpsi_fd
      (HasDerivAt.prodMk (hasDerivAt_const τ σ) (hasDerivAt_id' τ))
  exact (hcomp.congr_deriv (by
    simp only [smul_apply, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring)).deriv

/-- Spatial partial derivative `∂_σ (phiForward m ψ_proj φ_proj)` on `(0, ∞) × ℝ`. -/
theorem deriv_sigma_phiForward {m : ℝ} (hm : 0 < m) (ψ_proj φ_proj : ℝ → ℝ)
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
    deriv (fun s ↦ phiForward m ψ_proj φ_proj s τ) σ =
      let A := MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj)
      let B := MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj)
      let ω := Real.sqrt (m / (m + 1))
      4 / ω * ∫ k in Set.Ioi (0 : ℝ),
        ((ω * k * B k) * Real.cos (ω * k * τ) + (1 * k * A k) * Real.sin (ω * k * τ)) *
          (-k * σ ^ (-(1 / m + 1 + 1) / 2) *
            Real.besselJ (1 / m + 1 + 1) (2 * k * Real.sqrt σ)) := by
  have hphi_fd := hasFDerivAt_phiForward_aux hm ψ_proj φ_proj hA2 hA4 hB2 hB4 hσ τ
  have hcomp : HasDerivAt (fun s ↦ phiForward m ψ_proj φ_proj s τ) _ σ :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (s, τ)) σ hphi_fd
      (HasDerivAt.prodMk (hasDerivAt_id' σ) (hasDerivAt_const σ τ))
  exact (hcomp.congr_deriv (by
    simp only [smul_apply, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring)).deriv

/-- Temporal partial derivative `∂_τ (phiForward m ψ_proj φ_proj)` on `(0, ∞) × ℝ`. -/
theorem deriv_tau_phiForward {m : ℝ} (hm : 0 < m) (ψ_proj φ_proj : ℝ → ℝ)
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
    deriv (fun t ↦ phiForward m ψ_proj φ_proj σ t) τ =
      let A := MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj)
      let B := MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj)
      let ω := Real.sqrt (m / (m + 1))
      4 / ω * ∫ k in Set.Ioi (0 : ℝ),
        (-ω * k * (ω * k * B k) * Real.sin (ω * k * τ) +
          ω * k * (1 * k * A k) * Real.cos (ω * k * τ)) *
          (σ ^ (-(1 / m + 1) / 2) * Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ)) := by
  have hphi_fd := hasFDerivAt_phiForward_aux hm ψ_proj φ_proj hA2 hA4 hB2 hB4 hσ τ
  have hcomp : HasDerivAt (fun t ↦ phiForward m ψ_proj φ_proj σ t) _ τ :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ (σ, t)) τ hphi_fd
      (HasDerivAt.prodMk (hasDerivAt_const τ σ) (hasDerivAt_id' τ))
  exact (hcomp.congr_deriv (by
    simp only [smul_apply, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring)).deriv

/-- The Fourier–Bessel representations `psiForward` and `phiForward` satisfy the linear hyperbolic
hodograph system `SatisfiesHodographSystemAt m` at every `(σ, τ)` with `0 < σ` under spectral
integrability of orders `1 + 1/m` through `4 + 1/m`. -/
theorem satisfiesHodographSystemAt_psiForward_phiForward {m : ℝ} (hm : 0 < m)
    (ψ_proj φ_proj : ℝ → ℝ)
    (hA1 : IntegrableOn
      (fun k ↦ k ^ (1 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m)
        (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hA4 : IntegrableOn
      (fun k ↦ k ^ (4 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m)
        (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB1 : IntegrableOn
      (fun k ↦ k ^ (1 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m + 1)
        (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    (hB4 : IntegrableOn
      (fun k ↦ k ^ (4 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m + 1)
        (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    SatisfiesHodographSystemAt m (psiForward m ψ_proj φ_proj) (phiForward m ψ_proj φ_proj)
      σ τ := by
  set A := MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj)
  set B := MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj)
  set ω := Real.sqrt (m / (m + 1))
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (div_pos hm (by linarith))
  have hω_sq : ω ^ 2 = m / (m + 1) := Real.sq_sqrt (div_nonneg hm.le (by linarith))
  have hA2 := integrableOn_rpow_abs_of_le_of_le (p₀ := 1 + 1 / m) (p := 2 + 1 / m)
    (p₁ := 4 + 1 / m) (by linarith) (by linarith) hA1 hA4
  have hA3 := integrableOn_rpow_abs_of_le_of_le (p₀ := 1 + 1 / m) (p := 3 + 1 / m)
    (p₁ := 4 + 1 / m) (by linarith) (by linarith) hA1 hA4
  have hB2 := integrableOn_rpow_abs_of_le_of_le (p₀ := 1 + 1 / m) (p := 2 + 1 / m)
    (p₁ := 4 + 1 / m) (by linarith) (by linarith) hB1 hB4
  have hB3 := integrableOn_rpow_abs_of_le_of_le (p₀ := 1 + 1 / m) (p := 3 + 1 / m)
    (p₁ := 4 + 1 / m) (by linarith) (by linarith) hB1 hB4
  have hν0 : -1 < 1 / m := by linarith [one_div_pos.mpr hm]
  have hν1 : -1 < 1 / m + 1 := by linarith [one_div_pos.mpr hm]
  have hA_meas := aestronglyMeasurable_besselHankelTransform2 hν0 (psiProjQuad ψ_proj)
  have hB_meas := aestronglyMeasurable_besselHankelTransform2 hν1 (phiProjQuad φ_proj)
  have h2B := integrableOn_rpow_abs_const_mul_id_mul (μ := 1 / m + 1) (c := ω) (by ring) hB2
  have h2A := integrableOn_rpow_abs_const_mul_id_mul (μ := 1 / m + 1) (c := 1) (by ring) hA2
  have h4B := integrableOn_rpow_abs_const_mul_id_mul (μ := 1 / m + 1 + 2) (c := ω) (by ring) hB4
  have h4A := integrableOn_rpow_abs_const_mul_id_mul (μ := 1 / m + 1 + 2) (c := 1) (by ring) hA4
  have hdpsi_σ := deriv_sigma_psiForward hm ψ_proj φ_proj hA1 hA3 hB1 hB3 hσ τ
  have hdpsi_τ := deriv_tau_psiForward hm ψ_proj φ_proj hA1 hA3 hB1 hB3 hσ τ
  have hdphi_σ := deriv_sigma_phiForward hm ψ_proj φ_proj hA2 hA4 hB2 hB4 hσ τ
  have hdphi_τ := deriv_tau_phiForward hm ψ_proj φ_proj hA2 hA4 hB2 hB4 hσ τ
  rw [satisfiesHodographSystemAt_def]
  refine ⟨?_, ?_⟩
  · rw [hdpsi_τ, hdphi_σ, phiForward_eq_kernel_integral]
    dsimp only
    have hm1_ne : m + 1 ≠ 0 := by linarith
    have hm_ne : m ≠ 0 := hm.ne'
    have htr_φ (k : ℝ) :
        |(ω * k * B k) * Real.cos (ω * k * τ) + (1 * k * A k) * Real.sin (ω * k * τ)| ≤
          |ω * k * B k| + |1 * k * A k| := by
      calc |(ω * k * B k) * Real.cos (ω * k * τ) + (1 * k * A k) * Real.sin (ω * k * τ)|
          ≤ |(ω * k * B k) * Real.cos (ω * k * τ)| +
              |(1 * k * A k) * Real.sin (ω * k * τ)| := abs_add_le _ _
        _ = |ω * k * B k| * |Real.cos (ω * k * τ)| +
              |1 * k * A k| * |Real.sin (ω * k * τ)| := by
            rw [abs_mul (ω * k * B k), abs_mul (1 * k * A k)]
        _ ≤ |ω * k * B k| * 1 + |1 * k * A k| * 1 := by
            gcongr; exacts [Real.abs_cos_le_one _, Real.abs_sin_le_one _]
        _ = |ω * k * B k| + |1 * k * A k| := by ring
    have hsm_trig : AEStronglyMeasurable
        (fun k : ℝ ↦ (ω * k * B k) * Real.cos (ω * k * τ) + (1 * k * A k) * Real.sin (ω * k * τ))
        (volume.restrict (Set.Ioi 0)) :=
      ((((measurable_id.const_mul ω).aestronglyMeasurable.mul hB_meas).mul
        (Real.continuous_cos.measurable.comp
          (((measurable_const (a := ω)).mul measurable_id).mul_const τ)).aestronglyMeasurable).add
        (((measurable_id.const_mul 1).aestronglyMeasurable.mul hA_meas).mul
          (Real.continuous_sin.measurable.comp
            (((measurable_const (a := ω)).mul measurable_id).mul_const τ)).aestronglyMeasurable))
    have hφ_int : IntegrableOn
        (fun k ↦ ((ω * k * B k) * Real.cos (ω * k * τ) + (1 * k * A k) * Real.sin (ω * k * τ)) *
          (σ ^ (-(1 / m + 1) / 2) * Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ)))
        (Set.Ioi 0) volume := by
      refine ((h2B.const_mul (Real.Gamma (1 / m + 2))⁻¹).add
        (h2A.const_mul (Real.Gamma (1 / m + 2))⁻¹)).mono'
        (hsm_trig.mul ((measurable_const.mul ((measurable_besselJ_real (1 / m + 1)).comp
          ((measurable_const.mul measurable_id).mul_const (Real.sqrt σ)))).aestronglyMeasurable)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have hk0 : 0 < k := Set.mem_Ioi.mp hk
      have hK := abs_rpow_neg_div_two_mul_besselJ_sqrt_le (μ := 1 / m + 1)
        (by linarith [one_div_pos.mpr hm]) hσ hk0
      rw [show (1 / m + 1) + 1 = 1 / m + 2 by ring] at hK
      have htr := htr_φ k
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul]
      calc |(ω * k * B k) * Real.cos (ω * k * τ) + (1 * k * A k) * Real.sin (ω * k * τ)| *
            |σ ^ (-(1 / m + 1) / 2) * Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ)|
          ≤ (|ω * k * B k| + |1 * k * A k|) * (k ^ (1 / m + 1) / Real.Gamma (1 / m + 2)) := by
            gcongr
        _ = _ := by ring
    have hdφ_int : IntegrableOn
        (fun k ↦ ((ω * k * B k) * Real.cos (ω * k * τ) + (1 * k * A k) * Real.sin (ω * k * τ)) *
          (-k * σ ^ (-(1 / m + 1 + 1) / 2) *
            Real.besselJ (1 / m + 1 + 1) (2 * k * Real.sqrt σ)))
        (Set.Ioi 0) volume := by
      have hsm_k : AEStronglyMeasurable
          (fun k : ℝ ↦ -k * σ ^ (-(1 / m + 1 + 1) / 2) *
            Real.besselJ (1 / m + 1 + 1) (2 * k * Real.sqrt σ))
          (volume.restrict (Set.Ioi 0)) :=
        ((measurable_id.neg.mul_const (σ ^ (-(1 / m + 1 + 1) / 2))).mul
          ((measurable_besselJ_real (1 / m + 1 + 1)).comp
            ((measurable_id.const_mul 2).mul_const (Real.sqrt σ)))).aestronglyMeasurable
      refine ((h4B.const_mul (Real.Gamma (1 / m + 3))⁻¹).add
        (h4A.const_mul (Real.Gamma (1 / m + 3))⁻¹)).mono' (hsm_trig.mul hsm_k) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have hk0 : 0 < k := Set.mem_Ioi.mp hk
      have hK := abs_rpow_neg_div_two_mul_besselJ_sqrt_le (μ := 1 / m + 1 + 1)
        (by linarith [one_div_pos.mpr hm]) hσ hk0
      rw [show (1 / m + 1 + 1) + 1 = 1 / m + 3 by ring] at hK
      have hp : k * k ^ (1 / m + 1 + 1) = k ^ (1 / m + 1 + 2) := by
        nth_rw 1 [← Real.rpow_one k]
        rw [← Real.rpow_add hk0, show 1 + (1 / m + 1 + 1) = 1 / m + 1 + 2 by ring]
      have htr := htr_φ k
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, show ((ω * k * B k) * Real.cos (ω * k * τ) +
            (1 * k * A k) * Real.sin (ω * k * τ)) *
            (-k * σ ^ (-(1 / m + 1 + 1) / 2) *
              Real.besselJ (1 / m + 1 + 1) (2 * k * Real.sqrt σ)) =
          -(((ω * k * B k) * Real.cos (ω * k * τ) + (1 * k * A k) * Real.sin (ω * k * τ)) * k *
            (σ ^ (-(1 / m + 1 + 1) / 2) *
              Real.besselJ (1 / m + 1 + 1) (2 * k * Real.sqrt σ))) by ring,
        abs_neg, abs_mul, abs_mul, abs_of_pos hk0]
      calc |(ω * k * B k) * Real.cos (ω * k * τ) + (1 * k * A k) * Real.sin (ω * k * τ)| * k *
            |σ ^ (-(1 / m + 1 + 1) / 2) * Real.besselJ (1 / m + 1 + 1) (2 * k * Real.sqrt σ)|
          ≤ (|ω * k * B k| + |1 * k * A k|) * k *
              (k ^ (1 / m + 1 + 1) / Real.Gamma (1 / m + 3)) := by gcongr
        _ = _ := by rw [← hp]; ring
    have hφ_rew :
        4 / ω * ∫ k in Set.Ioi (0 : ℝ),
          k * (A k * Real.sin (ω * k * τ) + ω * B k * Real.cos (ω * k * τ)) *
            (σ ^ (-1 / (2 * m) - 1 / 2) * Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ)) =
        4 / ω * ∫ k in Set.Ioi (0 : ℝ),
          ((ω * k * B k) * Real.cos (ω * k * τ) + (1 * k * A k) * Real.sin (ω * k * τ)) *
            (σ ^ (-(1 / m + 1) / 2) * Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ)) := by
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
      rw [show -1 / (2 * m) - 1 / 2 = -(1 / m + 1) / 2 by ring]; ring
    rw [hφ_rew]
    have hcomb_int :
        m / (m + 1) * σ *
          (4 / ω * ∫ k in Set.Ioi (0 : ℝ),
            ((ω * k * B k) * Real.cos (ω * k * τ) + (1 * k * A k) * Real.sin (ω * k * τ)) *
              (-k * σ ^ (-(1 / m + 1 + 1) / 2) *
                Real.besselJ (1 / m + 1 + 1) (2 * k * Real.sqrt σ))) +
        4 / ω * ∫ k in Set.Ioi (0 : ℝ),
          ((ω * k * B k) * Real.cos (ω * k * τ) + (1 * k * A k) * Real.sin (ω * k * τ)) *
            (σ ^ (-(1 / m + 1) / 2) * Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ)) =
        4 * ∫ k in Set.Ioi (0 : ℝ),
          (ω * k * (1 * k * A k) * Real.sin (ω * k * τ) +
            ω ^ 2 * k * (k * B k) * Real.cos (ω * k * τ)) *
            (σ ^ (-(1 / m) / 2) * Real.besselJ (1 / m) (2 * k * Real.sqrt σ)) := by
      rw [show m / (m + 1) * σ *
            (4 / ω * ∫ k in Set.Ioi (0 : ℝ),
              ((ω * k * B k) * Real.cos (ω * k * τ) + (1 * k * A k) * Real.sin (ω * k * τ)) *
                (-k * σ ^ (-(1 / m + 1 + 1) / 2) *
                  Real.besselJ (1 / m + 1 + 1) (2 * k * Real.sqrt σ))) =
          4 / ω * (m / (m + 1) * σ * ∫ k in Set.Ioi (0 : ℝ),
            ((ω * k * B k) * Real.cos (ω * k * τ) + (1 * k * A k) * Real.sin (ω * k * τ)) *
              (-k * σ ^ (-(1 / m + 1 + 1) / 2) *
                Real.besselJ (1 / m + 1 + 1) (2 * k * Real.sqrt σ))) by ring,
        ← integral_const_mul (m / (m + 1) * σ), ← mul_add,
        ← integral_add (hdφ_int.const_mul _) hφ_int,
        ← integral_const_mul (4 / ω), ← integral_const_mul 4]
      refine setIntegral_congr_fun measurableSet_Ioi fun k hk ↦ ?_
      have hk0 : 0 < k := Set.mem_Ioi.mp hk
      have hrec := add_one_mul_add_mul_deriv_rpow_neg_div_two_mul_besselJ_sqrt (1 / m) hk0 hσ
      rw [deriv_rpow_neg_div_two_mul_besselJ_sqrt (1 / m + 1) hk0 hσ] at hrec
      have hcoeff : m / (m + 1) * (1 / m + 1) = 1 := by field_simp [hm_ne, hm1_ne]; ring
      have hker :
          m / (m + 1) * σ * (-k * σ ^ (-(1 / m + 1 + 1) / 2) *
              Real.besselJ (1 / m + 1 + 1) (2 * k * Real.sqrt σ)) +
            σ ^ (-(1 / m + 1) / 2) * Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ) =
          ω ^ 2 * k * (σ ^ (-(1 / m) / 2) * Real.besselJ (1 / m) (2 * k * Real.sqrt σ)) := by
        calc m / (m + 1) * σ * (-k * σ ^ (-(1 / m + 1 + 1) / 2) *
                Real.besselJ (1 / m + 1 + 1) (2 * k * Real.sqrt σ)) +
              σ ^ (-(1 / m + 1) / 2) * Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ)
            = m / (m + 1) *
                ((1 / m + 1) * (σ ^ (-(1 / m + 1) / 2) *
                  Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ)) +
                σ * (-k * σ ^ (-(1 / m + 1 + 1) / 2) *
                  Real.besselJ (1 / m + 1 + 1) (2 * k * Real.sqrt σ))) := by
              linear_combination (σ ^ (-(1 / m + 1) / 2) *
                Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ)) * hcoeff.symm
          _ = _ := by rw [hrec, hω_sq]; ring
      calc 4 / ω * (m / (m + 1) * σ *
              (((ω * k * B k) * Real.cos (ω * k * τ) + (1 * k * A k) * Real.sin (ω * k * τ)) *
                (-k * σ ^ (-(1 / m + 1 + 1) / 2) *
                  Real.besselJ (1 / m + 1 + 1) (2 * k * Real.sqrt σ))) +
            ((ω * k * B k) * Real.cos (ω * k * τ) + (1 * k * A k) * Real.sin (ω * k * τ)) *
              (σ ^ (-(1 / m + 1) / 2) * Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ)))
          = 4 / ω * (((ω * k * B k) * Real.cos (ω * k * τ) + (1 * k * A k) * Real.sin (ω * k * τ)) *
              (m / (m + 1) * σ * (-k * σ ^ (-(1 / m + 1 + 1) / 2) *
                Real.besselJ (1 / m + 1 + 1) (2 * k * Real.sqrt σ)) +
              σ ^ (-(1 / m + 1) / 2) * Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ))) := by ring
        _ = 4 / ω * (((ω * k * B k) * Real.cos (ω * k * τ) + (1 * k * A k) * Real.sin (ω * k * τ)) *
              (ω ^ 2 * k * (σ ^ (-(1 / m) / 2) * Real.besselJ (1 / m) (2 * k * Real.sqrt σ)))) := by
            rw [hker]
        _ = 4 * ((ω * k * (1 * k * A k) * Real.sin (ω * k * τ) +
              ω ^ 2 * k * (k * B k) * Real.cos (ω * k * τ)) *
              (σ ^ (-(1 / m) / 2) * Real.besselJ (1 / m) (2 * k * Real.sqrt σ))) := by
            rw [div_eq_mul_inv]
            linear_combination (4 * ((ω * k * B k) * Real.cos (ω * k * τ) +
                (1 * k * A k) * Real.sin (ω * k * τ)) *
              (ω * k * (σ ^ (-(1 / m) / 2) * Real.besselJ (1 / m) (2 * k * Real.sqrt σ)))) *
              inv_mul_cancel₀ hω_pos.ne'
    have hneg_eq :
        ∫ k in Set.Ioi (0 : ℝ),
          (-ω * k * (1 * k * A k) * Real.sin (ω * k * τ) +
            ω * k * (-ω * k * B k) * Real.cos (ω * k * τ)) *
            (σ ^ (-(1 / m) / 2) * Real.besselJ (1 / m) (2 * k * Real.sqrt σ)) =
        -∫ k in Set.Ioi (0 : ℝ),
          (ω * k * (1 * k * A k) * Real.sin (ω * k * τ) +
            ω ^ 2 * k * (k * B k) * Real.cos (ω * k * τ)) *
            (σ ^ (-(1 / m) / 2) * Real.besselJ (1 / m) (2 * k * Real.sqrt σ)) := by
      rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ by ring
    linarith [hcomb_int, congrArg (4 * ·) hneg_eq]
  · dsimp only at hdphi_τ hdpsi_σ
    rw [hdphi_τ, hdpsi_σ, ← integral_const_mul (4 / ω), ← integral_const_mul 4]
    have heq_int :
        ∫ k in Set.Ioi (0 : ℝ),
          4 / ω * ((-ω * k * (ω * k * B k) * Real.sin (ω * k * τ) +
              ω * k * (1 * k * A k) * Real.cos (ω * k * τ)) *
            (σ ^ (-(1 / m + 1) / 2) * Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ))) =
        -∫ k in Set.Ioi (0 : ℝ),
          4 * (((1 * k * A k) * Real.cos (ω * k * τ) + (-ω * k * B k) * Real.sin (ω * k * τ)) *
            (-k * σ ^ (-(1 / m + 1) / 2) * Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ))) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
      rw [div_eq_mul_inv]
      linear_combination (4 * k * ((1 * k * A k) * Real.cos (ω * k * τ) -
          (ω * k * B k) * Real.sin (ω * k * τ)) *
        (σ ^ (-(1 / m + 1) / 2) * Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ))) *
        inv_mul_cancel₀ hω_pos.ne'
    linarith [heq_int]

/-- The forward Fourier–Bessel pressure `psiForward m ψ_proj φ_proj` satisfies the second-order
linear hodograph wave equation `SatisfiesHodographWaveAt m` at every `(σ, τ)` with `0 < σ` under
spectral integrability of orders `1 + 1/m` through `6 + 1/m`. -/
theorem satisfiesHodographWaveAt_psiForward {m : ℝ} (hm : 0 < m)
    (ψ_proj φ_proj : ℝ → ℝ)
    (hA1 : IntegrableOn
      (fun k ↦ k ^ (1 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m)
        (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hA6 : IntegrableOn
      (fun k ↦ k ^ (6 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m)
        (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB1 : IntegrableOn
      (fun k ↦ k ^ (1 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m + 1)
        (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    (hB6 : IntegrableOn
      (fun k ↦ k ^ (6 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m + 1)
        (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    SatisfiesHodographWaveAt m (psiForward m ψ_proj φ_proj) σ τ := by
  have hA2 := integrableOn_rpow_abs_of_le_of_le (p₀ := 1 + 1 / m) (p := 2 + 1 / m)
    (p₁ := 6 + 1 / m) (by linarith) (by linarith) hA1 hA6
  have hA4 := integrableOn_rpow_abs_of_le_of_le (p₀ := 1 + 1 / m) (p := 4 + 1 / m)
    (p₁ := 6 + 1 / m) (by linarith) (by linarith) hA1 hA6
  have hB2 := integrableOn_rpow_abs_of_le_of_le (p₀ := 1 + 1 / m) (p := 2 + 1 / m)
    (p₁ := 6 + 1 / m) (by linarith) (by linarith) hB1 hB6
  have hB4 := integrableOn_rpow_abs_of_le_of_le (p₀ := 1 + 1 / m) (p := 4 + 1 / m)
    (p₁ := 6 + 1 / m) (by linarith) (by linarith) hB1 hB6
  exact satisfiesHodographWaveAt_of_hodographSystem
    (U := {q : ℝ × ℝ | 0 < q.1}) (isOpen_lt continuous_const continuous_fst) hσ
    (contDiffAt_two_phiForward hm ψ_proj φ_proj hA2 hA6 hB2 hB6 hσ τ)
    (fun q hq ↦ satisfiesHodographSystemAt_psiForward_phiForward hm ψ_proj φ_proj
      hA1 hA4 hB1 hB4 (Set.mem_ofPred.mp hq) q.2)

/-- Global `L^∞` bound on `|psiForward m ψ_proj φ_proj σ τ|` uniformly for `0 < σ` and `τ : ℝ`. -/
theorem abs_psiForward_le {m : ℝ} (hm : 0 < m) (ψ_proj φ_proj : ℝ → ℝ)
    (hA1 : IntegrableOn
      (fun k ↦ k ^ (1 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m)
        (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB1 : IntegrableOn
      (fun k ↦ k ^ (1 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m + 1)
        (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    |psiForward m ψ_proj φ_proj σ τ| ≤
      4 / Real.Gamma (1 / m + 1) *
        ∫ k in Set.Ioi (0 : ℝ),
          k ^ (1 + 1 / m) *
            (|MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k| +
              Real.sqrt (m / (m + 1)) *
                |MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) := by
  set A := MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj)
  set B := MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj)
  set ω := Real.sqrt (m / (m + 1))
  have hb_int : IntegrableOn
      (fun k ↦ (Real.Gamma (1 / m + 1))⁻¹ *
        (k ^ (1 + 1 / m) * (|A k| + ω * |B k|))) (Set.Ioi 0) volume := by
    refine Integrable.congr ((hA1.add (hB1.const_mul ω)).const_mul (Real.Gamma (1 / m + 1))⁻¹) ?_
    filter_upwards with k; dsimp only [Pi.add_apply]; ring
  rw [psiForward_eq_kernel_integral]
  dsimp only
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  let f_ker : ℝ → ℝ := fun k ↦
    k * (A k * Real.cos (ω * k * τ) - ω * B k * Real.sin (ω * k * τ)) *
      (σ ^ (-1 / (2 * m)) * Real.besselJ (1 / m) (2 * k * Real.sqrt σ))
  have hint_le :
      |∫ k in Set.Ioi (0 : ℝ), f_ker k| ≤
      ∫ k in Set.Ioi (0 : ℝ),
        (Real.Gamma (1 / m + 1))⁻¹ * (k ^ (1 + 1 / m) * (|A k| + ω * |B k|)) := by
    refine (norm_integral_le_integral_norm f_ker).trans
      (integral_mono_of_nonneg (ae_of_all _ fun k ↦ norm_nonneg (f_ker k)) hb_int ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk0 : 0 < k := Set.mem_Ioi.mp hk
    have hK := abs_rpow_neg_div_two_mul_besselJ_sqrt_le (μ := 1 / m)
      (by linarith [one_div_pos.mpr hm]) hσ hk0
    rw [show -(1 / m) / 2 = -1 / (2 * m) by ring] at hK
    have hp : k * k ^ (1 / m) = k ^ (1 + 1 / m) := by
      nth_rw 1 [← Real.rpow_one k]; rw [← Real.rpow_add hk0]
    have htr : |A k * Real.cos (ω * k * τ) - ω * B k * Real.sin (ω * k * τ)| ≤
        |A k| + ω * |B k| := by
      calc |A k * Real.cos (ω * k * τ) - ω * B k * Real.sin (ω * k * τ)|
          ≤ |A k * Real.cos (ω * k * τ)| + |ω * B k * Real.sin (ω * k * τ)| := abs_sub _ _
        _ = |A k| * |Real.cos (ω * k * τ)| + ω * |B k| * |Real.sin (ω * k * τ)| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ |A k| * 1 + ω * |B k| * 1 := by
            gcongr; exacts [Real.abs_cos_le_one _, Real.abs_sin_le_one _]
        _ = |A k| + ω * |B k| := by ring
    dsimp only [f_ker]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hk0]
    calc k * |A k * Real.cos (ω * k * τ) - ω * B k * Real.sin (ω * k * τ)| *
          |σ ^ (-1 / (2 * m)) * Real.besselJ (1 / m) (2 * k * Real.sqrt σ)|
        ≤ k * (|A k| + ω * |B k|) * (k ^ (1 / m) / Real.Gamma (1 / m + 1)) := by gcongr
      _ = _ := by rw [← hp]; ring
  calc 4 * |∫ k in Set.Ioi (0 : ℝ), f_ker k|
      ≤ 4 * ∫ k in Set.Ioi (0 : ℝ),
          (Real.Gamma (1 / m + 1))⁻¹ * (k ^ (1 + 1 / m) * (|A k| + ω * |B k|)) :=
        mul_le_mul_of_nonneg_left hint_le (by norm_num)
    _ = 4 / Real.Gamma (1 / m + 1) *
          ∫ k in Set.Ioi (0 : ℝ), k ^ (1 + 1 / m) * (|A k| + ω * |B k|) := by
        rw [integral_const_mul]; ring

/-- Global `L^∞` bound on `|phiForward m ψ_proj φ_proj σ τ|` uniformly for `0 < σ` and `τ : ℝ`. -/
theorem abs_phiForward_le {m : ℝ} (hm : 0 < m) (ψ_proj φ_proj : ℝ → ℝ)
    (hA2 : IntegrableOn
      (fun k ↦ k ^ (2 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m)
        (psiProjQuad ψ_proj) k|) (Set.Ioi 0) volume)
    (hB2 : IntegrableOn
      (fun k ↦ k ^ (2 + 1 / m) * |MeasureTheory.besselHankelTransform2 (1 / m + 1)
        (phiProjQuad φ_proj) k|) (Set.Ioi 0) volume)
    {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    |phiForward m ψ_proj φ_proj σ τ| ≤
      4 / (Real.sqrt (m / (m + 1)) * Real.Gamma (2 + 1 / m)) *
        ∫ k in Set.Ioi (0 : ℝ),
          k ^ (2 + 1 / m) *
            (|MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj) k| +
              Real.sqrt (m / (m + 1)) *
                |MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj) k|) := by
  set A := MeasureTheory.besselHankelTransform2 (1 / m) (psiProjQuad ψ_proj)
  set B := MeasureTheory.besselHankelTransform2 (1 / m + 1) (phiProjQuad φ_proj)
  set ω := Real.sqrt (m / (m + 1))
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (div_pos hm (by linarith))
  have hb_int : IntegrableOn
      (fun k ↦ (Real.Gamma (2 + 1 / m))⁻¹ *
        (k ^ (2 + 1 / m) * (|A k| + ω * |B k|))) (Set.Ioi 0) volume := by
    refine Integrable.congr ((hA2.add (hB2.const_mul ω)).const_mul (Real.Gamma (2 + 1 / m))⁻¹) ?_
    filter_upwards with k; dsimp only [Pi.add_apply]; ring
  rw [phiForward_eq_kernel_integral]
  dsimp only
  rw [abs_mul, abs_of_pos (div_pos (by norm_num) hω_pos)]
  let f_ker : ℝ → ℝ := fun k ↦
    k * (A k * Real.sin (ω * k * τ) + ω * B k * Real.cos (ω * k * τ)) *
      (σ ^ (-1 / (2 * m) - 1 / 2) * Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ))
  have hint_le :
      |∫ k in Set.Ioi (0 : ℝ), f_ker k| ≤
      ∫ k in Set.Ioi (0 : ℝ),
        (Real.Gamma (2 + 1 / m))⁻¹ * (k ^ (2 + 1 / m) * (|A k| + ω * |B k|)) := by
    refine (norm_integral_le_integral_norm f_ker).trans
      (integral_mono_of_nonneg (ae_of_all _ fun k ↦ norm_nonneg (f_ker k)) hb_int ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk0 : 0 < k := Set.mem_Ioi.mp hk
    have hK := abs_rpow_neg_div_two_mul_besselJ_sqrt_le (μ := 1 / m + 1)
      (by linarith [one_div_pos.mpr hm]) hσ hk0
    rw [show -(1 / m + 1) / 2 = -1 / (2 * m) - 1 / 2 by ring,
      show (1 / m + 1) + 1 = 2 + 1 / m by ring] at hK
    have hp : k * k ^ (1 / m + 1) = k ^ (2 + 1 / m) := by
      nth_rw 1 [← Real.rpow_one k]
      rw [← Real.rpow_add hk0, show 1 + (1 / m + 1) = 2 + 1 / m by ring]
    have htr : |A k * Real.sin (ω * k * τ) + ω * B k * Real.cos (ω * k * τ)| ≤
        |A k| + ω * |B k| := by
      calc |A k * Real.sin (ω * k * τ) + ω * B k * Real.cos (ω * k * τ)|
          ≤ |A k * Real.sin (ω * k * τ)| + |ω * B k * Real.cos (ω * k * τ)| := abs_add_le _ _
        _ = |A k| * |Real.sin (ω * k * τ)| + ω * |B k| * |Real.cos (ω * k * τ)| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ |A k| * 1 + ω * |B k| * 1 := by
            gcongr; exacts [Real.abs_sin_le_one _, Real.abs_cos_le_one _]
        _ = |A k| + ω * |B k| := by ring
    dsimp only [f_ker]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hk0]
    calc k * |A k * Real.sin (ω * k * τ) + ω * B k * Real.cos (ω * k * τ)| *
          |σ ^ (-1 / (2 * m) - 1 / 2) * Real.besselJ (1 / m + 1) (2 * k * Real.sqrt σ)|
        ≤ k * (|A k| + ω * |B k|) * (k ^ (1 / m + 1) / Real.Gamma (2 + 1 / m)) := by gcongr
      _ = _ := by rw [← hp]; ring
  calc 4 / ω * |∫ k in Set.Ioi (0 : ℝ), f_ker k|
      ≤ 4 / ω * ∫ k in Set.Ioi (0 : ℝ),
          (Real.Gamma (2 + 1 / m))⁻¹ * (k ^ (2 + 1 / m) * (|A k| + ω * |B k|)) :=
        mul_le_mul_of_nonneg_left hint_le (div_nonneg (by norm_num) hω_pos.le)
    _ = 4 / (ω * Real.Gamma (2 + 1 / m)) *
          ∫ k in Set.Ioi (0 : ℝ), k ^ (2 + 1 / m) * (|A k| + ω * |B k|) := by
        rw [integral_const_mul]; ring

end Papers.arxiv_2502_07793
