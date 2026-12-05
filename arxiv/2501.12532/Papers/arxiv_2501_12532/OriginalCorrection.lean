module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric J. Ching, Ryan F. Johnson, Andrew D.
   Kercher, "Conservative, pressure-equilibrium-preserving discontinuous Galerkin method for
   compressible, multicomponent flows", arXiv:2501.12532, https://arxiv.org/abs/2501.12532.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_12532/README.md.
-/

public import Papers.arxiv_2501_12532.PressureBasedUncorrected

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Original Abgrall Total-Energy Correction Formulation

Formalization of the original Abgrall correction term for the pressure-based multicomponent Euler
discontinuous Galerkin semi-discretization under standard Lean axioms, including the
Lax--Friedrichs total-energy numerical flux, denominator nonnegativity and degeneracy criteria,
colocated lumped-mass interpolation reduction, semi-discrete local total-energy conservation
(Proposition 4), velocity-equilibrium and element-average identities for correction terms, and
concrete genuine-carrier counterexamples showing failure of pressure-equilibrium preservation,
velocity-equilibrium preservation, and zero-species preservation (Proposition 5).

## Main declarations

* `laxFriedrichsTotalEnergyFlux`, `laxFriedrichsTotalEnergyFlux_consistent`,
  `laxFriedrichsTotalEnergyFlux_conservative`, `energySurfIntegral`.
* `origCorrDenom`, `origCorrDenom_eq_sum_fluct_sq`, `origCorrDenom_nonneg`,
  `origCorrDenom_eq_zero_iff`, `origCorrDenom_eq_zero_of_const_state`, `origCorrAlpha`,
  `origCorrTerm`, `origCorrTerm_sum_zero`, `origCorr_residual_constraint`.
* `l2Proj_colocated_lumped_eq_interp`,
  `PolyhedralDGElement.l2Proj_eq_self_of_colocated_lumped`.
* `prop4_totalEnergy_conservation_original`,
  `prop4_totalEnergy_conservation_original_laxFriedrichs`.
* `corrTerm_pressDeriv_formula`, `corrTerm_velDeriv_formula`, `origCorrTerm_velDeriv_formula`,
  `sum_massMatrix_mulVec_origCorrTerm_timeDeriv_eq_zero`,
  `integral_pressDGTimeDerivAt_origCorrTerm_eq_zero`.
* `prop5_originalCorrection_fails_PEP_VEP_zeroSpecies`.

## Source correspondence

* Section 3.2 (`\label{subsec:correction-term-original}`, L709--965) of `PEP_journal_paper.tex`:
  `\label{eq:correction-term-original}` (L734), conservativity (L743),
  `\label{eq:total-energy-correction-constraint}` (L758),
  `\label{eq:numerical-flux-energy-lax-friedrichs}` (L763), denominator identity and nonnegativity
  (L771--784), colocated lumped-mass remark (L805--806, L866--875), Proposition 4
  (`\label{eq:total-energy-conservation-discrete-local}`, L836--865), Proposition 5
  (`\label{prop:PEP-VEP-original-correction}`, L921--949),
  `\label{eq:correction-term-velocity-equilibrium-contribution}` (L941), and element-local species
  average remark (L957--958).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2501_12532

open MeasureTheory Matrix Set TauCeti

/-! ### Lax--Friedrichs total-energy numerical flux and surface integral -/

section LaxFriedrichsTotalEnergyFlux

variable {d nf nb nq ns : ℕ}

/-- Lax--Friedrichs-type scalar numerical flux for total energy
`(1 / 2) ∑_r (F_{ρ e_t, r}(y⁺) + F_{ρ e_t, r}(y⁻)) n_r + (1 / 2) λ (ρ e_t(y⁺) - ρ e_t(y⁻))`. -/
noncomputable def laxFriedrichsTotalEnergyFlux (mix : ThermallyPerfectMixture ns)
    (waveSpeed : ℝ) (yPlus yMinus : Fin (d + 1 + ns) → ℝ)
    (n : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∑ r : Fin d,
      (pressTotalEnergyFlux mix yPlus r + pressTotalEnergyFlux mix yMinus r) * n r +
    (1 / 2 : ℝ) * waveSpeed * (totalEnergyOfPress mix yPlus - totalEnergyOfPress mix yMinus)

theorem laxFriedrichsTotalEnergyFlux_def (mix : ThermallyPerfectMixture ns) (waveSpeed : ℝ)
    (yPlus yMinus : Fin (d + 1 + ns) → ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    laxFriedrichsTotalEnergyFlux mix waveSpeed yPlus yMinus n =
      (1 / 2 : ℝ) * ∑ r : Fin d,
          (pressTotalEnergyFlux mix yPlus r + pressTotalEnergyFlux mix yMinus r) * n r +
        (1 / 2 : ℝ) * waveSpeed *
          (totalEnergyOfPress mix yPlus - totalEnergyOfPress mix yMinus) := by rfl

@[simp, grind =]
theorem laxFriedrichsTotalEnergyFlux_apply (mix : ThermallyPerfectMixture ns) (waveSpeed : ℝ)
    (yPlus yMinus : Fin (d + 1 + ns) → ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    laxFriedrichsTotalEnergyFlux mix waveSpeed yPlus yMinus n =
      (1 / 2 : ℝ) * ∑ r : Fin d,
          (pressTotalEnergyFlux mix yPlus r + pressTotalEnergyFlux mix yMinus r) * n r +
        (1 / 2 : ℝ) * waveSpeed *
          (totalEnergyOfPress mix yPlus - totalEnergyOfPress mix yMinus) := by rfl

/-- Consistency of the Lax--Friedrichs total-energy numerical flux when `y⁺ = y⁻ = y`. -/
theorem laxFriedrichsTotalEnergyFlux_consistent (mix : ThermallyPerfectMixture ns) (waveSpeed : ℝ)
    (y : Fin (d + 1 + ns) → ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    laxFriedrichsTotalEnergyFlux mix waveSpeed y y n =
      ∑ r : Fin d, pressTotalEnergyFlux mix y r * n r := by
  simp only [laxFriedrichsTotalEnergyFlux_apply, sub_self, mul_zero, add_zero]
  rw [show (∑ r : Fin d, (pressTotalEnergyFlux mix y r + pressTotalEnergyFlux mix y r) * n r) =
      2 * ∑ r : Fin d, pressTotalEnergyFlux mix y r * n r from by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  ring

/-- Conservativity (skew-symmetry) of the Lax--Friedrichs total-energy numerical flux under
swapping `(y⁺, y⁻)` and negating the unit outward normal `n`. -/
theorem laxFriedrichsTotalEnergyFlux_conservative (mix : ThermallyPerfectMixture ns)
    (waveSpeed : ℝ) (yPlus yMinus : Fin (d + 1 + ns) → ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    laxFriedrichsTotalEnergyFlux mix waveSpeed yMinus yPlus (-n) =
      -laxFriedrichsTotalEnergyFlux mix waveSpeed yPlus yMinus n := by
  simp only [laxFriedrichsTotalEnergyFlux_apply, PiLp.neg_apply]
  rw [show (∑ r : Fin d,
        (pressTotalEnergyFlux mix yMinus r + pressTotalEnergyFlux mix yPlus r) * -n r) =
      -∑ r : Fin d,
        (pressTotalEnergyFlux mix yPlus r + pressTotalEnergyFlux mix yMinus r) * n r from by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  ring

/-- Element boundary integral `∮_{∂κ} F†_{ρ e_t} ds = ∑_f ∫_{Γ_f} F†_{ρ e_t, f} ds` of a scalar
total-energy numerical flux. -/
noncomputable def energySurfIntegral (elem : PolyhedralDGElement d nf nb nq)
    (energyNumFlux : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ f : Fin nf, elem.facetIntegral f (energyNumFlux f)

theorem energySurfIntegral_def (elem : PolyhedralDGElement d nf nb nq)
    (energyNumFlux : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ) :
    energySurfIntegral elem energyNumFlux =
      ∑ f : Fin nf, elem.facetIntegral f (energyNumFlux f) := by rfl

@[simp, grind =]
theorem energySurfIntegral_apply (elem : PolyhedralDGElement d nf nb nq)
    (energyNumFlux : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ) :
    energySurfIntegral elem energyNumFlux =
      ∑ f : Fin nf, elem.facetIntegral f (energyNumFlux f) := by rfl

end LaxFriedrichsTotalEnergyFlux

/-! ### Original Abgrall correction denominator, parameter `α`, and lumped-mass remark -/

section OriginalCorrectionAlgebra

variable {d nf nb nq ns m : ℕ}

/-- Denominator `∑_k ŵ_k · (ŵ_k - w̄)` of the original Abgrall correction parameter `α`. -/
noncomputable def origCorrDenom (wHat : Fin nb → Fin m → ℝ) : ℝ :=
  ∑ k : Fin nb, wHat k ⬝ᵥ coeffFluct wHat k

theorem origCorrDenom_def (wHat : Fin nb → Fin m → ℝ) :
    origCorrDenom wHat = ∑ k : Fin nb, wHat k ⬝ᵥ coeffFluct wHat k := by rfl

@[simp, grind =]
theorem origCorrDenom_apply (wHat : Fin nb → Fin m → ℝ) :
    origCorrDenom wHat = ∑ k : Fin nb, wHat k ⬝ᵥ coeffFluct wHat k := by rfl

/-- Equivalent symmetric sum-of-squares form `∑_k (ŵ_k - w̄) · (ŵ_k - w̄)` of `origCorrDenom`. -/
theorem origCorrDenom_eq_sum_fluct_sq (hnb : nb ≠ 0) (wHat : Fin nb → Fin m → ℝ) :
    origCorrDenom wHat = ∑ k : Fin nb, coeffFluct wHat k ⬝ᵥ coeffFluct wHat k :=
  sum_dot_coeffFluct_eq_sum_fluct_dot_fluct hnb wHat wHat

/-- Nonnegativity of the original correction denominator. -/
theorem origCorrDenom_nonneg (hnb : nb ≠ 0) (wHat : Fin nb → Fin m → ℝ) :
    0 ≤ origCorrDenom wHat :=
  sum_dot_coeffFluct_self_nonneg hnb wHat

/-- The original correction denominator vanishes if and only if every coefficient fluctuation
`ŵ_k - w̄` vanishes. -/
theorem origCorrDenom_eq_zero_iff (hnb : nb ≠ 0) (wHat : Fin nb → Fin m → ℝ) :
    origCorrDenom wHat = 0 ↔ ∀ k : Fin nb, coeffFluct wHat k = 0 :=
  sum_dot_coeffFluct_self_eq_zero_iff hnb wHat

/-- If the discrete state `y` takes a constant value `c` at every quadrature node of `elem`, then
the projected total-energy gradient `ŵ` is constant and `origCorrDenom ŵ = 0`. -/
theorem origCorrDenom_eq_zero_of_const_state (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (hnb : nb ≠ 0)
    (yHat : Fin nb → Fin (d + 1 + ns) → ℝ) (c : Fin (d + 1 + ns) → ℝ)
    (hconst : ∀ q : Fin nq, elem.evalField yHat (elem.quadPts q) = c) :
    origCorrDenom (projectedTotalEnergyW elem mix yHat) = 0 := by
  rw [origCorrDenom_eq_zero_iff hnb]
  have hw : ∀ k : Fin nb, projectedTotalEnergyW elem mix yHat k = totalEnergyW mix c := fun k ↦ by
    have hfun : (fun q ↦ totalEnergyW mix (elem.evalField yHat (elem.quadPts q))) =
        fun _ ↦ totalEnergyW mix c := funext fun q ↦ by rw [hconst q]
    rw [projectedTotalEnergyW_def, hfun, elem.l2Proj_const]
  exact coeffFluct_eq_zero_of_const hnb _ (totalEnergyW mix c) hw

/-- Scalar parameter `α = E / ∑_k ŵ_k · (ŵ_k - w̄)` for the original Abgrall correction. -/
noncomputable def origCorrAlpha (energySurf : ℝ) (wHat Rtilde : Fin nb → Fin m → ℝ) : ℝ :=
  energyConsistencyError energySurf wHat Rtilde / origCorrDenom wHat

theorem origCorrAlpha_def (energySurf : ℝ) (wHat Rtilde : Fin nb → Fin m → ℝ) :
    origCorrAlpha energySurf wHat Rtilde =
      energyConsistencyError energySurf wHat Rtilde / origCorrDenom wHat := by rfl

@[simp, grind =]
theorem origCorrAlpha_apply (energySurf : ℝ) (wHat Rtilde : Fin nb → Fin m → ℝ) :
    origCorrAlpha energySurf wHat Rtilde =
      energyConsistencyError energySurf wHat Rtilde / origCorrDenom wHat := by rfl

/-- Original Abgrall residual correction term `r_{k,a} = α (ŵ_{k,a} - w̄_a)`. -/
noncomputable def origCorrTerm (α : ℝ) (wHat : Fin nb → Fin m → ℝ) (k : Fin nb) (a : Fin m) : ℝ :=
  α * coeffFluct wHat k a

theorem origCorrTerm_def (α : ℝ) (wHat : Fin nb → Fin m → ℝ) :
    origCorrTerm α wHat = fun k a ↦ α * coeffFluct wHat k a := by rfl

@[simp, grind =]
theorem origCorrTerm_apply (α : ℝ) (wHat : Fin nb → Fin m → ℝ) (k : Fin nb) (a : Fin m) :
    origCorrTerm α wHat k a = α * coeffFluct wHat k a := by rfl

/-- Conservativity of the original correction term: `∑_k r_{k,a} = 0` for every component `a`. -/
theorem origCorrTerm_sum_zero (hnb : nb ≠ 0) (α : ℝ) (wHat : Fin nb → Fin m → ℝ) (a : Fin m) :
    ∑ k : Fin nb, origCorrTerm α wHat k a = 0 := by
  simp only [origCorrTerm_apply, ← Finset.mul_sum, sum_coeffFluct_eq_zero hnb wHat a, mul_zero]

/-- Total-energy residual constraint: whenever `origCorrDenom wHat ≠ 0`, the original correction
enforces `∑_k ŵ_k · (R̃_k + r_k) = energySurf`. -/
theorem origCorr_residual_constraint {energySurf : ℝ} {wHat Rtilde : Fin nb → Fin m → ℝ}
    (hdenom : origCorrDenom wHat ≠ 0) :
    ∑ k : Fin nb, wHat k ⬝ᵥ
        pressDGCorrectedResidual Rtilde
          (origCorrTerm (origCorrAlpha energySurf wHat Rtilde) wHat) k = energySurf := by
  have hsplit : ∀ k : Fin nb,
      wHat k ⬝ᵥ pressDGCorrectedResidual Rtilde
          (origCorrTerm (origCorrAlpha energySurf wHat Rtilde) wHat) k =
        wHat k ⬝ᵥ Rtilde k +
          origCorrAlpha energySurf wHat Rtilde * (wHat k ⬝ᵥ coeffFluct wHat k) := fun k ↦ by
    simp only [dotProduct, pressDGCorrectedResidual_apply, origCorrTerm_apply, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← origCorrDenom_apply, origCorrAlpha_apply, div_mul_cancel₀ _ hdenom,
    energyConsistencyError_apply]
  ring

/-- Colocated quadrature and lumped diagonal mass matrix: when `V_q = I` and
`M = W = diag(ω)` with nonzero weights `ω_i ≠ 0`, the quadrature `L²` projection
`M⁻¹ V_qᵀ W w_q` recovers the nodal interpolant `w_q`. -/
theorem l2Proj_colocated_lumped_eq_interp {n : ℕ} {ω : Fin n → ℝ} (hω : ∀ i : Fin n, ω i ≠ 0)
    {Vq : Matrix (Fin n) (Fin n) ℝ} (hVq : Vq = 1) (w_q : Fin n → Fin m → ℝ) (k : Fin n)
    (a : Fin m) :
    ((Matrix.diagonal ω)⁻¹ *ᵥ (Vqᵀ *ᵥ (Matrix.diagonal ω *ᵥ fun q ↦ w_q q a))) k = w_q k a := by
  have hdet : IsUnit (Matrix.diagonal ω).det := by
    rw [Matrix.det_diagonal]
    exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hω i).isUnit
  rw [hVq, Matrix.transpose_one, Matrix.one_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Element specialization of the colocated lumped-mass remark: if an element has `n` basis
functions and `n` colocated quadrature nodes with `V_q = 1` and `M = W`, then `elem.l2Proj` is
the identity (recovers the nodal interpolant). -/
theorem PolyhedralDGElement.l2Proj_eq_self_of_colocated_lumped {n : ℕ}
    (elem : PolyhedralDGElement d nf n n) (hVq : elem.quadInterpMatrix = 1)
    (hMW : elem.massMatrix = elem.quadWeightMatrix) (w_q : Fin n → Fin m → ℝ) :
    elem.l2Proj w_q = w_q := by
  ext k a
  rw [PolyhedralDGElement.l2Proj_apply, PolyhedralDGElement.l2ProjVec_def, hVq,
    Matrix.transpose_one, Matrix.one_mulVec, ← hMW, elem.inv_mulVec_massMatrix]

end OriginalCorrectionAlgebra

/-! ### Proposition 4: Semi-discrete local total-energy conservation -/

section Proposition4TotalEnergyConservation

variable {d nf nb nq ns : ℕ}

/-- Semi-discrete local conservation of total energy for the original Abgrall correction: along
any differentiable solution `yHat` of `M d_t yHat + R̃ + r = 0` with physically admissible
quadrature states and nonzero correction denominator, the quadrature total energy satisfies
`d/dt (∑_q ω_q ρ e_t(y(x_q))) = -energySurf`. -/
theorem prop4_totalEnergy_conservation_original (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) {yHat : ℝ → Fin nb → Fin (d + 1 + ns) → ℝ}
    {dyHat Rtilde : Fin nb → Fin (d + 1 + ns) → ℝ} {t energySurf : ℝ}
    (hvalid : mix.IsValid)
    (hyHat : ∀ j a, HasDerivAt (fun s ↦ yHat s j a) (dyHat j a) t)
    (hphys : ∀ q : Fin nq,
      IsPhysicalPressState mix (elem.evalField (yHat t) (elem.quadPts q)))
    (hdenom : origCorrDenom (projectedTotalEnergyW elem mix (yHat t)) ≠ 0)
    (hsemidisc : ∀ k a,
      (elem.massMatrix *ᵥ fun j ↦ dyHat j a) k +
        pressDGCorrectedResidual Rtilde
          (origCorrTerm (origCorrAlpha energySurf (projectedTotalEnergyW elem mix (yHat t)) Rtilde)
            (projectedTotalEnergyW elem mix (yHat t))) k a = 0) :
    HasDerivAt
      (fun s ↦ ∑ q : Fin nq, elem.quadWeights q *
        totalEnergyOfPress mix (elem.evalField (yHat s) (elem.quadPts q)))
      (-energySurf) t :=
  quadTotalEnergy_conservation_of_residual_constraint elem mix hvalid hyHat hphys hsemidisc
    (origCorr_residual_constraint hdenom)

/-- Companion local total-energy conservation statement with the Lax--Friedrichs total-energy
boundary surface integral `∮_{∂κ} F†_{ρ e_t}(y⁺, y⁻, n) ds`. -/
theorem prop4_totalEnergy_conservation_original_laxFriedrichs
    (elem : PolyhedralDGElement d nf nb nq) (mix : ThermallyPerfectMixture ns)
    {yHat : ℝ → Fin nb → Fin (d + 1 + ns) → ℝ}
    {dyHat Rtilde : Fin nb → Fin (d + 1 + ns) → ℝ} {t : ℝ}
    (waveSpeed : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ)
    (yPlus yMinus : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ)
    (hvalid : mix.IsValid)
    (hyHat : ∀ j a, HasDerivAt (fun s ↦ yHat s j a) (dyHat j a) t)
    (hphys : ∀ q : Fin nq,
      IsPhysicalPressState mix (elem.evalField (yHat t) (elem.quadPts q)))
    (hdenom : origCorrDenom (projectedTotalEnergyW elem mix (yHat t)) ≠ 0)
    (hsemidisc :
      let energySurf := energySurfIntegral elem fun f x ↦
        laxFriedrichsTotalEnergyFlux mix (waveSpeed f x) (yPlus f x) (yMinus f x) (elem.normals f)
      let wHat := projectedTotalEnergyW elem mix (yHat t)
      ∀ k a, (elem.massMatrix *ᵥ fun j ↦ dyHat j a) k +
        pressDGCorrectedResidual Rtilde
          (origCorrTerm (origCorrAlpha energySurf wHat Rtilde) wHat) k a = 0) :
    HasDerivAt
      (fun s ↦ ∑ q : Fin nq, elem.quadWeights q *
        totalEnergyOfPress mix (elem.evalField (yHat s) (elem.quadPts q)))
      (-energySurfIntegral elem fun f x ↦
        laxFriedrichsTotalEnergyFlux mix (waveSpeed f x) (yPlus f x) (yMinus f x) (elem.normals f))
      t :=
  prop4_totalEnergy_conservation_original elem mix hvalid hyHat hphys hdenom hsemidisc

end Proposition4TotalEnergyConservation

/-! ### Equilibrium contributions and element-local average preservation of correction terms -/

section CorrectionTermEquilibriumAndAverage

variable {d nf nb nq ns m : ℕ}

/-- Spatial additivity of residual-driven time derivatives:
`∂_t y_{R̃ + r}(x) = ∂_t y_{R̃}(x) + ∂_t y_r(x)`. -/
theorem pressDGTimeDerivAtOfResidual_corrected (elem : PolyhedralDGElement d nf nb nq)
    (Rtilde r : Fin nb → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : Fin m) :
    pressDGTimeDerivAtOfResidual elem (pressDGCorrectedResidual Rtilde r) x a =
      pressDGTimeDerivAtOfResidual elem Rtilde x a + pressDGTimeDerivAtOfResidual elem r x a := by
  simp only [pressDGTimeDerivAtOfResidual_apply, pressDGTimeDerivHatOfResidual_corrected, mul_add,
    Finset.sum_add_distrib]

/-- When the uncorrected residual `R̃` preserves pressure equilibrium at `x`, the corrected
pressure time derivative equals the contribution of the correction term `r` alone. -/
theorem corrTerm_pressDeriv_formula (elem : PolyhedralDGElement d nf nb nq)
    (Rtilde r : Fin nb → Fin (d + 1 + ns) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hRtilde_pep : pressDGTimeDerivAtOfResidual elem Rtilde x thermoIdx = 0) :
    pressDGTimeDerivAtOfResidual elem (pressDGCorrectedResidual Rtilde r) x thermoIdx =
      pressDGTimeDerivAtOfResidual elem r x thermoIdx := by
  rw [pressDGTimeDerivAtOfResidual_corrected, hRtilde_pep, zero_add]

/-- Velocity-equilibrium contribution of a general correction term `r`: when `R̃` preserves
velocity equilibrium at `x` with velocity `v₀ = v(x)`, the corrected velocity time derivative
depends solely on the correction term `r`. -/
theorem corrTerm_velDeriv_formula (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (v₀ : Fin d → ℝ)
    (y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ)
    (Rtilde r : Fin nb → Fin (d + 1 + ns) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d)
    (hv : velocityOfState mix (y x) = v₀)
    (hRtilde_vep :
      pressDGTimeDerivAtOfResidual elem Rtilde x (momIdx j) =
        densityOfState mix (pressDGTimeDerivAtOfResidual elem Rtilde x) * v₀ j) :
    consDGTimeDerivVel mix (y x)
        (pressDGTimeDerivAtOfResidual elem (pressDGCorrectedResidual Rtilde r) x) j =
      (1 / densityOfState mix (y x)) *
        (pressDGTimeDerivAtOfResidual elem r x (momIdx j) -
          v₀ j * ∑ i : Fin ns, mix.molarMass i *
            pressDGTimeDerivAtOfResidual elem r x (specIdx i)) := by
  simp only [consDGTimeDerivVel_apply, pressDGTimeDerivAtOfResidual_corrected, hv, mul_add,
    Finset.sum_add_distrib]
  rw [hRtilde_vep, densityOfState_apply mix (pressDGTimeDerivAtOfResidual elem Rtilde x)]
  ring

/-- Explicit velocity-equilibrium contribution of the original Abgrall correction
`r_k = α (ŵ_k - w̄)` when the uncorrected residual preserves velocity equilibrium at `x`. -/
theorem origCorrTerm_velDeriv_formula (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (v₀ : Fin d → ℝ)
    (y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ)
    (Rtilde wHat : Fin nb → Fin (d + 1 + ns) → ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d)
    (hv : velocityOfState mix (y x) = v₀)
    (hRtilde_vep :
      pressDGTimeDerivAtOfResidual elem Rtilde x (momIdx j) =
        densityOfState mix (pressDGTimeDerivAtOfResidual elem Rtilde x) * v₀ j) :
    consDGTimeDerivVel mix (y x)
        (pressDGTimeDerivAtOfResidual elem
          (pressDGCorrectedResidual Rtilde (origCorrTerm α wHat)) x) j =
      -(α / densityOfState mix (y x)) *
        ∑ k : Fin nb, elem.basis k x *
          ((elem.massMatrix⁻¹ *ᵥ fun l ↦ coeffFluct wHat l (momIdx j)) k -
            v₀ j * ∑ i : Fin ns, mix.molarMass i *
              (elem.massMatrix⁻¹ *ᵥ fun l ↦ coeffFluct wHat l (specIdx i)) k) := by
  rw [corrTerm_velDeriv_formula elem mix v₀ y Rtilde (origCorrTerm α wHat) x j hv hRtilde_vep]
  have hcomp : ∀ a : Fin (d + 1 + ns),
      pressDGTimeDerivAtOfResidual elem (origCorrTerm α wHat) x a =
        -α * ∑ k : Fin nb, elem.basis k x *
          (elem.massMatrix⁻¹ *ᵥ fun l ↦ coeffFluct wHat l a) k := fun a ↦ by
    have hfun : (fun l ↦ origCorrTerm α wHat l a) = α • fun l ↦ coeffFluct wHat l a := rfl
    simp only [pressDGTimeDerivAtOfResidual_apply, pressDGTimeDerivHatOfResidual_apply, hfun,
      Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcomp (momIdx j)]
  simp_rw [hcomp]
  have hspec : (∑ i : Fin ns, mix.molarMass i *
        (-α * ∑ k : Fin nb, elem.basis k x *
          (elem.massMatrix⁻¹ *ᵥ fun l ↦ coeffFluct wHat l (specIdx i)) k)) =
      -α * ∑ k : Fin nb, elem.basis k x *
        ∑ i : Fin ns, mix.molarMass i *
          (elem.massMatrix⁻¹ *ᵥ fun l ↦ coeffFluct wHat l (specIdx i)) k := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcomb : (∑ k : Fin nb, elem.basis k x *
        ((elem.massMatrix⁻¹ *ᵥ fun l ↦ coeffFluct wHat l (momIdx j)) k -
          v₀ j * ∑ i : Fin ns, mix.molarMass i *
            (elem.massMatrix⁻¹ *ᵥ fun l ↦ coeffFluct wHat l (specIdx i)) k)) =
      (∑ k : Fin nb, elem.basis k x *
          (elem.massMatrix⁻¹ *ᵥ fun l ↦ coeffFluct wHat l (momIdx j)) k) -
        v₀ j * ∑ k : Fin nb, elem.basis k x *
          ∑ i : Fin ns, mix.molarMass i *
            (elem.massMatrix⁻¹ *ᵥ fun l ↦ coeffFluct wHat l (specIdx i)) k := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hspec, hcomb]; ring

/-- Sum of mass-weighted time-derivative coefficients driven by the original correction term
vanishes componentwise: `∑_k (M d_t yHat_r)_k = 0`. -/
theorem sum_massMatrix_mulVec_origCorrTerm_timeDeriv_eq_zero
    (elem : PolyhedralDGElement d nf nb nq) (hnb : nb ≠ 0) (α : ℝ)
    (wHat : Fin nb → Fin m → ℝ) (a : Fin m) :
    ∑ k : Fin nb,
        (elem.massMatrix *ᵥ
          fun j ↦ pressDGTimeDerivHatOfResidual elem (origCorrTerm α wHat) j a) k = 0 := by
  have hM := massMatrix_mulVec_pressDGTimeDerivHatOfResidual elem (origCorrTerm α wHat) a
  have hneg : ∀ k : Fin nb,
      (elem.massMatrix *ᵥ
          fun j ↦ pressDGTimeDerivHatOfResidual elem (origCorrTerm α wHat) j a) k =
        -origCorrTerm α wHat k a := fun k ↦ by
    have hk := congrFun hM k
    simp only [Pi.add_apply, Pi.zero_apply] at hk
    linarith
  simp_rw [hneg, Finset.sum_neg_distrib, origCorrTerm_sum_zero hnb α wHat a, neg_zero]

/-- Element-local average preservation: for any state or species component `a`, the element
integral of the original correction time derivative vanishes identically:
`∫_κ ∂_t y_{r,a}(x) dx = 0`. -/
theorem integral_pressDGTimeDerivAt_origCorrTerm_eq_zero
    (elem : PolyhedralDGElement d nf nb nq) (hnb : nb ≠ 0) (α : ℝ)
    (wHat : Fin nb → Fin m → ℝ) (a : Fin m) :
    ∫ x in elem.cell, pressDGTimeDerivAtOfResidual elem (origCorrTerm α wHat) x a = 0 := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦
        pressDGTimeDerivAtOfResidual elem (origCorrTerm α wHat) x a) =
      fun x ↦ ∑ j : Fin nb,
        elem.basis j x * pressDGTimeDerivHatOfResidual elem (origCorrTerm α wHat) j a :=
    funext fun x ↦ pressDGTimeDerivAtOfResidual_apply elem _ x a
  rw [hfun, integral_finsetSum _ fun j _ ↦
    (elem.integrableOn_cell_of_continuousOn
      (elem.contDiffBasis j).continuous.continuousOn).mul_const _]
  simp_rw [integral_mul_const, ← elem.sum_massMatrix_row_eq_integral, Finset.sum_mul]
  rw [Finset.sum_comm]
  simpa only [Matrix.mulVec, dotProduct] using
    sum_massMatrix_mulVec_origCorrTerm_timeDeriv_eq_zero elem hnb α wHat a

end CorrectionTermEquilibriumAndAverage

/-! ### Proposition 5: Concrete counterexample failing PEP, VEP, and zero-species preservation -/

section Proposition5Counterexample

private lemma integral_unitIntervalP1_basis_deriv_affine (i : Fin 2) (a b : ℝ) :
    (∫ x in unitIntervalP1Element.cell,
      fderiv ℝ (unitIntervalP1Element.basis i) x (EuclideanSpace.single 0 1) * (a + b * x 0)) =
      (if i = 0 then (-1 : ℝ) else 1) * (a + b / 2) := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hfd : ∀ x : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ (unitIntervalP1Element.basis i) x (EuclideanSpace.single 0 1) =
        if i = 0 then -1 else 1 := fun x ↦ by
    fin_cases i
    · change fderiv ℝ (unitIntervalP1Element.basis 0) x (EuclideanSpace.single 0 1) = -1
      have hb : unitIntervalP1Element.basis 0 = fun z ↦ 1 - p0 z :=
        funext fun z ↦ by rw [unitIntervalP1Element_basis_zero]; rfl
      rw [hb, ((hasFDerivAt_const (1 : ℝ) x).fun_sub p0.hasFDerivAt).fderiv]; simp [p0]
    · change fderiv ℝ (unitIntervalP1Element.basis 1) x (EuclideanSpace.single 0 1) = 1
      have hb : unitIntervalP1Element.basis 1 = fun z ↦ p0 z :=
        funext fun z ↦ by rw [unitIntervalP1Element_basis_one]; rfl
      rw [hb, p0.hasFDerivAt.fderiv]; simp [p0]
  have hb0 : ∫ x in unitIntervalP1Element.cell, unitIntervalP1Element.basis 0 x = 1 / 2 := by
    rw [← unitIntervalP1Element.sum_massMatrix_col_eq_integral 0, unitIntervalP1Element_massMatrix,
      Fin.sum_univ_two]; simp; norm_num
  have hb1 : ∫ x in unitIntervalP1Element.cell, unitIntervalP1Element.basis 1 x = 1 / 2 := by
    rw [← unitIntervalP1Element.sum_massMatrix_col_eq_integral 1, unitIntervalP1Element_massMatrix,
      Fin.sum_univ_two]; simp; norm_num
  set c : ℝ := if i = 0 then -1 else 1
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        fderiv ℝ (unitIntervalP1Element.basis i) x (EuclideanSpace.single 0 1) * (a + b * x 0)) =
      fun x ↦ (c * a) * unitIntervalP1Element.basis 0 x +
        (c * (a + b)) * unitIntervalP1Element.basis 1 x := funext fun x ↦ by
    rw [hfd x, unitIntervalP1Element_basis_zero, unitIntervalP1Element_basis_one]; ring
  rw [heq, integral_add
      ((unitIntervalP1Element.integrableOn_cell_of_continuousOn
        (unitIntervalP1Element.contDiffBasis 0).continuous.continuousOn).const_mul _)
      ((unitIntervalP1Element.integrableOn_cell_of_continuousOn
        (unitIntervalP1Element.contDiffBasis 1).continuous.continuousOn).const_mul _),
    integral_const_mul, integral_const_mul, hb0, hb1]
  ring

private noncomputable def prop5Mixture : ThermallyPerfectMixture 3 where
  molarMass := ![1, 1, 1]
  gasConst := 1
  refTemp := 0
  refEnthalpy := ![0, 0, 0]
  cpPoly := ![Polynomial.C 4, Polynomial.C 2, Polynomial.C 3]

private noncomputable def prop5Y0 : Fin (1 + 1 + 3) → ℝ := mkState 1 3 ![3] 1 ![2, 1, 0]

private noncomputable def prop5Y1 : Fin (1 + 1 + 3) → ℝ := mkState 1 3 ![3] 1 ![1, 2, 0]

private noncomputable def prop5YExt : Fin (1 + 1 + 3) → ℝ := mkState 1 3 ![2] 1 ![1, 1, 0]

private noncomputable def prop5YHat : Fin 2 → Fin (1 + 1 + 3) → ℝ := ![prop5Y0, prop5Y1]

private lemma prop5Mixture_valid : prop5Mixture.IsValid :=
  (ThermallyPerfectMixture.isValid_iff prop5Mixture).mpr
    ⟨by norm_num [prop5Mixture], fun i ↦ by fin_cases i <;> norm_num [prop5Mixture]⟩

private lemma prop5Mixture_speciesU (i : Fin 3) (T : ℝ) :
    prop5Mixture.speciesInternalEnergy i T = (match i with | 0 => 3 | 1 => 1 | 2 => 2) * T := by
  fin_cases i <;>
    simp [ThermallyPerfectMixture.speciesInternalEnergy_apply,
      ThermallyPerfectMixture.speciesEnthalpy_apply,
      ThermallyPerfectMixture.speciesGasConst_apply, prop5Mixture,
      intervalIntegral.integral_const] <;> ring

private lemma prop5Eval_eq (x : EuclideanSpace ℝ (Fin 1)) :
    unitIntervalP1Element.evalField prop5YHat x =
      mkState 1 3 ![3] 1 ![2 - x 0, 1 + x 0, 0] := by
  rw [state_ext_iff]
  refine ⟨fun k ↦ ?_, ?_, fun i ↦ ?_⟩
  · fin_cases k
    simp [PolyhedralDGElement.evalField_apply, Fin.sum_univ_two, prop5YHat, prop5Y0, prop5Y1,
      unitIntervalP1Element_basis_zero, unitIntervalP1Element_basis_one]; ring
  · simp [PolyhedralDGElement.evalField_apply, Fin.sum_univ_two, prop5YHat, prop5Y0, prop5Y1,
      unitIntervalP1Element_basis_zero, unitIntervalP1Element_basis_one]
  · fin_cases i <;>
      simp [PolyhedralDGElement.evalField_apply, Fin.sum_univ_two, prop5YHat, prop5Y0, prop5Y1,
        unitIntervalP1Element_basis_zero, unitIntervalP1Element_basis_one] <;> ring

private lemma prop5Eval_zero :
    unitIntervalP1Element.evalField prop5YHat (WithLp.toLp 2 fun _ ↦ (0 : ℝ)) = prop5Y0 := by
  rw [prop5Eval_eq, state_ext_iff]
  refine ⟨fun k ↦ by fin_cases k; simp [prop5Y0], by simp [prop5Y0], fun i ↦ ?_⟩
  fin_cases i <;> simp [prop5Y0]

private lemma prop5Eval_one :
    unitIntervalP1Element.evalField prop5YHat (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) = prop5Y1 := by
  rw [prop5Eval_eq, state_ext_iff]
  refine ⟨fun k ↦ by fin_cases k; simp [prop5Y1], by simp [prop5Y1], fun i ↦ ?_⟩
  fin_cases i <;> simp [prop5Y1] <;> norm_num

private lemma prop5Eval_rho (x : EuclideanSpace ℝ (Fin 1)) :
    densityOfState prop5Mixture (unitIntervalP1Element.evalField prop5YHat x) = 3 := by
  rw [prop5Eval_eq]
  simp [densityOfState_apply, prop5Mixture, Fin.sum_univ_three]; ring

private lemma prop5Eval_totalC (x : EuclideanSpace ℝ (Fin 1)) :
    totalMolarConc (speciesConc (d := 1) (ns := 3)
      (unitIntervalP1Element.evalField prop5YHat x)) = 3 := by
  rw [prop5Eval_eq]
  simp [totalMolarConc_apply, speciesConc_apply, Fin.sum_univ_three]; ring

private lemma prop5Eval_vel (x : EuclideanSpace ℝ (Fin 1)) :
    velocityOfState prop5Mixture (unitIntervalP1Element.evalField prop5YHat x) = fun _ ↦ 1 := by
  ext k; fin_cases k
  rw [velocityOfState_apply, prop5Eval_rho x, prop5Eval_eq]; simp

private lemma prop5Y0_vel : velocityOfState prop5Mixture prop5Y0 = fun _ ↦ 1 := by
  rw [← prop5Eval_zero]; exact prop5Eval_vel _

private lemma prop5Y1_vel : velocityOfState prop5Mixture prop5Y1 = fun _ ↦ 1 := by
  rw [← prop5Eval_one]; exact prop5Eval_vel _

private lemma prop5YExt_rho : densityOfState prop5Mixture prop5YExt = 2 := by
  simp [prop5YExt, densityOfState_apply, prop5Mixture, Fin.sum_univ_three]; norm_num

private lemma prop5YExt_totalC :
    totalMolarConc (speciesConc (d := 1) (ns := 3) prop5YExt) = 2 := by
  simp [prop5YExt, totalMolarConc_apply, speciesConc_apply, Fin.sum_univ_three]; norm_num

private lemma prop5YExt_vel : velocityOfState prop5Mixture prop5YExt = fun _ ↦ 1 := by
  ext k; fin_cases k; rw [velocityOfState_apply, prop5YExt_rho]; simp [prop5YExt]

private lemma prop5_totalEnergy_mkState (mv P c₁ c₂ : ℝ) :
    totalEnergyOfPress prop5Mixture (mkState 1 3 ![mv] P ![c₁, c₂, 0]) =
      (3 * c₁ + c₂) * (P / (c₁ + c₂)) + (1 / 2 : ℝ) * mv ^ 2 / (c₁ + c₂) := by
  simp only [totalEnergyOfPress_apply, ThermallyPerfectMixture.internalEnergyOfPress_apply,
    ThermallyPerfectMixture.mixtureInternalEnergyDensity_apply,
    ThermallyPerfectMixture.tempFromPressure_apply, kineticEnergyOfState_apply,
    densityOfState_apply, totalMolarConc_apply, speciesConc_apply, Fin.sum_univ_three,
    Fin.sum_univ_one, prop5Mixture_speciesU]
  simp [prop5Mixture]; ring

private lemma prop5_w_mkState {c₁ c₂ : ℝ} (hc : c₁ + c₂ = 3) :
    totalEnergyW prop5Mixture (mkState 1 3 ![3] 1 ![c₁, c₂, 0]) =
      mkState 1 3 ![1] ((3 * c₁ + c₂) / 3)
        ![1 / 2 - (3 * c₁ + c₂) / 9, -1 / 6 - (3 * c₁ + c₂) / 9, 1 / 6 - (3 * c₁ + c₂) / 9] := by
  rw [state_ext_iff]
  refine ⟨fun k ↦ ?_, ?_, fun i ↦ ?_⟩
  · fin_cases k
    simp [totalEnergyW_momIdx, velocityOfState_apply, densityOfState_apply, prop5Mixture,
      Fin.sum_univ_three, hc]
  · simp [totalEnergyW_thermoIdx, dRhoUdP_apply, ThermallyPerfectMixture.mixtureCvDensity_apply,
      ThermallyPerfectMixture.speciesCv_apply, ThermallyPerfectMixture.speciesCp_apply,
      ThermallyPerfectMixture.speciesGasConst_apply, totalMolarConc_apply, speciesConc_apply,
      Fin.sum_univ_three, prop5Mixture, hc]; ring
  · fin_cases i <;>
      simp [totalEnergyW_specIdx, dRhoUdC_apply, ThermallyPerfectMixture.mixtureCvDensity_apply,
        ThermallyPerfectMixture.speciesCv_apply, ThermallyPerfectMixture.speciesCp_apply,
        ThermallyPerfectMixture.speciesGasConst_apply,
        ThermallyPerfectMixture.tempFromPressure_apply, totalMolarConc_apply, speciesConc_apply,
        Fin.sum_univ_three, prop5Mixture, hc] <;> ring

private lemma prop5_wHat (k : Fin 2) :
    projectedTotalEnergyW unitIntervalP1Element prop5Mixture prop5YHat k =
      if k = 0 then mkState 1 3 ![1] 3 ![-1 / 2, -7 / 6, -5 / 6]
      else mkState 1 3 ![1] 1 ![1 / 6, -1 / 2, -1 / 6] := by
  have hw0 := prop5_w_mkState (c₁ := 2) (c₂ := 1) (by norm_num)
  have hw1 := prop5_w_mkState (c₁ := 1) (c₂ := 2) (by norm_num)
  have hgen : ∀ a : Fin (1 + 1 + 3),
      projectedTotalEnergyW unitIntervalP1Element prop5Mixture prop5YHat k a =
        if k = 0 then 2 * totalEnergyW prop5Mixture prop5Y0 a - totalEnergyW prop5Mixture prop5Y1 a
        else -totalEnergyW prop5Mixture prop5Y0 a + 2 * totalEnergyW prop5Mixture prop5Y1 a := by
    intro a
    rw [projectedTotalEnergyW_apply, PolyhedralDGElement.l2Proj_apply,
      PolyhedralDGElement.l2ProjVec_def, unitIntervalP1Element_massMatrix_inv]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.transpose_apply, PolyhedralDGElement.quadInterpMatrix_apply,
      PolyhedralDGElement.quadWeightMatrix_apply, unitIntervalP1Element_basis_zero,
      unitIntervalP1Element_basis_one, unitIntervalP1Element_quadPts_zero,
      unitIntervalP1Element_quadPts_one, unitIntervalP1Element_quadWeights_zero,
      unitIntervalP1Element_quadWeights_one, prop5Eval_zero, prop5Eval_one]
    fin_cases k <;> simp <;> ring
  rw [state_ext_iff]
  refine ⟨fun j ↦ ?_, ?_, fun i ↦ ?_⟩
  · fin_cases j; rw [hgen, prop5Y0, prop5Y1, hw0, hw1]; fin_cases k <;> simp <;> norm_num
  · rw [hgen, prop5Y0, prop5Y1, hw0, hw1]; fin_cases k <;> simp <;> norm_num
  · fin_cases i <;> (rw [hgen, prop5Y0, prop5Y1, hw0, hw1]; fin_cases k <;> simp <;> norm_num)

private lemma prop5_fluct (k : Fin 2) :
    coeffFluct (projectedTotalEnergyW unitIntervalP1Element prop5Mixture prop5YHat) k =
      if k = 0 then mkState 1 3 ![0] 1 ![-1 / 3, -1 / 3, -1 / 3]
      else mkState 1 3 ![0] (-1) ![1 / 3, 1 / 3, 1 / 3] := by
  rw [state_ext_iff]
  refine ⟨fun j ↦ ?_, ?_, fun i ↦ ?_⟩
  · fin_cases j
    simp only [coeffFluct_apply, coeffMean_apply, Fin.sum_univ_two, prop5_wHat]
    fin_cases k <;> simp <;> norm_num
  · simp only [coeffFluct_apply, coeffMean_apply, Fin.sum_univ_two, prop5_wHat]
    fin_cases k <;> simp <;> norm_num
  · fin_cases i <;> (
      simp only [coeffFluct_apply, coeffMean_apply, Fin.sum_univ_two, prop5_wHat]
      fin_cases k <;> simp <;> norm_num)

private lemma prop5_denom :
    origCorrDenom (projectedTotalEnergyW unitIntervalP1Element prop5Mixture prop5YHat) = 8 / 3 := by
  rw [origCorrDenom_apply, Fin.sum_univ_two, dotProduct_split, dotProduct_split]
  simp only [Fin.sum_univ_one, Fin.sum_univ_three, prop5_wHat, prop5_fluct]
  simp; norm_num

private lemma prop5_energySurf (lam : ℝ) :
    energySurfIntegral unitIntervalP1Element
        (fun f x ↦ laxFriedrichsTotalEnergyFlux prop5Mixture lam
          (unitIntervalP1Element.evalField prop5YHat x) prop5YExt
          (unitIntervalP1Element.normals f)) = -1 / 3 + lam / 2 := by
  rw [energySurfIntegral_apply, Fin.sum_univ_two, unitIntervalP1Element_facetIntegral_zero,
    unitIntervalP1Element_facetIntegral_one, prop5Eval_one, prop5Eval_zero]
  have he0 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by simp
  simp only [laxFriedrichsTotalEnergyFlux_apply, Fin.sum_univ_one, pressTotalEnergyFlux_apply,
    unitIntervalP1Element_normals_zero, unitIntervalP1Element_normals_one, PiLp.neg_apply, he0,
    prop5Y1_vel, prop5Y0_vel, prop5YExt_vel]
  simp only [prop5Y0, prop5Y1, prop5YExt, prop5_totalEnergy_mkState, mkState_thermoIdx]
  ring

private lemma prop5_Rtilde (cSq : EuclideanSpace ℝ (Fin 1) → ℝ)
    (cSqAvg : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ) (lam : ℝ) (k : Fin 2) :
    pressDGUncorrectedResidual unitIntervalP1Element prop5Mixture
        (fun f x ↦ laxFriedrichsFlux (pressConvectiveFlux prop5Mixture) lam
          (unitIntervalP1Element.evalField prop5YHat x) prop5YExt
          (unitIntervalP1Element.normals f))
        cSq cSqAvg (unitIntervalP1Element.evalField prop5YHat)
        (fun _ ↦ unitIntervalP1Element.evalField prop5YHat) (fun _ _ ↦ prop5YExt) k =
      if k = 0 then mkState 1 3 ![1 / 2 + lam / 2] 0 ![lam / 2, 1 / 2, 0]
      else mkState 1 3 ![-1 / 2 + lam / 2] 0 ![-1 / 2, lam / 2, 0] := by
  have hvol : ∀ (a : Fin (1 + 1 + 3)) (c₀ c₁ : ℝ),
      (∀ x : EuclideanSpace ℝ (Fin 1),
        pressConvectiveFlux prop5Mixture (unitIntervalP1Element.evalField prop5YHat x) 0 a =
          c₀ + c₁ * x 0) →
      consDGVolumeTerm unitIntervalP1Element
          (fun x ↦ pressConvectiveFlux prop5Mixture
            (unitIntervalP1Element.evalField prop5YHat x)) k a =
        (if k = 0 then (-1 : ℝ) else 1) * (c₀ + c₁ / 2) := fun a c₀ c₁ hfl ↦ by
    rw [consDGVolumeTerm_apply]
    simp_rw [Fin.sum_univ_one, hfl]
    exact integral_unitIntervalP1_basis_deriv_affine k c₀ c₁
  rw [state_ext_iff]
  refine ⟨fun j ↦ ?_, ?_, fun i ↦ ?_⟩
  · fin_cases j
    rw [pressDGUncorrectedResidual_apply, pressDGNonconsJumpTerm_momIdx,
      pressDGNonconsVolTerm_momIdx, add_zero, add_zero, consDGSurfaceTerm_apply,
      hvol _ 4 0 fun x ↦ by
        rw [pressConvectiveFlux_momIdx, prop5Eval_vel x, prop5Eval_eq]; simp; norm_num]
    rw [Fin.sum_univ_two, unitIntervalP1Element_facetIntegral_zero,
      unitIntervalP1Element_facetIntegral_one, prop5Eval_one, prop5Eval_zero]
    fin_cases k <;>
      simp [laxFriedrichsFlux_apply, pressConvectiveFlux_momIdx, unitIntervalP1Element_basis_zero,
        unitIntervalP1Element_basis_one, unitIntervalP1Element_normals_zero,
        unitIntervalP1Element_normals_one, prop5Mixture, Fin.sum_univ_three, prop5Y0, prop5Y1,
        prop5YExt] <;> ring
  · have h0 := pressDGUncorrectedResidual_thermoIdx_eq_zero_of_const_press_vel
      unitIntervalP1Element prop5Mixture 1 (fun _ ↦ 1) cSq cSqAvg
      (y := unitIntervalP1Element.evalField prop5YHat)
      (waveSpeed := fun _ _ ↦ lam)
      (yPlus := fun _ ↦ unitIntervalP1Element.evalField prop5YHat)
      (yMinus := fun _ _ ↦ prop5YExt)
      (fun x _ ↦ unitIntervalP1Element.differentiableAt_evalField prop5YHat x)
      (fun x _ ↦ by rw [prop5Eval_eq]; simp)
      (fun x _ ↦ by rw [prop5Eval_rho x]; norm_num)
      (fun x _ ↦ prop5Eval_vel x)
      (fun _ x _ ↦ by rw [prop5Eval_eq]; simp)
      (fun _ x _ ↦ by rw [prop5Eval_rho x]; norm_num)
      (fun _ x _ ↦ prop5Eval_vel x)
      (fun _ _ _ ↦ by simp [prop5YExt])
      (fun _ _ _ ↦ by rw [prop5YExt_rho]; norm_num)
      (fun _ _ _ ↦ prop5YExt_vel) k
    dsimp only at h0
    rw [h0]; fin_cases k <;> simp
  · rw [pressDGUncorrectedResidual_apply, pressDGNonconsJumpTerm_specIdx,
      pressDGNonconsVolTerm_specIdx, add_zero, add_zero, consDGSurfaceTerm_apply,
      hvol (specIdx i) (![2, 1, 0] i) (![-1, 1, 0] i) fun x ↦ by
        rw [pressConvectiveFlux_specIdx, prop5Eval_vel x, prop5Eval_eq]
        fin_cases i <;> simp; ring,
      Fin.sum_univ_two, unitIntervalP1Element_facetIntegral_zero,
      unitIntervalP1Element_facetIntegral_one, prop5Eval_one, prop5Eval_zero]
    fin_cases i <;> fin_cases k <;>
      simp [laxFriedrichsFlux_apply, pressConvectiveFlux_specIdx, unitIntervalP1Element_basis_zero,
        unitIntervalP1Element_basis_one, unitIntervalP1Element_normals_zero,
        unitIntervalP1Element_normals_one, prop5Mixture, Fin.sum_univ_three, prop5Y0, prop5Y1,
        prop5YExt] <;> ring

private lemma prop5_alpha (cSq : EuclideanSpace ℝ (Fin 1) → ℝ)
    (cSqAvg : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ) (lam : ℝ) :
    origCorrAlpha
        (energySurfIntegral unitIntervalP1Element
          (fun f x ↦ laxFriedrichsTotalEnergyFlux prop5Mixture lam
            (unitIntervalP1Element.evalField prop5YHat x) prop5YExt
            (unitIntervalP1Element.normals f)))
        (projectedTotalEnergyW unitIntervalP1Element prop5Mixture prop5YHat)
        (pressDGUncorrectedResidual unitIntervalP1Element prop5Mixture
          (fun f x ↦ laxFriedrichsFlux (pressConvectiveFlux prop5Mixture) lam
            (unitIntervalP1Element.evalField prop5YHat x) prop5YExt
            (unitIntervalP1Element.normals f))
          cSq cSqAvg (unitIntervalP1Element.evalField prop5YHat)
          (fun _ ↦ unitIntervalP1Element.evalField prop5YHat) (fun _ _ ↦ prop5YExt)) = 1 / 8 := by
  rw [origCorrAlpha_apply, energyConsistencyError_apply, prop5_energySurf, prop5_denom,
    Fin.sum_univ_two, dotProduct_split, dotProduct_split]
  simp only [Fin.sum_univ_one, Fin.sum_univ_three, prop5_wHat, prop5_Rtilde]
  simp; ring

/-- Counterexample showing that the pressure-based DG semi-discretization with the original
Abgrall correction term fails pressure-equilibrium preservation (`∂_t P ≠ 0`),
velocity-equilibrium preservation (`∂_t v ≠ 0`), and preservation of zero species concentrations
(`∂_t C_3 ≠ 0` despite `C_3 ≡ 0`) on `unitIntervalP1Element` for a valid three-species thermally
perfect mixture in exact physical pressure and velocity equilibrium, using the actual
Lax--Friedrichs uncorrected residual and Lax--Friedrichs total-energy boundary flux. -/
theorem prop5_originalCorrection_fails_PEP_VEP_zeroSpecies :
    ∃ (mix : ThermallyPerfectMixture 3) (P₀ : ℝ) (v₀ : Fin 1 → ℝ)
      (yHat : Fin 2 → Fin (1 + 1 + 3) → ℝ)
      (yMinus : Fin 2 → EuclideanSpace ℝ (Fin 1) → Fin (1 + 1 + 3) → ℝ),
      let y := unitIntervalP1Element.evalField yHat
      let wHat := projectedTotalEnergyW unitIntervalP1Element mix yHat
      mix.IsValid ∧
        (∀ x ∈ closure unitIntervalP1Element.cell,
          IsPhysicalPressState mix (y x) ∧
            velocityOfState mix (y x) = v₀ ∧
            y x (thermoIdx (d := 1) (ns := 3)) = P₀ ∧
            y x (specIdx (d := 1) (ns := 3) 2) = 0) ∧
        (∀ f : Fin 2, ∀ x ∈ unitIntervalP1Element.facet f,
          IsPhysicalPressState mix (yMinus f x) ∧
            velocityOfState mix (yMinus f x) = v₀ ∧
            yMinus f x (thermoIdx (d := 1) (ns := 3)) = P₀ ∧
            yMinus f x (specIdx (d := 1) (ns := 3) 2) = 0) ∧
        0 < origCorrDenom wHat ∧
        ∀ (cSq : EuclideanSpace ℝ (Fin 1) → ℝ)
          (cSqAvg : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ) (lam : ℝ),
          let numFlux := fun f x ↦ laxFriedrichsFlux (pressConvectiveFlux mix) lam
            (y x) (yMinus f x) (unitIntervalP1Element.normals f)
          let Rtilde := pressDGUncorrectedResidual unitIntervalP1Element mix numFlux
            cSq cSqAvg y (fun _ ↦ y) yMinus
          let energySurf := energySurfIntegral unitIntervalP1Element fun f x ↦
            laxFriedrichsTotalEnergyFlux mix lam (y x) (yMinus f x)
              (unitIntervalP1Element.normals f)
          let α := origCorrAlpha energySurf wHat Rtilde
          let R := pressDGCorrectedResidual Rtilde (origCorrTerm α wHat)
          α ≠ 0 ∧
            (∃ x ∈ unitIntervalP1Element.cell,
              pressDGTimeDerivAtOfResidual unitIntervalP1Element R x
                (thermoIdx (d := 1) (ns := 3)) ≠ 0) ∧
            (∃ x ∈ unitIntervalP1Element.cell,
              consDGTimeDerivVel mix (y x)
                (pressDGTimeDerivAtOfResidual unitIntervalP1Element R x) 0 ≠ 0) ∧
            (∃ x ∈ unitIntervalP1Element.cell,
              pressDGTimeDerivAtOfResidual unitIntervalP1Element R x
                (specIdx (d := 1) (ns := 3) 2) ≠ 0) := by
  refine ⟨prop5Mixture, 1, fun _ ↦ 1, prop5YHat, fun _ _ ↦ prop5YExt, ?_⟩
  have hcl_eq : closure unitIntervalP1Element.cell =
      {x : EuclideanSpace ℝ (Fin 1) | ∀ k, 0 ≤ x k ∧ x k ≤ 1} := by
    rw [unitIntervalP1Element_cell, closure_openPolyhedron_eq_closedPolyhedron
      (nonempty_and_isBounded_openPolyhedron_unitCube 1).1, closedPolyhedron_unitCube 1]
  refine ⟨prop5Mixture_valid, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hcl_eq] at hx
    have hx0 := (hx 0).1; have hx1 := (hx 0).2
    refine ⟨(isPhysicalPressState_iff _ _).mpr ⟨?_, ?_, ?_, ?_, ?_⟩,
      prop5Eval_vel x, by rw [prop5Eval_eq]; simp, by rw [prop5Eval_eq]; simp⟩
    · rw [prop5Eval_rho x]; norm_num
    · rw [prop5Eval_totalC x]; norm_num
    · intro i; rw [prop5Eval_eq]; fin_cases i <;> simp <;> linarith
    · rw [prop5Eval_eq]; simp
    · rw [prop5Eval_eq]
      simp [ThermallyPerfectMixture.mixtureCvDensity_apply,
        ThermallyPerfectMixture.speciesCv_apply, ThermallyPerfectMixture.speciesCp_apply,
        ThermallyPerfectMixture.speciesGasConst_apply, prop5Mixture, Fin.sum_univ_three]
      linarith
  · intro f x _
    refine ⟨(isPhysicalPressState_iff _ _).mpr ⟨?_, ?_, ?_, ?_, ?_⟩,
      prop5YExt_vel, by simp [prop5YExt], by simp [prop5YExt]⟩
    · rw [prop5YExt_rho]; norm_num
    · rw [prop5YExt_totalC]; norm_num
    · intro i; fin_cases i <;> simp [prop5YExt]
    · simp [prop5YExt]
    · simp [ThermallyPerfectMixture.mixtureCvDensity_apply,
        ThermallyPerfectMixture.speciesCv_apply, ThermallyPerfectMixture.speciesCp_apply,
        ThermallyPerfectMixture.speciesGasConst_apply, prop5Mixture, prop5YExt,
        Fin.sum_univ_three]
      norm_num
  · rw [prop5_denom]; norm_num
  · intro cSq cSqAvg lam
    let xQ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 4 : ℝ)
    have hxQ : xQ ∈ unitIntervalP1Element.cell := by
      rw [unitIntervalP1Element_cell, openPolyhedron_unitCube 1]
      intro k; fin_cases k; change (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1; norm_num
    have hQ : ∀ (R : Fin 2 → Fin (1 + 1 + 3) → ℝ) (a : Fin (1 + 1 + 3)),
        pressDGTimeDerivAtOfResidual unitIntervalP1Element R xQ a =
          -(5 / 2 : ℝ) * R 0 a + (1 / 2 : ℝ) * R 1 a := fun R a ↦ by
      have hx0 : xQ 0 = 1 / 4 := rfl
      simp only [pressDGTimeDerivAtOfResidual_apply, pressDGTimeDerivHatOfResidual_apply,
        unitIntervalP1Element_massMatrix_inv, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fin.sum_univ_two, unitIntervalP1Element_basis_zero, unitIntervalP1Element_basis_one, hx0]
      simp; ring
    have hα : origCorrAlpha _ _ _ = 1 / 8 := prop5_alpha cSq cSqAvg lam
    let Rtilde := pressDGUncorrectedResidual unitIntervalP1Element prop5Mixture
      (fun f x ↦ laxFriedrichsFlux (pressConvectiveFlux prop5Mixture) lam
        (unitIntervalP1Element.evalField prop5YHat x) prop5YExt
        (unitIntervalP1Element.normals f))
      cSq cSqAvg (unitIntervalP1Element.evalField prop5YHat)
      (fun _ ↦ unitIntervalP1Element.evalField prop5YHat) (fun _ _ ↦ prop5YExt)
    have hcorrAt :
        pressDGTimeDerivAtOfResidual unitIntervalP1Element
            (origCorrTerm (1 / 8)
              (projectedTotalEnergyW unitIntervalP1Element prop5Mixture prop5YHat)) xQ =
          mkState 1 3 ![0] (-3 / 8) ![1 / 8, 1 / 8, 1 / 8] := by
      rw [state_ext_iff]
      refine ⟨fun j ↦ ?_, ?_, fun i ↦ ?_⟩
      · fin_cases j; rw [hQ]; simp only [origCorrTerm_apply, prop5_fluct]; simp
      · rw [hQ]; simp only [origCorrTerm_apply, prop5_fluct]; simp; norm_num
      · rw [hQ]; simp only [origCorrTerm_apply, prop5_fluct]; fin_cases i <;> simp <;> norm_num
    have hRtildeAt :
        pressDGTimeDerivAtOfResidual unitIntervalP1Element Rtilde xQ =
          mkState 1 3 ![-3 / 2 - lam] 0
            ![-1 / 4 - 5 / 4 * lam, -5 / 4 + 1 / 4 * lam, 0] := by
      rw [state_ext_iff]
      refine ⟨fun j ↦ ?_, ?_, fun i ↦ ?_⟩
      · fin_cases j; rw [hQ]; simp only [Rtilde, prop5_Rtilde]; simp; ring
      · rw [hQ]; simp only [Rtilde, prop5_Rtilde]; simp
      · rw [hQ]; simp only [Rtilde, prop5_Rtilde]; fin_cases i <;> simp <;> ring
    refine ⟨by rw [hα]; norm_num, ?_, ?_, ?_⟩
    · refine ⟨xQ, hxQ, ?_⟩
      rw [hα, pressDGTimeDerivAtOfResidual_corrected, hRtildeAt, hcorrAt]; simp
    · refine ⟨xQ, hxQ, ?_⟩
      have hvep : pressDGTimeDerivAtOfResidual unitIntervalP1Element Rtilde xQ
            (momIdx (d := 1) (ns := 3) 0) =
          densityOfState prop5Mixture
            (pressDGTimeDerivAtOfResidual unitIntervalP1Element Rtilde xQ) * 1 := by
        rw [hRtildeAt, densityOfState_apply, Fin.sum_univ_three]
        simp [prop5Mixture]; ring
      rw [hα, corrTerm_velDeriv_formula unitIntervalP1Element prop5Mixture (fun _ ↦ 1)
        (unitIntervalP1Element.evalField prop5YHat) _ _ xQ 0 (prop5Eval_vel xQ) hvep,
        prop5Eval_rho xQ, hcorrAt, Fin.sum_univ_three]
      simp [prop5Mixture]; norm_num
    · refine ⟨xQ, hxQ, ?_⟩
      rw [hα, pressDGTimeDerivAtOfResidual_corrected, hRtildeAt, hcorrAt]; simp

end Proposition5Counterexample

end Papers.arxiv_2501_12532
