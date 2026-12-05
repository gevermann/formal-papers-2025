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

public import Papers.arxiv_2501_12532.ConservativeDG

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Uncorrected Pressure-Based Discontinuous Galerkin Scheme and Correction Algebra

Formalization of the pressure-based multicomponent Euler discontinuous Galerkin discretization,
thermally perfect gas reduction, velocity-equilibrium preservation inheritance from conservative
DG, pressure-equilibrium preservation (Lemma 3), Forward Euler and 3-stage Shu--Osher SSPRK
preservation of both pressure and velocity equilibria, and shared elementwise correction algebra
and quadrature chain-rule helpers from Section 3 of `arXiv:2501.12532`.

## Main declarations

* `pressDGNonconsVolTerm`, `pressDGNonconsJumpTerm`, `pressDGUncorrectedResidual`,
  `pressDGCorrectedResidual`, `pressDGTimeDerivHatOfResidual`, `pressDGTimeDerivAtOfResidual`,
  `massMatrix_mulVec_pressDGTimeDerivHatOfResidual`, `pressDGUncorrectedTimeDerivHat`,
  `pressDGUncorrectedTimeDerivAt`.
* `nonconsTensorP_fderiv_contract_thermallyPerfect`: thermally perfect gas reduction
  `B_P(y) : ∇y = (γ - 1) P ∇·v`.
* `pressDGUncorrectedResidual_momIdx_eq_cons`, `pressDGUncorrectedResidual_specIdx_eq_cons`,
  `pressDGUncorrected_preserves_velocityEquilibrium_iff`,
  `pressDGUncorrected_laxFriedrichs_preserves_velocityEquilibrium`.
* `laxFriedrichsFlux_pressConvectiveFlux_thermoIdx_const`,
  `pressDGNonconsVolTerm_eq_zero_of_const_vel`, `pressDGNonconsJumpTerm_eq_zero_of_const_vel`,
  `pressDGUncorrectedResidual_thermoIdx_eq_zero_of_const_press_vel`, `lemma3_dg_uncorrected_PEP`.
* `forwardEuler_pressDGUncorrected_preserves_PEP_VEP`,
  `shuOsherRK3_pressDGUncorrected_preserves_PEP_VEP`.
* `coeffMean`, `coeffFluct`, `sum_coeffFluct_eq_zero`, `coeffFluct_eq_zero_of_const`,
  `coeffFluct_comp_eq_zero_of_const`, `sum_dot_coeffFluct_eq_sum_fluct_dot_fluct`,
  `energyConsistencyError`, `projectedTotalEnergyW`, `hasDerivAt_quadTotalEnergy`,
  `quadTotalEnergy_conservation_of_residual_constraint`.

## Source correspondence

* Section 3 (`PEP_journal_paper.tex`, L591--818): `\label{eq:pressure-evolution-equation}` (L603),
  thermally perfect gas reduction (L605--611),
  `\label{eq:conservation-law-strong-form-with-pressure}` (L616),
  `\label{eq:DG-discretization-nonconservative}` (L650), VEP inheritance (L667--670),
  `\label{lem:dg-uncorrected-PEP}` (L677--707), `\label{eq:uncorrected-residual}` (L720),
  `\label{eq:DG-semidiscretization-with-corrected-residual}` (L725--730),
  `\label{eq:total-energy-consistency-error}` (L767), `\label{eq:L2-projection-quadrature}` (L803),
  and `\label{eq:total-energy-integral-quadrature}` (L809--813).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2501_12532

open MeasureTheory Matrix Set

/-! ### Nonconservative DG terms, residuals, and semi-discrete time derivatives -/

section NonconservativeDGTerms

variable {d nf nb nq ns m : ℕ}

section
variable (elem : PolyhedralDGElement d nf nb nq) (mix : ThermallyPerfectMixture ns)
  (cSq : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ)

/-- Element volume integral of the nonconservative term `∫_κ φ_i (B(y) : ∇y)_a dx`, supported
exclusively on the pressure component `a = thermoIdx`. -/
noncomputable def pressDGNonconsVolTerm (i : Fin nb) (a : Fin (d + 1 + ns)) : ℝ :=
  if a = thermoIdx then
    ∫ x in elem.cell, elem.basis i x *
      ∑ r : Fin d, nonconsTensorP mix (cSq x) (y x) r ⬝ᵥ fderiv ℝ y x (EuclideanSpace.single r 1)
  else 0

theorem pressDGNonconsVolTerm_def (i : Fin nb) (a : Fin (d + 1 + ns)) :
    pressDGNonconsVolTerm elem mix cSq y i a =
      if a = thermoIdx then
        ∫ x in elem.cell, elem.basis i x *
          ∑ r : Fin d, nonconsTensorP mix (cSq x) (y x) r ⬝ᵥ
            fderiv ℝ y x (EuclideanSpace.single r 1)
      else 0 := by rfl

@[simp, grind =] theorem pressDGNonconsVolTerm_thermoIdx (i : Fin nb) :
    pressDGNonconsVolTerm elem mix cSq y i thermoIdx =
      ∫ x in elem.cell, elem.basis i x *
        ∑ r : Fin d, nonconsTensorP mix (cSq x) (y x) r ⬝ᵥ
          fderiv ℝ y x (EuclideanSpace.single r 1) := by
  simp [pressDGNonconsVolTerm_def]

@[simp, grind =] theorem pressDGNonconsVolTerm_momIdx (i : Fin nb) (k : Fin d) :
    pressDGNonconsVolTerm elem mix cSq y i (momIdx k) = 0 := by simp [pressDGNonconsVolTerm_def]

@[simp, grind =] theorem pressDGNonconsVolTerm_specIdx (i : Fin nb) (s : Fin ns) :
    pressDGNonconsVolTerm elem mix cSq y i (specIdx s) = 0 := by simp [pressDGNonconsVolTerm_def]

end

section
variable (elem : PolyhedralDGElement d nf nb nq) (mix : ThermallyPerfectMixture ns)
  (cSqAvg : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ)
  (yPlus yMinus : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ)

/-- Element boundary jump integral of the nonconservative term `∮_{∂κ} φ_i D_a(y⁺, y⁻, n) ds`,
supported exclusively on the pressure component `a = thermoIdx`. -/
noncomputable def pressDGNonconsJumpTerm (i : Fin nb) (a : Fin (d + 1 + ns)) : ℝ :=
  if a = thermoIdx then
    ∑ f : Fin nf, elem.facetIntegral f fun x ↦
      elem.basis i x * nonconsJumpP mix (cSqAvg f x) (yPlus f x) (yMinus f x) (elem.normals f)
  else 0

theorem pressDGNonconsJumpTerm_def (i : Fin nb) (a : Fin (d + 1 + ns)) :
    pressDGNonconsJumpTerm elem mix cSqAvg yPlus yMinus i a =
      if a = thermoIdx then
        ∑ f : Fin nf, elem.facetIntegral f fun x ↦
          elem.basis i x * nonconsJumpP mix (cSqAvg f x) (yPlus f x) (yMinus f x) (elem.normals f)
      else 0 := by rfl

@[simp, grind =] theorem pressDGNonconsJumpTerm_thermoIdx (i : Fin nb) :
    pressDGNonconsJumpTerm elem mix cSqAvg yPlus yMinus i thermoIdx =
      ∑ f : Fin nf, elem.facetIntegral f fun x ↦
        elem.basis i x * nonconsJumpP mix (cSqAvg f x) (yPlus f x) (yMinus f x) (elem.normals f) :=
  by simp [pressDGNonconsJumpTerm_def]

@[simp, grind =] theorem pressDGNonconsJumpTerm_momIdx (i : Fin nb) (k : Fin d) :
    pressDGNonconsJumpTerm elem mix cSqAvg yPlus yMinus i (momIdx k) = 0 := by
  simp [pressDGNonconsJumpTerm_def]

@[simp, grind =] theorem pressDGNonconsJumpTerm_specIdx (i : Fin nb) (s : Fin ns) :
    pressDGNonconsJumpTerm elem mix cSqAvg yPlus yMinus i (specIdx s) = 0 := by
  simp [pressDGNonconsJumpTerm_def]

end

section
variable (elem : PolyhedralDGElement d nf nb nq) (mix : ThermallyPerfectMixture ns)
  (numFlux : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ)
  (cSq : EuclideanSpace ℝ (Fin d) → ℝ) (cSqAvg : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ)
  (y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ)
  (yPlus yMinus : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ)

/-- Uncorrected pressure-based DG residual
`R̃_{i,a} = ∮_{∂κ} φ_i F†_a ds - ∫_κ ∇φ_i · F_a dx + ∮_{∂κ} φ_i D_a ds + ∫_κ φ_i (B : ∇y)_a dx`
satisfying `M d_t yHat + R̃ = 0`. -/
noncomputable def pressDGUncorrectedResidual (i : Fin nb) (a : Fin (d + 1 + ns)) : ℝ :=
  consDGSurfaceTerm elem numFlux i a -
    consDGVolumeTerm elem (fun x ↦ pressConvectiveFlux mix (y x)) i a +
    pressDGNonconsJumpTerm elem mix cSqAvg yPlus yMinus i a +
    pressDGNonconsVolTerm elem mix cSq y i a

theorem pressDGUncorrectedResidual_def (i : Fin nb) (a : Fin (d + 1 + ns)) :
    pressDGUncorrectedResidual elem mix numFlux cSq cSqAvg y yPlus yMinus i a =
      consDGSurfaceTerm elem numFlux i a -
        consDGVolumeTerm elem (fun x ↦ pressConvectiveFlux mix (y x)) i a +
        pressDGNonconsJumpTerm elem mix cSqAvg yPlus yMinus i a +
        pressDGNonconsVolTerm elem mix cSq y i a := by rfl

@[simp, grind =] theorem pressDGUncorrectedResidual_apply (i : Fin nb) (a : Fin (d + 1 + ns)) :
    pressDGUncorrectedResidual elem mix numFlux cSq cSqAvg y yPlus yMinus i a =
      consDGSurfaceTerm elem numFlux i a -
        consDGVolumeTerm elem (fun x ↦ pressConvectiveFlux mix (y x)) i a +
        pressDGNonconsJumpTerm elem mix cSqAvg yPlus yMinus i a +
        pressDGNonconsVolTerm elem mix cSq y i a := by rfl

/-- Relation between `pressDGUncorrectedResidual` and `-consDGResidual` plus nonconservative
terms. -/
theorem pressDGUncorrectedResidual_eq_neg_consDGResidual_add (i : Fin nb)
    (a : Fin (d + 1 + ns)) :
    pressDGUncorrectedResidual elem mix numFlux cSq cSqAvg y yPlus yMinus i a =
      -consDGResidual elem (fun x ↦ pressConvectiveFlux mix (y x)) numFlux i a +
        pressDGNonconsJumpTerm elem mix cSqAvg yPlus yMinus i a +
        pressDGNonconsVolTerm elem mix cSq y i a := by
  simp only [pressDGUncorrectedResidual_apply, consDGResidual_apply]; ring

end

/-- Corrected pressure-based DG residual `R_i = R̃_i + r_i`. -/
def pressDGCorrectedResidual (Rtilde r : Fin nb → Fin m → ℝ) (i : Fin nb) (a : Fin m) : ℝ :=
  Rtilde i a + r i a

theorem pressDGCorrectedResidual_def (Rtilde r : Fin nb → Fin m → ℝ) :
    pressDGCorrectedResidual Rtilde r = fun i a ↦ Rtilde i a + r i a := by rfl

@[simp, grind =] theorem pressDGCorrectedResidual_apply (Rtilde r : Fin nb → Fin m → ℝ)
    (i : Fin nb) (a : Fin m) : pressDGCorrectedResidual Rtilde r i a = Rtilde i a + r i a := by rfl

section
variable (elem : PolyhedralDGElement d nf nb nq) (R : Fin nb → Fin m → ℝ)

/-- Modal/nodal coefficient time derivative `d_t yHat = -M⁻¹ R` solving `M d_t yHat + R = 0`. -/
noncomputable def pressDGTimeDerivHatOfResidual (i : Fin nb) (a : Fin m) : ℝ :=
  -(elem.massMatrix⁻¹ *ᵥ fun j ↦ R j a) i

theorem pressDGTimeDerivHatOfResidual_def (i : Fin nb) (a : Fin m) :
    pressDGTimeDerivHatOfResidual elem R i a = -(elem.massMatrix⁻¹ *ᵥ fun j ↦ R j a) i := by rfl

@[simp, grind =] theorem pressDGTimeDerivHatOfResidual_apply (i : Fin nb) (a : Fin m) :
    pressDGTimeDerivHatOfResidual elem R i a = -(elem.massMatrix⁻¹ *ᵥ fun j ↦ R j a) i := by rfl

/-- Spatial evaluation `∂_t y(x) = ∑_k φ_k(x) (d_t yHat)_k` of the residual-driven time
derivative. -/
noncomputable def pressDGTimeDerivAtOfResidual (x : EuclideanSpace ℝ (Fin d)) : Fin m → ℝ :=
  elem.evalField (pressDGTimeDerivHatOfResidual elem R) x

theorem pressDGTimeDerivAtOfResidual_def (x : EuclideanSpace ℝ (Fin d)) :
    pressDGTimeDerivAtOfResidual elem R x =
      elem.evalField (pressDGTimeDerivHatOfResidual elem R) x := by rfl

@[simp, grind =] theorem pressDGTimeDerivAtOfResidual_apply (x : EuclideanSpace ℝ (Fin d))
    (a : Fin m) :
    pressDGTimeDerivAtOfResidual elem R x a =
      ∑ k : Fin nb, elem.basis k x * pressDGTimeDerivHatOfResidual elem R k a := by
  rw [pressDGTimeDerivAtOfResidual_def, PolyhedralDGElement.evalField_apply]

/-- Semi-discrete mass-matrix equation `M *ᵥ (d_t yHat)_a + R_a = 0`. -/
theorem massMatrix_mulVec_pressDGTimeDerivHatOfResidual (a : Fin m) :
    elem.massMatrix *ᵥ (fun j ↦ pressDGTimeDerivHatOfResidual elem R j a) + (fun j ↦ R j a) =
      0 := by
  have hfun : (fun j ↦ pressDGTimeDerivHatOfResidual elem R j a) =
      -(elem.massMatrix⁻¹ *ᵥ fun j ↦ R j a) := rfl
  rw [hfun, Matrix.mulVec_neg, elem.massMatrix_mulVec_inv, neg_add_cancel]

end

/-- Additivity of `pressDGTimeDerivHatOfResidual` on a corrected residual `R̃ + r`. -/
theorem pressDGTimeDerivHatOfResidual_corrected (elem : PolyhedralDGElement d nf nb nq)
    (Rtilde r : Fin nb → Fin m → ℝ) (i : Fin nb) (a : Fin m) :
    pressDGTimeDerivHatOfResidual elem (pressDGCorrectedResidual Rtilde r) i a =
      pressDGTimeDerivHatOfResidual elem Rtilde i a +
        pressDGTimeDerivHatOfResidual elem r i a := by
  have hfun : (fun j ↦ pressDGCorrectedResidual Rtilde r j a) =
      (fun j ↦ Rtilde j a) + fun j ↦ r j a := rfl
  simp only [pressDGTimeDerivHatOfResidual_apply, hfun, Matrix.mulVec_add, Pi.add_apply]; ring

/-- Vanishing residual component `R_j a = 0` implies vanishing time-derivative coefficient. -/
theorem pressDGTimeDerivHatOfResidual_eq_zero_of_residual_zero
    (elem : PolyhedralDGElement d nf nb nq) {R : Fin nb → Fin m → ℝ} {a : Fin m}
    (hR : ∀ j : Fin nb, R j a = 0) (i : Fin nb) :
    pressDGTimeDerivHatOfResidual elem R i a = 0 := by
  have hfun : (fun j ↦ R j a) = 0 := funext hR
  simp [pressDGTimeDerivHatOfResidual_apply, hfun]

section
variable (elem : PolyhedralDGElement d nf nb nq) (mix : ThermallyPerfectMixture ns)
  (numFlux : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ)
  (cSq : EuclideanSpace ℝ (Fin d) → ℝ) (cSqAvg : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ)
  (y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ)
  (yPlus yMinus : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ)

/-- Uncorrected pressure-based DG modal/nodal time derivative `d_t yHat = -M⁻¹ R̃`. -/
noncomputable def pressDGUncorrectedTimeDerivHat (i : Fin nb) (a : Fin (d + 1 + ns)) : ℝ :=
  pressDGTimeDerivHatOfResidual elem
    (pressDGUncorrectedResidual elem mix numFlux cSq cSqAvg y yPlus yMinus) i a

theorem pressDGUncorrectedTimeDerivHat_def (i : Fin nb) (a : Fin (d + 1 + ns)) :
    pressDGUncorrectedTimeDerivHat elem mix numFlux cSq cSqAvg y yPlus yMinus i a =
      pressDGTimeDerivHatOfResidual elem
        (pressDGUncorrectedResidual elem mix numFlux cSq cSqAvg y yPlus yMinus) i a := by rfl

@[simp, grind =] theorem pressDGUncorrectedTimeDerivHat_apply (i : Fin nb)
    (a : Fin (d + 1 + ns)) :
    pressDGUncorrectedTimeDerivHat elem mix numFlux cSq cSqAvg y yPlus yMinus i a =
      -(elem.massMatrix⁻¹ *ᵥ
        fun j ↦ pressDGUncorrectedResidual elem mix numFlux cSq cSqAvg y yPlus yMinus j a) i := by
  rfl

/-- Uncorrected pressure-based DG spatial time derivative `∂_t y(x)`. -/
noncomputable def pressDGUncorrectedTimeDerivAt (x : EuclideanSpace ℝ (Fin d)) :
    Fin (d + 1 + ns) → ℝ :=
  elem.evalField (pressDGUncorrectedTimeDerivHat elem mix numFlux cSq cSqAvg y yPlus yMinus) x

theorem pressDGUncorrectedTimeDerivAt_def (x : EuclideanSpace ℝ (Fin d)) :
    pressDGUncorrectedTimeDerivAt elem mix numFlux cSq cSqAvg y yPlus yMinus x =
      elem.evalField
        (pressDGUncorrectedTimeDerivHat elem mix numFlux cSq cSqAvg y yPlus yMinus) x := by rfl

@[simp, grind =] theorem pressDGUncorrectedTimeDerivAt_apply (x : EuclideanSpace ℝ (Fin d))
    (a : Fin (d + 1 + ns)) :
    pressDGUncorrectedTimeDerivAt elem mix numFlux cSq cSqAvg y yPlus yMinus x a =
      ∑ k : Fin nb, elem.basis k x *
        pressDGUncorrectedTimeDerivHat elem mix numFlux cSq cSqAvg y yPlus yMinus k a := by
  rw [pressDGUncorrectedTimeDerivAt_def, PolyhedralDGElement.evalField_apply]

end

end NonconservativeDGTerms

/-! ### Thermally perfect gas reduction of the nonconservative term -/

section ThermallyPerfectReduction

variable {d ns : ℕ}

/-- For a thermally perfect gas with `c² = γ P / ρ`, the nonconservative contraction reduces to
`B_P(y) : ∇y = (γ - 1) P ∇·v`. -/
theorem nonconsTensorP_fderiv_contract_thermallyPerfect (mix : ThermallyPerfectMixture ns)
    {γ cSq : ℝ} {y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hy : DifferentiableAt ℝ y x)
    (hρ : densityOfState mix (y x) ≠ 0)
    (hcSq : cSq = γ * y x thermoIdx / densityOfState mix (y x)) :
    (∑ r : Fin d,
      nonconsTensorP mix cSq (y x) r ⬝ᵥ fderiv ℝ y x (EuclideanSpace.single r 1)) =
      (γ - 1) * y x thermoIdx *
        ∑ r : Fin d, fderiv ℝ (fun z ↦ velocityOfState mix (y z) r) x
          (EuclideanSpace.single r 1) := by
  rw [nonconsTensorP_fderiv_contract_eq mix cSq hy hρ, hcSq]; congr 1; field_simp [hρ]

end ThermallyPerfectReduction

/-! ### Velocity-equilibrium inheritance for uncorrected pressure-based DG -/

section VelocityEquilibriumInheritance

variable {d nf nb nq ns : ℕ}

section
variable (elem : PolyhedralDGElement d nf nb nq) (mix : ThermallyPerfectMixture ns) (P₀ : ℝ)
  (numFlux : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ)
  (cSq : EuclideanSpace ℝ (Fin d) → ℝ) (cSqAvg : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ)

/-- When `y` has constant pressure `P₀` on `closure elem.cell`, the momentum components of
`pressDGUncorrectedResidual` equal the negated conservative DG residuals for
`consConvectiveFluxOfP mix P₀`. -/
theorem pressDGUncorrectedResidual_momIdx_eq_cons
    {y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (yPlus yMinus : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ)
    (hP : ∀ x ∈ closure elem.cell, y x thermoIdx = P₀) (i : Fin nb) (k : Fin d) :
    pressDGUncorrectedResidual elem mix numFlux cSq cSqAvg y yPlus yMinus i (momIdx k) =
      -consDGResidual elem (fun x ↦ consConvectiveFluxOfP mix P₀ (y x)) numFlux i (momIdx k) := by
  rw [pressDGUncorrectedResidual_eq_neg_consDGResidual_add, pressDGNonconsJumpTerm_momIdx,
    pressDGNonconsVolTerm_momIdx, add_zero, add_zero]
  congr 1; simp only [consDGResidual_apply, consDGVolumeTerm_apply]; congr 1
  refine setIntegral_congr_fun elem.measurableSet_cell fun x hx ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [pressConvectiveFlux_momIdx, consConvectiveFluxOfP_momIdx, hP x (subset_closure hx)]

/-- The species concentration components of `pressDGUncorrectedResidual` equal the negated
conservative DG residuals for `consConvectiveFluxOfP mix P₀` (for any `P₀`). -/
theorem pressDGUncorrectedResidual_specIdx_eq_cons
    (y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ)
    (yPlus yMinus : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ) (i : Fin nb)
    (s : Fin ns) :
    pressDGUncorrectedResidual elem mix numFlux cSq cSqAvg y yPlus yMinus i (specIdx s) =
      -consDGResidual elem (fun x ↦ consConvectiveFluxOfP mix P₀ (y x)) numFlux i (specIdx s) := by
  rw [pressDGUncorrectedResidual_eq_neg_consDGResidual_add, pressDGNonconsJumpTerm_specIdx,
    pressDGNonconsVolTerm_specIdx, add_zero, add_zero]
  congr 1
  simp only [consDGResidual_apply, consDGVolumeTerm_apply, pressConvectiveFlux_specIdx,
    consConvectiveFluxOfP_specIdx]

/-- Momentum time-derivative coefficients of the uncorrected pressure-based DG scheme coincide
with those of the conservative DG scheme at constant pressure `P₀`. -/
theorem pressDGUncorrectedTimeDerivHat_momIdx_eq_cons
    {y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (yPlus yMinus : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ)
    (hP : ∀ x ∈ closure elem.cell, y x thermoIdx = P₀) (i : Fin nb) (k : Fin d) :
    pressDGUncorrectedTimeDerivHat elem mix numFlux cSq cSqAvg y yPlus yMinus i (momIdx k) =
      consDGTimeDerivHat elem (fun x ↦ consConvectiveFluxOfP mix P₀ (y x)) numFlux i (momIdx k) :=
  by
  have hfun : (fun j ↦ pressDGUncorrectedResidual elem mix numFlux cSq cSqAvg y yPlus yMinus j
      (momIdx k)) =
      -(fun j ↦ consDGResidual elem (fun x ↦ consConvectiveFluxOfP mix P₀ (y x)) numFlux j
        (momIdx k)) :=
    funext fun j ↦ pressDGUncorrectedResidual_momIdx_eq_cons elem mix P₀ numFlux cSq cSqAvg
      yPlus yMinus hP j k
  simp only [pressDGUncorrectedTimeDerivHat_apply, consDGTimeDerivHat_apply, hfun,
    Matrix.mulVec_neg, Pi.neg_apply, neg_neg]

/-- Species time-derivative coefficients of the uncorrected pressure-based DG scheme coincide
with those of the conservative DG scheme. -/
theorem pressDGUncorrectedTimeDerivHat_specIdx_eq_cons
    (y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ)
    (yPlus yMinus : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ) (i : Fin nb)
    (s : Fin ns) :
    pressDGUncorrectedTimeDerivHat elem mix numFlux cSq cSqAvg y yPlus yMinus i (specIdx s) =
      consDGTimeDerivHat elem (fun x ↦ consConvectiveFluxOfP mix P₀ (y x)) numFlux i (specIdx s) :=
  by
  have hfun : (fun j ↦ pressDGUncorrectedResidual elem mix numFlux cSq cSqAvg y yPlus yMinus j
      (specIdx s)) =
      -(fun j ↦ consDGResidual elem (fun x ↦ consConvectiveFluxOfP mix P₀ (y x)) numFlux j
        (specIdx s)) :=
    funext fun j ↦ pressDGUncorrectedResidual_specIdx_eq_cons elem mix P₀ numFlux cSq cSqAvg
      y yPlus yMinus j s
  simp only [pressDGUncorrectedTimeDerivHat_apply, consDGTimeDerivHat_apply, hfun,
    Matrix.mulVec_neg, Pi.neg_apply, neg_neg]

/-- At constant pressure `P₀`, the induced velocity time derivative of the uncorrected
pressure-based DG scheme equals that of the conservative DG scheme. -/
theorem pressDGUncorrectedTimeDerivVel_eq_cons
    {y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (yPlus yMinus : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ)
    (hP : ∀ x ∈ closure elem.cell, y x thermoIdx = P₀) (x : EuclideanSpace ℝ (Fin d))
    (j : Fin d) :
    consDGTimeDerivVel mix (y x)
        (pressDGUncorrectedTimeDerivAt elem mix numFlux cSq cSqAvg y yPlus yMinus x) j =
      consDGTimeDerivVel mix (y x)
        (consDGTimeDerivAt elem (fun z ↦ consConvectiveFluxOfP mix P₀ (y z)) numFlux x) j := by
  simp only [consDGTimeDerivVel_apply, pressDGUncorrectedTimeDerivAt_apply,
    consDGTimeDerivAt_apply]; congr 1
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun k _ ↦ ?_) (congrArg _ (Finset.sum_congr rfl
    fun s _ ↦ congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)))
  · rw [pressDGUncorrectedTimeDerivHat_momIdx_eq_cons elem mix P₀ numFlux cSq cSqAvg
      yPlus yMinus hP k j]
  · rw [pressDGUncorrectedTimeDerivHat_specIdx_eq_cons elem mix P₀ numFlux cSq cSqAvg
      y yPlus yMinus k s]

end

/-- **Velocity-equilibrium inheritance**: the uncorrected pressure-based DG scheme preserves
velocity equilibrium (`∂_t v = 0`) if and only if the numerical flux satisfies the boundary
cancellation condition from Lemma 1. -/
theorem pressDGUncorrected_preserves_velocityEquilibrium_iff
    (elem : PolyhedralDGElement d nf nb nq) (mix : ThermallyPerfectMixture ns) (P₀ : ℝ)
    (v₀ : Fin d → ℝ) (cSq : EuclideanSpace ℝ (Fin d) → ℝ)
    (cSqAvg : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ)
    {y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (yPlus yMinus : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ)
    (hy : ContinuousOn y (closure elem.cell))
    (hP : ∀ x ∈ closure elem.cell, y x thermoIdx = P₀)
    (hρ : ∀ x ∈ closure elem.cell, 0 < densityOfState mix (y x))
    (hv : ∀ x ∈ closure elem.cell, velocityOfState mix (y x) = v₀)
    {numFlux : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hnum : ∀ f : Fin nf, ∀ a : Fin (d + 1 + ns),
      ContinuousOn (fun x ↦ numFlux f x a) (elem.facet f)) :
    (∀ x ∈ elem.cell, ∀ j : Fin d, consDGTimeDerivVel mix (y x)
        (pressDGUncorrectedTimeDerivAt elem mix numFlux cSq cSqAvg y yPlus yMinus x) j = 0) ↔
      ∀ i : Fin nb, ∀ j : Fin d,
        P₀ * (∑ f : Fin nf, elem.normals f j * elem.facetIntegral f (elem.basis i)) -
          (∑ f : Fin nf, elem.facetIntegral f fun x ↦ elem.basis i x * numFlux f x (momIdx j)) +
          v₀ j * (∑ f : Fin nf, elem.facetIntegral f fun x ↦
            elem.basis i x * ∑ s : Fin ns, mix.molarMass s * numFlux f x (specIdx s)) = 0 := by
  have heq : (∀ x ∈ elem.cell, ∀ j : Fin d, consDGTimeDerivVel mix (y x)
        (pressDGUncorrectedTimeDerivAt elem mix numFlux cSq cSqAvg y yPlus yMinus x) j = 0) ↔
      (∀ x ∈ elem.cell, ∀ j : Fin d, consDGTimeDerivVel mix (y x)
        (consDGTimeDerivAt elem (fun z ↦ consConvectiveFluxOfP mix P₀ (y z)) numFlux x) j = 0) :=
    forall₂_congr fun x _ ↦ forall_congr' fun j ↦ by
      rw [pressDGUncorrectedTimeDerivVel_eq_cons elem mix P₀ numFlux cSq cSqAvg yPlus yMinus hP x j]
  exact heq.trans (lemma1_velocityEquilibrium_conservativeDG elem mix P₀ v₀ hy hρ hv hnum)

private lemma continuousOn_pressConvectiveFlux {E : Type*} [TopologicalSpace E]
    (mix : ThermallyPerfectMixture ns) {S : Set E} {y : E → Fin (d + 1 + ns) → ℝ}
    (hy : ContinuousOn y S) (hρ : ∀ x ∈ S, 0 < densityOfState mix (y x)) (r : Fin d) :
    ContinuousOn (fun x ↦ pressConvectiveFlux mix (y x) r) S := by
  have hyc := fun c ↦ (continuous_apply c).comp_continuousOn hy
  have hv : ∀ j, ContinuousOn (fun x ↦ velocityOfState mix (y x) j) S := fun j ↦
    ((hyc (momIdx j)).div (continuousOn_densityOfState mix hy) fun x hx ↦
      (hρ x hx).ne').congr fun _ _ ↦ by simp [velocityOfState_apply]
  refine continuousOn_state_of_components (fun j ↦ ?_)
    (((hyc thermoIdx).mul (hv r)).congr fun _ _ ↦ by simp [pressConvectiveFlux_thermoIdx])
    (fun s ↦ ((hv r).mul (hyc (specIdx s))).congr fun _ _ ↦ by simp [pressConvectiveFlux_specIdx])
  by_cases hrj : r = j
  · exact (((hyc (momIdx r)).mul (hv j)).add (hyc thermoIdx)).congr fun _ _ ↦ by
      simp [pressConvectiveFlux_momIdx, hrj]
  · exact ((hyc (momIdx r)).mul (hv j)).congr fun _ _ ↦ by simp [pressConvectiveFlux_momIdx, hrj]

private lemma continuousOn_laxFriedrichsFlux_press (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns)
    {waveSpeed : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ}
    {yPlus yMinus : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hw : ∀ f, ContinuousOn (waveSpeed f) (elem.facet f))
    (hyP : ∀ f, ContinuousOn (yPlus f) (elem.facet f))
    (hyM : ∀ f, ContinuousOn (yMinus f) (elem.facet f))
    (hρP : ∀ f, ∀ x ∈ elem.facet f, 0 < densityOfState mix (yPlus f x))
    (hρM : ∀ f, ∀ x ∈ elem.facet f, 0 < densityOfState mix (yMinus f x)) (f : Fin nf)
    (a : Fin (d + 1 + ns)) :
    ContinuousOn (fun x ↦ laxFriedrichsFlux (pressConvectiveFlux mix) (waveSpeed f x)
      (yPlus f x) (yMinus f x) (elem.normals f) a) (elem.facet f) := by
  let fcP := continuousOn_pressConvectiveFlux mix (hyP f) (hρP f)
  let fcM := continuousOn_pressConvectiveFlux mix (hyM f) (hρM f)
  refine (((continuousOn_const (c := (1 / 2 : ℝ))).mul (continuousOn_finsetSum Finset.univ
    fun r _ ↦ (continuousOn_const (c := elem.normals f r)).mul (((continuous_apply a
      ).comp_continuousOn (fcP r)).add ((continuous_apply a).comp_continuousOn (fcM r))))).add
    (((continuousOn_const (c := (1 / 2 : ℝ))).mul (hw f)).mul (((continuous_apply a
      ).comp_continuousOn (hyP f)).sub ((continuous_apply a).comp_continuousOn (hyM f))))).congr
    fun _ _ ↦ by simp [laxFriedrichsFlux_apply]

/-- Momentum component of the Lax--Friedrichs flux for `pressConvectiveFlux` matches that of
`consConvectiveFluxOfP` when both trace states have pressure `P₀`. -/
theorem laxFriedrichsFlux_press_momIdx_eq_cons (mix : ThermallyPerfectMixture ns) (P₀ : ℝ)
    (waveSpeed : ℝ) {yPlus yMinus : Fin (d + 1 + ns) → ℝ}
    (hPPlus : yPlus thermoIdx = P₀) (hPMinus : yMinus thermoIdx = P₀)
    (n : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    laxFriedrichsFlux (pressConvectiveFlux mix) waveSpeed yPlus yMinus n (momIdx j) =
      laxFriedrichsFlux (consConvectiveFluxOfP mix P₀) waveSpeed yPlus yMinus n (momIdx j) := by
  simp only [laxFriedrichsFlux_apply, pressConvectiveFlux_momIdx, consConvectiveFluxOfP_momIdx,
    hPPlus, hPMinus]

/-- Species component of the Lax--Friedrichs flux for `pressConvectiveFlux` matches that of
`consConvectiveFluxOfP` for any `P₀`. -/
theorem laxFriedrichsFlux_press_specIdx_eq_cons (mix : ThermallyPerfectMixture ns) (P₀ : ℝ)
    (waveSpeed : ℝ) (yPlus yMinus : Fin (d + 1 + ns) → ℝ) (n : EuclideanSpace ℝ (Fin d))
    (s : Fin ns) :
    laxFriedrichsFlux (pressConvectiveFlux mix) waveSpeed yPlus yMinus n (specIdx s) =
      laxFriedrichsFlux (consConvectiveFluxOfP mix P₀) waveSpeed yPlus yMinus n (specIdx s) := by
  simp only [laxFriedrichsFlux_apply, pressConvectiveFlux_specIdx, consConvectiveFluxOfP_specIdx]

/-- The uncorrected pressure-based DG scheme with the local Lax--Friedrichs flux preserves
velocity equilibrium (`∂_t v = 0`) under constant pressure `P₀` and constant velocity `v₀`. -/
theorem pressDGUncorrected_laxFriedrichs_preserves_velocityEquilibrium
    (elem : PolyhedralDGElement d nf nb nq) (mix : ThermallyPerfectMixture ns) (P₀ : ℝ)
    (v₀ : Fin d → ℝ) (cSq : EuclideanSpace ℝ (Fin d) → ℝ)
    (cSqAvg : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ)
    {y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hy : ContinuousOn y (closure elem.cell))
    (hP : ∀ x ∈ closure elem.cell, y x thermoIdx = P₀)
    (hρ : ∀ x ∈ closure elem.cell, 0 < densityOfState mix (y x))
    (hv : ∀ x ∈ closure elem.cell, velocityOfState mix (y x) = v₀)
    {waveSpeed : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ}
    {yPlus yMinus : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hw : ∀ f : Fin nf, ContinuousOn (waveSpeed f) (elem.facet f))
    (hyPlus : ∀ f : Fin nf, ContinuousOn (yPlus f) (elem.facet f))
    (hyMinus : ∀ f : Fin nf, ContinuousOn (yMinus f) (elem.facet f))
    (hPPlus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, yPlus f x thermoIdx = P₀)
    (hρPlus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, 0 < densityOfState mix (yPlus f x))
    (hvPlus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, velocityOfState mix (yPlus f x) = v₀)
    (hPMinus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, yMinus f x thermoIdx = P₀)
    (hρMinus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, 0 < densityOfState mix (yMinus f x))
    (hvMinus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, velocityOfState mix (yMinus f x) = v₀) :
    let numFlux := fun f x ↦ laxFriedrichsFlux (pressConvectiveFlux mix) (waveSpeed f x)
      (yPlus f x) (yMinus f x) (elem.normals f)
    ∀ x ∈ elem.cell, ∀ j : Fin d, consDGTimeDerivVel mix (y x)
      (pressDGUncorrectedTimeDerivAt elem mix numFlux cSq cSqAvg y yPlus yMinus x) j = 0 := by
  dsimp only
  let numFluxP := fun f x ↦ laxFriedrichsFlux (pressConvectiveFlux mix) (waveSpeed f x)
    (yPlus f x) (yMinus f x) (elem.normals f)
  let numFluxC := fun f x ↦ laxFriedrichsFlux (consConvectiveFluxOfP mix P₀) (waveSpeed f x)
    (yPlus f x) (yMinus f x) (elem.normals f)
  refine (pressDGUncorrected_preserves_velocityEquilibrium_iff elem mix P₀ v₀ cSq cSqAvg
    yPlus yMinus hy hP hρ hv
    (continuousOn_laxFriedrichsFlux_press elem mix hw hyPlus hyMinus hρPlus hρMinus)).mpr
    fun i j ↦ ?_
  have hcond := laxFriedrichsFlux_velocityEquilibriumCondition elem mix P₀ v₀ hw hyPlus hyMinus
    hρPlus hvPlus hρMinus hvMinus i j
  have hmom : (∑ f : Fin nf, elem.facetIntegral f fun x ↦ elem.basis i x * numFluxP f x (momIdx j))
      = ∑ f : Fin nf, elem.facetIntegral f fun x ↦ elem.basis i x * numFluxC f x (momIdx j) :=
    Finset.sum_congr rfl fun f _ ↦ by
      simp_rw [PolyhedralDGElement.facetIntegral_def]
      refine setIntegral_congr_fun (elem.measurableSet_facet f) fun x hx ↦ ?_
      dsimp only [numFluxP, numFluxC]
      rw [laxFriedrichsFlux_press_momIdx_eq_cons mix P₀ (waveSpeed f x) (hPPlus f x hx)
        (hPMinus f x hx) (elem.normals f) j]
  have hspec : (∑ f : Fin nf, elem.facetIntegral f fun x ↦
      elem.basis i x * ∑ s : Fin ns, mix.molarMass s * numFluxP f x (specIdx s)) =
      ∑ f : Fin nf, elem.facetIntegral f fun x ↦
        elem.basis i x * ∑ s : Fin ns, mix.molarMass s * numFluxC f x (specIdx s) :=
    Finset.sum_congr rfl fun f _ ↦ by
      simp_rw [PolyhedralDGElement.facetIntegral_def]
      refine setIntegral_congr_fun (elem.measurableSet_facet f) fun x _ ↦ congrArg _
        (Finset.sum_congr rfl fun s _ ↦ ?_)
      dsimp only [numFluxP, numFluxC]; rw [laxFriedrichsFlux_press_specIdx_eq_cons mix P₀]
  rw [hmom, hspec]; exact hcond

end VelocityEquilibriumInheritance

/-! ### Lemma 3: Uncorrected pressure-based DG pressure-equilibrium preservation and SSPRK -/

section Lemma3PEPAndSSPRK

variable {d nf nb nq ns : ℕ}

/-- At constant pressure `P₀` and constant velocity `v₀`, the pressure component of the
Lax--Friedrichs numerical flux reduces to `P₀ ∑_r v₀_r n_r`. -/
theorem laxFriedrichsFlux_pressConvectiveFlux_thermoIdx_const (mix : ThermallyPerfectMixture ns)
    (P₀ : ℝ) (v₀ : Fin d → ℝ) (waveSpeed : ℝ) {yPlus yMinus : Fin (d + 1 + ns) → ℝ}
    (hPPlus : yPlus thermoIdx = P₀) (hPMinus : yMinus thermoIdx = P₀)
    (hvPlus : velocityOfState mix yPlus = v₀) (hvMinus : velocityOfState mix yMinus = v₀)
    (n : EuclideanSpace ℝ (Fin d)) :
    laxFriedrichsFlux (pressConvectiveFlux mix) waveSpeed yPlus yMinus n thermoIdx =
      P₀ * ∑ r : Fin d, v₀ r * n r := by
  simp only [laxFriedrichsFlux_apply, pressConvectiveFlux_thermoIdx, hPPlus, hPMinus,
    congrFun hvPlus, congrFun hvMinus, sub_self, mul_zero, add_zero]
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The volume nonconservative term vanishes under constant velocity `v = v₀` on `elem.cell`. -/
theorem pressDGNonconsVolTerm_eq_zero_of_const_vel (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (v₀ : Fin d → ℝ) (cSq : EuclideanSpace ℝ (Fin d) → ℝ)
    {y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hy : ∀ x ∈ elem.cell, DifferentiableAt ℝ y x)
    (hρ : ∀ x ∈ elem.cell, densityOfState mix (y x) ≠ 0)
    (hv : ∀ x ∈ elem.cell, velocityOfState mix (y x) = v₀) (i : Fin nb) :
    pressDGNonconsVolTerm elem mix cSq y i thermoIdx = 0 := by
  rw [pressDGNonconsVolTerm_thermoIdx]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  rw [nonconsTensorP_fderiv_contract_eq mix (cSq x) (hy x hx) (hρ x hx)]
  have hdv : ∀ r : Fin d,
      fderiv ℝ (fun z ↦ velocityOfState mix (y z) r) x (EuclideanSpace.single r 1) = 0 := fun r ↦ by
    have hev : (fun z ↦ velocityOfState mix (y z) r) =ᶠ[nhds x] fun _ ↦ v₀ r :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨elem.cell, elem.isOpen_cell.mem_nhds hx, fun z hz ↦ congrFun (hv z hz) r⟩
    rw [hev.fderiv_eq, (hasFDerivAt_const (v₀ r) x).fderiv]; rfl
  simp_rw [hdv]; simp

/-- The facet nonconservative jump term vanishes under constant facet velocities `v⁺ = v⁻ = v₀`. -/
theorem pressDGNonconsJumpTerm_eq_zero_of_const_vel (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (v₀ : Fin d → ℝ)
    (cSqAvg : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ)
    {yPlus yMinus : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hρPlus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, densityOfState mix (yPlus f x) ≠ 0)
    (hvPlus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, velocityOfState mix (yPlus f x) = v₀)
    (hρMinus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, densityOfState mix (yMinus f x) ≠ 0)
    (hvMinus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, velocityOfState mix (yMinus f x) = v₀)
    (hρAvg : ∀ f : Fin nf, ∀ x ∈ elem.facet f,
      densityOfState mix ((1 / 2 : ℝ) • (yPlus f x + yMinus f x)) ≠ 0) (i : Fin nb) :
    pressDGNonconsJumpTerm elem mix cSqAvg yPlus yMinus i thermoIdx = 0 := by
  rw [pressDGNonconsJumpTerm_thermoIdx]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  rw [PolyhedralDGElement.facetIntegral_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  rw [nonconsJumpP_eq_zero_of_const_vel mix (cSqAvg f x)
    ((velocityOfState_const_eq (hρPlus f x hx)).mp (hvPlus f x hx))
    ((velocityOfState_const_eq (hρMinus f x hx)).mp (hvMinus f x hx)) (hρAvg f x hx)
    (elem.normals f), mul_zero]

/-- Under constant pressure `P = P₀` and constant velocity `v = v₀`, the pressure component of the
uncorrected pressure-based DG residual with Lax--Friedrichs numerical flux vanishes identically
for every basis function `i : Fin nb`. -/
theorem pressDGUncorrectedResidual_thermoIdx_eq_zero_of_const_press_vel
    (elem : PolyhedralDGElement d nf nb nq) (mix : ThermallyPerfectMixture ns) (P₀ : ℝ)
    (v₀ : Fin d → ℝ) (cSq : EuclideanSpace ℝ (Fin d) → ℝ)
    (cSqAvg : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ)
    {y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hy : ∀ x ∈ elem.cell, DifferentiableAt ℝ y x)
    (hP : ∀ x ∈ elem.cell, y x thermoIdx = P₀)
    (hρ : ∀ x ∈ elem.cell, densityOfState mix (y x) ≠ 0)
    (hv : ∀ x ∈ elem.cell, velocityOfState mix (y x) = v₀)
    {waveSpeed : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ}
    {yPlus yMinus : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hPPlus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, yPlus f x thermoIdx = P₀)
    (hρPlus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, 0 < densityOfState mix (yPlus f x))
    (hvPlus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, velocityOfState mix (yPlus f x) = v₀)
    (hPMinus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, yMinus f x thermoIdx = P₀)
    (hρMinus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, 0 < densityOfState mix (yMinus f x))
    (hvMinus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, velocityOfState mix (yMinus f x) = v₀)
    (i : Fin nb) :
    let numFlux := fun f x ↦ laxFriedrichsFlux (pressConvectiveFlux mix) (waveSpeed f x)
      (yPlus f x) (yMinus f x) (elem.normals f)
    pressDGUncorrectedResidual elem mix numFlux cSq cSqAvg y yPlus yMinus i thermoIdx = 0 := by
  dsimp only
  let numFlux := fun f x ↦ laxFriedrichsFlux (pressConvectiveFlux mix) (waveSpeed f x)
    (yPlus f x) (yMinus f x) (elem.normals f)
  have hρAvg : ∀ f : Fin nf, ∀ x ∈ elem.facet f,
      densityOfState mix ((1 / 2 : ℝ) • (yPlus f x + yMinus f x)) ≠ 0 := fun f x hx ↦ by
    rw [densityOfState_smul, densityOfState_add]; linarith [hρPlus f x hx, hρMinus f x hx]
  have hjump := pressDGNonconsJumpTerm_eq_zero_of_const_vel elem mix v₀ cSqAvg
    (fun f x hx ↦ (hρPlus f x hx).ne') hvPlus (fun f x hx ↦ (hρMinus f x hx).ne') hvMinus hρAvg i
  have hvol_nc := pressDGNonconsVolTerm_eq_zero_of_const_vel elem mix v₀ cSq hy hρ hv i
  have hsurf : consDGSurfaceTerm elem numFlux i thermoIdx = ∑ r : Fin d, (P₀ * v₀ r) *
      ∑ f : Fin nf, elem.normals f r * elem.facetIntegral f (elem.basis i) := by
    rw [consDGSurfaceTerm_apply]
    have hfac : ∀ f : Fin nf,
        elem.facetIntegral f (fun x ↦ elem.basis i x * numFlux f x thermoIdx) =
          ∑ r : Fin d, (P₀ * v₀ r) * (elem.normals f r * elem.facetIntegral f (elem.basis i)) := by
      intro f; rw [PolyhedralDGElement.facetIntegral_def]
      have hcongr : (∫ x in elem.facet f, elem.basis i x * numFlux f x thermoIdx ∂μHE[d - 1]) =
          ∫ x in elem.facet f,
            ∑ r : Fin d, (P₀ * v₀ r * elem.normals f r) * elem.basis i x ∂μHE[d - 1] := by
        refine setIntegral_congr_fun (elem.measurableSet_facet f) fun x hx ↦ ?_
        dsimp only [numFlux]
        rw [laxFriedrichsFlux_pressConvectiveFlux_thermoIdx_const mix P₀ v₀ (waveSpeed f x)
          (hPPlus f x hx) (hPMinus f x hx) (hvPlus f x hx) (hvMinus f x hx) (elem.normals f),
          Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hcongr, integral_finsetSum _ fun r _ ↦ (elem.integrableOn_facet_of_continuousOn f
        (elem.contDiffBasis i).continuous.continuousOn).const_mul _]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_const_mul, ← PolyhedralDGElement.facetIntegral_def]; ring
    simp_rw [hfac]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
  have hvol : consDGVolumeTerm elem (fun x ↦ pressConvectiveFlux mix (y x)) i thermoIdx =
      ∑ r : Fin d, (P₀ * v₀ r) *
        ∫ x in elem.cell, fderiv ℝ (elem.basis i) x (EuclideanSpace.single r 1) := by
    rw [consDGVolumeTerm_apply]
    have hcongr : (∫ x in elem.cell, ∑ r : Fin d,
          fderiv ℝ (elem.basis i) x (EuclideanSpace.single r 1) *
            pressConvectiveFlux mix (y x) r thermoIdx) =
        ∫ x in elem.cell, ∑ r : Fin d,
          (P₀ * v₀ r) * fderiv ℝ (elem.basis i) x (EuclideanSpace.single r 1) :=
      setIntegral_congr_fun elem.measurableSet_cell fun x hx ↦ Finset.sum_congr rfl fun r _ ↦ by
        simp only [pressConvectiveFlux_thermoIdx, hP x hx, congrFun (hv x hx) r]; ring
    rw [hcongr, integral_finsetSum _ fun r _ ↦ (elem.integrableOn_cell_of_continuousOn
      (continuous_fderiv_basis elem i r).continuousOn).const_mul _]
    exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
  rw [pressDGUncorrectedResidual_apply, hjump, hvol_nc, add_zero, add_zero, hsurf, hvol]
  simp_rw [elem.elem_divergence_const (elem.contDiffBasis i), sub_self]

/-- **Lemma 3 (Uncorrected pressure-based DG pressure-equilibrium preservation)**: under constant
pressure `P = P₀` and constant velocity `v = v₀`, the uncorrected pressure-based DG scheme with
the Lax--Friedrichs numerical flux satisfies `d_t P̂ = 0` and `∂_t P(x) = 0` everywhere. -/
theorem lemma3_dg_uncorrected_PEP (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (P₀ : ℝ) (v₀ : Fin d → ℝ)
    (cSq : EuclideanSpace ℝ (Fin d) → ℝ) (cSqAvg : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ)
    {y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hy : ∀ x ∈ elem.cell, DifferentiableAt ℝ y x)
    (hP : ∀ x ∈ elem.cell, y x thermoIdx = P₀)
    (hρ : ∀ x ∈ elem.cell, densityOfState mix (y x) ≠ 0)
    (hv : ∀ x ∈ elem.cell, velocityOfState mix (y x) = v₀)
    {waveSpeed : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ}
    {yPlus yMinus : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hPPlus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, yPlus f x thermoIdx = P₀)
    (hρPlus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, 0 < densityOfState mix (yPlus f x))
    (hvPlus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, velocityOfState mix (yPlus f x) = v₀)
    (hPMinus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, yMinus f x thermoIdx = P₀)
    (hρMinus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, 0 < densityOfState mix (yMinus f x))
    (hvMinus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, velocityOfState mix (yMinus f x) = v₀) :
    let numFlux := fun f x ↦ laxFriedrichsFlux (pressConvectiveFlux mix) (waveSpeed f x)
      (yPlus f x) (yMinus f x) (elem.normals f)
    (∀ i : Fin nb,
      pressDGUncorrectedTimeDerivHat elem mix numFlux cSq cSqAvg y yPlus yMinus i thermoIdx = 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      pressDGUncorrectedTimeDerivAt elem mix numFlux cSq cSqAvg y yPlus yMinus x thermoIdx =
        0) := by
  dsimp only
  have hhat : ∀ i : Fin nb,
      pressDGUncorrectedTimeDerivHat elem mix
        (fun f x ↦ laxFriedrichsFlux (pressConvectiveFlux mix) (waveSpeed f x) (yPlus f x)
          (yMinus f x) (elem.normals f))
        cSq cSqAvg y yPlus yMinus i thermoIdx = 0 := fun i ↦
    pressDGTimeDerivHatOfResidual_eq_zero_of_residual_zero elem
      (pressDGUncorrectedResidual_thermoIdx_eq_zero_of_const_press_vel elem mix P₀ v₀ cSq cSqAvg
        hy hP hρ hv hPPlus hρPlus hvPlus hPMinus hρMinus hvMinus) i
  refine ⟨hhat, fun x ↦ ?_⟩
  simp only [pressDGUncorrectedTimeDerivAt_apply, hhat, mul_zero, Finset.sum_const_zero]

private lemma evalField_add_smul {m : ℕ} (elem : PolyhedralDGElement d nf nb nq)
    (uHat dHat : Fin nb → Fin m → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    elem.evalField (uHat + τ • dHat) x = elem.evalField uHat x + τ • elem.evalField dHat x :=
  funext fun a ↦ by
    simp only [PolyhedralDGElement.evalField_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_add, mul_left_comm, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma evalField_smul {m : ℕ} (elem : PolyhedralDGElement d nf nb nq)
    (c : ℝ) (uHat : Fin nb → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    elem.evalField (c • uHat) x = c • elem.evalField uHat x :=
  funext fun a ↦ by
    simp only [PolyhedralDGElement.evalField_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm,
      ← Finset.mul_sum]

private lemma evalField_constMom_closure_of_cell (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (v₀ : Fin d → ℝ) (dHat : Fin nb → Fin (d + 1 + ns) → ℝ)
    (hcell : ∀ x ∈ elem.cell, ∀ j : Fin d,
      elem.evalField dHat x (momIdx j) = densityOfState mix (elem.evalField dHat x) * v₀ j) :
    ∀ x ∈ closure elem.cell, ∀ j : Fin d,
      elem.evalField dHat x (momIdx j) = densityOfState mix (elem.evalField dHat x) * v₀ j := by
  intro x hx j; have hc := continuous_evalField elem dHat
  have hmem : closure elem.cell ⊆ (fun z ↦ elem.evalField dHat z (momIdx j) -
      densityOfState mix (elem.evalField dHat z) * v₀ j) ⁻¹' {0} :=
    closure_minimal (fun z hz ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff]; linarith [hcell z hz j])
      (isClosed_singleton.preimage (((continuous_apply (momIdx j)).comp hc).sub
        ((continuousOn_univ.mp (continuousOn_densityOfState mix hc.continuousOn)).mul
          continuous_const)))
  exact sub_eq_zero.mp (Set.mem_preimage.mp (hmem hx))

private lemma pressDGUncorrected_stage_invariants (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (P₀ : ℝ) (v₀ : Fin d → ℝ)
    (cSq : EuclideanSpace ℝ (Fin d) → ℝ) (cSqAvg : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ)
    (waveSpeed : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ)
    (yMinus : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ)
    (uHat : Fin nb → Fin (d + 1 + ns) → ℝ)
    (hP : ∀ x ∈ closure elem.cell, elem.evalField uHat x thermoIdx = P₀)
    (hρ : ∀ x ∈ closure elem.cell, 0 < densityOfState mix (elem.evalField uHat x))
    (hv : ∀ x ∈ closure elem.cell, velocityOfState mix (elem.evalField uHat x) = v₀)
    (hw : ∀ f : Fin nf, ContinuousOn (waveSpeed f) (elem.facet f))
    (hyM : ∀ f : Fin nf, ContinuousOn (yMinus f) (elem.facet f))
    (hPM : ∀ f : Fin nf, ∀ x ∈ elem.facet f, yMinus f x thermoIdx = P₀)
    (hρM : ∀ f : Fin nf, ∀ x ∈ elem.facet f, 0 < densityOfState mix (yMinus f x))
    (hvM : ∀ f : Fin nf, ∀ x ∈ elem.facet f, velocityOfState mix (yMinus f x) = v₀) :
    let dHat := pressDGUncorrectedTimeDerivHat elem mix
      (fun f x ↦ laxFriedrichsFlux (pressConvectiveFlux mix) (waveSpeed f x)
        (elem.evalField uHat x) (yMinus f x) (elem.normals f))
      cSq cSqAvg (elem.evalField uHat) (fun _ ↦ elem.evalField uHat) yMinus
    (∀ x : EuclideanSpace ℝ (Fin d), elem.evalField dHat x thermoIdx = 0) ∧
    (∀ x ∈ closure elem.cell, ∀ j : Fin d,
      elem.evalField dHat x (momIdx j) = densityOfState mix (elem.evalField dHat x) * v₀ j) := by
  dsimp only
  have hpep := (lemma3_dg_uncorrected_PEP elem mix P₀ v₀ cSq cSqAvg (waveSpeed := waveSpeed)
    (fun x _ ↦ elem.differentiableAt_evalField uHat x)
    (fun x hx ↦ hP x (subset_closure hx)) (fun x hx ↦ (hρ x (subset_closure hx)).ne')
    (fun x hx ↦ hv x (subset_closure hx))
    (fun f x hx ↦ hP x (elem.facet_subset_closure f hx))
    (fun f x hx ↦ hρ x (elem.facet_subset_closure f hx))
    (fun f x hx ↦ hv x (elem.facet_subset_closure f hx)) hPM hρM hvM).2
  have hvep := pressDGUncorrected_laxFriedrichs_preserves_velocityEquilibrium elem mix P₀ v₀
    cSq cSqAvg (continuous_evalField elem uHat).continuousOn hP hρ hv hw
    (fun f ↦ (continuous_evalField elem uHat).continuousOn.mono (elem.facet_subset_closure f))
    hyM (fun f x hx ↦ hP x (elem.facet_subset_closure f hx))
    (fun f x hx ↦ hρ x (elem.facet_subset_closure f hx))
    (fun f x hx ↦ hv x (elem.facet_subset_closure f hx)) hPM hρM hvM
  refine ⟨hpep, evalField_constMom_closure_of_cell elem mix v₀ _ fun x hx j ↦ ?_⟩
  have h1 := hvep x hx j
  rw [consDGTimeDerivVel_apply, hv x (subset_closure hx), mul_eq_zero] at h1
  have h0 := h1.resolve_left (one_div_ne_zero (hρ x (subset_closure hx)).ne')
  rw [pressDGUncorrectedTimeDerivAt_def] at h0; rw [densityOfState_apply]; linarith [h0]

/-- One Forward Euler step of the uncorrected pressure-based DG scheme with Lax--Friedrichs flux
preserves both constant pressure `P = P₀` and constant velocity `v = v₀`. -/
theorem forwardEuler_pressDGUncorrected_preserves_PEP_VEP (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (P₀ : ℝ) (v₀ : Fin d → ℝ)
    (L : (Fin nb → Fin (d + 1 + ns) → ℝ) → (Fin nb → Fin (d + 1 + ns) → ℝ))
    (yHat : Fin nb → Fin (d + 1 + ns) → ℝ) (τ : ℝ)
    (cSq : EuclideanSpace ℝ (Fin d) → ℝ) (cSqAvg : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ)
    (waveSpeed : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ)
    (yMinus : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ)
    (hP : ∀ x ∈ closure elem.cell, elem.evalField yHat x thermoIdx = P₀)
    (hρ : ∀ x ∈ closure elem.cell, 0 < densityOfState mix (elem.evalField yHat x))
    (hv : ∀ x ∈ closure elem.cell, velocityOfState mix (elem.evalField yHat x) = v₀)
    (hw : ∀ f : Fin nf, ContinuousOn (waveSpeed f) (elem.facet f))
    (hyM : ∀ f : Fin nf, ContinuousOn (yMinus f) (elem.facet f))
    (hPM : ∀ f : Fin nf, ∀ x ∈ elem.facet f, yMinus f x thermoIdx = P₀)
    (hρM : ∀ f : Fin nf, ∀ x ∈ elem.facet f, 0 < densityOfState mix (yMinus f x))
    (hvM : ∀ f : Fin nf, ∀ x ∈ elem.facet f, velocityOfState mix (yMinus f x) = v₀)
    (hL : L yHat = pressDGUncorrectedTimeDerivHat elem mix
      (fun f x ↦ laxFriedrichsFlux (pressConvectiveFlux mix) (waveSpeed f x)
        (elem.evalField yHat x) (yMinus f x) (elem.normals f))
      cSq cSqAvg (elem.evalField yHat) (fun _ ↦ elem.evalField yHat) yMinus)
    (hρ_next : ∀ x ∈ elem.cell,
      0 < densityOfState mix (elem.evalField (forwardEulerStep L τ yHat) x)) :
    ∀ x ∈ elem.cell,
      elem.evalField (forwardEulerStep L τ yHat) x thermoIdx = P₀ ∧
        velocityOfState mix (elem.evalField (forwardEulerStep L τ yHat) x) = v₀ := by
  have ⟨hdP, hdM⟩ := pressDGUncorrected_stage_invariants elem mix P₀ v₀ cSq cSqAvg waveSpeed yMinus
    yHat hP hρ hv hw hyM hPM hρM hvM
  intro x hx; have hxcl := subset_closure hx
  rw [forwardEulerStep_apply, evalField_add_smul]
  refine ⟨?_, (velocityOfState_const_eq (by
      simpa only [forwardEulerStep_apply, evalField_add_smul] using (hρ_next x hx).ne')).mpr
      fun j ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hL, hP x hxcl, hdP x, mul_zero, add_zero]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, densityOfState_add, densityOfState_smul,
      hL, (velocityOfState_const_eq (hρ x hxcl).ne').mp (hv x hxcl) j, hdM x hxcl j]; ring

/-- The 3-stage, 3rd-order Shu--Osher SSPRK scheme combined with the uncorrected pressure-based DG
discretization and Lax--Friedrichs flux preserves both constant pressure `P = P₀` and constant
velocity `v = v₀` across all stages `i ≤ 3`. -/
theorem shuOsherRK3_pressDGUncorrected_preserves_PEP_VEP (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (P₀ : ℝ) (v₀ : Fin d → ℝ)
    (cSq : (Fin nb → Fin (d + 1 + ns) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (cSqAvg : (Fin nb → Fin (d + 1 + ns) → ℝ) → Fin nf → EuclideanSpace ℝ (Fin d) → ℝ)
    (waveSpeed : (Fin nb → Fin (d + 1 + ns) → ℝ) → Fin nf → EuclideanSpace ℝ (Fin d) → ℝ)
    (yMinus : (Fin nb → Fin (d + 1 + ns) → ℝ) → Fin nf → EuclideanSpace ℝ (Fin d) →
      Fin (d + 1 + ns) → ℝ)
    (Δt : ℝ) (u₀ : Fin nb → Fin (d + 1 + ns) → ℝ)
    (L : (Fin nb → Fin (d + 1 + ns) → ℝ) → (Fin nb → Fin (d + 1 + ns) → ℝ))
    (hL_def : ∀ uHat : Fin nb → Fin (d + 1 + ns) → ℝ,
      L uHat = pressDGUncorrectedTimeDerivHat elem mix
        (fun f x ↦ laxFriedrichsFlux (pressConvectiveFlux mix) (waveSpeed uHat f x)
          (elem.evalField uHat x) (yMinus uHat f x) (elem.normals f))
        (cSq uHat) (cSqAvg uHat) (elem.evalField uHat) (fun _ ↦ elem.evalField uHat)
        (yMinus uHat))
    (hu₀_P : ∀ x ∈ closure elem.cell, elem.evalField u₀ x thermoIdx = P₀)
    (hu₀_v : ∀ x ∈ closure elem.cell, velocityOfState mix (elem.evalField u₀ x) = v₀)
    (hρ_pos : ∀ i ≤ 3, ∀ x ∈ closure elem.cell, 0 < densityOfState mix
      (elem.evalField (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ i) x))
    (hstage_ext : ∀ k < 3, ∀ f : Fin nf,
      ContinuousOn (waveSpeed (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ k) f)
        (elem.facet f) ∧
      ContinuousOn (yMinus (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ k) f)
        (elem.facet f) ∧
      (∀ x ∈ elem.facet f,
        yMinus (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ k) f x thermoIdx = P₀) ∧
      (∀ x ∈ elem.facet f, 0 < densityOfState mix
        (yMinus (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ k) f x)) ∧
      (∀ x ∈ elem.facet f, velocityOfState mix
        (yMinus (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ k) f x) = v₀)) :
    ∀ i ≤ 3, ∀ x ∈ elem.cell,
      elem.evalField (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ i) x thermoIdx = P₀ ∧
        velocityOfState mix
          (elem.evalField (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ i) x) = v₀ := by
  let u := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀
  have hstep : ∀ k < 3,
      (∀ x ∈ closure elem.cell, elem.evalField (u k) x thermoIdx = P₀) →
      (∀ x ∈ closure elem.cell, velocityOfState mix (elem.evalField (u k) x) = v₀) →
      (∀ x : EuclideanSpace ℝ (Fin d), elem.evalField (L (u k)) x thermoIdx = 0) ∧
      (∀ x ∈ closure elem.cell, ∀ j : Fin d,
        elem.evalField (L (u k)) x (momIdx j) =
          densityOfState mix (elem.evalField (L (u k)) x) * v₀ j) := fun k hk hkP hkv ↦ by
    rw [hL_def (u k)]
    exact pressDGUncorrected_stage_invariants elem mix P₀ v₀ (cSq (u k)) (cSqAvg (u k))
      (waveSpeed (u k)) (yMinus (u k)) (u k) hkP (hρ_pos k hk.le) hkv
      (fun f ↦ (hstage_ext k hk f).1) (fun f ↦ (hstage_ext k hk f).2.1)
      (fun f ↦ (hstage_ext k hk f).2.2.1) (fun f ↦ (hstage_ext k hk f).2.2.2.1)
      (fun f ↦ (hstage_ext k hk f).2.2.2.2)
  have hcomb : ∀ (k : ℕ) (w : Fin nb → Fin (d + 1 + ns) → ℝ), k ≤ 3 → u k = u₀ + Δt • w →
      (∀ x : EuclideanSpace ℝ (Fin d), elem.evalField w x thermoIdx = 0) →
      (∀ x ∈ closure elem.cell, ∀ j : Fin d,
        elem.evalField w x (momIdx j) = densityOfState mix (elem.evalField w x) * v₀ j) →
      (∀ x ∈ closure elem.cell, elem.evalField (u k) x thermoIdx = P₀) ∧
      (∀ x ∈ closure elem.cell, velocityOfState mix (elem.evalField (u k) x) = v₀) :=
    fun k w hk hEq hwP hwM ↦ ⟨fun x hx ↦ by
      rw [hEq, evalField_add_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu₀_P x hx, hwP x,
        mul_zero, add_zero],
      fun x hx ↦ (velocityOfState_const_eq (hρ_pos k hk x hx).ne').mpr fun j ↦ by
        have hρ0 : densityOfState mix (elem.evalField u₀ x) ≠ 0 := by
          simpa only [shuOsherStages_zero] using (hρ_pos 0 (by omega) x hx).ne'
        dsimp only [u] at hEq
        rw [hEq, evalField_add_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, densityOfState_add,
          densityOfState_smul, (velocityOfState_const_eq hρ0).mp (hu₀_v x hx) j, hwM x hx j]; ring⟩
  have hst := ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution L Δt u₀)
  have hu0P : ∀ x ∈ closure elem.cell, elem.evalField (u 0) x thermoIdx = P₀ := by
    simpa only [u, shuOsherStages_zero] using hu₀_P
  have hu0v : ∀ x ∈ closure elem.cell, velocityOfState mix (elem.evalField (u 0) x) = v₀ := by
    simpa only [u, shuOsherStages_zero] using hu₀_v
  have ⟨hd0P, hd0M⟩ := hstep 0 (by omega) hu0P hu0v
  have hu1_eq : u 1 = u₀ + Δt • L (u 0) := by
    have h1 := (hst 1).symm
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      shuOsherRK3Tableau_matrix_one_zero, shuOsherRK3Tableau_matrix_of_le (le_refl (1 : Fin 3)),
      shuOsherRK3Tableau_matrix_of_le (show (1 : Fin 3) ≤ 2 by decide), one_smul, zero_smul,
      add_zero] at h1; exact h1
  have ⟨hu1P, hu1v⟩ := hcomb 1 (L (u 0)) (by omega) hu1_eq hd0P hd0M
  have ⟨hd1P, hd1M⟩ := hstep 1 (by omega) hu1P hu1v
  have hu2_eq : u 2 = u₀ + Δt • ((1 / 4 : ℝ) • L (u 0) + (1 / 4 : ℝ) • L (u 1)) := by
    have h2 := (hst 2).symm
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
      shuOsherRK3Tableau_matrix_of_le (le_refl (2 : Fin 3)), zero_smul, add_zero] at h2; exact h2
  have ⟨hu2P, hu2v⟩ := hcomb 2 ((1 / 4 : ℝ) • L (u 0) + (1 / 4 : ℝ) • L (u 1)) (by omega) hu2_eq
    (fun x ↦ by
      rw [show (1 / 4 : ℝ) • L (u 0) + (1 / 4 : ℝ) • L (u 1) =
          (1 / 4 : ℝ) • L (u 0) + (1 : ℝ) • ((1 / 4 : ℝ) • L (u 1)) by simp,
        evalField_add_smul, evalField_smul, evalField_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd0P x, hd1P x, mul_zero,
        add_zero])
    (fun x hx j ↦ by
      rw [show (1 / 4 : ℝ) • L (u 0) + (1 / 4 : ℝ) • L (u 1) =
          (1 / 4 : ℝ) • L (u 0) + (1 : ℝ) • ((1 / 4 : ℝ) • L (u 1)) by simp,
        evalField_add_smul, evalField_smul, evalField_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, densityOfState_add,
        densityOfState_smul, hd0M x hx j, hd1M x hx j]; ring)
  have ⟨hd2P, hd2M⟩ := hstep 2 (by omega) hu2P hu2v
  have hu3_eq : u 3 = u₀ + Δt •
      ((1 / 6 : ℝ) • L (u 0) + (1 / 6 : ℝ) • L (u 1) + (2 / 3 : ℝ) • L (u 2)) := by
    have h3 := shuOsherStages_three_eq_stageOut L Δt u₀
    simp only [ButcherTableau.stageOut_apply, Fin.sum_univ_three, Fin.isValue, Fin.val_zero,
      Fin.val_one, Fin.val_two, shuOsherRK3Tableau_weights_zero, shuOsherRK3Tableau_weights_one,
      shuOsherRK3Tableau_weights_two] at h3; exact h3
  have ⟨hu3P, hu3v⟩ := hcomb 3
    ((1 / 6 : ℝ) • L (u 0) + (1 / 6 : ℝ) • L (u 1) + (2 / 3 : ℝ) • L (u 2)) le_rfl hu3_eq
    (fun x ↦ by
      rw [show (1 / 6 : ℝ) • L (u 0) + (1 / 6 : ℝ) • L (u 1) + (2 / 3 : ℝ) • L (u 2) =
          ((1 / 6 : ℝ) • L (u 0) + (1 : ℝ) • ((1 / 6 : ℝ) • L (u 1))) +
            (1 : ℝ) • ((2 / 3 : ℝ) • L (u 2)) by simp,
        evalField_add_smul, evalField_add_smul, evalField_smul, evalField_smul, evalField_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd0P x, hd1P x, hd2P x,
        mul_zero, add_zero])
    (fun x hx j ↦ by
      rw [show (1 / 6 : ℝ) • L (u 0) + (1 / 6 : ℝ) • L (u 1) + (2 / 3 : ℝ) • L (u 2) =
          ((1 / 6 : ℝ) • L (u 0) + (1 : ℝ) • ((1 / 6 : ℝ) • L (u 1))) +
            (1 : ℝ) • ((2 / 3 : ℝ) • L (u 2)) by simp,
        evalField_add_smul, evalField_add_smul, evalField_smul, evalField_smul, evalField_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, densityOfState_add,
        densityOfState_smul, hd0M x hx j, hd1M x hx j, hd2M x hx j]; ring)
  intro i hi x hx; have hxcl := subset_closure hx
  interval_cases i
  · exact ⟨hu0P x hxcl, hu0v x hxcl⟩
  · exact ⟨hu1P x hxcl, hu1v x hxcl⟩
  · exact ⟨hu2P x hxcl, hu2v x hxcl⟩
  · exact ⟨hu3P x hxcl, hu3v x hxcl⟩

end Lemma3PEPAndSSPRK

/-! ### Shared correction algebra and quadrature total-energy chain rule -/

section CorrectionAlgebraAndQuadrature

variable {d nf nb nq ns m : ℕ}

/-- Elementwise coefficient mean `ū_a = (1 / n_b) ∑_k û_{k,a}`. -/
noncomputable def coeffMean (uHat : Fin nb → Fin m → ℝ) (a : Fin m) : ℝ :=
  (1 / (nb : ℝ)) * ∑ k : Fin nb, uHat k a

theorem coeffMean_def (uHat : Fin nb → Fin m → ℝ) :
    coeffMean uHat = fun a ↦ (1 / (nb : ℝ)) * ∑ k : Fin nb, uHat k a := by rfl

@[simp, grind =] theorem coeffMean_apply (uHat : Fin nb → Fin m → ℝ) (a : Fin m) :
    coeffMean uHat a = (1 / (nb : ℝ)) * ∑ k : Fin nb, uHat k a := by rfl

/-- Elementwise coefficient fluctuation `(Δu)_{k,a} = û_{k,a} - ū_a`. -/
noncomputable def coeffFluct (uHat : Fin nb → Fin m → ℝ) (k : Fin nb) (a : Fin m) : ℝ :=
  uHat k a - coeffMean uHat a

theorem coeffFluct_def (uHat : Fin nb → Fin m → ℝ) :
    coeffFluct uHat = fun k a ↦ uHat k a - coeffMean uHat a := by rfl

@[simp, grind =] theorem coeffFluct_apply (uHat : Fin nb → Fin m → ℝ) (k : Fin nb) (a : Fin m) :
    coeffFluct uHat k a = uHat k a - coeffMean uHat a := by rfl

/-- Zero-sum (conservation) identity `∑_k (û_{k,a} - ū_a) = 0` for `nb ≠ 0`. -/
theorem sum_coeffFluct_eq_zero (hnb : nb ≠ 0) (uHat : Fin nb → Fin m → ℝ) (a : Fin m) :
    ∑ k : Fin nb, coeffFluct uHat k a = 0 := by
  have hnb' : (nb : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnb
  simp only [coeffFluct_apply, coeffMean_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hnb']; ring

/-- A componentwise constant coefficient vector has zero fluctuation in that component. -/
theorem coeffFluct_comp_eq_zero_of_const (hnb : nb ≠ 0) (uHat : Fin nb → Fin m → ℝ) (a : Fin m)
    (c : ℝ) (hc : ∀ k : Fin nb, uHat k a = c) (k : Fin nb) : coeffFluct uHat k a = 0 := by
  have hnb' : (nb : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnb
  simp only [coeffFluct_apply, coeffMean_apply, hc, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hnb']; ring

/-- A constant coefficient vector `û_k = c` has identically zero fluctuations. -/
theorem coeffFluct_eq_zero_of_const (hnb : nb ≠ 0) (uHat : Fin nb → Fin m → ℝ) (c : Fin m → ℝ)
    (hc : ∀ k : Fin nb, uHat k = c) (k : Fin nb) : coeffFluct uHat k = 0 :=
  funext fun a ↦ coeffFluct_comp_eq_zero_of_const hnb uHat a (c a) (fun j ↦ congrFun (hc j) a) k

/-- Orthogonal projection identity
`∑_k ŵ_k · (ẑ_k - z̄) = ∑_k (ŵ_k - w̄) · (ẑ_k - z̄)` (used in both original and modified
correction denominators). -/
theorem sum_dot_coeffFluct_eq_sum_fluct_dot_fluct (hnb : nb ≠ 0)
    (wHat zHat : Fin nb → Fin m → ℝ) :
    (∑ k : Fin nb, wHat k ⬝ᵥ coeffFluct zHat k) =
      ∑ k : Fin nb, coeffFluct wHat k ⬝ᵥ coeffFluct zHat k := by
  simp only [dotProduct]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h0 : ∑ k : Fin nb, coeffMean wHat a * coeffFluct zHat k a = 0 := by
    rw [← Finset.mul_sum, sum_coeffFluct_eq_zero hnb zHat a, mul_zero]
  have hsub : (∑ k : Fin nb, coeffFluct wHat k a * coeffFluct zHat k a) =
      (∑ k : Fin nb, wHat k a * coeffFluct zHat k a) -
        ∑ k : Fin nb, coeffMean wHat a * coeffFluct zHat k a := by
    simp_rw [coeffFluct_apply, sub_mul, Finset.sum_sub_distrib]
  linarith

/-- Nonnegativity of the self-fluctuation inner product `∑_k ŵ_k · (ŵ_k - w̄) ≥ 0`. -/
theorem sum_dot_coeffFluct_self_nonneg (hnb : nb ≠ 0) (wHat : Fin nb → Fin m → ℝ) :
    0 ≤ ∑ k : Fin nb, wHat k ⬝ᵥ coeffFluct wHat k := by
  rw [sum_dot_coeffFluct_eq_sum_fluct_dot_fluct hnb wHat wHat]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- The self-fluctuation inner product `∑_k ŵ_k · (ŵ_k - w̄)` vanishes if and only if every
fluctuation `coeffFluct wHat k` vanishes. -/
theorem sum_dot_coeffFluct_self_eq_zero_iff (hnb : nb ≠ 0) (wHat : Fin nb → Fin m → ℝ) :
    (∑ k : Fin nb, wHat k ⬝ᵥ coeffFluct wHat k) = 0 ↔ ∀ k : Fin nb, coeffFluct wHat k = 0 := by
  rw [sum_dot_coeffFluct_eq_sum_fluct_dot_fluct hnb wHat wHat]
  refine ⟨fun h k ↦ ?_, fun h ↦ by simp [h]⟩
  have hk : coeffFluct wHat k ⬝ᵥ coeffFluct wHat k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _).mp h k (Finset.mem_univ k)
  ext a
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    mul_self_nonneg _).mp hk a (Finset.mem_univ a))

/-- Total-energy consistency error `E = ∮_{∂κ} F†_{ρ e_t} ds - ∑_k ŵ_k · R̃_k`. -/
def energyConsistencyError (energySurfIntegral : ℝ) (wHat Rtilde : Fin nb → Fin m → ℝ) : ℝ :=
  energySurfIntegral - ∑ k : Fin nb, wHat k ⬝ᵥ Rtilde k

theorem energyConsistencyError_def (energySurfIntegral : ℝ) (wHat Rtilde : Fin nb → Fin m → ℝ) :
    energyConsistencyError energySurfIntegral wHat Rtilde =
      energySurfIntegral - ∑ k : Fin nb, wHat k ⬝ᵥ Rtilde k := by rfl

@[simp, grind =] theorem energyConsistencyError_apply (energySurfIntegral : ℝ)
    (wHat Rtilde : Fin nb → Fin m → ℝ) :
    energyConsistencyError energySurfIntegral wHat Rtilde =
      energySurfIntegral - ∑ k : Fin nb, wHat k ⬝ᵥ Rtilde k := by rfl

/-- Quadrature-based `L²` projection `ŵ = M⁻¹ V_qᵀ W w_q` of the total-energy state gradient
`w = ∂(ρ e_t)/∂y` evaluated at the element quadrature nodes. -/
noncomputable def projectedTotalEnergyW (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (yHat : Fin nb → Fin (d + 1 + ns) → ℝ) :
    Fin nb → Fin (d + 1 + ns) → ℝ :=
  elem.l2Proj fun q ↦ totalEnergyW mix (elem.evalField yHat (elem.quadPts q))

theorem projectedTotalEnergyW_def (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (yHat : Fin nb → Fin (d + 1 + ns) → ℝ) :
    projectedTotalEnergyW elem mix yHat =
      elem.l2Proj fun q ↦ totalEnergyW mix (elem.evalField yHat (elem.quadPts q)) := by rfl

@[simp, grind =] theorem projectedTotalEnergyW_apply (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (yHat : Fin nb → Fin (d + 1 + ns) → ℝ) (k : Fin nb)
    (a : Fin (d + 1 + ns)) :
    projectedTotalEnergyW elem mix yHat k a =
      elem.l2Proj (fun q ↦ totalEnergyW mix (elem.evalField yHat (elem.quadPts q))) k a := by rfl

/-- **Quadrature total-energy chain rule**: along any differentiable coefficient trajectory
`t ↦ yHat t` with physically admissible quadrature states, the time derivative of the quadrature
total energy `∑_q ω_q (ρ e_t)(y(x_q))` equals `∑_k ∑_a ŵ_{k,a} (M d_t yHat_a)_k`. -/
theorem hasDerivAt_quadTotalEnergy (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns)
    {yHat : ℝ → Fin nb → Fin (d + 1 + ns) → ℝ}
    {dyHat : Fin nb → Fin (d + 1 + ns) → ℝ} {t : ℝ} (hvalid : mix.IsValid)
    (hyHat : ∀ j a, HasDerivAt (fun s ↦ yHat s j a) (dyHat j a) t)
    (hphys : ∀ q : Fin nq,
      IsPhysicalPressState mix (elem.evalField (yHat t) (elem.quadPts q))) :
    HasDerivAt
      (fun s ↦ ∑ q : Fin nq, elem.quadWeights q *
        totalEnergyOfPress mix (elem.evalField (yHat s) (elem.quadPts q)))
      (∑ k : Fin nb, ∑ a : Fin (d + 1 + ns),
        projectedTotalEnergyW elem mix (yHat t) k a *
          (elem.massMatrix *ᵥ fun j ↦ dyHat j a) k) t := by
  rw [ThermallyPerfectMixture.isValid_iff] at hvalid
  have hy : HasDerivAt yHat dyHat t :=
    hasDerivAt_pi.mpr fun j ↦ hasDerivAt_pi.mpr fun a ↦ hyHat j a
  have hE : ∀ q : Fin nq, HasFDerivAt (totalEnergyOfPress (d := d) mix)
      (∑ a : Fin (d + 1 + ns), totalEnergyW mix (elem.evalField (yHat t) (elem.quadPts q)) a •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1 + ns) ↦ ℝ) a)
      (elem.evalField (yHat t) (elem.quadPts q)) := fun q ↦ by
    have hq := (isPhysicalPressState_iff mix _).mp (hphys q)
    refine (hasFDerivAt_totalEnergyOfPress (d := d) hvalid.1.ne' hq.1.ne' hq.2.1.ne').congr_fderiv
      ?_
    ext dy; simp [dotProductCLM_apply, dotProduct]
  refine (elem.dot_massMatrix_l2Proj_hasDerivAt hy hE).congr_deriv ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [dotProduct, projectedTotalEnergyW_apply, Matrix.mulVec]

/-- **Semi-discrete local total-energy conservation**: if `M d_t yHat + R = 0` and the corrected
residual satisfies `∑_k ŵ_k · R_k = ∮_{∂κ} F†_{ρ e_t} ds`, then the quadrature total energy
satisfies `d/dt (∑_q ω_q ρ e_t(y_q)) = -∮_{∂κ} F†_{ρ e_t} ds`. -/
theorem quadTotalEnergy_conservation_of_residual_constraint
    (elem : PolyhedralDGElement d nf nb nq) (mix : ThermallyPerfectMixture ns)
    {yHat : ℝ → Fin nb → Fin (d + 1 + ns) → ℝ}
    {dyHat R : Fin nb → Fin (d + 1 + ns) → ℝ} {t energySurfIntegral : ℝ}
    (hvalid : mix.IsValid)
    (hyHat : ∀ j a, HasDerivAt (fun s ↦ yHat s j a) (dyHat j a) t)
    (hphys : ∀ q : Fin nq,
      IsPhysicalPressState mix (elem.evalField (yHat t) (elem.quadPts q)))
    (hsemidisc : ∀ k a, (elem.massMatrix *ᵥ fun j ↦ dyHat j a) k + R k a = 0)
    (hcons : ∑ k : Fin nb, projectedTotalEnergyW elem mix (yHat t) k ⬝ᵥ R k =
      energySurfIntegral) :
    HasDerivAt
      (fun s ↦ ∑ q : Fin nq, elem.quadWeights q *
        totalEnergyOfPress mix (elem.evalField (yHat s) (elem.quadPts q)))
      (-energySurfIntegral) t := by
  refine (hasDerivAt_quadTotalEnergy elem mix hvalid hyHat hphys).congr_deriv ?_
  have hneg : ∀ k a, (elem.massMatrix *ᵥ fun j ↦ dyHat j a) k = -R k a :=
    fun k a ↦ eq_neg_of_add_eq_zero_left (hsemidisc k a)
  simp_rw [hneg, mul_neg, Finset.sum_neg_distrib]
  rw [← hcons]; rfl

end CorrectionAlgebraAndQuadrature

end Papers.arxiv_2501_12532
