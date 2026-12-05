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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Conservative DG Pressure-Equilibrium Preservation, Counterexample, and CPG Reduction

Pressure-equilibrium preservation (PEP) for conservative discontinuous Galerkin
semi-discretizations, sharp pointwise and constant-coefficient characterizations, the
multicomponent spatially varying composition counterexample, and the monocomponent calorically
perfect gas (CPG) reduction from Section 2.1 of `arXiv:2501.12532`.

## Source correspondence

* Section 2.1 (`\label{sec:DG-discretization}`, L510--588) of `PEP_journal_paper.tex`:
  `\label{eq:pressure-evolution-equation-conservative-variables}` (L520), Proposition 2
  (`\label{eq:pressure-equilibrium-condition-general-numerical-flux}`, L523--550), and CPG PEP
  remark (`\label{eq:pressure-equilibrium-condition-general-numerical-flux-CPG}`, L567--588).

## Formalization Notes

* `PEP_journal_paper.tex` (L523--550) factors `(∂(ρ u)/∂C_i)_{P, C_{j≠i}}` outside `Φᵀ M⁻¹`.
  This holds when those derivatives are spatially constant
  (`prop2_pressureEquilibrium_constCoeff`), and fails for spatially varying compositions
  (`prop2_erratum_counterexample`); `prop2_pressureEquilibrium_pointwise` gives the exact
  pointwise characterization.
-/

public section

namespace Papers.arxiv_2501_12532

open Bornology MeasureTheory Matrix Module Set TauCeti
open scoped ENNReal

private lemma mul_sum_mul_comm {α : Type*} [Fintype α] (c : ℝ) (b f : α → ℝ) :
    c * (∑ i : α, b i * f i) = ∑ i : α, b i * (c * f i) := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Pressure-equilibrium preservation (PEP), general flux criterion, and CPG reduction -/

section PressureEquilibriumPreservation

variable {d nf nb nq ns : ℕ}

section
variable (elem : PolyhedralDGElement d nf nb nq) (mix : ThermallyPerfectMixture ns)
  (P₀ : ℝ) (v₀ : Fin d → ℝ) (y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ)
  (numFlux : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ)

/-- Energy-pressure conservative DG residual combination
`∫_κ (∇φ_i · v₀) ρ u dx - ∮ φ_i F†_{ρ e_t} ds + ∑_k v₀_k ∮ φ_i F†_{ρ v_k} ds -
(1/2) ‖v₀‖² ∮ φ_i ∑_s W_s F†_{C_s} ds`. -/
noncomputable def consDGEnergyPressResidual (i : Fin nb) : ℝ :=
  (∫ x in elem.cell, (∑ r : Fin d, fderiv ℝ (elem.basis i) x (EuclideanSpace.single r 1) * v₀ r) *
      mix.internalEnergyOfPress (speciesConc (y x)) P₀) -
    (∑ f : Fin nf, elem.facetIntegral f fun x ↦ elem.basis i x * numFlux f x thermoIdx) +
    (∑ k : Fin d, v₀ k * ∑ f : Fin nf, elem.facetIntegral f fun x ↦
      elem.basis i x * numFlux f x (momIdx k)) -
    ((1 / 2 : ℝ) * ∑ k : Fin d, v₀ k ^ 2) * ∑ f : Fin nf, elem.facetIntegral f fun x ↦
      elem.basis i x * ∑ s : Fin ns, mix.molarMass s * numFlux f x (specIdx s)

theorem consDGEnergyPressResidual_def (i : Fin nb) :
    consDGEnergyPressResidual elem mix P₀ v₀ y numFlux i =
      (∫ x in elem.cell, (∑ r : Fin d, fderiv ℝ (elem.basis i) x (EuclideanSpace.single r 1) *
          v₀ r) * mix.internalEnergyOfPress (speciesConc (y x)) P₀) -
        (∑ f : Fin nf, elem.facetIntegral f fun x ↦ elem.basis i x * numFlux f x thermoIdx) +
        (∑ k : Fin d, v₀ k * ∑ f : Fin nf, elem.facetIntegral f fun x ↦
          elem.basis i x * numFlux f x (momIdx k)) -
        ((1 / 2 : ℝ) * ∑ k : Fin d, v₀ k ^ 2) * ∑ f : Fin nf, elem.facetIntegral f fun x ↦
          elem.basis i x * ∑ s : Fin ns, mix.molarMass s * numFlux f x (specIdx s) := by rfl

@[simp, grind =] theorem consDGEnergyPressResidual_apply (i : Fin nb) :
    consDGEnergyPressResidual elem mix P₀ v₀ y numFlux i =
      (∫ x in elem.cell, (∑ r : Fin d, fderiv ℝ (elem.basis i) x (EuclideanSpace.single r 1) *
          v₀ r) * mix.internalEnergyOfPress (speciesConc (y x)) P₀) -
        (∑ f : Fin nf, elem.facetIntegral f fun x ↦ elem.basis i x * numFlux f x thermoIdx) +
        (∑ k : Fin d, v₀ k * ∑ f : Fin nf, elem.facetIntegral f fun x ↦
          elem.basis i x * numFlux f x (momIdx k)) -
        ((1 / 2 : ℝ) * ∑ k : Fin d, v₀ k ^ 2) * ∑ f : Fin nf, elem.facetIntegral f fun x ↦
          elem.basis i x * ∑ s : Fin ns, mix.molarMass s * numFlux f x (specIdx s) := by rfl

/-- Partial-density conservative DG residual `∫_κ (∇φ_i · v₀) ρ_s dx - ∮ φ_i W_s F†_{C_s} ds`. -/
noncomputable def consDGPartialDensityResidual (s : Fin ns) (i : Fin nb) : ℝ :=
  (∫ x in elem.cell, (∑ r : Fin d, fderiv ℝ (elem.basis i) x (EuclideanSpace.single r 1) * v₀ r) *
      (mix.molarMass s * y x (specIdx s))) -
    ∑ f : Fin nf, elem.facetIntegral f fun x ↦ elem.basis i x * (mix.molarMass s * numFlux f x
      (specIdx s))

theorem consDGPartialDensityResidual_def (s : Fin ns) (i : Fin nb) :
    consDGPartialDensityResidual elem mix v₀ y numFlux s i =
      (∫ x in elem.cell, (∑ r : Fin d, fderiv ℝ (elem.basis i) x (EuclideanSpace.single r 1) *
          v₀ r) * (mix.molarMass s * y x (specIdx s))) -
        ∑ f : Fin nf, elem.facetIntegral f fun x ↦
          elem.basis i x * (mix.molarMass s * numFlux f x (specIdx s)) := by rfl

@[simp, grind =] theorem consDGPartialDensityResidual_apply (s : Fin ns) (i : Fin nb) :
    consDGPartialDensityResidual elem mix v₀ y numFlux s i =
      (∫ x in elem.cell, (∑ r : Fin d, fderiv ℝ (elem.basis i) x (EuclideanSpace.single r 1) *
          v₀ r) * (mix.molarMass s * y x (specIdx s))) -
        ∑ f : Fin nf, elem.facetIntegral f fun x ↦
          elem.basis i x * (mix.molarMass s * numFlux f x (specIdx s)) := by rfl

end

private lemma continuousOn_pressToCons (mix : ThermallyPerfectMixture ns)
    {S : Set (EuclideanSpace ℝ (Fin d))} {y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hR : mix.gasConst ≠ 0) (hy : ContinuousOn y S)
    (hρ : ∀ x ∈ S, 0 < densityOfState mix (y x))
    (hC : ∀ x ∈ S, totalMolarConc (speciesConc (y x)) ≠ 0) :
    ContinuousOn (fun x ↦ pressToCons mix (y x)) S := by
  have hyc := fun c ↦ (continuous_apply c).comp_continuousOn hy
  have hT : ContinuousOn (fun x ↦ tempOfPressState mix (y x)) S :=
    ((hyc thermoIdx).div ((continuousOn_const (c := mix.gasConst)).mul
      (continuousOn_finsetSum Finset.univ fun i _ ↦ hyc (specIdx i))) fun x hx ↦
      mul_ne_zero hR (by simpa [totalMolarConc_apply] using hC x hx)).congr fun _ _ ↦ by
      simp [tempOfPressState_apply]
  have hint_E : ContinuousOn
      (fun x ↦ mix.internalEnergyOfPress (speciesConc (y x)) (y x thermoIdx)) S :=
    (continuousOn_finsetSum Finset.univ fun s _ ↦
      ((continuousOn_const (c := mix.molarMass s)).mul (hyc (specIdx s))).mul
        ((continuous_iff_continuousAt.mpr fun T ↦
          (mix.hasDerivAt_speciesInternalEnergy s T).continuousAt).comp_continuousOn hT)).congr
    fun _ _ ↦ by simp [ThermallyPerfectMixture.internalEnergyOfPress_apply,
      ThermallyPerfectMixture.mixtureInternalEnergyDensity_apply, tempOfPressState_apply,
      ThermallyPerfectMixture.tempFromPressure_apply, totalMolarConc_apply]
  have hkin : ContinuousOn (fun x ↦ kineticEnergyOfState mix (y x)) S :=
    (((continuousOn_const (c := (1 : ℝ))).div ((continuousOn_const (c := (2 : ℝ))).mul
        (continuousOn_densityOfState mix hy)) fun x hx ↦ mul_ne_zero two_ne_zero (hρ x hx).ne'
      ).mul (continuousOn_finsetSum Finset.univ fun k _ ↦ (hyc (momIdx k)).pow 2)).congr
      fun _ _ ↦ by simp [kineticEnergyOfState_apply]
  exact continuousOn_state_of_components
    (fun k ↦ (hyc (momIdx k)).congr fun _ _ ↦ by simp [pressToCons_apply])
    ((hint_E.add hkin).congr fun _ _ ↦ by simp [pressToCons_apply, totalEnergyOfPress_apply])
    (fun s ↦ (hyc (specIdx s)).congr fun _ _ ↦ by simp [pressToCons_apply])

private lemma consDGResidual_energy_and_species_eq (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (P₀ : ℝ) (v₀ : Fin d → ℝ)
    {y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hvalid : mix.IsValid) (hy : ContinuousOn y (closure elem.cell))
    (hρ : ∀ x ∈ closure elem.cell, 0 < densityOfState mix (y x))
    (hC : ∀ x ∈ closure elem.cell, totalMolarConc (speciesConc (y x)) ≠ 0)
    (hv : ∀ x ∈ closure elem.cell, velocityOfState mix (y x) = v₀)
    (hP : ∀ x ∈ closure elem.cell, y x thermoIdx = P₀)
    {numFlux : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hnum : ∀ f a, ContinuousOn (fun x ↦ numFlux f x a) (elem.facet f)) (i : Fin nb) :
    let flux := fun z ↦ consConvectiveFluxOfP mix P₀ (pressToCons mix (y z))
    consDGResidual elem flux numFlux i thermoIdx -
        (∑ k : Fin d, v₀ k * consDGResidual elem flux numFlux i (momIdx k)) +
        ((1 / 2 : ℝ) * ∑ k : Fin d, v₀ k ^ 2) *
          ∑ s : Fin ns, mix.molarMass s * consDGResidual elem flux numFlux i (specIdx s) =
      consDGEnergyPressResidual elem mix P₀ v₀ y numFlux i ∧
      ∀ s : Fin ns, mix.molarMass s * consDGResidual elem flux numFlux i (specIdx s) =
        consDGPartialDensityResidual elem mix v₀ y numFlux s i := by
  dsimp only; let flux := fun z ↦ consConvectiveFluxOfP mix P₀ (pressToCons mix (y z))
  have hy_cons := continuousOn_pressToCons mix
    ((ThermallyPerfectMixture.isValid_iff mix).mp hvalid).1.ne' hy hρ hC
  have hρ_cons : ∀ x ∈ closure elem.cell, 0 < densityOfState mix (pressToCons mix (y x)) :=
    fun x hx ↦ by
      simpa [pressToCons_apply, densityOfState_mkState, densityOfState_apply] using hρ x hx
  have hv_cons : ∀ x ∈ closure elem.cell, velocityOfState mix (pressToCons mix (y x)) = v₀ :=
    fun x hx ↦ by
      ext k; simpa [velocityOfState_apply, pressToCons_apply, densityOfState_mkState,
        densityOfState_apply] using congrFun (hv x hx) k
  have hvi := consDGVolumeTerm_integrableOn elem mix P₀ hy_cons hρ_cons i
  have hint_m : IntegrableOn (fun x ↦ ∑ k : Fin d, v₀ k * ∑ r : Fin d, fderiv ℝ (elem.basis i)
      x (EuclideanSpace.single r 1) * flux x r (momIdx k)) elem.cell volume :=
    integrable_finsetSum Finset.univ fun k _ ↦ (hvi (momIdx k)).const_mul (v₀ k)
  have hvol_eq : consDGVolumeTerm elem flux i thermoIdx -
      (∑ k : Fin d, v₀ k * consDGVolumeTerm elem flux i (momIdx k)) +
      ((1 / 2 : ℝ) * ∑ k : Fin d, v₀ k ^ 2) *
        ∑ s : Fin ns, mix.molarMass s * consDGVolumeTerm elem flux i (specIdx s) =
      ∫ x in elem.cell, (∑ r : Fin d, fderiv ℝ (elem.basis i) x (EuclideanSpace.single r 1) *
        v₀ r) * mix.internalEnergyOfPress (speciesConc (y x)) P₀ := by
    simp_rw [consDGVolumeTerm_apply, ← integral_const_mul]
    rw [← integral_finsetSum _ fun k _ ↦ (hvi (momIdx k)).const_mul (v₀ k),
      ← integral_finsetSum _ fun s _ ↦ (hvi (specIdx s)).const_mul (mix.molarMass s),
      ← integral_const_mul, ← integral_sub (hvi thermoIdx) hint_m,
      ← integral_add ((hvi thermoIdx).sub' hint_m) ((integrable_finsetSum Finset.univ
        fun s _ ↦ (hvi (specIdx s)).const_mul (mix.molarMass s)).const_mul _)]
    refine setIntegral_congr_fun elem.measurableSet_cell fun x hx ↦ ?_
    have hxcl := subset_closure hx; have hvx := congrFun (hv_cons x hxcl)
    have hmx : ∀ r, pressToCons mix (y x) (momIdx r) = densityOfState mix (y x) * v₀ r :=
      fun r ↦ by simpa [pressToCons_apply] using
        (velocityOfState_const_eq (hρ x hxcl).ne').mp (hv x hxcl) r
    have hth : pressToCons mix (y x) thermoIdx = mix.internalEnergyOfPress (speciesConc (y x)) P₀
        + (densityOfState mix (y x) / 2) * ∑ k : Fin d, v₀ k ^ 2 := by
      simp only [pressToCons_apply, mkState_thermoIdx, totalEnergyOfPress_apply, hP x hxcl,
        kineticEnergyOfState_eq_half_rho_sum_vel_sq (hρ x hxcl).ne', hv x hxcl]
    let D : Fin d → ℝ := fun r ↦ fderiv ℝ (elem.basis i) x (EuclideanSpace.single r 1)
    have ht1 : (∑ r : Fin d, D r * flux x r thermoIdx) = (∑ r : Fin d, D r * v₀ r) *
        (mix.internalEnergyOfPress (speciesConc (y x)) P₀ +
          (densityOfState mix (y x) / 2) * (∑ k : Fin d, v₀ k ^ 2) + P₀) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [flux, consConvectiveFluxOfP_thermoIdx, hvx r, hth]; ring
    have ht2 : (∑ k : Fin d, v₀ k * ∑ r : Fin d, D r * flux x r (momIdx k)) =
        (∑ r : Fin d, D r * v₀ r) * (densityOfState mix (y x) * (∑ k : Fin d, v₀ k ^ 2) + P₀) := by
      rw [sum_mul_sum_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hk : ∀ k : Fin d, v₀ k * flux x r (momIdx k) =
          (v₀ r * densityOfState mix (y x)) * v₀ k ^ 2 + if r = k then P₀ * v₀ k else 0 :=
        fun k ↦ by simp only [flux, consConvectiveFluxOfP_momIdx, hvx k, hmx r]; split_ifs <;> ring
      simp_rw [hk, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]; ring
    have ht3 : (∑ s : Fin ns, mix.molarMass s * ∑ r : Fin d, D r * flux x r (specIdx s)) =
        (∑ r : Fin d, D r * v₀ r) * densityOfState mix (y x) := by
      rw [sum_mul_sum_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show (∑ s : Fin ns, mix.molarMass s * flux x r (specIdx s)) =
          v₀ r * ∑ s : Fin ns, mix.molarMass s * y x (specIdx s) from by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [flux, consConvectiveFluxOfP_specIdx]; rw [hvx r]
        simp only [pressToCons_apply, mkState_specIdx, speciesConc_apply]; ring,
        ← densityOfState_apply]; ring
    change (∑ r : Fin d, D r * flux x r thermoIdx) - (∑ k : Fin d, v₀ k * ∑ r : Fin d, D r *
        flux x r (momIdx k)) + ((1 / 2 : ℝ) * ∑ k : Fin d, v₀ k ^ 2) *
        ∑ s : Fin ns, mix.molarMass s * ∑ r : Fin d, D r * flux x r (specIdx s) =
      (∑ r : Fin d, D r * v₀ r) * mix.internalEnergyOfPress (speciesConc (y x)) P₀
    rw [ht1, ht2, ht3]; ring
  refine ⟨?_, fun s ↦ ?_⟩
  · simp_rw [consDGResidual_apply, mul_sub, Finset.sum_sub_distrib,
      sum_molarMass_consDGSurfaceTerm elem mix hnum i, consDGEnergyPressResidual_apply,
      consDGSurfaceTerm_apply]; linarith [hvol_eq]
  · rw [consDGResidual_apply, mul_sub]; congr 1
    · rw [consDGVolumeTerm_apply, ← integral_const_mul]
      refine setIntegral_congr_fun elem.measurableSet_cell fun x hx ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [consConvectiveFluxOfP_specIdx]; rw [congrFun (hv_cons x (subset_closure hx)) r]
      simp only [pressToCons_apply, mkState_specIdx, speciesConc_apply]; ring
    · simp_rw [consDGSurfaceTerm_apply, Finset.mul_sum, PolyhedralDGElement.facetIntegral_def,
        ← integral_const_mul]
      exact Finset.sum_congr rfl fun f _ ↦
        setIntegral_congr_fun (elem.measurableSet_facet f) fun _ _ ↦ by ring

private lemma consToPressTimeDeriv_consDGTimeDerivAt_eq (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (P₀ : ℝ) (v₀ : Fin d → ℝ)
    {y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hvalid : mix.IsValid) (hy : ContinuousOn y (closure elem.cell))
    (hρ : ∀ x ∈ closure elem.cell, 0 < densityOfState mix (y x))
    (hC : ∀ x ∈ closure elem.cell, totalMolarConc (speciesConc (y x)) ≠ 0)
    (hv : ∀ x ∈ closure elem.cell, velocityOfState mix (y x) = v₀)
    (hP : ∀ x ∈ closure elem.cell, y x thermoIdx = P₀)
    {numFlux : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hnum : ∀ f a, ContinuousOn (fun x ↦ numFlux f x a) (elem.facet f))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure elem.cell) :
    let flux := fun z ↦ consConvectiveFluxOfP mix P₀ (pressToCons mix (y z))
    consToPressTimeDeriv mix (y x) (consDGTimeDerivAt elem flux numFlux x) =
      (dRhoUdP mix (speciesConc (y x)) P₀)⁻¹ *
        (∑ i : Fin nb, elem.basis i x *
            (elem.massMatrix⁻¹ *ᵥ consDGEnergyPressResidual elem mix P₀ v₀ y numFlux) i -
          ∑ s : Fin ns, dRhoUdRho mix (speciesConc (y x)) P₀ s * ∑ i : Fin nb, elem.basis i x *
            (elem.massMatrix⁻¹ *ᵥ consDGPartialDensityResidual elem mix v₀ y numFlux s) i) := by
  dsimp only; let flux := fun z ↦ consConvectiveFluxOfP mix P₀ (pressToCons mix (y z))
  have hres := consDGResidual_energy_and_species_eq elem mix P₀ v₀ hvalid hy hρ hC hv hP hnum
  have hRE_vec : consDGEnergyPressResidual elem mix P₀ v₀ y numFlux =
      (fun i ↦ consDGResidual elem flux numFlux i thermoIdx) -
        (∑ k : Fin d, v₀ k • fun i ↦ consDGResidual elem flux numFlux i (momIdx k)) +
        ((1 / 2 : ℝ) * ∑ k : Fin d, v₀ k ^ 2) • ∑ s : Fin ns, mix.molarMass s •
          fun i ↦ consDGResidual elem flux numFlux i (specIdx s) := funext fun i ↦ by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact (hres i).1.symm
  have hhatE : ∀ i : Fin nb, consDGTimeDerivHat elem flux numFlux i thermoIdx -
      (∑ k : Fin d, v₀ k * consDGTimeDerivHat elem flux numFlux i (momIdx k)) +
      ((1 / 2 : ℝ) * ∑ k : Fin d, v₀ k ^ 2) *
        ∑ s : Fin ns, mix.molarMass s * consDGTimeDerivHat elem flux numFlux i (specIdx s) =
      (elem.massMatrix⁻¹ *ᵥ consDGEnergyPressResidual elem mix P₀ v₀ y numFlux) i := fun i ↦ by
    rw [hRE_vec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_sum, Matrix.mulVec_smul,
      Matrix.mulVec_sum]
    simp only [consDGTimeDerivHat_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, Matrix.mulVec_smul]
  have hhatRho : ∀ s i, mix.molarMass s * consDGTimeDerivHat elem flux numFlux i (specIdx s) =
      (elem.massMatrix⁻¹ *ᵥ
        consDGPartialDensityResidual elem mix v₀ y numFlux s) i := fun s i ↦ by
    have hv' : consDGPartialDensityResidual elem mix v₀ y numFlux s =
        mix.molarMass s • fun k ↦ consDGResidual elem flux numFlux k (specIdx s) :=
      funext fun k ↦ by simp only [Pi.smul_apply, smul_eq_mul]; exact ((hres k).2 s).symm
    rw [hv', Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, consDGTimeDerivHat_apply]
  have hA : consDGTimeDerivAt elem flux numFlux x thermoIdx -
      (∑ k : Fin d, v₀ k * consDGTimeDerivAt elem flux numFlux x (momIdx k)) +
      ((1 / 2 : ℝ) * ∑ k : Fin d, v₀ k ^ 2) *
        ∑ s : Fin ns, mix.molarMass s * consDGTimeDerivAt elem flux numFlux x (specIdx s) =
      ∑ i : Fin nb, elem.basis i x *
        (elem.massMatrix⁻¹ *ᵥ consDGEnergyPressResidual elem mix P₀ v₀ y numFlux) i := by
    simp only [consDGTimeDerivAt_apply]
    rw [sum_mul_sum_comm (a := v₀), sum_mul_sum_comm (a := mix.molarMass),
      mul_sum_mul_comm ((1 / 2 : ℝ) * ∑ k : Fin d, v₀ k ^ 2) (fun i ↦ elem.basis i x) _,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← hhatE i]; ring
  have hB : (∑ s : Fin ns, dRhoUdC mix (speciesConc (y x)) P₀ s *
        consDGTimeDerivAt elem flux numFlux x (specIdx s)) =
      ∑ s : Fin ns, dRhoUdRho mix (speciesConc (y x)) P₀ s * ∑ i : Fin nb, elem.basis i x *
        (elem.massMatrix⁻¹ *ᵥ consDGPartialDensityResidual elem mix v₀ y numFlux s) i := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [show dRhoUdC mix (speciesConc (y x)) P₀ s = dRhoUdRho mix (speciesConc (y x)) P₀ s *
        mix.molarMass s from by rw [dRhoUdRho_apply, div_mul_cancel₀ _
          (((ThermallyPerfectMixture.isValid_iff mix).mp hvalid).2 s).ne'],
      mul_assoc, Finset.mul_sum, consDGTimeDerivAt_apply, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← hhatRho s i]; ring
  rw [consToPressTimeDeriv_apply, hP x hx]; simp_rw [congrFun (hv x hx)]; congr 1; rw [← hA, ← hB]

/-- Sharp pointwise pressure-equilibrium characterization: at constant pressure `P₀` and
constant velocity `v₀` with `∂(ρ u)/∂P ≠ 0`, `∂_t P = 0` holds pointwise on `elem.cell` if and
only if the exact basis expansion of `consDGEnergyPressResidual` matches the
`dRhoUdRho(x)`-weighted basis expansion of `consDGPartialDensityResidual` at every
`x ∈ elem.cell`. -/
theorem prop2_pressureEquilibrium_pointwise (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (P₀ : ℝ) (v₀ : Fin d → ℝ)
    {y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hvalid : mix.IsValid) (hy : ContinuousOn y (closure elem.cell))
    (hρ : ∀ x ∈ closure elem.cell, 0 < densityOfState mix (y x))
    (hC : ∀ x ∈ closure elem.cell, totalMolarConc (speciesConc (y x)) ≠ 0)
    (hv : ∀ x ∈ closure elem.cell, velocityOfState mix (y x) = v₀)
    (hP : ∀ x ∈ closure elem.cell, y x thermoIdx = P₀)
    (hdP : ∀ x ∈ elem.cell, dRhoUdP mix (speciesConc (y x)) P₀ ≠ 0)
    {numFlux : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hnum : ∀ f : Fin nf, ∀ a : Fin (d + 1 + ns),
      ContinuousOn (fun x ↦ numFlux f x a) (elem.facet f)) :
    (∀ x ∈ elem.cell, consToPressTimeDeriv mix (y x) (consDGTimeDerivAt elem
        (fun z ↦ consConvectiveFluxOfP mix P₀ (pressToCons mix (y z))) numFlux x) = 0) ↔
      ∀ x ∈ elem.cell, (∑ i : Fin nb, elem.basis i x *
          (elem.massMatrix⁻¹ *ᵥ consDGEnergyPressResidual elem mix P₀ v₀ y numFlux) i) =
          ∑ s : Fin ns, dRhoUdRho mix (speciesConc (y x)) P₀ s * ∑ i : Fin nb, elem.basis i x *
            (elem.massMatrix⁻¹ *ᵥ consDGPartialDensityResidual elem mix v₀ y numFlux s) i := by
  refine ⟨fun hzero x hx ↦ ?_, fun hpt x hx ↦ ?_⟩
  · have hz := hzero x hx
    rw [consToPressTimeDeriv_consDGTimeDerivAt_eq elem mix P₀ v₀ hvalid hy hρ hC hv hP hnum
      (subset_closure hx), mul_eq_zero] at hz
    exact sub_eq_zero.mp (hz.resolve_left (inv_ne_zero (hdP x hx)))
  · rw [consToPressTimeDeriv_consDGTimeDerivAt_eq elem mix P₀ v₀ hvalid hy hρ hC hv hP hnum
      (subset_closure hx), hpt x hx, sub_self, mul_zero]

/-- Constant-coefficient pressure-equilibrium characterization: when `(∂(ρ u)/∂ρ_s)_{P, ρ_{j≠s}}`
takes a spatially constant value `c s` across `elem.cell` (for example, uniform composition or a
monocomponent calorically perfect gas), `∂_t P = 0` everywhere on `elem.cell` if and only if
the global residual identity holds for all basis functions `i : Fin nb`. -/
theorem prop2_pressureEquilibrium_constCoeff (elem : PolyhedralDGElement d nf nb nq)
    (mix : ThermallyPerfectMixture ns) (P₀ : ℝ) (v₀ : Fin d → ℝ)
    {y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hvalid : mix.IsValid) (hy : ContinuousOn y (closure elem.cell))
    (hρ : ∀ x ∈ closure elem.cell, 0 < densityOfState mix (y x))
    (hC : ∀ x ∈ closure elem.cell, totalMolarConc (speciesConc (y x)) ≠ 0)
    (hv : ∀ x ∈ closure elem.cell, velocityOfState mix (y x) = v₀)
    (hP : ∀ x ∈ closure elem.cell, y x thermoIdx = P₀)
    (hdP : ∀ x ∈ elem.cell, dRhoUdP mix (speciesConc (y x)) P₀ ≠ 0) (c : Fin ns → ℝ)
    (hc : ∀ s : Fin ns, ∀ x ∈ elem.cell, dRhoUdRho mix (speciesConc (y x)) P₀ s = c s)
    {numFlux : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + ns) → ℝ}
    (hnum : ∀ f : Fin nf, ∀ a : Fin (d + 1 + ns),
      ContinuousOn (fun x ↦ numFlux f x a) (elem.facet f)) :
    (∀ x ∈ elem.cell, consToPressTimeDeriv mix (y x) (consDGTimeDerivAt elem
        (fun z ↦ consConvectiveFluxOfP mix P₀ (pressToCons mix (y z))) numFlux x) = 0) ↔
      ∀ i : Fin nb, consDGEnergyPressResidual elem mix P₀ v₀ y numFlux i =
        ∑ s : Fin ns, c s * consDGPartialDensityResidual elem mix v₀ y numFlux s i := by
  let R : Fin nb → ℝ := fun i ↦ consDGEnergyPressResidual elem mix P₀ v₀ y numFlux i -
    ∑ s : Fin ns, c s * consDGPartialDensityResidual elem mix v₀ y numFlux s i
  have hcomb : ∀ x ∈ elem.cell, (∑ i : Fin nb, elem.basis i x *
          (elem.massMatrix⁻¹ *ᵥ consDGEnergyPressResidual elem mix P₀ v₀ y numFlux) i) -
        (∑ s : Fin ns, dRhoUdRho mix (speciesConc (y x)) P₀ s * ∑ i : Fin nb, elem.basis i x *
          (elem.massMatrix⁻¹ *ᵥ consDGPartialDensityResidual elem mix v₀ y numFlux s) i) =
        ∑ i : Fin nb, elem.basis i x * (elem.massMatrix⁻¹ *ᵥ R) i := fun x hx ↦ by
    have hRv : R = consDGEnergyPressResidual elem mix P₀ v₀ y numFlux -
        ∑ s : Fin ns, c s • consDGPartialDensityResidual elem mix v₀ y numFlux s := by
      ext i; simp [R, Finset.sum_apply, smul_eq_mul]
    simp_rw [fun s ↦ hc s x hx]; rw [hRv, Matrix.mulVec_sub, Matrix.mulVec_sum]
    rw [sum_mul_sum_comm c (fun i ↦ elem.basis i x)
      (fun s i ↦ (elem.massMatrix⁻¹ *ᵥ consDGPartialDensityResidual elem mix v₀ y numFlux s) i),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Pi.sub_apply, Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      ring
  rw [prop2_pressureEquilibrium_pointwise elem mix P₀ v₀ hvalid hy hρ hC hv hP hdP hnum]
  refine ⟨fun hpt i ↦ sub_eq_zero.mp (congrFun (basis_sum_eq_zero_imp elem fun x hx ↦
    (hcomb x hx).symm.trans (sub_eq_zero.mpr (hpt x hx))) i), fun hcond x hx ↦ ?_⟩
  have hR0 : R = 0 := funext fun i ↦ sub_eq_zero.mpr (hcond i)
  have h0 : ∑ i : Fin nb, elem.basis i x * (elem.massMatrix⁻¹ *ᵥ R) i = 0 := by simp [hR0]
  rw [← hcomb x hx] at h0; exact sub_eq_zero.mp h0

section CounterexampleHelpers

private def unitIntervalEval1D : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 fun _ ↦ t
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq]
    simp [Finset.univ_unique, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]; rfl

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
  set c : ℝ := if i = 0 then -1 else 1
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ (c * a) * t + (c * b) * t ^ 2 / 2)
    (f' := fun t : ℝ ↦ (c * a) + (c * b) * t) (a := 0) (b := 1)
    (fun t _ ↦ (((hasDerivAt_id t).const_mul (c * a)).fun_add
      (((hasDerivAt_pow 2 t).const_mul (c * b)).div_const (2 : ℝ))).congr_deriv
      (by norm_num; ring))
    ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
  norm_num at hint
  have hpre := unitIntervalEval1D.symm.measurePreserving.setIntegral_preimage_emb
    unitIntervalEval1D.symm.toHomeomorph.measurableEmbedding (s := unitIntervalP1Element.cell)
    (fun x : EuclideanSpace ℝ (Fin 1) ↦ (c * a) + (c * b) * x 0)
  have hpre_set : unitIntervalEval1D.symm ⁻¹' unitIntervalP1Element.cell = Set.Ioo (0 : ℝ) 1 := by
    ext t; rw [Set.mem_preimage, unitIntervalP1Element_cell, openPolyhedron_unitCube 1]
    exact Fin.forall_fin_one
  change ∫ t in unitIntervalEval1D.symm ⁻¹' unitIntervalP1Element.cell, (c * a) + (c * b) * t = _
    at hpre
  rw [show (fun x : EuclideanSpace ℝ (Fin 1) ↦ _ * _) = fun x ↦ (c * a) + (c * b) * x 0 from
    funext fun x ↦ by rw [hfd x]; ring, ← hpre, hpre_set,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    hint]; ring

private noncomputable def exState (x : EuclideanSpace ℝ (Fin 1)) : Fin 4 → ℝ :=
  mkState 1 2 ![3] 2 ![2 - x 0, 1 + x 0]

private noncomputable def exNumFlux (f : Fin 2) (_ : EuclideanSpace ℝ (Fin 1)) : Fin 4 → ℝ :=
  if f = 0 then mkState 1 2 ![0] (6491 / 1500) ![0, 0]
  else mkState 1 2 ![0] (-4558 / 1125) ![-1, 0]

private lemma exState_rho (x : EuclideanSpace ℝ (Fin 1)) :
    densityOfState gaussianWaveMixture (exState x) = 3 := by
  simp [exState, densityOfState_apply, gaussianWaveMixture_molarMass, Fin.sum_univ_two]; ring

private lemma exState_totalC (x : EuclideanSpace ℝ (Fin 1)) :
    totalMolarConc (speciesConc (d := 1) (ns := 2) (exState x)) = 3 := by
  simp [exState, totalMolarConc_apply, speciesConc_apply, Fin.sum_univ_two]; ring

private lemma exState_vel (x : EuclideanSpace ℝ (Fin 1)) :
    velocityOfState gaussianWaveMixture (exState x) = (fun _ ↦ 1) := by
  ext k; fin_cases k; rw [velocityOfState_apply, exState_rho]; simp [exState]

private lemma exSpeciesU (i : Fin 2) :
    gaussianWaveMixture.speciesInternalEnergy i (2 / 3 : ℝ) =
      if i = 0 then 5 / 3 else 497 / 500 := by
  fin_cases i <;> simp [ThermallyPerfectMixture.speciesInternalEnergy_apply,
    ThermallyPerfectMixture.speciesEnthalpy_apply, ThermallyPerfectMixture.speciesGasConst_apply,
    gaussianWaveMixture_molarMass, gaussianWaveMixture_gasConst, gaussianWaveMixture_refTemp,
    gaussianWaveMixture_refEnthalpy, gaussianWaveMixture_cpPoly,
    intervalIntegral.integral_const] <;> norm_num

private lemma exState_u (x : EuclideanSpace ℝ (Fin 1)) :
    gaussianWaveMixture.internalEnergyOfPress (speciesConc (d := 1) (ns := 2) (exState x)) 2 =
      6491 / 1500 + (-(1009 / 1500)) * x 0 := by
  simp only [ThermallyPerfectMixture.internalEnergyOfPress_apply,
    ThermallyPerfectMixture.mixtureInternalEnergyDensity_apply,
    ThermallyPerfectMixture.tempFromPressure_apply, exState_totalC x, Fin.sum_univ_two,
    gaussianWaveMixture_gasConst, gaussianWaveMixture_molarMass]
  rw [show (2 : ℝ) / (1 * 3) = 2 / 3 by norm_num, exSpeciesU 0, exSpeciesU 1]
  simp only [exState, speciesConc_apply, mkState_specIdx, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue]; norm_num; ring

private lemma exState_cv (x : EuclideanSpace ℝ (Fin 1)) :
    gaussianWaveMixture.mixtureCvDensity (speciesConc (d := 1) (ns := 2) (exState x))
        (gaussianWaveMixture.tempFromPressure (speciesConc (d := 1) (ns := 2) (exState x)) 2) =
      6491 / 1000 - (1009 / 1000) * x 0 := by
  simp [ThermallyPerfectMixture.mixtureCvDensity_apply, ThermallyPerfectMixture.speciesCv_apply,
    ThermallyPerfectMixture.speciesCp_apply, ThermallyPerfectMixture.speciesGasConst_apply,
    gaussianWaveMixture_molarMass, gaussianWaveMixture_gasConst, gaussianWaveMixture_cpPoly,
    Fin.sum_univ_two, exState]; ring

private lemma exState_dRhoUdP (x : EuclideanSpace ℝ (Fin 1)) :
    dRhoUdP gaussianWaveMixture (speciesConc (d := 1) (ns := 2) (exState x)) 2 =
      (6491 / 1000 - (1009 / 1000) * x 0) / 3 := by
  rw [dRhoUdP_apply, exState_cv x, exState_totalC x, gaussianWaveMixture_gasConst]; ring

private lemma exState_dRhoUdRho (x : EuclideanSpace ℝ (Fin 1)) (s : Fin 2) :
    dRhoUdRho gaussianWaveMixture (speciesConc (d := 1) (ns := 2) (exState x)) 2 s =
      if s = 0 then 1009 / 4500 + (1009 / 4500) * x 0
      else -(1009 / 2250) + (1009 / 4500) * x 0 := by
  have hT : gaussianWaveMixture.tempFromPressure
      (speciesConc (d := 1) (ns := 2) (exState x)) 2 = 2 / 3 := by
    rw [ThermallyPerfectMixture.tempFromPressure_apply, exState_totalC x,
      gaussianWaveMixture_gasConst]; norm_num
  fin_cases s <;>
    · rw [dRhoUdRho_apply, dRhoUdC_apply, exState_cv x, exState_totalC x, hT, exSpeciesU]
      simp [gaussianWaveMixture_molarMass, gaussianWaveMixture_gasConst]
      ring

private lemma ex_resE (i : Fin 2) :
    consDGEnergyPressResidual unitIntervalP1Element gaussianWaveMixture 2 (fun _ ↦ 1) exState
        exNumFlux i = if i = 0 then 1009 / 1800 else -(1009 / 3000) := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
      consDGEnergyPressResidual_apply, Fin.sum_univ_one, Fin.sum_univ_two,
      unitIntervalP1Element_facetIntegral_zero, unitIntervalP1Element_facetIntegral_one,
      unitIntervalP1Element_basis_zero, unitIntervalP1Element_basis_one, exState_u, mul_one] <;>
    rw [integral_unitIntervalP1_basis_deriv_affine _ (6491 / 1500) (-(1009 / 1500))] <;>
    simp [exNumFlux, gaussianWaveMixture_molarMass] <;> norm_num

private lemma ex_resSpec (s i : Fin 2) :
    consDGPartialDensityResidual unitIntervalP1Element gaussianWaveMixture (fun _ ↦ 1) exState
        exNumFlux s i =
      if s = 0 then (if i = 0 then -(1 / 2) else 3 / 2)
      else (if i = 0 then -(3 / 2) else 3 / 2) := by
  have hi : ∀ (s i : Fin 2) (a b : ℝ), (∀ x, gaussianWaveMixture.molarMass s *
        exState x (specIdx (d := 1) (ns := 2) s) = a + b * x 0) →
      (∫ x in unitIntervalP1Element.cell,
        (fderiv ℝ (unitIntervalP1Element.basis i) x (EuclideanSpace.single 0 1) * 1) *
          (gaussianWaveMixture.molarMass s * exState x (specIdx (d := 1) (ns := 2) s))) =
        (if i = 0 then (-1 : ℝ) else 1) * (a + b / 2) := fun s i a b hab ↦ by
    rw [show (fun x : EuclideanSpace ℝ (Fin 1) ↦ _ * _) = fun x ↦
        fderiv ℝ (unitIntervalP1Element.basis i) x (EuclideanSpace.single 0 1) * (a + b * x 0)
      from funext fun x ↦ by rw [mul_one, hab x], integral_unitIntervalP1_basis_deriv_affine]
  fin_cases s <;> fin_cases i
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, consDGPartialDensityResidual_apply,
      Fin.sum_univ_one, Fin.sum_univ_two, unitIntervalP1Element_facetIntegral_zero,
      unitIntervalP1Element_facetIntegral_one, unitIntervalP1Element_basis_zero,
      unitIntervalP1Element_basis_one]
    first
    | rw [hi 0 _ 2 (-1) fun x ↦ by simp [exState, gaussianWaveMixture_molarMass]; ring]
    | rw [hi 1 _ 1 1 fun x ↦ by simp [exState, gaussianWaveMixture_molarMass]]
    simp [exNumFlux, gaussianWaveMixture_molarMass]; norm_num

end CounterexampleHelpers

/-- Counterexample to unguarded constant-coefficient pressure-equilibrium factorization: on
`unitIntervalP1Element` with the two-species `gaussianWaveMixture` at `P₀ = 2, v₀ = 1` and
spatially varying concentrations `C₁(x) = 2 - x`, `C₂(x) = 1 + x`, all physical admissibility
and validity hypotheses hold across `closure unitIntervalP1Element.cell`, and an explicit
boundary flux satisfies the constant-coefficient cancellation equation evaluated at `x₀ = 0` for
all basis functions `i : Fin 2`, yet `consToPressTimeDeriv` is strictly nonzero at `x = 1/2`
(inside the open cell) and at `x = 1`. -/
theorem prop2_erratum_counterexample :
    let y : EuclideanSpace ℝ (Fin 1) → Fin 4 → ℝ :=
      fun x ↦ mkState 1 2 ![3] 2 ![2 - x 0, 1 + x 0]
    let numFlux : Fin 2 → EuclideanSpace ℝ (Fin 1) → Fin 4 → ℝ := fun f _ ↦
      if f = 0 then mkState 1 2 ![0] (6491 / 1500) ![0, 0]
      else mkState 1 2 ![0] (-4558 / 1125) ![-1, 0]
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (0 : ℝ)
    let xMid : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
    let xOne : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    gaussianWaveMixture.IsValid ∧
      (∀ x ∈ closure unitIntervalP1Element.cell,
        IsPhysicalPressState gaussianWaveMixture (y x) ∧
          velocityOfState gaussianWaveMixture (y x) = (fun _ ↦ 1) ∧
          y x (thermoIdx (d := 1) (ns := 2)) = 2 ∧
          dRhoUdP gaussianWaveMixture (speciesConc (y x)) 2 ≠ 0) ∧
      (∀ i : Fin 2,
        consDGEnergyPressResidual unitIntervalP1Element gaussianWaveMixture 2 (fun _ ↦ 1) y
            numFlux i =
          ∑ s : Fin 2, dRhoUdRho gaussianWaveMixture (speciesConc (y x₀)) 2 s *
            consDGPartialDensityResidual unitIntervalP1Element gaussianWaveMixture (fun _ ↦ 1) y
              numFlux s i) ∧
      xMid ∈ unitIntervalP1Element.cell ∧
      consToPressTimeDeriv gaussianWaveMixture (y xMid)
        (consDGTimeDerivAt unitIntervalP1Element
          (fun z ↦ consConvectiveFluxOfP gaussianWaveMixture 2
            (pressToCons gaussianWaveMixture (y z)))
          numFlux xMid) ≠ 0 ∧
      consToPressTimeDeriv gaussianWaveMixture (y xOne)
        (consDGTimeDerivAt unitIntervalP1Element
          (fun z ↦ consConvectiveFluxOfP gaussianWaveMixture 2
            (pressToCons gaussianWaveMixture (y z)))
          numFlux xOne) ≠ 0 := by
  dsimp only
  have hvalid : gaussianWaveMixture.IsValid := (ThermallyPerfectMixture.isValid_iff _).mpr
    ⟨by norm_num [gaussianWaveMixture_gasConst],
      fun i ↦ by norm_num [gaussianWaveMixture_molarMass]⟩
  have hy_cont : Continuous exState := continuousOn_univ.mp <|
    continuousOn_state_of_components (d := 1) (ns := 2)
      (fun k ↦ by fin_cases k; simp only [exState, mkState_momIdx]; exact continuousOn_const)
      (by simp only [exState, mkState_thermoIdx]; exact continuousOn_const)
      (fun s ↦ by
        have hp : Continuous (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
          ContinuousLinearMap.continuous _
        fin_cases s <;> simp only [exState, mkState_specIdx]
        exacts [continuousOn_const.sub hp.continuousOn, continuousOn_const.add hp.continuousOn])
  have hcl_eq : closure unitIntervalP1Element.cell =
      {x : EuclideanSpace ℝ (Fin 1) | ∀ k, 0 ≤ x k ∧ x k ≤ 1} := by
    rw [unitIntervalP1Element_cell, closure_openPolyhedron_eq_closedPolyhedron
      (nonempty_and_isBounded_openPolyhedron_unitCube 1).1, closedPolyhedron_unitCube 1]
  have hphys : ∀ x ∈ closure unitIntervalP1Element.cell,
      IsPhysicalPressState gaussianWaveMixture (exState x) ∧
        velocityOfState gaussianWaveMixture (exState x) = (fun _ ↦ 1) ∧
        exState x (thermoIdx (d := 1) (ns := 2)) = 2 ∧
        dRhoUdP gaussianWaveMixture (speciesConc (d := 1) (ns := 2) (exState x)) 2 ≠ 0 := by
    intro x hx; rw [hcl_eq] at hx; have hx0 := (hx 0).1; have hx1 := (hx 0).2
    refine ⟨(isPhysicalPressState_iff _ _).mpr ⟨?_, ?_, ?_, ?_, ?_⟩,
      exState_vel x, by simp [exState], ?_⟩
    · rw [exState_rho x]; norm_num
    · rw [exState_totalC x]; norm_num
    · intro i; fin_cases i <;> simp [exState] <;> linarith
    · simp [exState]
    · have ht : tempOfPressState gaussianWaveMixture (exState x) =
          gaussianWaveMixture.tempFromPressure (speciesConc (exState x)) 2 := by
        simp [tempOfPressState_apply, ThermallyPerfectMixture.tempFromPressure_apply, exState,
          totalMolarConc_apply]
      rw [ht, exState_cv x]; linarith
    · rw [exState_dRhoUdP x]; linarith
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (0 : ℝ)
  let xMid : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  let xOne : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hcond_x0 : ∀ i : Fin 2,
      consDGEnergyPressResidual unitIntervalP1Element gaussianWaveMixture 2 (fun _ ↦ 1) exState
          exNumFlux i =
        ∑ s : Fin 2, dRhoUdRho gaussianWaveMixture (speciesConc (exState x₀)) 2 s *
          consDGPartialDensityResidual unitIntervalP1Element gaussianWaveMixture (fun _ ↦ 1)
            exState exNumFlux s i := fun i ↦ by
    have hc0 := exState_dRhoUdRho x₀ 0; have hc1 := exState_dRhoUdRho x₀ 1
    rw [show x₀ 0 = 0 from rfl] at hc0 hc1
    fin_cases i <;> rw [ex_resE, Fin.sum_univ_two, hc0, hc1, ex_resSpec 0, ex_resSpec 1] <;>
      norm_num
  have hxMid_mem : xMid ∈ unitIntervalP1Element.cell := by
    rw [unitIntervalP1Element_cell, openPolyhedron_unitCube 1]
    intro k; fin_cases k; change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1; norm_num
  have hxOne_mem : xOne ∈ closure unitIntervalP1Element.cell := by
    rw [hcl_eq]; intro k; fin_cases k; change (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1; norm_num
  have hpt_ne : ∀ x ∈ closure unitIntervalP1Element.cell, (x 0 = 1 / 2 ∨ x 0 = 1) →
      consToPressTimeDeriv gaussianWaveMixture (exState x)
        (consDGTimeDerivAt unitIntervalP1Element
          (fun z ↦ consConvectiveFluxOfP gaussianWaveMixture 2
            (pressToCons gaussianWaveMixture (exState z)))
          exNumFlux x) ≠ 0 := fun x hx hval ↦ by
    rw [consToPressTimeDeriv_consDGTimeDerivAt_eq unitIntervalP1Element gaussianWaveMixture 2
      (fun _ ↦ 1) hvalid hy_cont.continuousOn (fun z _ ↦ by rw [exState_rho z]; norm_num)
      (fun z _ ↦ by rw [exState_totalC z]; norm_num) (fun z _ ↦ exState_vel z)
      (fun z _ ↦ by simp [exState]) (numFlux := exNumFlux) (fun _ _ ↦ continuousOn_const) hx]
    simp only [Fin.sum_univ_two, unitIntervalP1Element_massMatrix_inv, Matrix.mulVec, dotProduct,
      Matrix.of_apply, unitIntervalP1Element_basis_zero, unitIntervalP1Element_basis_one,
      ex_resE 0, ex_resE 1, ex_resSpec 0 0, ex_resSpec 0 1, ex_resSpec 1 0, ex_resSpec 1 1,
      exState_dRhoUdRho x 0, exState_dRhoUdRho x 1, exState_dRhoUdP x]
    rcases hval with h | h <;> rw [h] <;> norm_num
  exact ⟨hvalid, hphys, hcond_x0, hxMid_mem,
    hpt_ne xMid (subset_closure hxMid_mem) (Or.inl rfl), hpt_ne xOne hxOne_mem (Or.inr rfl)⟩

private lemma cpgMixture_molarMass_eq {W R0 cpVal : ℝ} (hW : W ≠ 0) (hR0 : R0 ≠ 0)
    (hcv : cpVal - R0 / W ≠ 0) (i : Fin 1) : (cpgMixture W R0 cpVal).molarMass i = W := by
  fin_cases i; let mix := cpgMixture W R0 cpVal
  have ht := cpgMixture_thermo_identities (W := W) (R0 := R0) (cpVal := cpVal) (C := 1) (P := 1)
    hW hR0 one_ne_zero hcv
  have hdP_ne : dRhoUdP mix (fun _ ↦ 1) 1 ≠ 0 := by rw [ht.2.2.1]; exact one_div_ne_zero ht.1
  have hW_ne : mix.molarMass 0 ≠ 0 := fun h ↦ by
    simp [dRhoUdP_apply, ThermallyPerfectMixture.mixtureCvDensity_apply, h] at hdP_ne
  let y : Fin (1 + 1 + 1) → ℝ := mkState 1 1 ![1] 1 ![1]
  have hyC : speciesConc y = fun _ ↦ 1 := by ext j; fin_cases j; simp [y]
  have htot := cpgMixture_totalEnergyW_specIdx (d := 1) (W := W) (R0 := R0) (cpVal := cpVal)
    hW hR0 (by simp [y]) hcv (y := y)
  rw [totalEnergyW_specIdx, hyC, show y thermoIdx = 1 by simp [y], ht.2.2.2, Fin.sum_univ_one,
    show velocityOfState mix y 0 = (mix.molarMass 0)⁻¹ by simp [y, velocityOfState_apply]] at htot
  exact mul_right_cancel₀ (pow_ne_zero 2 (inv_ne_zero hW_ne)) (by linarith [htot] :
    (mix.molarMass 0) * ((mix.molarMass 0)⁻¹) ^ 2 = W * ((mix.molarMass 0)⁻¹) ^ 2)

private lemma cpgMixture_gasConst_eq {W R0 cpVal : ℝ} (hW : W ≠ 0) (hR0 : R0 ≠ 0)
    (hcv : cpVal - R0 / W ≠ 0) : (cpgMixture W R0 cpVal).gasConst = R0 := by
  let mix := cpgMixture W R0 cpVal
  have hu := (cpgMixture_thermo_identities (W := W) (R0 := R0) (cpVal := cpVal)
    (C := 1) (P := 1) hW hR0 one_ne_zero hcv).2.1
  simp only [ThermallyPerfectMixture.internalEnergyOfPress_apply,
    ThermallyPerfectMixture.mixtureInternalEnergyDensity_apply,
    ThermallyPerfectMixture.tempFromPressure_apply, totalMolarConc_apply, Fin.sum_univ_one,
    cpgMixture_molarMass_eq hW hR0 hcv 0, cpgMixture_speciesInternalEnergy] at hu
  have hcv' : cpVal * W - R0 ≠ 0 := fun h ↦ hcv (by rw [sub_eq_zero, eq_div_iff hW]; linarith)
  rw [show cpVal / (cpVal - R0 / W) - 1 = (R0 / W) / (cpVal - R0 / W) by
    field_simp [hW, hcv']; ring] at hu
  exact inv_injective (mul_left_cancel₀ (mul_ne_zero hW hcv) (calc
    (W * (cpVal - R0 / W)) * (mix.gasConst)⁻¹
        = W * 1 * ((cpVal - R0 / W) * (1 / (mix.gasConst * 1))) := by ring
      _ = 1 / ((R0 / W) / (cpVal - R0 / W)) := hu
      _ = (W * (cpVal - R0 / W)) * R0⁻¹ := by field_simp [hW, hR0]))

/-- Monocomponent calorically perfect gas PEP criterion: for `cpgMixture W R0 cpVal`
(`W, R⁰ > 0`, `c_v = c_p - R⁰/W ≠ 0`, `γ = c_p / c_v`), `(∂(ρ u)/∂C)_P = 0` vanishes
identically, so conservative DG preserves constant `(P₀, v₀)` if and only if the simplified CPG
boundary-flux balance holds. -/
theorem cpg_pressureEquilibriumCondition_iff (elem : PolyhedralDGElement d nf nb nq)
    {W R0 cpVal : ℝ} (hW : 0 < W) (hR0 : 0 < R0) (hcv : cpVal - R0 / W ≠ 0)
    (P₀ : ℝ) (v₀ : Fin d → ℝ) {y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + 1) → ℝ}
    (hy : ContinuousOn y (closure elem.cell))
    (hC_pos : ∀ x ∈ closure elem.cell, 0 < y x (specIdx 0))
    (hv : ∀ x ∈ closure elem.cell, velocityOfState (cpgMixture W R0 cpVal) (y x) = v₀)
    (hP : ∀ x ∈ closure elem.cell, y x thermoIdx = P₀)
    {numFlux : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + 1) → ℝ}
    (hnum : ∀ f : Fin nf, ∀ a : Fin (d + 1 + 1),
      ContinuousOn (fun x ↦ numFlux f x a) (elem.facet f)) :
    let mix := cpgMixture W R0 cpVal
    let γ := cpVal / (cpVal - R0 / W)
    (∀ x ∈ elem.cell, consToPressTimeDeriv mix (y x) (consDGTimeDerivAt elem
        (fun z ↦ consConvectiveFluxOfP mix P₀ (pressToCons mix (y z))) numFlux x) = 0) ↔
      ∀ i : Fin nb, (P₀ / (γ - 1)) * (∑ r : Fin d, v₀ r *
            ∫ x in elem.cell, fderiv ℝ (elem.basis i) x (EuclideanSpace.single r 1)) -
          (∑ f : Fin nf, elem.facetIntegral f fun x ↦ elem.basis i x * numFlux f x thermoIdx) +
          (∑ k : Fin d, v₀ k * ∑ f : Fin nf, elem.facetIntegral f fun x ↦
            elem.basis i x * numFlux f x (momIdx k)) -
          ((1 / 2 : ℝ) * ∑ k : Fin d, v₀ k ^ 2) * W *
            (∑ f : Fin nf, elem.facetIntegral f fun x ↦
              elem.basis i x * numFlux f x (specIdx 0)) = 0 := by
  dsimp only; let mix := cpgMixture W R0 cpVal; let γ := cpVal / (cpVal - R0 / W)
  have hWm : mix.molarMass 0 = W := cpgMixture_molarMass_eq hW.ne' hR0.ne' hcv 0
  have hRc : mix.gasConst = R0 := cpgMixture_gasConst_eq hW.ne' hR0.ne' hcv
  have hvalid : mix.IsValid := (ThermallyPerfectMixture.isValid_iff mix).mpr
    ⟨by rw [hRc]; exact hR0, fun i ↦ by rw [Fin.eq_zero i, hWm]; exact hW⟩
  have hρ : ∀ x ∈ closure elem.cell, 0 < densityOfState mix (y x) := fun x hx ↦ by
    simp only [densityOfState_apply, Fin.sum_univ_one]; rw [hWm]; exact mul_pos hW (hC_pos x hx)
  have hC : ∀ x ∈ closure elem.cell, totalMolarConc (speciesConc (y x)) ≠ 0 := fun x hx ↦ by
    simp only [totalMolarConc_apply, speciesConc_apply, Fin.sum_univ_one]; exact (hC_pos x hx).ne'
  have hid : ∀ x ∈ closure elem.cell, γ - 1 ≠ 0 ∧
      mix.internalEnergyOfPress (speciesConc (y x)) P₀ = P₀ / (γ - 1) ∧
      dRhoUdP mix (speciesConc (y x)) P₀ = 1 / (γ - 1) ∧
      dRhoUdRho mix (speciesConc (y x)) P₀ 0 = 0 := fun x hx ↦ by
    have hc_eq : speciesConc (y x) = fun _ ↦ y x (specIdx 0) := by
      ext i; fin_cases i; simp [speciesConc_apply]
    have ht := cpgMixture_thermo_identities (W := W) (R0 := R0) (cpVal := cpVal)
      (C := y x (specIdx 0)) (P := P₀) hW.ne' hR0.ne' (hC_pos x hx).ne' hcv
    rw [hc_eq]; exact ⟨ht.1, ht.2.1, ht.2.2.1, by rw [dRhoUdRho_apply, ht.2.2.2, zero_div]⟩
  have hcc := prop2_pressureEquilibrium_constCoeff elem mix P₀ v₀ hvalid hy hρ hC hv hP
    (fun x hx ↦ by
      rw [(hid x (subset_closure hx)).2.2.1]; exact one_div_ne_zero (hid x (subset_closure hx)).1)
    0 (fun s x hx ↦ by fin_cases s; exact (hid x (subset_closure hx)).2.2.2) hnum
  have hRE_eq : ∀ i : Fin nb, consDGEnergyPressResidual elem mix P₀ v₀ y numFlux i =
      (P₀ / (γ - 1)) * (∑ r : Fin d, v₀ r *
          ∫ x in elem.cell, fderiv ℝ (elem.basis i) x (EuclideanSpace.single r 1)) -
        (∑ f : Fin nf, elem.facetIntegral f fun x ↦ elem.basis i x * numFlux f x thermoIdx) +
        (∑ k : Fin d, v₀ k * ∑ f : Fin nf, elem.facetIntegral f fun x ↦
          elem.basis i x * numFlux f x (momIdx k)) -
        ((1 / 2 : ℝ) * ∑ k : Fin d, v₀ k ^ 2) * W *
          (∑ f : Fin nf, elem.facetIntegral f fun x ↦
            elem.basis i x * numFlux f x (specIdx 0)) := fun i ↦ by
    have hvol : (∫ x in elem.cell, (∑ r : Fin d, fderiv ℝ (elem.basis i) x
            (EuclideanSpace.single r 1) * v₀ r) *
            mix.internalEnergyOfPress (speciesConc (y x)) P₀) =
        (P₀ / (γ - 1)) * (∑ r : Fin d, v₀ r *
          ∫ x in elem.cell, fderiv ℝ (elem.basis i) x (EuclideanSpace.single r 1)) := by
      rw [setIntegral_congr_fun elem.measurableSet_cell fun x hx ↦ by
        rw [(hid x (subset_closure hx)).2.1, Finset.sum_mul]]
      rw [integral_finsetSum (f := fun r x ↦ (fderiv ℝ (elem.basis i) x
          (EuclideanSpace.single r 1) * v₀ r) * (P₀ / (γ - 1))) _ fun r _ ↦
        (elem.integrableOn_cell_of_continuousOn ((continuous_fderiv_basis elem i
          r).continuousOn.mul (continuousOn_const (c := v₀ r)))).mul_const _]
      simp_rw [integral_mul_const, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsurf : (∑ f : Fin nf, elem.facetIntegral f fun x ↦
          elem.basis i x * ∑ s : Fin 1, mix.molarMass s * numFlux f x (specIdx s)) =
        W * ∑ f : Fin nf, elem.facetIntegral f fun x ↦
          elem.basis i x * numFlux f x (specIdx 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ ↦ ?_
      simp only [Fin.sum_univ_one, PolyhedralDGElement.facetIntegral_def, ← integral_const_mul]
      exact setIntegral_congr_fun (elem.measurableSet_facet f) fun _ _ ↦ by rw [hWm]; ring
    simp only [consDGEnergyPressResidual_apply, hvol, hsurf]; ring
  simp_rw [hRE_eq] at hcc
  simpa only [Fin.sum_univ_one, Pi.zero_apply, zero_mul, Finset.sum_const_zero] using hcc

private lemma cpg_laxFriedrichs_pointwise {d : ℕ} {W R0 cpVal : ℝ}
    (hW : 0 < W) (hR0 : 0 < R0) (hcv : cpVal - R0 / W ≠ 0)
    (P₀ : ℝ) (v₀ : Fin d → ℝ) (waveSpeed : ℝ) (n : EuclideanSpace ℝ (Fin d))
    {yP yM : Fin (d + 1 + 1) → ℝ}
    (hCP : 0 < yP (specIdx 0)) (hvP : velocityOfState (cpgMixture W R0 cpVal) yP = v₀)
    (hPP : yP thermoIdx = P₀)
    (hCM : 0 < yM (specIdx 0)) (hvM : velocityOfState (cpgMixture W R0 cpVal) yM = v₀)
    (hPM : yM thermoIdx = P₀) :
    let mix := cpgMixture W R0 cpVal
    let γ := cpVal / (cpVal - R0 / W)
    let F := laxFriedrichsFlux (consConvectiveFluxOfP mix P₀) waveSpeed
      (pressToCons mix yP) (pressToCons mix yM) n
    (P₀ / (γ - 1)) * (∑ r : Fin d, v₀ r * n r) - F thermoIdx +
      (∑ k : Fin d, v₀ k * F (momIdx k)) -
      ((1 / 2 : ℝ) * ∑ k : Fin d, v₀ k ^ 2) * W * F (specIdx 0) = 0 := by
  dsimp only; let mix := cpgMixture W R0 cpVal; let γ := cpVal / (cpVal - R0 / W)
  have hWm : mix.molarMass 0 = W := cpgMixture_molarMass_eq hW.ne' hR0.ne' hcv 0
  set yp := pressToCons mix yP; set ym := pressToCons mix yM
  set ρp := densityOfState mix yp; set ρm := densityOfState mix ym
  have hρ_eq : ∀ z : Fin (d + 1 + 1) → ℝ,
      densityOfState mix (pressToCons mix z) = W * z (specIdx 0) := fun z ↦ by
    simp [densityOfState_apply, pressToCons_apply, hWm]
  have hρp_ne : ρp ≠ 0 := by
    change densityOfState mix (pressToCons mix yP) ≠ 0
    rw [hρ_eq yP]; exact mul_ne_zero hW.ne' hCP.ne'
  have hρm_ne : ρm ≠ 0 := by
    change densityOfState mix (pressToCons mix yM) ≠ 0
    rw [hρ_eq yM]; exact mul_ne_zero hW.ne' hCM.ne'
  have hvp : velocityOfState mix yp = v₀ := by
    ext k; simpa [yp, velocityOfState_apply, pressToCons_apply, densityOfState_mkState,
      densityOfState_apply] using congrFun hvP k
  have hvm : velocityOfState mix ym = v₀ := by
    ext k; simpa [ym, velocityOfState_apply, pressToCons_apply, densityOfState_mkState,
      densityOfState_apply] using congrFun hvM k
  have hth : ∀ z : Fin (d + 1 + 1) → ℝ, 0 < z (specIdx 0) → velocityOfState mix z = v₀ →
      z thermoIdx = P₀ → pressToCons mix z thermoIdx =
        P₀ / (γ - 1) + (densityOfState mix (pressToCons mix z) / 2) * ∑ k : Fin d, v₀ k ^ 2 :=
    fun z hCz hvz hPz ↦ by
      have hC : speciesConc z = fun _ ↦ z (specIdx 0) := by ext s; fin_cases s; simp
      have hρz_ne : densityOfState mix z ≠ 0 := by
        simp only [densityOfState_apply, Fin.sum_univ_one, hWm]; exact mul_ne_zero hW.ne' hCz.ne'
      have hid := (cpgMixture_thermo_identities (W := W) (R0 := R0) (cpVal := cpVal)
        (C := z (specIdx 0)) (P := P₀) hW.ne' hR0.ne' hCz.ne' hcv).2.1
      rw [pressToCons_apply, mkState_thermoIdx, totalEnergyOfPress_apply, hPz, hC, hid,
        kineticEnergyOfState_eq_half_rho_sum_vel_sq hρz_ne, hvz]
      congr 2; simp only [densityOfState_apply, mkState_specIdx, Fin.sum_univ_one]
  have hF_th : laxFriedrichsFlux (consConvectiveFluxOfP mix P₀) waveSpeed yp ym n thermoIdx =
      (P₀ / (γ - 1) + P₀) * (∑ r : Fin d, n r * v₀ r) +
        (1 / 4 : ℝ) * (ρp + ρm) * (∑ k : Fin d, v₀ k ^ 2) * (∑ r : Fin d, n r * v₀ r) +
        (1 / 4 : ℝ) * waveSpeed * (ρp - ρm) * ∑ k : Fin d, v₀ k ^ 2 := by
    simp only [laxFriedrichsFlux_apply, consConvectiveFluxOfP_thermoIdx, hvp, hvm]
    dsimp only [yp, ym]; rw [hth yP hCP hvP hPP, hth yM hCM hvM hPM]
    change (1 / 2 : ℝ) * (∑ r : Fin d, n r * (v₀ r * (P₀ / (γ - 1) + ρp / 2 *
        (∑ k : Fin d, v₀ k ^ 2) + P₀) + v₀ r * (P₀ / (γ - 1) + ρm / 2 *
        (∑ k : Fin d, v₀ k ^ 2) + P₀))) + (1 / 2 : ℝ) * waveSpeed * _ = _
    rw [show (∑ r : Fin d, n r * (v₀ r * (P₀ / (γ - 1) + ρp / 2 * (∑ k : Fin d, v₀ k ^ 2) +
        P₀) + v₀ r * (P₀ / (γ - 1) + ρm / 2 * (∑ k : Fin d, v₀ k ^ 2) + P₀))) =
        (2 * (P₀ / (γ - 1) + P₀) + (ρp + ρm) / 2 * ∑ k : Fin d, v₀ k ^ 2) *
          ∑ r : Fin d, n r * v₀ r from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
  have hF_mom : (∑ k : Fin d, v₀ k *
      laxFriedrichsFlux (consConvectiveFluxOfP mix P₀) waveSpeed yp ym n (momIdx k)) =
      P₀ * (∑ r : Fin d, n r * v₀ r) +
        (1 / 2 : ℝ) * (ρp + ρm) * (∑ k : Fin d, v₀ k ^ 2) * (∑ r : Fin d, n r * v₀ r) +
        (1 / 2 : ℝ) * waveSpeed * (ρp - ρm) * ∑ k : Fin d, v₀ k ^ 2 := by
    have ht : ∀ k : Fin d, v₀ k *
        laxFriedrichsFlux (consConvectiveFluxOfP mix P₀) waveSpeed yp ym n (momIdx k) =
        v₀ k ^ 2 * ((1 / 2 : ℝ) * (ρp + ρm) * (∑ r : Fin d, n r * v₀ r) +
          (1 / 2 : ℝ) * waveSpeed * (ρp - ρm)) + P₀ * (n k * v₀ k) := fun k ↦ by
      rw [laxFriedrichsFlux_constVel_mom mix P₀ v₀ waveSpeed hρp_ne hvp hρm_ne hvm n k]; ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; ring
  have hF_spec : W *
      laxFriedrichsFlux (consConvectiveFluxOfP mix P₀) waveSpeed yp ym n (specIdx 0) =
      (1 / 2 : ℝ) * (ρp + ρm) * (∑ r : Fin d, n r * v₀ r) +
        (1 / 2 : ℝ) * waveSpeed * (ρp - ρm) := by
    have hs := laxFriedrichsFlux_constVel_specSum mix P₀ v₀ waveSpeed hvp hvm n
    simp only [Fin.sum_univ_one] at hs; rwa [hWm] at hs
  rw [hF_th, hF_mom, mul_assoc _ W, hF_spec,
    show (∑ r : Fin d, v₀ r * n r) = ∑ r : Fin d, n r * v₀ r from
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]; ring

/-- Monocomponent CPG pressure-equilibrium preservation under Lax--Friedrichs: in arbitrary
dimension `d`, conservative DG with the local Lax--Friedrichs flux preserves constant `(P₀, v₀)`
identically for a monocomponent calorically perfect gas across smooth or discontinuous facet
densities. -/
theorem cpg_laxFriedrichs_preserves_pressureEquilibrium (elem : PolyhedralDGElement d nf nb nq)
    {W R0 cpVal : ℝ} (hW : 0 < W) (hR0 : 0 < R0) (hcv : cpVal - R0 / W ≠ 0)
    (P₀ : ℝ) (v₀ : Fin d → ℝ) {y : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + 1) → ℝ}
    (hy : ContinuousOn y (closure elem.cell))
    (hC_pos : ∀ x ∈ closure elem.cell, 0 < y x (specIdx 0))
    (hv : ∀ x ∈ closure elem.cell, velocityOfState (cpgMixture W R0 cpVal) (y x) = v₀)
    (hP : ∀ x ∈ closure elem.cell, y x thermoIdx = P₀)
    {waveSpeed : Fin nf → EuclideanSpace ℝ (Fin d) → ℝ}
    {yPlus yMinus : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + 1) → ℝ}
    (hw : ∀ f : Fin nf, ContinuousOn (waveSpeed f) (elem.facet f))
    (hyPlus : ∀ f : Fin nf, ContinuousOn (yPlus f) (elem.facet f))
    (hyMinus : ∀ f : Fin nf, ContinuousOn (yMinus f) (elem.facet f))
    (hCPlus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, 0 < yPlus f x (specIdx 0))
    (hvPlus : ∀ f : Fin nf, ∀ x ∈ elem.facet f,
      velocityOfState (cpgMixture W R0 cpVal) (yPlus f x) = v₀)
    (hPPlus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, yPlus f x thermoIdx = P₀)
    (hCMinus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, 0 < yMinus f x (specIdx 0))
    (hvMinus : ∀ f : Fin nf, ∀ x ∈ elem.facet f,
      velocityOfState (cpgMixture W R0 cpVal) (yMinus f x) = v₀)
    (hPMinus : ∀ f : Fin nf, ∀ x ∈ elem.facet f, yMinus f x thermoIdx = P₀) :
    let mix := cpgMixture W R0 cpVal
    let numFlux := fun f x ↦ laxFriedrichsFlux (consConvectiveFluxOfP mix P₀) (waveSpeed f x)
      (pressToCons mix (yPlus f x)) (pressToCons mix (yMinus f x)) (elem.normals f)
    ∀ x ∈ elem.cell, consToPressTimeDeriv mix (y x) (consDGTimeDerivAt elem
        (fun z ↦ consConvectiveFluxOfP mix P₀ (pressToCons mix (y z))) numFlux x) = 0 := by
  dsimp only; let mix := cpgMixture W R0 cpVal; let γ := cpVal / (cpVal - R0 / W)
  let numFlux : Fin nf → EuclideanSpace ℝ (Fin d) → Fin (d + 1 + 1) → ℝ := fun f x ↦
    laxFriedrichsFlux (consConvectiveFluxOfP mix P₀) (waveSpeed f x)
      (pressToCons mix (yPlus f x)) (pressToCons mix (yMinus f x)) (elem.normals f)
  have hWm : mix.molarMass 0 = W := cpgMixture_molarMass_eq hW.ne' hR0.ne' hcv 0
  have hRc : mix.gasConst = R0 := cpgMixture_gasConst_eq hW.ne' hR0.ne' hcv
  have hpc_cont : ∀ (z : EuclideanSpace ℝ (Fin d) → Fin (d + 1 + 1) → ℝ) (f : Fin nf),
      ContinuousOn z (elem.facet f) → (∀ x ∈ elem.facet f, 0 < z x (specIdx 0)) →
      ContinuousOn (fun x ↦ pressToCons mix (z x)) (elem.facet f) := fun z f hz hCz ↦
    continuousOn_pressToCons mix (by rw [hRc]; exact hR0.ne') hz
      (fun x hx ↦ by
        simp only [densityOfState_apply, Fin.sum_univ_one]; rw [hWm]; exact mul_pos hW (hCz x hx))
      (fun x hx ↦ by
        simp only [totalMolarConc_apply, speciesConc_apply, Fin.sum_univ_one]
        exact (hCz x hx).ne')
  have hnum_cont : ∀ f a, ContinuousOn (fun x ↦ numFlux f x a) (elem.facet f) := fun f a ↦
    continuousOn_laxFriedrichsFlux elem mix P₀ hw
      (fun f ↦ hpc_cont (yPlus f) f (hyPlus f) (hCPlus f))
      (fun f ↦ hpc_cont (yMinus f) f (hyMinus f) (hCMinus f))
      (fun f x hx ↦ by
        simp only [pressToCons_apply, densityOfState_mkState,
          ThermallyPerfectMixture.densityOfConc_apply, Fin.sum_univ_one, speciesConc_apply]
        rw [hWm]; exact mul_pos hW (hCPlus f x hx))
      (fun f x hx ↦ by
        simp only [pressToCons_apply, densityOfState_mkState,
          ThermallyPerfectMixture.densityOfConc_apply, Fin.sum_univ_one, speciesConc_apply]
        rw [hWm]; exact mul_pos hW (hCMinus f x hx)) f a
  refine (cpg_pressureEquilibriumCondition_iff elem hW hR0 hcv P₀ v₀ hy hC_pos hv hP
    hnum_cont).mpr fun i ↦ ?_
  have hbc : Continuous (elem.basis i) := (elem.contDiffBasis i).continuous
  have hgg : (P₀ / (γ - 1)) * (∑ r : Fin d, v₀ r *
      ∫ x in elem.cell, fderiv ℝ (elem.basis i) x (EuclideanSpace.single r 1)) =
      ∑ f : Fin nf, elem.facetIntegral f fun x ↦
        elem.basis i x * ((P₀ / (γ - 1)) * ∑ r : Fin d, v₀ r * elem.normals f r) := by
    simp_rw [fun r ↦ elem.elem_divergence_const (elem.contDiffBasis i) r,
      mul_comm (elem.normals _ _) (elem.facetIntegral _ _)]
    rw [sum_mul_sum_comm v₀ (fun f ↦ elem.facetIntegral f (elem.basis i))
      (fun r f ↦ elem.normals f r), mul_sum_mul_comm (P₀ / (γ - 1)) _ _]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp_rw [PolyhedralDGElement.facetIntegral_def, ← integral_mul_const]
  rw [hgg, sum_const_mul_facetIntegral elem v₀
    (g := fun k f x ↦ elem.basis i x * numFlux f x (momIdx k))
    (fun k f ↦ hbc.continuousOn.mul (hnum_cont f (momIdx k))), mul_sum_facetIntegral]
  refine sum_facetIntegral_eq_zero_of_sub_add_sub elem
    (fun _ ↦ hbc.continuousOn.mul continuousOn_const)
    (fun f ↦ hbc.continuousOn.mul (hnum_cont f thermoIdx))
    (fun f ↦ continuousOn_finsetSum Finset.univ fun k _ ↦
      continuousOn_const.mul (hbc.continuousOn.mul (hnum_cont f (momIdx k))))
    (fun f ↦ continuousOn_const.mul (hbc.continuousOn.mul (hnum_cont f (specIdx 0))))
    fun f x hx ↦ ?_
  have hpt := cpg_laxFriedrichs_pointwise hW hR0 hcv P₀ v₀ (waveSpeed f x) (elem.normals f)
    (hCPlus f x hx) (hvPlus f x hx) (hPPlus f x hx)
    (hCMinus f x hx) (hvMinus f x hx) (hPMinus f x hx)
  rw [← mul_sum_mul_comm (elem.basis i x) v₀ (fun k ↦ numFlux f x (momIdx k))]
  linear_combination elem.basis i x * hpt

end PressureEquilibriumPreservation

end Papers.arxiv_2501_12532
